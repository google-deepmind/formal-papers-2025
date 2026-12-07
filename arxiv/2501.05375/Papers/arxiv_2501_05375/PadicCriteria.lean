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

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# DVR and `p`-adic Factorization Criteria for Power Series (`arXiv:2501.05375v2`)

Formalization of the discrete valuation domain and `p`-adic factorization and reducibility
criteria from Rishu Garg and Jitender Singh, *Some factorization results for formal power
series*:

* `theorem2G` and `remark_theorem2G_addVal`: upper bound `Ω_f ≤ min k (j + ℓ)` for power
  series over a DVR `R` (`th:2G` and following remark).
* `theorem2` and `theorem2_sharp_example`: upper bound `Ω_f ≤ min k j` over `ℤ` via
  localization at `(p)` (`th:2` and sharpness remark for `(p - X) ^ n`).
* `theoremA2_part1`, `theoremA2_poly_counterexample`, `theoremA2_part2`, and
  `theoremA2_two_factors_of_not_irreducible`: the `p`-adic reducibility criterion `th:A2`
  in `ℤ⟦X⟧` and `ℤ_[p][X]`, the counterexample `25 + 5X + 3X^2` in `ℤ[X]`, and the
  exact two-factor remark.

## Source correspondence

* `POWERSERIES2025v4.tex`:
  - Section 1 (`th:A2`, lines 122–128): `theoremA2_part1`, `theoremA2_poly_counterexample`,
    `theoremA2_part2`.
  - Section 2 (`th:2`, lines 157–174): `theorem2`, `theorem2_sharp_example`,
    `theoremA2_two_factors_of_not_irreducible`.
  - Section 2 (`th:2G`, lines 177–212): `theorem2G`, `remark_theorem2G_addVal`.

## Formalization Notes

See `README.md#formalization-notes` for `th:A2(ii)`: the polynomial `25 + 5z + 3z^2` is
irreducible in `ℤ[z]` yet has a root in `5 ℤ_[5]` (`theoremA2_poly_counterexample`), and the
repaired equivalence `theoremA2_part2` holds in `ℤ⟦X⟧` for polynomials of degree `≥ 2`.
-/

public section

open scoped Polynomial PowerSeries Topology

namespace Papers.arxiv_2501_05375

section DVRAndZCriteria

private theorem addVal_multiset_prod {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (s : Multiset R) :
    IsDiscreteValuationRing.addVal R s.prod =
      (s.map (IsDiscreteValuationRing.addVal R)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.prod_cons, IsDiscreteValuationRing.addVal_mul, ih,
      Multiset.map_cons, Multiset.sum_cons]

private theorem addVal_finset_prod {R ι : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (s : Finset ι) (f : ι → R) :
    IsDiscreteValuationRing.addVal R (∏ i ∈ s, f i) =
      ∑ i ∈ s, IsDiscreteValuationRing.addVal R (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.prod_insert his, IsDiscreteValuationRing.addVal_mul, ih, Finset.sum_insert his]

private theorem list_prod_eq_fin_prod {M : Type*} [CommMonoid M] (L : List M) :
    L.prod = ∏ i : Fin L.length, L[i] := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.prod_cons, ih]
    exact (Fin.prod_univ_succ (fun i : Fin (L.length + 1) ↦ (a :: L)[i])).symm

private theorem addVal_dvd_pow_of_le {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {π : R} (hπ : Irreducible π) (m : ℕ) {x : R}
    (hx : (m : ℕ∞) ≤ IsDiscreteValuationRing.addVal R x) : π ^ m ∣ x := by
  rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, hπ.addVal_pow]
  exact hx

/-- **Theorem 2G (`th:2G`)**: Let `R` be a discrete valuation ring with uniformizer `π`,
and let `f ∈ R⟦X⟧` satisfy `f(0) = u * π ^ k` with `u` a unit and `k > 0`. If `π ^ ℓ ∣ a_j`
and `¬ π ^ (ℓ + 1) ∣ a_j` for some `j ≥ 1` and `ℓ ≥ 0`, then `f` is nonzero, nonunit,
has `seriesFactorCount f ≤ min k (j + ℓ)`, and is irreducible whenever `k = 1` or
`(j = 1 ∧ ℓ = 0)`. -/
theorem theorem2G {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) (f : R⟦X⟧) {u : R} (hu : IsUnit u)
    {k : ℕ} (hk : 0 < k) (ha0 : PowerSeries.constantCoeff f = u * π ^ k)
    {ℓ j : ℕ} (hj : 1 ≤ j) (hdvd : π ^ ℓ ∣ PowerSeries.coeff j f)
    (hndvd : ¬ π ^ (ℓ + 1) ∣ PowerSeries.coeff j f) :
    f ≠ 0 ∧ ¬ IsUnit f ∧ seriesFactorCount f ≤ min k (j + ℓ) ∧
      ((k = 1 ∨ (j = 1 ∧ ℓ = 0)) → Irreducible f) := by
  have ha0_ne : PowerSeries.constantCoeff f ≠ 0 := by
    rw [ha0]
    exact mul_ne_zero hu.ne_zero (pow_ne_zero k hπ.ne_zero)
  have hf0 : f ≠ 0 := by
    intro h0
    apply ha0_ne
    simp [h0]
  have hfnu : ¬ IsUnit f := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ha0]
    intro hunit
    have hπu : IsUnit π := by
      have hd : π ∣ u * π ^ k := dvd_mul_of_dvd_right (dvd_pow_self π hk.ne') u
      exact isUnit_of_dvd_unit hd hunit
    exact hπ.not_isUnit hπu
  have hpos : 0 < seriesFactorCount f :=
    seriesFactorCount_pos_of_ne_zero_of_not_isUnit hf0 hfnu
  obtain ⟨s, hs_irr, hs_prod, hs_card⟩ :=
    exists_factors_prod_eq_of_seriesFactorCount_pos hf0 hpos
  have hs_ne0 : ∀ g ∈ s, PowerSeries.constantCoeff g ≠ 0 := by
    intro g hg hg0
    apply ha0_ne
    have hmap : PowerSeries.constantCoeff f = (s.map PowerSeries.constantCoeff).prod := by
      rw [← hs_prod]
      clear ha0_ne hf0 hfnu hpos hs_irr hs_prod hs_card hg hg0
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons x t ih => simp [Multiset.prod_cons, map_mul, ih]
    rw [hmap]
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨g, hg, hg0⟩)
  have hs_ge1 : ∀ g ∈ s,
      (1 : ℕ∞) ≤ IsDiscreteValuationRing.addVal R (PowerSeries.constantCoeff g) := by
    intro g hg
    have hg0 : PowerSeries.constantCoeff g ≠ 0 := hs_ne0 g hg
    have hgnu : ¬ IsUnit (PowerSeries.constantCoeff g) := by
      rw [← PowerSeries.isUnit_iff_constantCoeff]
      exact (hs_irr g hg).not_isUnit
    have hntop : IsDiscreteValuationRing.addVal R (PowerSeries.constantCoeff g) ≠ ⊤ :=
      IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hg0
    have hn0 : IsDiscreteValuationRing.addVal R (PowerSeries.constantCoeff g) ≠ 0 :=
      IsDiscreteValuationRing.addVal_eq_zero_iff.not.mpr hgnu
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hntop
    rw [← hn]
    have hn_ne : n ≠ 0 := fun h ↦ hn0 (by rw [← hn, h, Nat.cast_zero])
    exact ENat.natCast_le_natCast.mpr (Nat.pos_of_ne_zero hn_ne)
  have hk_bound : s.card ≤ k := by
    have hval0 : IsDiscreteValuationRing.addVal R (PowerSeries.constantCoeff f) = (k : ℕ∞) := by
      rw [ha0, IsDiscreteValuationRing.addVal_mul,
        IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hu, zero_add,
        IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_uniformizer hπ,
        nsmul_one]
    have hsum : IsDiscreteValuationRing.addVal R (PowerSeries.constantCoeff f) =
        ((s.map PowerSeries.constantCoeff).map
          (IsDiscreteValuationRing.addVal R)).sum := by
      have hmap : PowerSeries.constantCoeff f = (s.map PowerSeries.constantCoeff).prod := by
        rw [← hs_prod]
        clear ha0_ne hf0 hfnu hpos hs_irr hs_prod hs_card hs_ne0 hs_ge1 hval0
        induction s using Multiset.induction_on with
        | empty => simp
        | @cons x t ih => simp [Multiset.prod_cons, map_mul, ih]
      rw [hmap, addVal_multiset_prod]
    have hge_card : (s.card : ℕ∞) ≤
        ((s.map PowerSeries.constantCoeff).map
          (IsDiscreteValuationRing.addVal R)).sum := by
      have h1 : (Multiset.replicate s.card (1 : ℕ∞)).sum ≤
          (s.map (fun g ↦ IsDiscreteValuationRing.addVal R
            (PowerSeries.constantCoeff g))).sum := by
        clear ha0_ne hf0 hfnu hpos hs_irr hs_prod hs_card hs_ne0 hval0 hsum
        induction s using Multiset.induction_on with
        | empty => simp
        | @cons x t ih =>
          simp only [Multiset.card_cons, Multiset.replicate_succ, Multiset.sum_cons,
            Multiset.map_cons]
          exact add_le_add (hs_ge1 x (Multiset.mem_cons_self x t))
            (ih (fun y hy ↦ hs_ge1 y (Multiset.mem_cons_of_mem hy)))
      simpa [Multiset.sum_replicate, nsmul_one, Multiset.map_map, Function.comp_def] using h1
    rw [← hsum, hval0] at hge_card
    exact ENat.natCast_le_natCast.mp hge_card
  have hjl_bound : s.card ≤ j + ℓ := by
    by_contra hlt
    have hr_gt : j + ℓ < s.card := lt_of_not_ge hlt
    have hv_aj : IsDiscreteValuationRing.addVal R (PowerSeries.coeff j f) = (ℓ : ℕ∞) := by
      have hle : (ℓ : ℕ∞) ≤ IsDiscreteValuationRing.addVal R (PowerSeries.coeff j f) := by
        rw [← hπ.addVal_pow ℓ, IsDiscreteValuationRing.addVal_le_iff_dvd]
        exact hdvd
      have hnle : ¬ ((ℓ + 1 : ℕ) : ℕ∞) ≤
          IsDiscreteValuationRing.addVal R (PowerSeries.coeff j f) := by
        intro hle'
        exact hndvd (addVal_dvd_pow_of_le hπ (ℓ + 1) hle')
      have hntop : IsDiscreteValuationRing.addVal R (PowerSeries.coeff j f) ≠ ⊤ := by
        intro htop
        apply hnle
        rw [htop]
        exact le_top
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hntop
      rw [← hm] at hle hnle ⊢
      simp only [ENat.natCast_le_natCast] at hle hnle
      exact congrArg Nat.cast (by omega)
    let L : List R⟦X⟧ := s.toList
    have hL_len : L.length = s.card := Multiset.length_toList s
    let g : Fin L.length → R⟦X⟧ := fun i ↦ L[i]
    have hg_prod : (∏ i : Fin L.length, g i) = f := by
      rw [← list_prod_eq_fin_prod L, Multiset.prod_toList, hs_prod]
    have hg_ge1 : ∀ i : Fin L.length,
        (1 : ℕ∞) ≤ IsDiscreteValuationRing.addVal R (PowerSeries.constantCoeff (g i)) := by
      intro i
      apply hs_ge1 (L[i])
      rw [← Multiset.mem_toList]
      exact List.getElem_mem _
    have hdvd_sum : π ^ (ℓ + 1) ∣ PowerSeries.coeff j f := by
      rw [← hg_prod, PowerSeries.coeff_prod]
      refine Finset.dvd_sum fun α hα ↦ ?_
      have hsum_α : ∑ i : Fin L.length, α i = j :=
        (Finset.mem_finsuppAntidiag.mp hα).1
      let Z : Finset (Fin L.length) := Finset.univ.filter (fun i ↦ α i = 0)
      let P : Finset (Fin L.length) := Finset.univ.filter (fun i ↦ α i ≠ 0)
      have hP_card : P.card ≤ j := by
        calc P.card = ∑ _i ∈ P, 1 := by simp
          _ ≤ ∑ i ∈ P, α i := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hne := (Finset.mem_filter.mp hi).2
            omega
          _ ≤ ∑ i : Fin L.length, α i :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = j := hsum_α
      have hZP_disj : Disjoint Z P := by
        rw [Finset.disjoint_left]
        intro i hiZ hiP
        exact (Finset.mem_filter.mp hiP).2 (Finset.mem_filter.mp hiZ).2
      have hZP_union : Z ∪ P = Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Z, P]
        tauto
      have hcard_eq : Z.card + P.card = L.length := by
        rw [← Finset.card_union_of_disjoint hZP_disj, hZP_union, Finset.card_univ,
          Fintype.card_fin]
      have hZ_ge : ℓ + 1 ≤ Z.card := by omega
      refine addVal_dvd_pow_of_le hπ (ℓ + 1) ?_
      rw [addVal_finset_prod]
      have hZ_sum : (Z.card : ℕ∞) ≤
          ∑ i ∈ Z, IsDiscreteValuationRing.addVal R (PowerSeries.coeff (α i) (g i)) := by
        have h1 : ∑ _i ∈ Z, (1 : ℕ∞) ≤
            ∑ i ∈ Z, IsDiscreteValuationRing.addVal R (PowerSeries.coeff (α i) (g i)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi0 : α i = 0 := (Finset.mem_filter.mp hi).2
          rw [hi0, PowerSeries.coeff_zero_eq_constantCoeff]
          exact hg_ge1 i
        simpa using h1
      calc ((ℓ + 1 : ℕ) : ℕ∞) ≤ (Z.card : ℕ∞) := ENat.natCast_le_natCast.mpr hZ_ge
        _ ≤ ∑ i ∈ Z, IsDiscreteValuationRing.addVal R (PowerSeries.coeff (α i) (g i)) := hZ_sum
        _ ≤ ∑ i : Fin L.length,
            IsDiscreteValuationRing.addVal R (PowerSeries.coeff (α i) (g i)) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hle_top : ((ℓ + 1 : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal R (PowerSeries.coeff j f) := by
      rw [← hπ.addVal_pow (ℓ + 1), IsDiscreteValuationRing.addVal_le_iff_dvd]
      exact hdvd_sum
    rw [hv_aj] at hle_top
    have : ℓ + 1 ≤ ℓ := ENat.natCast_le_natCast.mp hle_top
    omega
  have hcount : seriesFactorCount f ≤ min k (j + ℓ) := by
    rw [← hs_card]
    exact le_min hk_bound hjl_bound
  refine ⟨hf0, hfnu, hcount, fun hcase ↦ ?_⟩
  have hle1 : seriesFactorCount f ≤ 1 := by
    rcases hcase with rfl | ⟨rfl, rfl⟩
    · exact hcount.trans (min_le_left 1 (j + ℓ))
    · exact hcount.trans ((min_le_right k (1 + 0)).trans (by simp))
  exact seriesFactorCount_eq_one_iff.mp (le_antisymm hle1 hpos)

/-- **Remark following Theorem 2G**: Using the DVR additive valuation
`IsDiscreteValuationRing.addVal R`, if `v(a_j) = ℓ` for `j ≥ 1` and `f(0) = u * π ^ k` (`k ≥ 1`),
then `seriesFactorCount f ≤ min k (j + ℓ)`. -/
theorem remark_theorem2G_addVal {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {π : R} (hπ : Irreducible π) (f : R⟦X⟧)
    {u : R} (hu : IsUnit u) {k : ℕ} (hk : 1 ≤ k)
    (ha0 : PowerSeries.constantCoeff f = u * π ^ k)
    {ℓ j : ℕ} (hj : 1 ≤ j)
    (hval : IsDiscreteValuationRing.addVal R (PowerSeries.coeff j f) = (ℓ : ℕ∞)) :
    seriesFactorCount f ≤ min k (j + ℓ) := by
  have hdvd : π ^ ℓ ∣ PowerSeries.coeff j f := by
    refine addVal_dvd_pow_of_le hπ ℓ ?_
    rw [hval]
  have hndvd : ¬ π ^ (ℓ + 1) ∣ PowerSeries.coeff j f := by
    intro h
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, hπ.addVal_pow (ℓ + 1), hval] at h
    have : ℓ + 1 ≤ ℓ := ENat.natCast_le_natCast.mp h
    omega
  exact (theorem2G hπ f hu hk ha0 hj hdvd hndvd).2.2.1

private theorem dvd_prime_of_dvd_pow_of_not_isUnit {p : ℤ} (hp : Prime p) {a : ℤ} {n : ℕ}
    (hnu : ¬ IsUnit a) (hdvd : a ∣ p ^ n) : p ∣ a := by
  by_contra hnp
  have hcop : IsCoprime p a := hp.coprime_iff_not_dvd.mpr hnp
  obtain ⟨x, y, hxy⟩ := hcop.pow_left
  exact hnu (isUnit_of_dvd_one (hxy ▸ dvd_add (dvd_mul_of_dvd_right hdvd x)
    (dvd_mul_of_dvd_right dvd_rfl y)))

/-- **Theorem 2 (`th:2`)**: Let `f ∈ ℤ⟦X⟧` have constant term `± p ^ k` (`p` prime, `k > 0`),
and suppose `¬ (p : ℤ) ∣ coeff j f` for some `j ≥ 1`. Then `f ≠ 0`, `¬ IsUnit f`,
`seriesFactorCount f ≤ min k j`, and `f` is irreducible if `k = 1` or `j = 1`. -/
theorem theorem2 (f : ℤ⟦X⟧) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k)
    (ha0 : PowerSeries.constantCoeff f = (p : ℤ) ^ k ∨
      PowerSeries.constantCoeff f = -((p : ℤ) ^ k))
    {j : ℕ} (hj : 1 ≤ j) (hndvd : ¬ (p : ℤ) ∣ PowerSeries.coeff j f) :
    f ≠ 0 ∧ ¬ IsUnit f ∧ seriesFactorCount f ≤ min k j ∧
      ((k = 1 ∨ j = 1) → Irreducible f) := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have ha0_ne : PowerSeries.constantCoeff f ≠ 0 := by
    have hpk : (p : ℤ) ^ k ≠ 0 := pow_ne_zero k (Int.natCast_ne_zero.mpr hp.ne_zero)
    rcases ha0 with h | h <;> rw [h]
    · exact hpk
    · exact neg_ne_zero.mpr hpk
  have hf0 : f ≠ 0 := fun h0 ↦ ha0_ne (by simp [h0])
  have hp_nu : ¬ IsUnit ((p : ℤ) ^ k) := by
    intro hu
    exact hp_int.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self (p : ℤ) hk.ne') hu)
  have hfnu : ¬ IsUnit f := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    rcases ha0 with h | h <;> rw [h]
    · exact hp_nu
    · exact fun hu ↦ hp_nu (neg_neg ((p : ℤ) ^ k) ▸ hu.neg)
  have hpos : 0 < seriesFactorCount f :=
    seriesFactorCount_pos_of_ne_zero_of_not_isUnit hf0 hfnu
  obtain ⟨s, hs_irr, hs_prod, hs_card⟩ :=
    exists_factors_prod_eq_of_seriesFactorCount_pos hf0 hpos
  have hP := isPrime_span_singleton_prime hp_int
  have : (Ideal.span ({(p : ℤ)} : Set ℤ)).IsPrime := hP.1
  let : IsDiscreteValuationRing (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) :=
    isDiscreteValuationRing_atPrime hp_int
  let φ : ℤ →+* Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ)) := algebraMap ℤ _
  have hφ_inj : Function.Injective φ :=
    IsLocalization.injective (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ)))
      (Ideal.span ({(p : ℤ)} : Set ℤ)).primeCompl_le_nonZeroDivisors
  have hπ : Irreducible (φ (p : ℤ)) := irreducible_algebraMap_atPrime hp_int
  have hmap0 : PowerSeries.map φ f ≠ 0 := by
    intro h0
    apply ha0_ne
    have hc : φ (PowerSeries.constantCoeff f) = 0 := by
      have h1 : PowerSeries.coeff 0 (PowerSeries.map φ f) = 0 := by simp [h0]
      rwa [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff] at h1
    exact hφ_inj (hc.trans (map_zero φ).symm)
  have hnu : ∀ g ∈ s, ¬ IsUnit (φ (PowerSeries.constantCoeff g)) := by
    intro g hg hu_loc
    have hgn : ¬ IsUnit (PowerSeries.constantCoeff g) := by
      rw [← PowerSeries.isUnit_iff_constantCoeff]
      exact (hs_irr g hg).not_isUnit
    have hdvd_prod : PowerSeries.constantCoeff g ∣ PowerSeries.constantCoeff f := by
      rw [← hs_prod]
      clear ha0_ne hf0 hfnu hpos hs_irr hs_prod hs_card hP hφ_inj hπ hmap0 hu_loc hgn
      induction s using Multiset.induction_on with
      | empty => exact False.elim (Multiset.notMem_zero g hg)
      | @cons x t ih =>
        rw [Multiset.prod_cons, map_mul]
        rcases Multiset.mem_cons.mp hg with rfl | hgt
        · exact dvd_mul_right _ _
        · exact dvd_mul_of_dvd_right (ih hgt) _
    have hdvd_pk : PowerSeries.constantCoeff g ∣ (p : ℤ) ^ k := by
      rcases ha0 with h | h <;> rw [h] at hdvd_prod
      · exact hdvd_prod
      · exact dvd_neg.mp hdvd_prod
    have hpdvd : (p : ℤ) ∣ PowerSeries.constantCoeff g :=
      dvd_prime_of_dvd_pow_of_not_isUnit hp_int hgn hdvd_pk
    exact hπ.not_isUnit (isUnit_of_dvd_unit (map_dvd φ hpdvd) hu_loc)
  have hcard_le : s.card ≤ seriesFactorCount (PowerSeries.map φ f) :=
    card_le_seriesFactorCount_map φ hs_prod hmap0 hnu
  have ha0_map : PowerSeries.constantCoeff (PowerSeries.map φ f) =
      (if PowerSeries.constantCoeff f = (p : ℤ) ^ k then (1 : _) else -1) *
        (φ (p : ℤ)) ^ k := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, ← map_pow]
    split_ifs with h
    · rw [h, one_mul]
    · have h' : PowerSeries.constantCoeff f = -((p : ℤ) ^ k) := ha0.resolve_left h
      rw [h', map_neg, neg_one_mul]
  have hu_map : IsUnit (if PowerSeries.constantCoeff f = (p : ℤ) ^ k then
      (1 : Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) else -1) := by
    split_ifs
    · exact isUnit_one
    · exact isUnit_one.neg
  have hndvd_map : ¬ (φ (p : ℤ)) ^ (0 + 1) ∣ PowerSeries.coeff j (PowerSeries.map φ f) := by
    rw [zero_add, pow_one, PowerSeries.coeff_map]
    intro hdvd
    obtain ⟨q, hq⟩ := hdvd
    have hval1 : ((1 : ℕ) : ℕ∞) ≤ pidAtPrimeAddVal hp_int (φ (PowerSeries.coeff j f)) := by
      rw [hq, (pidAtPrimeAddVal hp_int).map_mul, pidAtPrimeAddVal_algebraMap hp_int]
      exact le_self_add
    rw [natCast_le_pidAtPrimeAddVal_iff hp_int (PowerSeries.coeff j f) 1, pow_one] at hval1
    exact hndvd hval1
  have h2G := (theorem2G hπ (PowerSeries.map φ f) hu_map hk ha0_map hj (by simp) hndvd_map).2.2.1
  have hcount : seriesFactorCount f ≤ min k j := by
    rw [← hs_card]
    exact hcard_le.trans (by simpa using h2G)
  refine ⟨hf0, hfnu, hcount, fun hcase ↦ ?_⟩
  have hle1 : seriesFactorCount f ≤ 1 := by
    rcases hcase with rfl | rfl
    · exact hcount.trans (min_le_left 1 j)
    · exact hcount.trans (min_le_right k 1)
  exact seriesFactorCount_eq_one_iff.mp (le_antisymm hle1 hpos)

/-- **Sharpness Remark for Theorem 2**: For every prime `p` and `n > 0`,
`seriesFactorCount ((PowerSeries.C (p : ℤ) - PowerSeries.X) ^ n) = n`. -/
theorem theorem2_sharp_example (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : 0 < n) :
    seriesFactorCount ((PowerSeries.C (p : ℤ) - PowerSeries.X) ^ n) = n := by
  let g : ℤ⟦X⟧ := PowerSeries.C (p : ℤ) - PowerSeries.X
  have ha0 : PowerSeries.constantCoeff g = (p : ℤ) ^ 1 := by simp [g]
  have hndvd : ¬ (p : ℤ) ∣ PowerSeries.coeff 1 g := by
    simp only [g, map_sub, PowerSeries.coeff_C, one_ne_zero, ↓reduceIte,
      PowerSeries.coeff_X, zero_sub, dvd_neg]
    exact_mod_cast hp.not_dvd_one
  have hirr : Irreducible g :=
    (theorem2 g hp Nat.one_pos (Or.inl ha0) le_rfl hndvd).2.2.2 (Or.inl rfl)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hcard : seriesFactorCount (g ^ (m + 1)) = (Multiset.replicate (m + 1) g).card := by
    refine seriesFactorCount_eq_card_of_prod_associated
      (s := Multiset.replicate (m + 1) g) ?_ ?_
    · intro x hx
      rw [Multiset.eq_of_mem_replicate hx]
      exact hirr
    · rw [Multiset.prod_replicate]
  simpa [g] using hcard

end DVRAndZCriteria

section TheoremA2Lifting

private theorem padicInt_lifting_step {p : ℕ} [Fact p.Prime] (G₀ : ℤ_[p]⟦X⟧) (k₁ : ℕ) :
    ∃ (u : ℕ → ℤ_[p]) (b : ℕ → ℤ),
      u 0 = 1 ∧ b 0 = (p : ℤ) ^ k₁ ∧
      ∀ n : ℕ, u (n + 1) * (p : ℤ_[p]) ^ k₁ +
        ∑ i ∈ Finset.range (n + 1), u i * PowerSeries.coeff (n + 1 - i) G₀ =
          (b (n + 1) : ℤ_[p]) := by
  let F : (n : ℕ) → (∀ m < n, ℤ_[p] × ℤ) → ℤ_[p] × ℤ := fun n prev ↦
    match n with
    | 0 => (1, (p : ℤ) ^ k₁)
    | n + 1 =>
      let S : ℤ_[p] := ∑ i : Fin (n + 1),
        (prev i.1 i.isLt).1 * PowerSeries.coeff (n + 1 - i.1) G₀
      let m : ℤ := Classical.choose (exists_int_sub_dvd_pow S k₁)
      let hm := Classical.choose_spec (exists_int_sub_dvd_pow S k₁)
      let q : ℤ_[p] := Classical.choose hm
      (-q, m)
  let ub : ℕ → ℤ_[p] × ℤ := Nat.lt_wfRel.wf.fix F
  have hub : ∀ n, ub n = F n (fun m _ ↦ ub m) :=
    fun n ↦ WellFounded.fix_eq Nat.lt_wfRel.wf F n
  refine ⟨fun n ↦ (ub n).1, fun n ↦ (ub n).2, ?_, ?_, fun n ↦ ?_⟩
  · simp [hub 0, F]
  · simp [hub 0, F]
  · have hsucc := hub (n + 1)
    dsimp [F] at hsucc
    set S : ℤ_[p] := ∑ i : Fin (n + 1),
      (ub i.1).1 * PowerSeries.coeff (n + 1 - i.1) G₀
    have hS_eq : ∑ i ∈ Finset.range (n + 1),
        (ub i).1 * PowerSeries.coeff (n + 1 - i) G₀ = S := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (ub i).1 * PowerSeries.coeff (n + 1 - i) G₀)]
    let m : ℤ := Classical.choose (exists_int_sub_dvd_pow S k₁)
    have hm := Classical.choose_spec (exists_int_sub_dvd_pow S k₁)
    let q : ℤ_[p] := Classical.choose hm
    have hq : S - (m : ℤ_[p]) = (p : ℤ_[p]) ^ k₁ * q := Classical.choose_spec hm
    have hu_eq : (ub (n + 1)).1 = -q := congrArg Prod.fst hsucc
    have hb_eq : (ub (n + 1)).2 = m := congrArg Prod.snd hsucc
    dsimp only
    rw [hu_eq, hb_eq, hS_eq]
    calc (-q) * (p : ℤ_[p]) ^ k₁ + S
        = (-q) * (p : ℤ_[p]) ^ k₁ + ((m : ℤ_[p]) + (p : ℤ_[p]) ^ k₁ * q) := by
          rw [← hq, add_sub_cancel]
      _ = (m : ℤ_[p]) := by ring

private theorem exists_mul_eq_of_map_padicInt {p : ℕ} [Fact p.Prime] (f : ℤ⟦X⟧)
    {G₀ H₀ : ℤ_[p]⟦X⟧} {k₁ k₂ : ℕ}
    (hfac : f.map (Int.castRingHom ℤ_[p]) = G₀ * H₀)
    (hG₀ : PowerSeries.constantCoeff G₀ = (p : ℤ_[p]) ^ k₁)
    (hH₀ : PowerSeries.constantCoeff H₀ = (p : ℤ_[p]) ^ k₂) :
    ∃ B C : ℤ⟦X⟧, f = B * C ∧
      PowerSeries.constantCoeff B = (p : ℤ) ^ k₁ ∧
      PowerSeries.constantCoeff C = (p : ℤ) ^ k₂ := by
  obtain ⟨u, b, hu0, hb0, hub⟩ := padicInt_lifting_step G₀ k₁
  let U : ℤ_[p]⟦X⟧ := PowerSeries.mk u
  let B : ℤ⟦X⟧ := PowerSeries.mk b
  have hU0 : PowerSeries.constantCoeff U = (1 : ℤ_[p]ˣ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, hu0, Units.val_one]
  let V : ℤ_[p]⟦X⟧ := PowerSeries.invOfUnit U 1
  have hUV : U * V = 1 := PowerSeries.mul_invOfUnit U 1 hU0
  have hUG₀ : U * G₀ = B.map (Int.castRingHom ℤ_[p]) := by
    refine PowerSeries.ext fun r ↦ ?_
    rw [PowerSeries.coeff_map, Int.coe_castRingHom, PowerSeries.coeff_mk]
    cases r with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
        show PowerSeries.constantCoeff U = u 0 from by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk],
        hu0, one_mul, hG₀, hb0]
      push_cast
      rfl
    | succ n =>
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ PowerSeries.coeff i U * PowerSeries.coeff j G₀),
        Finset.sum_range_succ]
      simp only [U, PowerSeries.coeff_mk, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff,
        hG₀]
      rw [add_comm]
      exact hub n
  let H : ℤ_[p]⟦X⟧ := V * H₀
  have hBH : B.map (Int.castRingHom ℤ_[p]) * H = f.map (Int.castRingHom ℤ_[p]) := by
    calc B.map (Int.castRingHom ℤ_[p]) * H
        = (U * G₀) * (V * H₀) := by rw [hUG₀]
      _ = (U * V) * (G₀ * H₀) := by ring
      _ = f.map (Int.castRingHom ℤ_[p]) := by rw [hUV, one_mul, hfac]
  have hp_ne : (p : ℤ_[p]) ^ k₁ ≠ 0 := pow_ne_zero k₁ (NeZero.ne (p : ℤ_[p]))
  have hH_int : ∀ r : ℕ, ∃ c : ℤ, PowerSeries.coeff r H = (c : ℤ_[p]) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      have hcoeff : PowerSeries.coeff r (B.map (Int.castRingHom ℤ_[p]) * H) =
          PowerSeries.coeff r (f.map (Int.castRingHom ℤ_[p])) := by
        rw [hBH]
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ PowerSeries.coeff i (B.map (Int.castRingHom ℤ_[p])) *
            PowerSeries.coeff j H),
        Finset.sum_range_succ'] at hcoeff
      have hrange : ∀ i ∈ Finset.range r, ∃ c : ℤ,
          PowerSeries.coeff (r - (i + 1)) H = (c : ℤ_[p]) := by
        intro i hi
        have hlt : r - (i + 1) < r := by
          have := Finset.mem_range.mp hi
          omega
        exact ih _ hlt
      choose c hc using fun (i : ℕ) (hi : i ∈ Finset.range r) ↦ hrange i hi
      let S_int : ℤ := ∑ i ∈ (Finset.range r).attach,
        b (i.1 + 1) * c i.1 i.2
      have hS_cast : ∑ i ∈ Finset.range r,
          PowerSeries.coeff (i + 1) (B.map (Int.castRingHom ℤ_[p])) *
            PowerSeries.coeff (r - (i + 1)) H = (S_int : ℤ_[p]) := by
        rw [← Finset.sum_attach (Finset.range r)]
        push_cast [S_int]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [PowerSeries.coeff_map, Int.coe_castRingHom, PowerSeries.coeff_mk, hc i.1 i.2]
      rw [hS_cast] at hcoeff
      simp only [B, Nat.sub_zero, PowerSeries.coeff_map, Int.coe_castRingHom,
        PowerSeries.coeff_mk, hb0] at hcoeff
      have hmul : (p : ℤ_[p]) ^ k₁ * PowerSeries.coeff r H =
          ((PowerSeries.coeff r f - S_int : ℤ) : ℤ_[p]) := by
        push_cast at hcoeff ⊢
        linear_combination hcoeff
      have hdvd_padic : (p : ℤ_[p]) ^ k₁ ∣ ((PowerSeries.coeff r f - S_int : ℤ) : ℤ_[p]) :=
        ⟨PowerSeries.coeff r H, hmul.symm⟩
      rw [PadicInt.pow_p_dvd_int_iff] at hdvd_padic
      obtain ⟨c_r, hcr⟩ := hdvd_padic
      refine ⟨c_r, ?_⟩
      apply mul_left_cancel₀ hp_ne
      rw [hmul, hcr]
      push_cast
      ring
  choose c hc using hH_int
  let C : ℤ⟦X⟧ := PowerSeries.mk c
  have hC_map : C.map (Int.castRingHom ℤ_[p]) = H := by
    refine PowerSeries.ext fun r ↦ ?_
    rw [PowerSeries.coeff_map, Int.coe_castRingHom, PowerSeries.coeff_mk, hc r]
  have hBC_map : (B * C).map (Int.castRingHom ℤ_[p]) = f.map (Int.castRingHom ℤ_[p]) := by
    rw [map_mul, hC_map, hBH]
  have hBC : B * C = f := PowerSeries.map_injective _ Int.cast_injective hBC_map
  refine ⟨B, C, hBC.symm, ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, hb0]
  · apply Int.cast_injective (α := ℤ_[p])
    have hc0 : ((PowerSeries.constantCoeff C : ℤ) : ℤ_[p]) = PowerSeries.constantCoeff H := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
        ← hC_map, PowerSeries.coeff_map, Int.coe_castRingHom]
    rw [hc0]
    have hV0 : PowerSeries.constantCoeff V = 1 :=
      PowerSeries.constantCoeff_invOfUnit U 1
    rw [map_mul, hV0, one_mul, hH₀]
    push_cast
    rfl

end TheoremA2Lifting

section TheoremA2

private theorem padicInt_norm_sum_le {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (g : ι → ℤ_[p]) {B : ℝ} (hB : 0 ≤ B) (hg : ∀ i ∈ s, ‖g i‖ ≤ B) :
    ‖∑ i ∈ s, g i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    refine (PadicInt.nonarchimedean _ _).trans (max_le ?_ ?_)
    · exact hg a (Finset.mem_insert_self a s)
    · exact ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- **Theorem A2, part (i) (`th:A2`)**: Under the hypotheses of `th:A2` with `2 * m < n`,
`f` is reducible in both `ℤ⟦X⟧` and `ℤ_[p][X]`. -/
theorem theoremA2_part1 (f : ℤ[X]) {p : ℕ} [Fact p.Prime] {n m : ℕ} {γ : ℤ}
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hγ : 1 ≤ γ)
    (ha0 : f.coeff 0 = (p : ℤ) ^ n) (ha1 : f.coeff 1 = (p : ℤ) ^ m * γ)
    (hγp : ¬ (p : ℤ) ∣ γ)
    (hai : ∀ i, 2 ≤ i → i ≤ f.natDegree → ¬ (p : ℤ) ∣ f.coeff i)
    (hnm : 2 * m < n) :
    ¬ Irreducible (f : ℤ⟦X⟧) ∧ ¬ Irreducible (f.map (Int.castRingHom ℤ_[p])) := by
  have hp : p.Prime := Fact.out
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdeg_pos : 1 ≤ f.natDegree := by
    apply Polynomial.le_natDegree_of_ne_zero
    rw [ha1]
    exact mul_ne_zero (pow_ne_zero m (Int.natCast_ne_zero.mpr hp.ne_zero)) (by omega)
  by_cases hdeg1 : f.natDegree = 1
  · have hfeq : f = Polynomial.C ((p : ℤ) ^ m) *
        (Polynomial.C ((p : ℤ) ^ (n - m)) + Polynomial.C γ * Polynomial.X) := by
      ext i
      rcases i with _ | _ | i
      · simp only [ha0, Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_C_zero,
          Polynomial.coeff_X_zero, mul_zero, add_zero]
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      · simp only [ha1, Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_C,
          one_ne_zero, ↓reduceIte, zero_add, Polynomial.coeff_X_one, mul_one]
      · have hgt : f.natDegree < i + 2 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_C_mul,
          Polynomial.coeff_add, Polynomial.coeff_C,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), zero_add,
          Polynomial.coeff_C_mul, Polynomial.coeff_X,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), mul_zero, mul_zero]
    have h1 : ¬ Irreducible (f : ℤ⟦X⟧) := by
      have hfac : (f : ℤ⟦X⟧) = PowerSeries.C ((p : ℤ) ^ m) *
          (PowerSeries.C ((p : ℤ) ^ (n - m)) + PowerSeries.C γ * PowerSeries.X) := by
        rw [hfeq]
        push_cast
        rfl
      rw [hfac]
      intro hirr
      rcases hirr.isUnit_or_isUnit rfl with hu1 | hu2
      · rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C] at hu1
        exact hp_int.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self (p : ℤ) (by omega)) hu1)
      · rw [PowerSeries.isUnit_iff_constantCoeff, map_add, PowerSeries.constantCoeff_C,
          map_mul, PowerSeries.constantCoeff_X, mul_zero, add_zero] at hu2
        exact hp_int.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self (p : ℤ) (by omega)) hu2)
    have h2 : ¬ Irreducible (f.map (Int.castRingHom ℤ_[p])) := by
      have hfac : f.map (Int.castRingHom ℤ_[p]) = Polynomial.C ((p : ℤ_[p]) ^ m) *
          (Polynomial.C ((p : ℤ_[p]) ^ (n - m)) +
            Polynomial.C (γ : ℤ_[p]) * Polynomial.X) := by
        rw [hfeq]
        simp
      rw [hfac]
      intro hirr
      rcases hirr.isUnit_or_isUnit rfl with hu1 | hu2
      · rw [Polynomial.isUnit_C] at hu1
        have hpu : IsUnit (p : ℤ_[p]) :=
          isUnit_of_dvd_unit (dvd_pow_self (p : ℤ_[p]) (by omega)) hu1
        exact PadicInt.irreducible_p.not_isUnit hpu
      · have hγ_ne : (γ : ℤ_[p]) ≠ 0 := by
          intro h0
          have hd : (p : ℤ) ∣ γ := by
            rw [← PadicInt.norm_intCast_lt_one_iff, h0, norm_zero]
            exact zero_lt_one
          exact hγp hd
        have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hu2
        have hd1 : (Polynomial.C ((p : ℤ_[p]) ^ (n - m)) +
            Polynomial.C (γ : ℤ_[p]) * Polynomial.X).natDegree = 1 := by
          rw [add_comm]
          exact Polynomial.natDegree_linear hγ_ne
        omega
    exact ⟨h1, h2⟩
  · have hd : 2 ≤ f.natDegree := by omega
    have hP_exp : ∀ i : ℕ, 2 ≤ i → n < i * (n - m) := by
      intro i hi
      have hk1 : m + 1 ≤ n - m := by omega
      have h2k : n < 2 * (n - m) := by omega
      have hle : 2 * (n - m) ≤ i * (n - m) := Nat.mul_le_mul_right (n - m) hi
      omega
    let P : ℤ[X] := 1 + Polynomial.C γ * Polynomial.X +
      ∑ i ∈ Finset.Icc 2 f.natDegree,
        Polynomial.C (f.coeff i * (p : ℤ) ^ (i * (n - m) - n)) * Polynomial.X ^ i
    have hP_eval : ∀ t : ℤ_[p],
        (f.map (Int.castRingHom ℤ_[p])).eval ((p : ℤ_[p]) ^ (n - m) * t) =
          (p : ℤ_[p]) ^ n * P.aeval t := by
      intro t
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      have hsplit : ∑ i ∈ Finset.range (f.natDegree + 1),
          (Int.castRingHom ℤ_[p]) (f.coeff i) * ((p : ℤ_[p]) ^ (n - m) * t) ^ i =
          (Int.castRingHom ℤ_[p]) (f.coeff 0) +
            (Int.castRingHom ℤ_[p]) (f.coeff 1) * ((p : ℤ_[p]) ^ (n - m) * t) +
          ∑ i ∈ Finset.Icc 2 f.natDegree,
            (Int.castRingHom ℤ_[p]) (f.coeff i) * ((p : ℤ_[p]) ^ (n - m) * t) ^ i := by
        rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < f.natDegree + 1),
          Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < f.natDegree + 1)]
        change (Int.castRingHom ℤ_[p]) (f.coeff 0) * ((p : ℤ_[p]) ^ (n - m) * t) ^ 0 +
            ((Int.castRingHom ℤ_[p]) (f.coeff 1) * ((p : ℤ_[p]) ^ (n - m) * t) ^ 1 +
              ∑ x ∈ Finset.Ico 2 (Order.succ f.natDegree),
                (Int.castRingHom ℤ_[p]) (f.coeff x) * ((p : ℤ_[p]) ^ (n - m) * t) ^ x) = _
        rw [Finset.Ico_succ_right_eq_Icc]
        simp only [pow_zero, mul_one, pow_one]
        ring
      rw [hsplit, ha0, ha1]
      have haeval_P : P.aeval t = 1 + (γ : ℤ_[p]) * t +
          ∑ i ∈ Finset.Icc 2 f.natDegree,
            (f.coeff i : ℤ_[p]) * (p : ℤ_[p]) ^ (i * (n - m) - n) * t ^ i := by
        simp [P, map_add, map_mul, map_pow, map_sum, Polynomial.aeval_X]
      rw [haeval_P, mul_add, mul_add, Finset.mul_sum]
      congr 1
      · congr 1
        · simp
        · simp only [Int.coe_castRingHom]
          push_cast
          have hpow : (p : ℤ_[p]) ^ m * (p : ℤ_[p]) ^ (n - m) = (p : ℤ_[p]) ^ n := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          linear_combination ((γ : ℤ_[p]) * t) * hpow
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
        have hlt : n < i * (n - m) := hP_exp i hi2
        rw [Int.coe_castRingHom, mul_pow, ← pow_mul, mul_comm (n - m) i]
        have hpow : (p : ℤ_[p]) ^ (i * (n - m)) =
            (p : ℤ_[p]) ^ n * (p : ℤ_[p]) ^ (i * (n - m) - n) := by
          rw [← pow_add, Nat.add_sub_of_le hlt.le]
        rw [hpow]
        ring
    have hcop : IsCoprime γ (p : ℤ) := hp_int.coprime_iff_not_dvd.mpr hγp |>.symm
    obtain ⟨u, v, huv⟩ := hcop
    let a : ℤ_[p] := ((-u : ℤ) : ℤ_[p])
    have ha_norm : ‖a‖ = 1 := by
      rw [PadicInt.norm_intCast_eq_one_iff]
      refine ⟨-γ, v, ?_⟩
      linear_combination huv
    have hPa_lt : ‖P.aeval a‖ < 1 := by
      rw [PadicInt.norm_lt_one_iff_dvd]
      have hP_val : P.aeval a = ((1 + γ * (-u) : ℤ) : ℤ_[p]) +
          ∑ i ∈ Finset.Icc 2 f.natDegree,
            ((f.coeff i * (p : ℤ) ^ (i * (n - m) - n) * (-u) ^ i : ℤ) : ℤ_[p]) := by
        simp [P, a, map_add, map_mul, map_pow, map_sum, Polynomial.aeval_X]
      rw [hP_val]
      refine dvd_add ?_ (Finset.dvd_sum fun i hi ↦ ?_)
      · have heq : (1 + γ * (-u) : ℤ) = (p : ℤ) * v := by linear_combination -huv
        rw [heq]
        push_cast
        exact dvd_mul_right _ _
      · have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
        have hpos : 1 ≤ i * (n - m) - n := Nat.sub_pos_of_lt (hP_exp i hi2)
        have hdvd_i : (p : ℤ) ∣ f.coeff i * (p : ℤ) ^ (i * (n - m) - n) * (-u) ^ i :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by omega)) _) _
        exact map_dvd (Int.castRingHom ℤ_[p]) hdvd_i
    have hP'_norm : ‖P.derivative.aeval a‖ = 1 := by
      have hP'_eq : P.derivative = Polynomial.C γ +
          ∑ i ∈ Finset.Icc 2 f.natDegree,
            Polynomial.C (f.coeff i * (p : ℤ) ^ (i * (n - m) - n)) *
              (Polynomial.C (i : ℤ) * Polynomial.X ^ (i - 1)) := by
        simp only [P, map_add, Polynomial.derivative_one, zero_add, Polynomial.derivative_mul,
          Polynomial.derivative_C, zero_mul, Polynomial.derivative_X, mul_one, map_sum,
          Polynomial.derivative_X_pow, Polynomial.C_eq_natCast]
      have hsum_eq : P.derivative.aeval a = (γ : ℤ_[p]) +
          ∑ i ∈ Finset.Icc 2 f.natDegree,
            ((f.coeff i * (p : ℤ) ^ (i * (n - m) - n) * i : ℤ) : ℤ_[p]) * a ^ (i - 1) := by
        simp only [hP'_eq, map_add, map_sum, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X, show algebraMap ℤ ℤ_[p] = Int.castRingHom ℤ_[p] from rfl,
          Int.coe_castRingHom]
        refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        push_cast
        ring
      have htail_lt : ‖∑ i ∈ Finset.Icc 2 f.natDegree,
          ((f.coeff i * (p : ℤ) ^ (i * (n - m) - n) * i : ℤ) : ℤ_[p]) *
            a ^ (i - 1)‖ < 1 := by
        rw [PadicInt.norm_lt_one_iff_dvd]
        refine Finset.dvd_sum fun i hi ↦ ?_
        have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
        have hpos : 1 ≤ i * (n - m) - n := Nat.sub_pos_of_lt (hP_exp i hi2)
        have hdvd_i : (p : ℤ) ∣ f.coeff i * (p : ℤ) ^ (i * (n - m) - n) * i :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by omega)) _) _
        exact dvd_mul_of_dvd_left (map_dvd (Int.castRingHom ℤ_[p]) hdvd_i) _
      have hγ_norm : ‖(γ : ℤ_[p])‖ = 1 :=
        PadicInt.norm_intCast_eq_one_iff.mpr (hp_int.coprime_iff_not_dvd.mpr hγp).symm
      rw [hsum_eq, PadicInt.norm_add_eq_max_of_ne (by linarith), hγ_norm,
        max_eq_left htail_lt.le]
    have hhnorm : ‖P.aeval a‖ < ‖P.derivative.aeval a‖ ^ 2 := by
      rw [hP'_norm, one_pow]
      exact hPa_lt
    obtain ⟨t, ht_root, ht_dist, _, _⟩ := hensels_lemma hhnorm
    have ht_norm : ‖t‖ = 1 := by
      rw [hP'_norm] at ht_dist
      have hlt : ‖t - a‖ < ‖a‖ := by rwa [ha_norm]
      have hadd : t = (t - a) + a := by ring
      rw [hadd, PadicInt.norm_add_eq_max_of_ne (by linarith), max_eq_right hlt.le, ha_norm]
    have ht_unit : IsUnit t := PadicInt.isUnit_iff.mpr ht_norm
    let ρ : ℤ_[p] := (p : ℤ_[p]) ^ (n - m) * t
    have hρ_root : (f.map (Int.castRingHom ℤ_[p])).IsRoot ρ := by
      rw [Polynomial.IsRoot, hP_eval t, ht_root, mul_zero]
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hρ_root
    have hf_map_deg : (f.map (Int.castRingHom ℤ_[p])).natDegree = f.natDegree := by
      refine le_antisymm Polynomial.natDegree_map_le ?_
      apply Polynomial.le_natDegree_of_ne_zero
      rw [Polynomial.coeff_map, Int.coe_castRingHom]
      intro h0
      have hdvd_lead : (p : ℤ) ∣ f.leadingCoeff := by
        rw [← PadicInt.norm_intCast_lt_one_iff]
        change ‖((f.coeff f.natDegree : ℤ) : ℤ_[p])‖ < 1
        change ((f.coeff f.natDegree : ℤ) : ℤ_[p]) = 0 at h0
        rw [h0, norm_zero]
        exact zero_lt_one
      exact hai f.natDegree hd le_rfl hdvd_lead
    have h2 : ¬ Irreducible (f.map (Int.castRingHom ℤ_[p])) := by
      rw [hQ]
      intro hirr
      rcases hirr.isUnit_or_isUnit rfl with hu1 | hu2
      · have hd1 := Polynomial.natDegree_eq_zero_of_isUnit hu1
        rw [Polynomial.natDegree_X_sub_C] at hd1
        omega
      · have hne0 : f.map (Int.castRingHom ℤ_[p]) ≠ 0 := by
          intro h0
          rw [h0, Polynomial.natDegree_zero] at hf_map_deg
          omega
        rw [hQ] at hne0
        have hQ_ne0 : Q ≠ 0 := right_ne_zero_of_mul hne0
        have hdeg_mul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero ρ) hQ_ne0
        rw [← hQ, hf_map_deg, Polynomial.natDegree_X_sub_C] at hdeg_mul
        have hQ_deg0 := Polynomial.natDegree_eq_zero_of_isUnit hu2
        omega
    have h1 : ¬ Irreducible (f : ℤ⟦X⟧) := by
      obtain ⟨ut, hut⟩ := ht_unit
      let u₀ : ℤ_[p]ˣ := -ut
      let G₀ : ℤ_[p]⟦X⟧ := PowerSeries.C ((u₀⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) *
        ((Polynomial.X - Polynomial.C ρ : ℤ_[p][X]) : ℤ_[p]⟦X⟧)
      let H₀ : ℤ_[p]⟦X⟧ := PowerSeries.C (u₀ : ℤ_[p]) * (Q : ℤ_[p]⟦X⟧)
      have hfac_ps : (f : ℤ⟦X⟧).map (Int.castRingHom ℤ_[p]) = G₀ * H₀ := by
        rw [← Polynomial.polynomial_map_coe, hQ, Polynomial.coe_mul]
        have hinv : PowerSeries.C ((u₀⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * PowerSeries.C (u₀ : ℤ_[p]) =
            (1 : ℤ_[p]⟦X⟧) := by
          rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
        calc ((Polynomial.X - Polynomial.C ρ : ℤ_[p][X]) : ℤ_[p]⟦X⟧) * (Q : ℤ_[p]⟦X⟧)
            = (PowerSeries.C ((u₀⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * PowerSeries.C (u₀ : ℤ_[p])) *
                (((Polynomial.X - Polynomial.C ρ : ℤ_[p][X]) : ℤ_[p]⟦X⟧) *
                  (Q : ℤ_[p]⟦X⟧)) := by rw [hinv, one_mul]
          _ = G₀ * H₀ := by dsimp [G₀, H₀]; ring
      have hG₀ : PowerSeries.constantCoeff G₀ = (p : ℤ_[p]) ^ (n - m) := by
        simp only [G₀, map_mul, PowerSeries.constantCoeff_C, Polynomial.constantCoeff_coe,
          Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
        have hρ_eq : -ρ = (u₀ : ℤ_[p]) * (p : ℤ_[p]) ^ (n - m) := by
          dsimp [ρ, u₀]
          rw [← hut]
          ring
        rw [hρ_eq, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      have hH₀ : PowerSeries.constantCoeff H₀ = (p : ℤ_[p]) ^ m := by
        have hprod : PowerSeries.constantCoeff G₀ * PowerSeries.constantCoeff H₀ =
            (p : ℤ_[p]) ^ n := by
          rw [← map_mul, ← hfac_ps, ← PowerSeries.coeff_zero_eq_constantCoeff,
            PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
            Polynomial.constantCoeff_coe, ha0]
          simp
        rw [hG₀] at hprod
        have hn_eq : (p : ℤ_[p]) ^ n = (p : ℤ_[p]) ^ (n - m) * (p : ℤ_[p]) ^ m := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [hn_eq] at hprod
        exact mul_left_cancel₀ (pow_ne_zero (n - m) (NeZero.ne (p : ℤ_[p]))) hprod
      obtain ⟨B, C, hBC, hB0, hC0⟩ :=
        exists_mul_eq_of_map_padicInt (f : ℤ⟦X⟧) hfac_ps hG₀ hH₀
      intro hirr
      rw [hBC] at hirr
      rcases hirr.isUnit_or_isUnit rfl with huB | huC
      · rw [PowerSeries.isUnit_iff_constantCoeff, hB0] at huB
        exact hp_int.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self (p : ℤ) (by omega)) huB)
      · rw [PowerSeries.isUnit_iff_constantCoeff, hC0] at huC
        exact hp_int.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self (p : ℤ) (by omega)) huC)
    exact ⟨h1, h2⟩

/-- **Counterexample to the literal `ℤ[z]` statement of `th:A2(ii)`**:
The polynomial `f(X) = 25 + 5X + 3X^2 ∈ ℤ[X]` satisfies all hypotheses of `th:A2`
(`p = 5`, `n = 2`, `m = 1`, `γ = 1`, `n ≤ 2m`) and is irreducible in `ℤ[X]`, yet has a
root `ρ ∈ 5 ℤ_[5]`. -/
theorem theoremA2_poly_counterexample :
    let f : ℤ[X] :=
      Polynomial.C 25 + Polynomial.C 5 * Polynomial.X + Polynomial.C 3 * Polynomial.X ^ 2
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    f.natDegree = 2 ∧
    f.coeff 0 = (5 : ℤ) ^ 2 ∧
    f.coeff 1 = (5 : ℤ) ^ 1 * 1 ∧
    ¬ (5 : ℤ) ∣ 1 ∧
    (∀ i, 2 ≤ i → i ≤ f.natDegree → ¬ (5 : ℤ) ∣ f.coeff i) ∧
    (2 : ℕ) ≤ 2 * 1 ∧
    Irreducible f ∧
    ∃ ρ : ℤ_[5], (5 : ℤ_[5]) ∣ ρ ∧ (f.map (Int.castRingHom ℤ_[5])).IsRoot ρ := by
  let f : ℤ[X] :=
    Polynomial.C 25 + Polynomial.C 5 * Polynomial.X + Polynomial.C 3 * Polynomial.X ^ 2
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hdeg : f.natDegree = 2 := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [show N ≠ 0 by omega, show N ≠ 1 by omega, show N ≠ 2 by omega]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      norm_num
  have hc0 : f.coeff 0 = (5 : ℤ) ^ 2 := by norm_num [f]
  have hc1 : f.coeff 1 = (5 : ℤ) ^ 1 * 1 := by norm_num [f]
  have hc2 : f.coeff 2 = 3 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    norm_num
  have h5nd1 : ¬ (5 : ℤ) ∣ 1 := by norm_num
  have hai : ∀ i, 2 ≤ i → i ≤ f.natDegree → ¬ (5 : ℤ) ∣ f.coeff i := by
    intro i hi1 hi2
    have : i = 2 := by omega
    subst this
    rw [hc2]
    norm_num
  have hirr_f : Irreducible f := by
    have hfQ : Irreducible (f.map (Int.castRingHom ℚ)) := by
      refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx ↦ ?_
      · have hdegQ : (f.map (Int.castRingHom ℚ)).natDegree = 2 := by
          rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
        rw [hdegQ, Finset.mem_Icc]
        omega
      · rw [Polynomial.IsRoot, Polynomial.eval_map] at hx
        have hval : f.eval₂ (Int.castRingHom ℚ) x = 25 + 5 * x + 3 * x ^ 2 := by
          simp [f]
        rw [hval] at hx
        have hpos : (0 : ℚ) < 12 * (25 + 5 * x + 3 * x ^ 2) := by
          have : 12 * (25 + 5 * x + 3 * x ^ 2) = (6 * x + 5) ^ 2 + 275 := by ring
          rw [this]
          positivity
        linarith
    have hf_ne0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hc0
    refine ⟨?_, fun {g h} hgh ↦ ?_⟩
    · intro hu
      have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · have hmap_eq : f.map (Int.castRingHom ℚ) =
          g.map (Int.castRingHom ℚ) * h.map (Int.castRingHom ℚ) := by
        rw [hgh, Polynomial.map_mul]
      rcases hfQ.isUnit_or_isUnit hmap_eq with hug | huh
      · have hgd : g.natDegree = 0 := by
          have h1 := Polynomial.natDegree_eq_zero_of_isUnit hug
          rwa [Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at h1
        rw [Polynomial.eq_C_of_natDegree_eq_zero hgd] at hgh ⊢
        have hc_dvd1 : g.coeff 0 ∣ f.coeff 1 := by
          rw [hgh, Polynomial.coeff_C_mul]
          exact dvd_mul_right _ _
        have hc_dvd2 : g.coeff 0 ∣ f.coeff 2 := by
          rw [hgh, Polynomial.coeff_C_mul]
          exact dvd_mul_right _ _
        rw [hc1] at hc_dvd1
        rw [hc2] at hc_dvd2
        have hc_dvd_one : g.coeff 0 ∣ 1 := by
          have : (1 : ℤ) = 2 * 3 - 5 * 1 := by norm_num
          rw [this]
          exact dvd_sub (dvd_mul_of_dvd_right hc_dvd2 2) hc_dvd1
        exact Or.inl (Polynomial.isUnit_C.mpr (isUnit_of_dvd_one hc_dvd_one))
      · have hhd : h.natDegree = 0 := by
          have h1 := Polynomial.natDegree_eq_zero_of_isUnit huh
          rwa [Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at h1
        rw [Polynomial.eq_C_of_natDegree_eq_zero hhd] at hgh ⊢
        have hc_dvd1 : h.coeff 0 ∣ f.coeff 1 := by
          rw [hgh, Polynomial.coeff_mul_C]
          exact dvd_mul_left _ _
        have hc_dvd2 : h.coeff 0 ∣ f.coeff 2 := by
          rw [hgh, Polynomial.coeff_mul_C]
          exact dvd_mul_left _ _
        rw [hc1] at hc_dvd1
        rw [hc2] at hc_dvd2
        have hc_dvd_one : h.coeff 0 ∣ 1 := by
          have : (1 : ℤ) = 2 * 3 - 5 * 1 := by norm_num
          rw [this]
          exact dvd_sub (dvd_mul_of_dvd_right hc_dvd2 2) hc_dvd1
        exact Or.inr (Polynomial.isUnit_C.mpr (isUnit_of_dvd_one hc_dvd_one))
  have hroot : ∃ ρ : ℤ_[5], (5 : ℤ_[5]) ∣ ρ ∧ (f.map (Int.castRingHom ℤ_[5])).IsRoot ρ := by
    have hfa : f.aeval (5 : ℤ_[5]) = (5 : ℤ_[5]) ^ 3 := by
      simp only [f, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      norm_num
    have hf'a : f.derivative.aeval (5 : ℤ_[5]) = (5 : ℤ_[5]) * (7 : ℤ_[5]) := by
      have hderiv : f.derivative = Polynomial.C 5 + Polynomial.C 6 * Polynomial.X := by
        simp only [f, map_add, Polynomial.derivative_C, zero_add, Polynomial.derivative_mul,
          zero_mul, Polynomial.derivative_X, mul_one, Polynomial.derivative_X_pow]
        ext i
        rcases i with _ | _ | i <;> simp [Polynomial.coeff_X]
      rw [hderiv]
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      norm_num
    have hn_fa : ‖f.aeval (5 : ℤ_[5])‖ = (5 : ℝ) ^ (-3 : ℤ) := by
      rw [hfa]
      change ‖((5 : ℕ) : ℤ_[5]) ^ 3‖ = (5 : ℝ) ^ (-3 : ℤ)
      rw [PadicInt.norm_p_pow 3]
      norm_num
    have hn_f'a : ‖f.derivative.aeval (5 : ℤ_[5])‖ = (5 : ℝ)⁻¹ := by
      rw [hf'a, norm_mul]
      change ‖((5 : ℕ) : ℤ_[5])‖ * ‖((7 : ℤ) : ℤ_[5])‖ = (5 : ℝ)⁻¹
      rw [PadicInt.norm_p]
      have h7 : ‖((7 : ℤ) : ℤ_[5])‖ = 1 := by
        rw [PadicInt.norm_intCast_eq_one_iff]
        decide
      rw [h7, mul_one]
      norm_num
    have hh : ‖f.aeval (5 : ℤ_[5])‖ < ‖f.derivative.aeval (5 : ℤ_[5])‖ ^ 2 := by
      rw [hn_fa, hn_f'a]
      norm_num
    obtain ⟨ρ, hρ_root, hρ_dist, _, _⟩ := hensels_lemma hh
    refine ⟨ρ, ?_, ?_⟩
    · change ((5 : ℕ) : ℤ_[5]) ∣ ρ
      rw [← PadicInt.norm_lt_one_iff_dvd]
      have h5_lt : ‖(5 : ℤ_[5])‖ < 1 := by
        change ‖((5 : ℕ) : ℤ_[5])‖ < 1
        rw [PadicInt.norm_p]
        norm_num
      have hdist_lt : ‖ρ - 5‖ < 1 := lt_trans hρ_dist (by rw [hn_f'a]; norm_num)
      have hsum : ρ = (ρ - 5) + 5 := by ring
      rw [hsum]
      exact PadicInt.norm_lt_one_add hdist_lt h5_lt
    · rw [Polynomial.IsRoot, Polynomial.eval_map]
      exact hρ_root
  exact ⟨hdeg, hc0, hc1, h5nd1, hai, by omega, hirr_f, hroot⟩

/-- **Theorem A2, part (ii) (`th:A2`, repaired in `ℤ⟦X⟧` for `deg f ≥ 2`)**: Under the
hypotheses of `th:A2` with `2 ≤ f.natDegree` and `n ≤ 2 * m` (noting `1 ≤ m` follows from
`2 ≤ n ≤ 2 * m`, and `1 ≤ γ` is unnecessary), `f` is reducible in `ℤ⟦X⟧` if and only if
`f` has a `p`-adic integer root `ρ ∈ p ℤ_[p]`. -/
theorem theoremA2_part2 (f : ℤ[X]) {p : ℕ} [Fact p.Prime] {n m : ℕ} {γ : ℤ}
    (hn : 2 ≤ n) (ha0 : f.coeff 0 = (p : ℤ) ^ n) (ha1 : f.coeff 1 = (p : ℤ) ^ m * γ)
    (hγp : ¬ (p : ℤ) ∣ γ)
    (hai : ∀ i, 2 ≤ i → i ≤ f.natDegree → ¬ (p : ℤ) ∣ f.coeff i)
    (hd : 2 ≤ f.natDegree) (hnm : n ≤ 2 * m) :
    ¬ Irreducible (f : ℤ⟦X⟧) ↔
      ∃ ρ : ℤ_[p], (p : ℤ_[p]) ∣ ρ ∧ (f.map (Int.castRingHom ℤ_[p])).IsRoot ρ := by
  have hp : p.Prime := Fact.out
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  constructor
  · intro hred
    have ha0_ne : PowerSeries.constantCoeff (f : ℤ⟦X⟧) ≠ 0 := by
      rw [Polynomial.constantCoeff_coe, ha0]
      exact pow_ne_zero n (Int.natCast_ne_zero.mpr hp.ne_zero)
    have hf0 : (f : ℤ⟦X⟧) ≠ 0 := fun h0 ↦ ha0_ne (by simp [h0])
    have hfnu : ¬ IsUnit (f : ℤ⟦X⟧) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe, ha0]
      intro hu
      exact hp_int.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self (p : ℤ) (by omega)) hu)
    have hfact : ∃ g h : ℤ⟦X⟧, (f : ℤ⟦X⟧) = g * h ∧ ¬ IsUnit g ∧ ¬ IsUnit h := by
      by_contra hno
      push Not at hno
      apply hred
      refine ⟨hfnu, fun {g h} hgh ↦ ?_⟩
      by_contra hboth
      push Not at hboth
      exact hboth.2 (hno g h hgh hboth.1)
    obtain ⟨g, h, hgh, hgnu, hhnu⟩ := hfact
    have hg0_nu : ¬ IsUnit (PowerSeries.constantCoeff g) := by
      rwa [← PowerSeries.isUnit_iff_constantCoeff]
    have hh0_nu : ¬ IsUnit (PowerSeries.constantCoeff h) := by
      rwa [← PowerSeries.isUnit_iff_constantCoeff]
    have hconst : PowerSeries.constantCoeff g * PowerSeries.constantCoeff h = (p : ℤ) ^ n := by
      rw [← map_mul, ← hgh, Polynomial.constantCoeff_coe, ha0]
    have hpg0 : (p : ℤ) ∣ PowerSeries.constantCoeff g :=
      dvd_prime_of_dvd_pow_of_not_isUnit hp_int hg0_nu ⟨_, hconst.symm⟩
    have hph0 : (p : ℤ) ∣ PowerSeries.constantCoeff h :=
      dvd_prime_of_dvd_pow_of_not_isUnit hp_int hh0_nu ⟨_, by rw [mul_comm, hconst]⟩
    have hpa2 : ¬ (p : ℤ) ∣ f.coeff 2 := hai 2 le_rfl hd
    have hpg1 : ¬ (p : ℤ) ∣ PowerSeries.coeff 1 g := by
      intro hp1
      apply hpa2
      have hc2 : f.coeff 2 = PowerSeries.coeff 0 g * PowerSeries.coeff 2 h +
          PowerSeries.coeff 1 g * PowerSeries.coeff 1 h +
          PowerSeries.coeff 2 g * PowerSeries.coeff 0 h := by
        rw [← Polynomial.coeff_coe, hgh, PowerSeries.coeff_mul]
        have : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := rfl
        rw [this]
        simp [Finset.sum_insert]
        ring
      rw [hc2]
      refine dvd_add (dvd_add ?_ ?_) ?_
      · exact dvd_mul_of_dvd_left (by simpa using hpg0) _
      · exact dvd_mul_of_dvd_left hp1 _
      · exact dvd_mul_of_dvd_right (by simpa using hph0) _
    have hex_r : ∀ N : ℕ, f.natDegree ≤ N →
        ∃ r : ℤ_[p], (g.trunc (N + 1)).aeval r = 0 ∧ ‖r‖ ≤ (p : ℝ)⁻¹ := by
      intro N hN
      let gN : ℤ[X] := g.trunc (N + 1)
      have hgN0 : ‖gN.aeval (0 : ℤ_[p])‖ < 1 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero]
        have hc0 : gN.coeff 0 = PowerSeries.constantCoeff g := by
          simp [gN, PowerSeries.coeff_trunc]
        rw [hc0, show (algebraMap ℤ ℤ_[p]) (PowerSeries.constantCoeff g) =
          ((PowerSeries.constantCoeff g : ℤ) : ℤ_[p]) from rfl]
        exact PadicInt.norm_intCast_lt_one_iff.mpr hpg0
      have hgN1 : ‖gN.derivative.aeval (0 : ℤ_[p])‖ = 1 := by
        have hderiv0 : gN.derivative.coeff 0 = PowerSeries.coeff 1 g := by
          rw [Polynomial.coeff_derivative]
          simp [gN, PowerSeries.coeff_trunc, show (1 : ℕ) < N + 1 by omega]
        have hval : gN.derivative.aeval (0 : ℤ_[p]) =
            ((PowerSeries.coeff 1 g : ℤ) : ℤ_[p]) := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, hderiv0]
          rfl
        rw [hval, PadicInt.norm_intCast_eq_one_iff]
        exact (hp_int.coprime_iff_not_dvd.mpr hpg1).symm
      have hhN : ‖gN.aeval (0 : ℤ_[p])‖ < ‖gN.derivative.aeval (0 : ℤ_[p])‖ ^ 2 := by
        rw [hgN1, one_pow]
        exact hgN0
      obtain ⟨r, hr0, hr_dist, _, _⟩ := hensels_lemma hhN
      refine ⟨r, hr0, ?_⟩
      have hr_lt1 : ‖r‖ < 1 := by simpa [hgN1] using hr_dist
      rw [PadicInt.norm_lt_one_iff_dvd] at hr_lt1
      obtain ⟨w, rfl⟩ := hr_lt1
      rw [norm_mul, PadicInt.norm_p]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p)) (PadicInt.norm_le_one w)
    choose r hr_root hr_norm using fun N (hN : f.natDegree ≤ N) ↦ hex_r N hN
    let s : ℕ → ℤ_[p] := fun k ↦ r (f.natDegree + k) (Nat.le_add_right _ k)
    obtain ⟨ρ, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_univ : IsCompact (Set.univ : Set ℤ_[p])).tendsto_subseq
        (fun k ↦ Set.mem_univ (s k))
    have hρ_norm : ‖ρ‖ ≤ (p : ℝ)⁻¹ := by
      refine le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hφ_lim) ?_
      exact Filter.Eventually.of_forall fun k ↦ hr_norm _ _
    have hρ_dvd : (p : ℤ_[p]) ∣ ρ := by
      rw [← PadicInt.norm_lt_one_iff_dvd]
      have hp_inv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
      exact lt_of_le_of_lt hρ_norm hp_inv_lt
    have hf_bound : ∀ k : ℕ, ‖f.aeval (s k)‖ ≤ ((p : ℝ)⁻¹) ^ (f.natDegree + k + 1) := by
      intro k
      let N := f.natDegree + k
      have hdvd_X : Polynomial.X ^ (N + 1) ∣ g.trunc (N + 1) * h.trunc (N + 1) - f := by
        rw [Polynomial.X_pow_dvd_iff]
        intro d hd_lt
        rw [Polynomial.coeff_sub, sub_eq_zero, ← Polynomial.coeff_coe, Polynomial.coe_mul,
          ← PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc g h hd_lt, ← hgh,
          Polynomial.coeff_coe]
      obtain ⟨Q, hQ⟩ := hdvd_X
      have heval : (g.trunc (N + 1)).aeval (s k) * (h.trunc (N + 1)).aeval (s k) -
          f.aeval (s k) = (s k) ^ (N + 1) * Q.aeval (s k) := by
        rw [← map_mul, ← map_sub, hQ, map_mul, map_pow, Polynomial.aeval_X]
      have hzero : (g.trunc (N + 1)).aeval (s k) = 0 := hr_root _ _
      rw [hzero, zero_mul, zero_sub] at heval
      have hneg : f.aeval (s k) = -((s k) ^ (N + 1) * Q.aeval (s k)) := by
        linear_combination -heval
      rw [hneg, norm_neg, norm_mul, norm_pow]
      have h1 : ‖s k‖ ^ (N + 1) ≤ ((p : ℝ)⁻¹) ^ (N + 1) :=
        pow_le_pow_left₀ (norm_nonneg _) (hr_norm _ _) _
      have h2 : ‖Q.aeval (s k)‖ ≤ 1 := PadicInt.norm_le_one _
      calc ‖s k‖ ^ (N + 1) * ‖Q.aeval (s k)‖
          ≤ ((p : ℝ)⁻¹) ^ (N + 1) * 1 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = ((p : ℝ)⁻¹) ^ (f.natDegree + k + 1) := by rw [mul_one]
    have hcont : Continuous (fun x : ℤ_[p] ↦ ‖f.aeval x‖) :=
      continuous_norm.comp (Polynomial.continuous_aeval f)
    have hlim1 : Filter.Tendsto (fun k ↦ ‖f.aeval (s (φ k))‖) Filter.atTop (𝓝 ‖f.aeval ρ‖) :=
      hcont.continuousAt.tendsto.comp hφ_lim
    have hp_inv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
    have hp_inv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    have hlim_pow : Filter.Tendsto (fun k : ℕ ↦ ((p : ℝ)⁻¹) ^ k) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hp_inv_nonneg hp_inv_lt1
    have hlim0 : Filter.Tendsto (fun k ↦ ‖f.aeval (s (φ k))‖) Filter.atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_pow
        (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
      refine (hf_bound (φ k)).trans ?_
      have hk_le : k ≤ φ k := hφ_mono.id_le k
      exact pow_le_pow_of_le_one hp_inv_nonneg hp_inv_lt1.le (by omega)
    have hnorm0 : ‖f.aeval ρ‖ = 0 := tendsto_nhds_unique hlim1 hlim0
    refine ⟨ρ, hρ_dvd, ?_⟩
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    exact norm_eq_zero.mp hnorm0
  · rintro ⟨ρ, hρ_dvd, hρ_root⟩
    have hρ_ne0 : ρ ≠ 0 := by
      intro h0
      rw [Polynomial.IsRoot, h0, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
        Int.coe_castRingHom, ha0] at hρ_root
      push_cast at hρ_root
      exact pow_ne_zero n (NeZero.ne (p : ℤ_[p])) hρ_root
    let k : ℕ := ρ.valuation
    have hk_pos : 1 ≤ k := by
      have hlt : ‖ρ‖ < 1 := (PadicInt.norm_lt_one_iff_dvd ρ).mpr hρ_dvd
      rw [PadicInt.norm_eq_zpow_neg_valuation hρ_ne0] at hlt
      by_contra h0
      have hk0 : k = 0 := by omega
      dsimp only [k] at hk0
      rw [hk0] at hlt
      norm_num at hlt
    let uρ : ℤ_[p]ˣ := PadicInt.unitCoeff hρ_ne0
    have hspec : ρ = (uρ : ℤ_[p]) * (p : ℤ_[p]) ^ k := PadicInt.unitCoeff_spec hρ_ne0
    let T₀ : ℤ_[p] := (p : ℤ_[p]) ^ n
    let T₁ : ℤ_[p] := (p : ℤ_[p]) ^ m * (γ : ℤ_[p]) * ρ
    let T₂ : ℤ_[p] := ∑ i ∈ Finset.Icc 2 f.natDegree, (f.coeff i : ℤ_[p]) * ρ ^ i
    have hsum0 : T₀ + T₁ + T₂ = 0 := by
      have heval : (f.map (Int.castRingHom ℤ_[p])).eval ρ = 0 := hρ_root
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
        Finset.sum_range_eq_add_Ico _ (by omega : 0 < f.natDegree + 1),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < f.natDegree + 1)] at heval
      change (Int.castRingHom ℤ_[p]) (f.coeff 0) * ρ ^ 0 +
          ((Int.castRingHom ℤ_[p]) (f.coeff 1) * ρ ^ 1 +
            ∑ x ∈ Finset.Ico 2 (Order.succ f.natDegree),
              (Int.castRingHom ℤ_[p]) (f.coeff x) * ρ ^ x) = 0 at heval
      rw [Finset.Ico_succ_right_eq_Icc] at heval
      simp only [pow_zero, mul_one, pow_one, ha0, ha1, Int.coe_castRingHom] at heval
      push_cast at heval
      linear_combination heval
    have hnT₀ : ‖T₀‖ = (p : ℝ) ^ (-n : ℤ) := PadicInt.norm_p_pow n
    have hγ_norm : ‖(γ : ℤ_[p])‖ = 1 :=
      PadicInt.norm_intCast_eq_one_iff.mpr (hp_int.coprime_iff_not_dvd.mpr hγp).symm
    have hρ_norm : ‖ρ‖ = (p : ℝ) ^ (-k : ℤ) := PadicInt.norm_eq_zpow_neg_valuation hρ_ne0
    have hnT₁ : ‖T₁‖ = (p : ℝ) ^ (-(m + k : ℤ)) := by
      dsimp [T₁]
      rw [norm_mul, norm_mul, PadicInt.norm_p_pow m, hγ_norm, mul_one, hρ_norm,
        ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.ne_zero)]
      congr 1
      ring
    have hnT₂ : ‖T₂‖ = (p : ℝ) ^ (-(2 * k : ℤ)) := by
      let S_tail := (Finset.Icc 2 f.natDegree).erase 2
      have h2_mem : 2 ∈ Finset.Icc 2 f.natDegree := Finset.mem_Icc.mpr ⟨le_rfl, hd⟩
      have hT₂_split : T₂ = (f.coeff 2 : ℤ_[p]) * ρ ^ 2 +
          ∑ i ∈ S_tail, (f.coeff i : ℤ_[p]) * ρ ^ i := by
        dsimp [T₂, S_tail]
        exact (Finset.add_sum_erase _ _ h2_mem).symm
      have ha2_norm : ‖(f.coeff 2 : ℤ_[p])‖ = 1 :=
        PadicInt.norm_intCast_eq_one_iff.mpr
          (hp_int.coprime_iff_not_dvd.mpr (hai 2 le_rfl hd)).symm
      have hlead_norm : ‖(f.coeff 2 : ℤ_[p]) * ρ ^ 2‖ = (p : ℝ) ^ (-(2 * k : ℤ)) := by
        rw [norm_mul, ha2_norm, one_mul, norm_pow, hρ_norm, ← zpow_natCast, ← zpow_mul]
        congr 1
        ring
      have htail_norm : ‖∑ i ∈ S_tail, (f.coeff i : ℤ_[p]) * ρ ^ i‖ ≤
          (p : ℝ) ^ (-(3 * k : ℤ)) := by
        refine padicInt_norm_sum_le S_tail _ (by positivity) fun i hi ↦ ?_
        have hi_mem : i ∈ Finset.Icc 2 f.natDegree := (Finset.mem_erase.mp hi).2
        have hi_ne2 : i ≠ 2 := (Finset.mem_erase.mp hi).1
        have hi3 : 3 ≤ i := by
          have := (Finset.mem_Icc.mp hi_mem).1
          omega
        rw [norm_mul]
        calc ‖(f.coeff i : ℤ_[p])‖ * ‖ρ ^ i‖
            ≤ 1 * ‖ρ‖ ^ i := by
              rw [norm_pow]
              exact mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (by positivity)
          _ = ‖ρ‖ ^ i := one_mul _
          _ ≤ ‖ρ‖ ^ 3 := pow_le_pow_of_le_one (norm_nonneg _) (PadicInt.norm_le_one _) hi3
          _ = (p : ℝ) ^ (-(3 * k : ℤ)) := by
              rw [hρ_norm, ← zpow_natCast, ← zpow_mul]
              congr 1
              ring
      have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      have hstrict : (p : ℝ) ^ (-(3 * k : ℤ)) < (p : ℝ) ^ (-(2 * k : ℤ)) := by
        rw [zpow_lt_zpow_iff_right₀ hp_gt1]
        omega
      have hlt_lead : ‖∑ i ∈ S_tail, (f.coeff i : ℤ_[p]) * ρ ^ i‖ <
          ‖(f.coeff 2 : ℤ_[p]) * ρ ^ 2‖ := htail_norm.trans_lt (hlead_norm ▸ hstrict)
      rw [hT₂_split, PadicInt.norm_add_eq_max_of_ne hlt_lead.ne', max_eq_left hlt_lead.le,
        hlead_norm]
    have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have h2k_eq_n : 2 * k = n := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hkm : k < m := by omega
        have hlt1 : ‖T₀‖ < ‖T₂‖ := by
          rw [hnT₀, hnT₂, zpow_lt_zpow_iff_right₀ hp_gt1]
          omega
        have hlt2 : ‖T₁‖ < ‖T₂‖ := by
          rw [hnT₁, hnT₂, zpow_lt_zpow_iff_right₀ hp_gt1]
          omega
        have h01 : ‖T₀ + T₁‖ < ‖T₂‖ :=
          (PadicInt.nonarchimedean T₀ T₁).trans_lt (max_lt hlt1 hlt2)
        have htot : ‖T₀ + T₁ + T₂‖ = ‖T₂‖ := by
          rw [PadicInt.norm_add_eq_max_of_ne h01.ne, max_eq_right h01.le]
        rw [hsum0, norm_zero, hnT₂] at htot
        have hzpos : (0 : ℝ) < (p : ℝ) ^ (-(2 * k : ℤ)) := zpow_pos (by positivity) _
        linarith
      · have hmk : n < m + k := by omega
        have hlt1 : ‖T₁‖ < ‖T₀‖ := by
          rw [hnT₁, hnT₀, zpow_lt_zpow_iff_right₀ hp_gt1]
          omega
        have hlt2 : ‖T₂‖ < ‖T₀‖ := by
          rw [hnT₂, hnT₀, zpow_lt_zpow_iff_right₀ hp_gt1]
          omega
        have h12 : ‖T₁ + T₂‖ < ‖T₀‖ :=
          (PadicInt.nonarchimedean T₁ T₂).trans_lt (max_lt hlt1 hlt2)
        have htot : ‖T₀ + (T₁ + T₂)‖ = ‖T₀‖ := by
          rw [PadicInt.norm_add_eq_max_of_ne h12.ne', max_eq_left h12.le]
        have hsum0' : T₀ + (T₁ + T₂) = 0 := by linear_combination hsum0
        rw [hsum0', norm_zero, hnT₀] at htot
        have hzpos : (0 : ℝ) < (p : ℝ) ^ (-n : ℤ) := zpow_pos (by positivity) _
        linarith
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hρ_root
    let u₀ : ℤ_[p]ˣ := -uρ
    let G₀ : ℤ_[p]⟦X⟧ := PowerSeries.C ((u₀⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) *
      ((Polynomial.X - Polynomial.C ρ : ℤ_[p][X]) : ℤ_[p]⟦X⟧)
    let H₀ : ℤ_[p]⟦X⟧ := PowerSeries.C (u₀ : ℤ_[p]) * (Q : ℤ_[p]⟦X⟧)
    have hfac_ps : (f : ℤ⟦X⟧).map (Int.castRingHom ℤ_[p]) = G₀ * H₀ := by
      rw [← Polynomial.polynomial_map_coe, hQ, Polynomial.coe_mul]
      have hinv : PowerSeries.C ((u₀⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * PowerSeries.C (u₀ : ℤ_[p]) =
          (1 : ℤ_[p]⟦X⟧) := by
        rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      calc ((Polynomial.X - Polynomial.C ρ : ℤ_[p][X]) : ℤ_[p]⟦X⟧) * (Q : ℤ_[p]⟦X⟧)
          = (PowerSeries.C ((u₀⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * PowerSeries.C (u₀ : ℤ_[p])) *
              (((Polynomial.X - Polynomial.C ρ : ℤ_[p][X]) : ℤ_[p]⟦X⟧) *
                (Q : ℤ_[p]⟦X⟧)) := by rw [hinv, one_mul]
        _ = G₀ * H₀ := by dsimp [G₀, H₀]; ring
    have hG₀ : PowerSeries.constantCoeff G₀ = (p : ℤ_[p]) ^ k := by
      simp only [G₀, map_mul, PowerSeries.constantCoeff_C, Polynomial.constantCoeff_coe,
        Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
      have hρ_eq : -ρ = (u₀ : ℤ_[p]) * (p : ℤ_[p]) ^ k := by
        dsimp [u₀]
        linear_combination -hspec
      rw [hρ_eq, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    have hH₀ : PowerSeries.constantCoeff H₀ = (p : ℤ_[p]) ^ k := by
      have hprod : PowerSeries.constantCoeff G₀ * PowerSeries.constantCoeff H₀ =
          (p : ℤ_[p]) ^ n := by
        rw [← map_mul, ← hfac_ps, ← PowerSeries.coeff_zero_eq_constantCoeff,
          PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
          Polynomial.constantCoeff_coe, ha0]
        simp
      rw [hG₀] at hprod
      have hn_eq : (p : ℤ_[p]) ^ n = (p : ℤ_[p]) ^ k * (p : ℤ_[p]) ^ k := by
        rw [← pow_add, show k + k = n by omega]
      rw [hn_eq] at hprod
      exact mul_left_cancel₀ (pow_ne_zero k (NeZero.ne (p : ℤ_[p]))) hprod
    obtain ⟨B, C, hBC, hB0, hC0⟩ :=
      exists_mul_eq_of_map_padicInt (f : ℤ⟦X⟧) hfac_ps hG₀ hH₀
    intro hirr
    rw [hBC] at hirr
    rcases hirr.isUnit_or_isUnit rfl with huB | huC
    · rw [PowerSeries.isUnit_iff_constantCoeff, hB0] at huB
      exact hp_int.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self (p : ℤ) (by omega)) huB)
    · rw [PowerSeries.isUnit_iff_constantCoeff, hC0] at huC
      exact hp_int.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self (p : ℤ) (by omega)) huC)

/-- **Remark following Theorem 2**: If a polynomial `f` satisfies the standing hypotheses of
`th:A2` with `2 ≤ f.natDegree` and is reducible in `ℤ⟦X⟧`, then
`seriesFactorCount (f : ℤ⟦X⟧) = 2`. -/
theorem theoremA2_two_factors_of_not_irreducible (f : ℤ[X]) {p : ℕ} [Fact p.Prime]
    {n : ℕ} (hn : 2 ≤ n) (ha0 : f.coeff 0 = (p : ℤ) ^ n)
    (hai : ∀ i, 2 ≤ i → i ≤ f.natDegree → ¬ (p : ℤ) ∣ f.coeff i)
    (hd : 2 ≤ f.natDegree) (hred : ¬ Irreducible (f : ℤ⟦X⟧)) :
    seriesFactorCount (f : ℤ⟦X⟧) = 2 := by
  have hp : p.Prime := Fact.out
  have hconst : PowerSeries.constantCoeff (f : ℤ⟦X⟧) = (p : ℤ) ^ n := by
    rw [Polynomial.constantCoeff_coe, ha0]
  have hndvd : ¬ (p : ℤ) ∣ PowerSeries.coeff 2 (f : ℤ⟦X⟧) := by
    rw [Polynomial.coeff_coe]
    exact hai 2 le_rfl hd
  obtain ⟨hf0, hfnu, hle, _⟩ :=
    theorem2 (f : ℤ⟦X⟧) hp (by omega) (Or.inl hconst) (by omega : 1 ≤ 2) hndvd
  have hpos : 0 < seriesFactorCount (f : ℤ⟦X⟧) :=
    seriesFactorCount_pos_of_ne_zero_of_not_isUnit hf0 hfnu
  have hne1 : seriesFactorCount (f : ℤ⟦X⟧) ≠ 1 := by
    intro h1
    exact hred (seriesFactorCount_eq_one_iff.mp h1)
  have hle2 : seriesFactorCount (f : ℤ⟦X⟧) ≤ 2 := hle.trans (min_le_right n 2)
  omega

end TheoremA2

end Papers.arxiv_2501_05375
