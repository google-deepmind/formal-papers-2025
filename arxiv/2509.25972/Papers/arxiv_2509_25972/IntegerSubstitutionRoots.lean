module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Calero-Sanz, Luis Felipe
   Prieto-Martínez, "Roots in the substitution group and in the group of Riordan matrices with
   ones in the main diagonal", arXiv:2509.25972, https://arxiv.org/abs/2509.25972v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jorge Calero-Sanz and Luis Felipe
Prieto-Martínez, "Roots in the substitution group and in the group of Riordan matrices with
ones in the main diagonal", arXiv:2509.25972 (v1), https://arxiv.org/abs/2509.25972v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25972.Multiplicity
import Mathlib.Data.ZMod.Basic

/-!
# Roots in the Integer Substitution Group $\mathcal{J}(\mathbb{Z})$

This module formalizes Section 3.3 of `arXiv:2509.25972v1` on roots in the integer
substitution group $\mathcal{J}(\mathbb{Z})$ (`substitutionSubgroup ℤ`), using standard Lean
axioms:

1. **Proposition 9**: `substitutionSubgroup ℤ` is a URE-group
   (`hasUniqueRoots_substitutionSubgroup_int`), yet is not algebraically complete
   (`not_isAlgebraicallyComplete_substitutionSubgroup_int`): for every `p ≥ 2`,
   `mkStrict (X + X ^ 2)` has no `p`-th root via reduction modulo `p`
   (`exists_no_root_substitutionSubgroup_int`).
2. **Proposition 10**: parity dichotomy for extending a square root from `R_k(1, g)` to
   `R_{k+1}(1, g̃)` (`exists_parity_succ_principalSubmatrix_sq_eq`).
3. **Proposition 11 and Erratum 3**: exact degree-2, -3, and -4 square-root equations
   (`principalSubmatrix_four_sq_eq_iff_coeff_equations`, `coeff_two_three_four_of_sq_eq`),
   necessity (`prop_eleven_necessity_of_principalSubmatrix`, `prop_eleven_necessity`),
   sufficiency (`prop_eleven_sufficiency`, `prop_eleven_iff`), and the counterexample
   `erratum_prop_eleven_coeff_three_four_int`.
4. **Proposition 12**: if `4 ∣ g_k` for every `k ≥ 2`, then `g` has a square root with even
   higher coefficients (`exists_principalSubmatrix_sq_eq_even_of_four_dvd`,
   `exists_sq_eq_even_of_four_dvd_coeff`, `exists_sq_eq_of_four_dvd_coeff`).

## Main declarations

* `hasUniqueRoots_substitutionSubgroup_int`, `exists_no_root_substitutionSubgroup_int`,
  `not_isAlgebraicallyComplete_substitutionSubgroup_int`.
* `exists_parity_succ_principalSubmatrix_sq_eq`,
  `exists_parity_succ_principalSubmatrix_sq_eq_of_eq`.
* `principalSubmatrix_four_sq_eq_iff_coeff_equations`, `coeff_two_three_four_of_sq_eq`,
  `dvd_sixteen_paper_iff_true`, `prop_eleven_necessity_of_principalSubmatrix`,
  `prop_eleven_necessity`, `prop_eleven_sufficiency`, `prop_eleven_iff`,
  `erratum_prop_eleven_coeff_three_four_int`.
* `exists_principalSubmatrix_sq_eq_even_of_four_dvd`, `exists_sq_eq_even_of_four_dvd_coeff`,
  `exists_sq_eq_of_four_dvd_coeff`.

## Source correspondence

`arXiv:2509.25972v1`, Section 3.3:
* Proposition 9 (lines 718–729): `hasUniqueRoots_substitutionSubgroup_int`,
  `exists_no_root_substitutionSubgroup_int`, `not_isAlgebraicallyComplete_substitutionSubgroup_int`.
* Proposition 10 (lines 758–766): `exists_parity_succ_principalSubmatrix_sq_eq`,
  `exists_parity_succ_principalSubmatrix_sq_eq_of_eq`.
* Proposition 11 (lines 782–820): `prop_eleven_necessity_of_principalSubmatrix`,
  `prop_eleven_necessity`, `prop_eleven_sufficiency`, `prop_eleven_iff`,
  `erratum_prop_eleven_coeff_three_four_int`.
* Proposition 12 (lines 836–853): `exists_principalSubmatrix_sq_eq_even_of_four_dvd`,
  `exists_sq_eq_even_of_four_dvd_coeff`, `exists_sq_eq_of_four_dvd_coeff`.

## Formalization Notes

* In `arXiv:2509.25972v1`, Section 3.3, Proposition 11 (lines 789, 807, 811, 817), the `(3, 1)`
  entry of `(R_4(1, ω))^2` is printed as `2 ω_2 + 2 ω_3` instead of `2 ω_2^2 + 2 ω_3`,
  causing the printed explicit formulas `ω_3 = (g_3 - g_2) / 2` and
  `ω_4 = (8 g_4 - 10 g_2 (g_3 - g_2) - g_2^3) / 16` to fail. The true formulas are
  `4 ω_3 = 2 g_3 - g_2^2` and `16 ω_4 = 8 g_4 - 10 g_2 g_3 + 4 g_2^3`. When `g_2` is even,
  `16 ∣ 8 g_4 - 10 g_2 (g_3 - g_2) - g_2^3 ↔ 16 ∣ 8 g_4 - 10 g_2 g_3 + 4 g_2^3`
  (`dvd_sixteen_paper_iff_true`), so the existence criterion remains valid while
  `erratum_prop_eleven_coeff_three_four_int` refutes both printed explicit coefficient formulas.
* In Proposition 9 (lines 725–728), "for every positive integer `p`" tacitly requires `2 ≤ p`.
-/

public section

namespace Papers.arxiv_2509_25972

open PowerSeries
open scoped BigOperators

/-! ### Proposition 9: Unique Root Extraction and Non-Completeness in $\mathcal{J}(\mathbb{Z})$ -/

section PropositionNine

/-- **Proposition 9 (Part 1)**: `substitutionSubgroup ℤ` is a URE-group (`HasUniqueRoots`),
deduced by embedding `substitutionSubgroup ℤ` into `substitutionSubgroup ℚ`. -/
theorem hasUniqueRoots_substitutionSubgroup_int :
    HasUniqueRoots (substitutionSubgroup ℤ) where
  pow_left_injective n hn ω₁ ω₂ h := by
    dsimp only at h
    have hq :
        mapSubstitutionSubgroup (Int.castRingHom ℚ) ω₁ ^ n =
          mapSubstitutionSubgroup (Int.castRingHom ℚ) ω₂ ^ n := by
      rw [← map_pow, ← map_pow, h]
    exact mapSubstitutionSubgroup_injective Int.cast_injective
      ((hasUniqueRoots_substitutionSubgroup ℚ).pow_left_injective hn hq)

/-- **Proposition 9 (Part 2)**: For every `p ≥ 2`, `mkStrict (X + X ^ 2)` admits no `p`-th root
in `substitutionSubgroup ℤ`, detected via reduction modulo `p`. -/
theorem exists_no_root_substitutionSubgroup_int {p : ℕ} (hp : 2 ≤ p) :
    ∃ g : substitutionSubgroup ℤ, ∀ ω : substitutionSubgroup ℤ, ω ^ p ≠ g := by
  let g : substitutionSubgroup ℤ :=
    mkStrict (X + X ^ 2 : ℤ⟦X⟧) (by simp) (by simp [coeff_X])
  refine ⟨g, fun ω hω ↦ ?_⟩
  let φ := mapSubstitutionSubgroup (Int.castRingHom (ZMod p))
  have hred : (φ ω) ^ p = φ g := by rw [← map_pow, hω]
  have hcoeff := congrArg (fun ψ : substitutionSubgroup (ZMod p) ↦ coeff 2 ψ.1.toPowerSeries) hred
  rw [coeff_two_pow_substitutionSubgroup, ZMod.natCast_self, zero_mul] at hcoeff
  have hg2 : coeff 2 g.1.toPowerSeries = 1 := by
    have hX2 : coeff 2 (X : ℤ⟦X⟧) = 0 := by simp [coeff_X]
    have hX2sq : coeff 2 (X ^ 2 : ℤ⟦X⟧) = 1 := by simp [coeff_X_pow]
    dsimp only [g]
    rw [toPowerSeries_coe_mkStrict, map_add, hX2, hX2sq, zero_add]
  have hrhs : coeff 2 (φ g).1.toPowerSeries = (1 : ZMod p) := by
    dsimp only [φ]
    rw [toPowerSeries_coe_mapSubstitutionSubgroup, coeff_map, hg2, map_one]
  rw [hrhs] at hcoeff
  have hp1 : p = 1 := ZMod.one_eq_zero_iff.mp hcoeff.symm
  omega

/-- **Proposition 9 (Part 3)**: `substitutionSubgroup ℤ` is not algebraically complete. -/
theorem not_isAlgebraicallyComplete_substitutionSubgroup_int :
    ¬ IsAlgebraicallyComplete (substitutionSubgroup ℤ) := by
  intro h
  obtain ⟨g, hg⟩ := exists_no_root_substitutionSubgroup_int (p := 2) le_rfl
  obtain ⟨ω, hω⟩ := (isAlgebraicallyComplete_iff (substitutionSubgroup ℤ)).mp h g (n := 2)
    (by decide)
  exact hg ω hω

end PropositionNine

/-! ### Proposition 10: Parity Obstruction for One-Step Truncation Extensions -/

section PropositionTen

private theorem coeff_eq_of_principalSubmatrix_pow_eq
    {Z : Type*} [CommRing Z] {n m : ℕ} (hn : 1 ≤ n) (hreg : IsSMulRegular Z n)
    {ω₁ ω₂ g₁ g₂ : substitutionSubgroup Z} (hm : 2 ≤ m)
    (h1 :
      (principalSubmatrix m (lagrangeStrict ω₁)) ^ n =
        principalSubmatrix m (lagrangeStrict g₁))
    (h2 :
      (principalSubmatrix m (lagrangeStrict ω₂)) ^ n =
        principalSubmatrix m (lagrangeStrict g₂))
    (hg : ∀ i, 2 ≤ i → i ≤ m → coeff i g₁.1.toPowerSeries = coeff i g₂.1.toPowerSeries) :
    ∀ k, 2 ≤ k → k ≤ m → coeff k ω₁.1.toPowerSeries = coeff k ω₂.1.toPowerSeries := by
  obtain ⟨h1_2, h1_k⟩ :=
    (principalSubmatrix_lagrangeStrict_pow_eq_iff_coeff_equations hm hn).mp h1
  obtain ⟨h2_2, h2_k⟩ :=
    (principalSubmatrix_lagrangeStrict_pow_eq_iff_coeff_equations hm hn).mp h2
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro hk2 hkm
      rcases eq_or_lt_of_le hk2 with rfl | hk3
      · apply hreg
        dsimp only
        rw [nsmul_eq_mul, nsmul_eq_mul, h1_2, h2_2, hg 2 le_rfl hm]
      · have hlt : ∀ i, 2 ≤ i → i < k →
            coeff i ω₁.1.toPowerSeries = coeff i ω₂.1.toPowerSeries :=
          fun i hi2 hik ↦ ih i hik hi2 (by omega)
        have heq1 := h1_k k hk3 hkm
        have heq2 := h2_k k hk3 hkm
        rw [rowVec_congr hlt, iterPolyMatrix_congr hlt n, colVec_congr hlt, hg k hk2 hkm] at heq1
        apply hreg
        dsimp only
        rw [nsmul_eq_mul, nsmul_eq_mul, heq1, heq2]

private theorem even_sub_iff_even_sub_mod_two (x a : ℤ) :
    Even (x - a % 2) ↔ Even (x - a) :=
  ⟨fun ⟨r, hr⟩ ↦ ⟨r - a / 2, by omega⟩, fun ⟨r, hr⟩ ↦ ⟨r + a / 2, by omega⟩⟩

/-- **Proposition 10**: Let `g : substitutionSubgroup ℤ` and `k ≥ 1` be such that `R_k(1, g)`
admits a square root in $\mathcal{L}_k'(\mathbb{Z})$. Then there exists `p ∈ {0, 1}` such that for
every `g̃ : substitutionSubgroup ℤ` agreeing with `g` in degrees `2 ≤ i ≤ k`:
* if `Even (coeff (k + 1) g̃ - p)`, then `R_{k+1}(1, g̃)` admits a square root;
* if `¬ Even (coeff (k + 1) g̃ - p)`, then `R_{k+1}(1, g̃)` admits no square root. -/
theorem exists_parity_succ_principalSubmatrix_sq_eq (g : substitutionSubgroup ℤ) {k : ℕ}
    (hk : 1 ≤ k)
    (hg : ∃ ω : substitutionSubgroup ℤ,
      (principalSubmatrix k (lagrangeStrict ω)) ^ 2 = principalSubmatrix k (lagrangeStrict g)) :
    ∃ p : ℤ, (p = 0 ∨ p = 1) ∧
      ∀ gtilde : substitutionSubgroup ℤ,
        (∀ i, 2 ≤ i → i ≤ k → coeff i gtilde.1.toPowerSeries = coeff i g.1.toPowerSeries) →
        (Even (coeff (k + 1) gtilde.1.toPowerSeries - p) →
          ∃ ω' : substitutionSubgroup ℤ,
            (principalSubmatrix (k + 1) (lagrangeStrict ω')) ^ 2 =
              principalSubmatrix (k + 1) (lagrangeStrict gtilde)) ∧
        (¬ Even (coeff (k + 1) gtilde.1.toPowerSeries - p) →
          ∀ ω' : substitutionSubgroup ℤ,
            (principalSubmatrix (k + 1) (lagrangeStrict ω')) ^ 2 ≠
              principalSubmatrix (k + 1) (lagrangeStrict gtilde)) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · refine ⟨0, Or.inl rfl, fun gtilde _ ↦ ⟨fun heven ↦ ?_, fun hodd ω' hω' ↦ ?_⟩⟩
    · rw [sub_zero] at heven
      obtain ⟨c, hc⟩ := heven
      let ω' : substitutionSubgroup ℤ :=
        mkStrict (X + C c * X ^ 2 : ℤ⟦X⟧)
          (by simp) (by rw [map_add, coeff_X, coeff_C_mul_X_pow]; simp)
      refine ⟨ω', ?_⟩
      rw [principalSubmatrix_lagrangeStrict_pow_eq_iff_coeff_equations (by decide) (by decide)]
      refine ⟨?_, fun j hj3 hj2 ↦ by omega⟩
      have hX2 : coeff 2 (X : ℤ⟦X⟧) = 0 := by simp [coeff_X]
      dsimp only [ω']
      rw [Nat.cast_ofNat, toPowerSeries_coe_mkStrict, map_add, hX2, zero_add, coeff_C_mul_X_pow]
      simp only [ite_true]
      linarith
    · rw [principalSubmatrix_lagrangeStrict_pow_eq_iff_coeff_equations (by decide) (by decide),
        Nat.cast_ofNat] at hω'
      exact hodd ⟨coeff 2 ω'.1.toPowerSeries, by linarith [hω'.1]⟩
  · obtain ⟨ω, hω⟩ := hg
    let a : ℤ := dotProduct (rowVec ω (k + 1)) (colVec ω (k + 1))
    refine ⟨a % 2, Int.emod_two_eq_zero_or_one a, fun gtilde hgt ↦
      ⟨fun heven ↦ ?_, fun hodd ω' hω' ↦ ?_⟩⟩
    · obtain ⟨c, hc⟩ :=
        (even_sub_iff_even_sub_mod_two (coeff (k + 1) gtilde.1.toPowerSeries) a).mp heven
      let ω' : substitutionSubgroup ℤ :=
        mkStrict (PowerSeries.mk fun i ↦ if i = k + 1 then c else coeff i ω.1.toPowerSeries)
          (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp)
          (by
            rw [coeff_mk, ite_eq_right_iff.mpr fun _ ↦ by omega]
            exact coeff_one_coe_substitutionSubgroup ω)
      have hcoeff_ω' (i : ℕ) :
          coeff i ω'.1.toPowerSeries = if i = k + 1 then c else coeff i ω.1.toPowerSeries := by
        dsimp only [ω']
        rw [toPowerSeries_coe_mkStrict, coeff_mk]
      obtain ⟨hω2, hωj⟩ :=
        (principalSubmatrix_lagrangeStrict_pow_eq_iff_coeff_equations hk2 (by decide : 1 ≤ 2)).mp
          hω
      refine ⟨ω', ?_⟩
      rw [principalSubmatrix_lagrangeStrict_pow_eq_iff_coeff_equations (by omega)
        (by decide : 1 ≤ 2), Nat.cast_ofNat]
      refine ⟨?_, fun j hj3 hjk ↦ ?_⟩
      · rw [hcoeff_ω' 2, ite_eq_right_iff.mpr fun _ ↦ by omega, hgt 2 le_rfl hk2]
        simpa only [Nat.cast_ofNat] using hω2
      · have hlt : ∀ i, 2 ≤ i → i < j →
            coeff i ω'.1.toPowerSeries = coeff i ω.1.toPowerSeries := fun i _ hij ↦ by
          rw [hcoeff_ω' i, ite_eq_right_iff.mpr fun _ ↦ by omega]
        rw [iterPolyMatrix_two, Matrix.one_mulVec, rowVec_congr hlt, colVec_congr hlt]
        rcases eq_or_lt_of_le hjk with rfl | hjk_lt
        · rw [hcoeff_ω' (k + 1)]
          simp only [ite_true]
          dsimp only [a] at hc
          linarith
        · rw [hcoeff_ω' j, ite_eq_right_iff.mpr fun _ ↦ by omega, hgt j (by omega) (by omega)]
          have hstep := hωj j hj3 (by omega)
          rwa [Nat.cast_ofNat, iterPolyMatrix_two, Matrix.one_mulVec] at hstep
    · obtain ⟨hω'2, hω'j⟩ :=
        (principalSubmatrix_lagrangeStrict_pow_eq_iff_coeff_equations (by omega : 2 ≤ k + 1)
          (by decide : 1 ≤ 2)).mp hω'
      have hω'_k :
          (principalSubmatrix k (lagrangeStrict ω')) ^ 2 =
            principalSubmatrix k (lagrangeStrict gtilde) := by
        rw [principalSubmatrix_lagrangeStrict_pow_eq_iff_coeff_equations hk2 (by decide : 1 ≤ 2)]
        exact ⟨hω'2, fun j hj3 hjk ↦ hω'j j hj3 (by omega)⟩
      have hreg2 : IsSMulRegular ℤ 2 := fun _ _ hxy ↦ by
        simp only [nsmul_eq_mul] at hxy
        omega
      have hagree := coeff_eq_of_principalSubmatrix_pow_eq (by decide) hreg2 hk2 hω'_k hω hgt
      have hlt : ∀ i, 2 ≤ i → i < k + 1 →
          coeff i ω'.1.toPowerSeries = coeff i ω.1.toPowerSeries :=
        fun i hi2 hik ↦ hagree i hi2 (by omega)
      have hlast := hω'j (k + 1) (by omega) le_rfl
      rw [Nat.cast_ofNat, iterPolyMatrix_two, Matrix.one_mulVec, rowVec_congr hlt,
        colVec_congr hlt] at hlast
      have heven_a : Even (coeff (k + 1) gtilde.1.toPowerSeries - a) :=
        ⟨coeff (k + 1) ω'.1.toPowerSeries, by dsimp only [a]; linarith⟩
      exact hodd
        ((even_sub_iff_even_sub_mod_two (coeff (k + 1) gtilde.1.toPowerSeries) a).mpr heven_a)

/-- Matrix-agreement formulation of Proposition 10 via `principalSubmatrix k` equality. -/
theorem exists_parity_succ_principalSubmatrix_sq_eq_of_eq (g : substitutionSubgroup ℤ) {k : ℕ}
    (hk : 1 ≤ k)
    (hg : ∃ ω : substitutionSubgroup ℤ,
      (principalSubmatrix k (lagrangeStrict ω)) ^ 2 = principalSubmatrix k (lagrangeStrict g)) :
    ∃ p : ℤ, (p = 0 ∨ p = 1) ∧
      ∀ gtilde : substitutionSubgroup ℤ,
        principalSubmatrix k (lagrangeStrict gtilde) = principalSubmatrix k (lagrangeStrict g) →
        (Even (coeff (k + 1) gtilde.1.toPowerSeries - p) →
          ∃ ω' : substitutionSubgroup ℤ,
            (principalSubmatrix (k + 1) (lagrangeStrict ω')) ^ 2 =
              principalSubmatrix (k + 1) (lagrangeStrict gtilde)) ∧
        (¬ Even (coeff (k + 1) gtilde.1.toPowerSeries - p) →
          ∀ ω' : substitutionSubgroup ℤ,
            (principalSubmatrix (k + 1) (lagrangeStrict ω')) ^ 2 ≠
              principalSubmatrix (k + 1) (lagrangeStrict gtilde)) := by
  obtain ⟨p, hp, hmain⟩ := exists_parity_succ_principalSubmatrix_sq_eq g hk hg
  exact ⟨p, hp, fun gtilde hmat ↦
    hmain gtilde (principalSubmatrix_lagrangeStrict_eq_iff_two_le.mp hmat)⟩

end PropositionTen

/-! ### Proposition 11: Degree-4 Square-Root Criterion and Erratum 3 -/

section PropositionEleven

section GeneralRingDegreeFour

variable {Z : Type*} [CommRing Z]

private theorem coeff_mul_eq_sum_range (n : ℕ) (φ ψ : Z⟦X⟧) :
    coeff n (φ * ψ) = ∑ i ∈ Finset.range (n + 1), coeff i φ * coeff (n - i) ψ := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ coeff i φ * coeff j ψ) n

private theorem coeff_two_sq_of_substitutionSubgroup (ω : substitutionSubgroup Z) :
    coeff 2 (ω.1.toPowerSeries ^ 2) = 1 := by
  rw [sq, coeff_mul_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [coeff_zero_coe_substitutionSubgroup, coeff_one_coe_substitutionSubgroup]
  ring

private theorem coeff_three_sq_of_substitutionSubgroup (ω : substitutionSubgroup Z) :
    coeff 3 (ω.1.toPowerSeries ^ 2) = 2 * coeff 2 ω.1.toPowerSeries := by
  rw [sq, coeff_mul_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [coeff_zero_coe_substitutionSubgroup, coeff_one_coe_substitutionSubgroup]
  ring

private theorem coeff_four_sq_of_substitutionSubgroup (ω : substitutionSubgroup Z) :
    coeff 4 (ω.1.toPowerSeries ^ 2) =
      2 * coeff 3 ω.1.toPowerSeries + (coeff 2 ω.1.toPowerSeries) ^ 2 := by
  rw [sq, coeff_mul_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [coeff_zero_coe_substitutionSubgroup, coeff_one_coe_substitutionSubgroup]
  ring

private theorem coeff_four_cube_of_substitutionSubgroup (ω : substitutionSubgroup Z) :
    coeff 4 (ω.1.toPowerSeries ^ 3) = 3 * coeff 2 ω.1.toPowerSeries := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, coeff_mul_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 : coeff 0 (ω.1.toPowerSeries ^ 2) = 0 := by
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_coe_substitutionSubgroup,
      zero_pow]
    decide
  have h1 : coeff 1 (ω.1.toPowerSeries ^ 2) = 0 := by
    rw [sq, coeff_mul_eq_sum_range]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [coeff_zero_coe_substitutionSubgroup]
    ring
  rw [coeff_zero_coe_substitutionSubgroup, coeff_one_coe_substitutionSubgroup, h0, h1,
    coeff_two_sq_of_substitutionSubgroup, coeff_three_sq_of_substitutionSubgroup]
  ring

private theorem dotProduct_rowVec_colVec_three (ω : substitutionSubgroup Z) :
    dotProduct (rowVec ω 3) (colVec ω 3) = 2 * (coeff 2 ω.1.toPowerSeries) ^ 2 := by
  rw [dotProduct, Fin.sum_univ_one]
  simp only [Fin.val_zero, zero_add, rowVec_apply_eq_coeff, colVec_apply]
  rw [coeff_three_sq_of_substitutionSubgroup]
  ring

private theorem dotProduct_rowVec_colVec_four (ω : substitutionSubgroup Z) :
    dotProduct (rowVec ω 4) (colVec ω 4) =
      5 * coeff 2 ω.1.toPowerSeries * coeff 3 ω.1.toPowerSeries +
        (coeff 2 ω.1.toPowerSeries) ^ 3 := by
  rw [dotProduct, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, zero_add, Nat.reduceAdd, rowVec_apply_eq_coeff,
    colVec_apply]
  rw [coeff_four_sq_of_substitutionSubgroup, coeff_four_cube_of_substitutionSubgroup]
  ring

/-- Over any commutative ring `Z`, `(R_4(1, ω))^2 = R_4(1, g)` holds if and only if
`2 ω_2 = g_2`, `2 ω_3 + 2 ω_2^2 = g_3`, and `2 ω_4 + 5 ω_2 ω_3 + ω_2^3 = g_4`. -/
theorem principalSubmatrix_four_sq_eq_iff_coeff_equations
    {ω g : substitutionSubgroup Z} :
    (principalSubmatrix 4 (lagrangeStrict ω)) ^ 2 = principalSubmatrix 4 (lagrangeStrict g) ↔
      2 * coeff 2 ω.1.toPowerSeries = coeff 2 g.1.toPowerSeries ∧
        2 * coeff 3 ω.1.toPowerSeries + 2 * (coeff 2 ω.1.toPowerSeries) ^ 2 =
          coeff 3 g.1.toPowerSeries ∧
        2 * coeff 4 ω.1.toPowerSeries +
            5 * coeff 2 ω.1.toPowerSeries * coeff 3 ω.1.toPowerSeries +
            (coeff 2 ω.1.toPowerSeries) ^ 3 =
          coeff 4 g.1.toPowerSeries := by
  rw [principalSubmatrix_lagrangeStrict_pow_eq_iff_coeff_equations (by decide : 2 ≤ 4)
    (by decide : 1 ≤ 2), Nat.cast_ofNat]
  refine and_congr_right' ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h3, h4⟩ k hk3 hk4 ↦ ?_⟩
  · have h3 := h 3 le_rfl (by decide)
    rw [iterPolyMatrix_two, Matrix.one_mulVec, dotProduct_rowVec_colVec_three] at h3
    exact add_eq_of_eq_sub h3
  · have h4 := h 4 (by decide) le_rfl
    rw [iterPolyMatrix_two, Matrix.one_mulVec, dotProduct_rowVec_colVec_four] at h4
    linear_combination add_eq_of_eq_sub h4
  · rcases (by omega : k = 3 ∨ k = 4) with rfl | rfl
    · rw [iterPolyMatrix_two, Matrix.one_mulVec, dotProduct_rowVec_colVec_three]
      exact eq_sub_of_add_eq h3
    · rw [iterPolyMatrix_two, Matrix.one_mulVec, dotProduct_rowVec_colVec_four]
      exact eq_sub_of_add_eq (by linear_combination h4)

/-- If `ω ^ 2 = g` in `substitutionSubgroup Z`, then the exact degree-2, -3, and -4 square-root
equations hold. -/
theorem coeff_two_three_four_of_sq_eq {ω g : substitutionSubgroup Z} (h : ω ^ 2 = g) :
    2 * coeff 2 ω.1.toPowerSeries = coeff 2 g.1.toPowerSeries ∧
      2 * coeff 3 ω.1.toPowerSeries + 2 * (coeff 2 ω.1.toPowerSeries) ^ 2 =
        coeff 3 g.1.toPowerSeries ∧
      2 * coeff 4 ω.1.toPowerSeries +
          5 * coeff 2 ω.1.toPowerSeries * coeff 3 ω.1.toPowerSeries +
          (coeff 2 ω.1.toPowerSeries) ^ 3 =
        coeff 4 g.1.toPowerSeries :=
  principalSubmatrix_four_sq_eq_iff_coeff_equations.mp
    (lagrangeStrict_pow_eq_iff_forall_principalSubmatrix.mp h 4 (by decide))

end GeneralRingDegreeFour

/-- Whenever `g_2 : ℤ` is even, `16 ∣ 8 g_4 - 10 g_2 (g_3 - g_2) - g_2^3` is equivalent to
`16 ∣ 8 g_4 - 10 g_2 g_3 + 4 g_2^3`. -/
theorem dvd_sixteen_paper_iff_true {g2 g3 g4 : ℤ} (hg2 : Even g2) :
    (16 : ℤ) ∣ 8 * g4 - 10 * g2 * (g3 - g2) - g2 ^ 3 ↔
      (16 : ℤ) ∣ 8 * g4 - 10 * g2 * g3 + 4 * g2 ^ 3 := by
  obtain ⟨a, ha⟩ := hg2
  have hg2_eq : g2 = 2 * a := by linarith
  have hdiff_id :
      (8 * g4 - 10 * g2 * g3 + 4 * g2 ^ 3) - (8 * g4 - 10 * g2 * (g3 - g2) - g2 ^ 3) =
        40 * a ^ 2 * (a - 1) := by
    rw [hg2_eq]
    ring
  have hdvd_diff : (16 : ℤ) ∣ 40 * a ^ 2 * (a - 1) := by
    rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨10 * k ^ 2 * (2 * k - 1), by ring⟩
    · exact ⟨5 * (2 * k + 1) ^ 2 * k, by ring⟩
  rw [← hdiff_id] at hdvd_diff
  exact ⟨fun h ↦ by simpa only [add_sub_cancel] using dvd_add h hdvd_diff,
    fun h ↦ by simpa only [sub_sub_cancel] using dvd_sub h hdvd_diff⟩

/-- **Proposition 11 (Forward necessity from `R_4`)**: If `(R_4(1, ω))^2 = R_4(1, g)` in
$\mathcal{L}_4'(\mathbb{Z})$, then `g_2, g_3` are even, both the printed and true mod-16
congruences hold, and `2 ω_2 = g_2`, `4 ω_3 = 2 g_3 - g_2^2`,
`16 ω_4 = 8 g_4 - 10 g_2 g_3 + 4 g_2^3`. -/
theorem prop_eleven_necessity_of_principalSubmatrix {ω g : substitutionSubgroup ℤ}
    (h : (principalSubmatrix 4 (lagrangeStrict ω)) ^ 2 = principalSubmatrix 4 (lagrangeStrict g)) :
    Even (coeff 2 g.1.toPowerSeries) ∧
      Even (coeff 3 g.1.toPowerSeries) ∧
      (16 : ℤ) ∣
        8 * coeff 4 g.1.toPowerSeries -
          10 * coeff 2 g.1.toPowerSeries *
            (coeff 3 g.1.toPowerSeries - coeff 2 g.1.toPowerSeries) -
          (coeff 2 g.1.toPowerSeries) ^ 3 ∧
      (16 : ℤ) ∣
        8 * coeff 4 g.1.toPowerSeries -
          10 * coeff 2 g.1.toPowerSeries * coeff 3 g.1.toPowerSeries +
          4 * (coeff 2 g.1.toPowerSeries) ^ 3 ∧
      2 * coeff 2 ω.1.toPowerSeries = coeff 2 g.1.toPowerSeries ∧
      4 * coeff 3 ω.1.toPowerSeries =
        2 * coeff 3 g.1.toPowerSeries - (coeff 2 g.1.toPowerSeries) ^ 2 ∧
      16 * coeff 4 ω.1.toPowerSeries =
        8 * coeff 4 g.1.toPowerSeries -
          10 * coeff 2 g.1.toPowerSeries * coeff 3 g.1.toPowerSeries +
          4 * (coeff 2 g.1.toPowerSeries) ^ 3 := by
  obtain ⟨h2, h3, h4⟩ := principalSubmatrix_four_sq_eq_iff_coeff_equations.mp h
  have hg2 : Even (coeff 2 g.1.toPowerSeries) := ⟨coeff 2 ω.1.toPowerSeries, by linarith⟩
  have hg3 : Even (coeff 3 g.1.toPowerSeries) :=
    ⟨coeff 3 ω.1.toPowerSeries + (coeff 2 ω.1.toPowerSeries) ^ 2, by linarith⟩
  have hω3 :
      4 * coeff 3 ω.1.toPowerSeries =
        2 * coeff 3 g.1.toPowerSeries - (coeff 2 g.1.toPowerSeries) ^ 2 := by
    rw [← h2, ← h3]; ring
  have hω4 :
      16 * coeff 4 ω.1.toPowerSeries =
        8 * coeff 4 g.1.toPowerSeries -
          10 * coeff 2 g.1.toPowerSeries * coeff 3 g.1.toPowerSeries +
          4 * (coeff 2 g.1.toPowerSeries) ^ 3 := by
    rw [← h2, ← h3, ← h4]; ring
  have hdvd_true :
      (16 : ℤ) ∣
        8 * coeff 4 g.1.toPowerSeries -
          10 * coeff 2 g.1.toPowerSeries * coeff 3 g.1.toPowerSeries +
          4 * (coeff 2 g.1.toPowerSeries) ^ 3 :=
    ⟨coeff 4 ω.1.toPowerSeries, by linarith⟩
  exact ⟨hg2, hg3, (dvd_sixteen_paper_iff_true hg2).mpr hdvd_true, hdvd_true, h2, hω3, hω4⟩

/-- **Proposition 11 (Forward necessity from `ω ^ 2 = g`)**. -/
theorem prop_eleven_necessity {ω g : substitutionSubgroup ℤ} (h : ω ^ 2 = g) :
    Even (coeff 2 g.1.toPowerSeries) ∧
      Even (coeff 3 g.1.toPowerSeries) ∧
      (16 : ℤ) ∣
        8 * coeff 4 g.1.toPowerSeries -
          10 * coeff 2 g.1.toPowerSeries *
            (coeff 3 g.1.toPowerSeries - coeff 2 g.1.toPowerSeries) -
          (coeff 2 g.1.toPowerSeries) ^ 3 ∧
      (16 : ℤ) ∣
        8 * coeff 4 g.1.toPowerSeries -
          10 * coeff 2 g.1.toPowerSeries * coeff 3 g.1.toPowerSeries +
          4 * (coeff 2 g.1.toPowerSeries) ^ 3 ∧
      2 * coeff 2 ω.1.toPowerSeries = coeff 2 g.1.toPowerSeries ∧
      4 * coeff 3 ω.1.toPowerSeries =
        2 * coeff 3 g.1.toPowerSeries - (coeff 2 g.1.toPowerSeries) ^ 2 ∧
      16 * coeff 4 ω.1.toPowerSeries =
        8 * coeff 4 g.1.toPowerSeries -
          10 * coeff 2 g.1.toPowerSeries * coeff 3 g.1.toPowerSeries +
          4 * (coeff 2 g.1.toPowerSeries) ^ 3 :=
  prop_eleven_necessity_of_principalSubmatrix
    (lagrangeStrict_pow_eq_iff_forall_principalSubmatrix.mp h 4 (by decide))

/-- **Proposition 11 (Sufficiency for `R_4`)**: If `g_2, g_3` are even and
`16 ∣ 8 g_4 - 10 g_2 (g_3 - g_2) - g_2^3`, then `R_4(1, g)` admits a square root in
$\mathcal{L}_4'(\mathbb{Z})$. -/
theorem prop_eleven_sufficiency {g : substitutionSubgroup ℤ}
    (hg2 : Even (coeff 2 g.1.toPowerSeries))
    (hg3 : Even (coeff 3 g.1.toPowerSeries))
    (hdvd :
      (16 : ℤ) ∣
        8 * coeff 4 g.1.toPowerSeries -
          10 * coeff 2 g.1.toPowerSeries *
            (coeff 3 g.1.toPowerSeries - coeff 2 g.1.toPowerSeries) -
          (coeff 2 g.1.toPowerSeries) ^ 3) :
    ∃ ω : substitutionSubgroup ℤ,
      (principalSubmatrix 4 (lagrangeStrict ω)) ^ 2 = principalSubmatrix 4 (lagrangeStrict g) := by
  obtain ⟨a, ha⟩ := hg2
  obtain ⟨b, hb⟩ := hg3
  obtain ⟨c, hc⟩ := (dvd_sixteen_paper_iff_true ⟨a, ha⟩).mp hdvd
  let s : ℤ⟦X⟧ := X + C a * X ^ 2 + C (b - a ^ 2) * X ^ 3 + C c * X ^ 4
  have hs0 : constantCoeff s = 0 := by simp [s]
  have hs1 : coeff 1 s = 1 := by
    simp only [s, map_add, coeff_X, coeff_C_mul_X_pow]
    simp
  let ω : substitutionSubgroup ℤ := mkStrict s hs0 hs1
  have hX2 : coeff 2 (X : ℤ⟦X⟧) = 0 := by simp [coeff_X]
  have hX3 : coeff 3 (X : ℤ⟦X⟧) = 0 := by simp [coeff_X]
  have hX4 : coeff 4 (X : ℤ⟦X⟧) = 0 := by simp [coeff_X]
  have hω2 : coeff 2 ω.1.toPowerSeries = a := by
    simp only [ω, s, toPowerSeries_coe_mkStrict, map_add, hX2, coeff_C_mul_X_pow]
    simp
  have hω3 : coeff 3 ω.1.toPowerSeries = b - a ^ 2 := by
    simp only [ω, s, toPowerSeries_coe_mkStrict, map_add, hX3, coeff_C_mul_X_pow]
    simp
  have hω4 : coeff 4 ω.1.toPowerSeries = c := by
    simp only [ω, s, toPowerSeries_coe_mkStrict, map_add, hX4, coeff_C_mul_X_pow]
    simp
  refine ⟨ω, principalSubmatrix_four_sq_eq_iff_coeff_equations.mpr ⟨?_, ?_, ?_⟩⟩
  · rw [hω2]; linarith
  · rw [hω2, hω3]; linarith
  · rw [hω2, hω3, hω4]
    have h8 : 8 * (2 * c + 5 * a * (b - a ^ 2) + a ^ 3) = 8 * coeff 4 g.1.toPowerSeries := by
      have hg2_eq : coeff 2 g.1.toPowerSeries = 2 * a := by linarith
      have hg3_eq : coeff 3 g.1.toPowerSeries = 2 * b := by linarith
      rw [hg2_eq, hg3_eq] at hc
      linarith
    omega

/-- Equivalence form of Proposition 11 for the existence of a square root of `R_4(1, g)` in
$\mathcal{L}_4'(\mathbb{Z})$. -/
theorem prop_eleven_iff {g : substitutionSubgroup ℤ} :
    (∃ ω : substitutionSubgroup ℤ,
      (principalSubmatrix 4 (lagrangeStrict ω)) ^ 2 = principalSubmatrix 4 (lagrangeStrict g)) ↔
      Even (coeff 2 g.1.toPowerSeries) ∧
        Even (coeff 3 g.1.toPowerSeries) ∧
        (16 : ℤ) ∣
          8 * coeff 4 g.1.toPowerSeries -
            10 * coeff 2 g.1.toPowerSeries *
              (coeff 3 g.1.toPowerSeries - coeff 2 g.1.toPowerSeries) -
            (coeff 2 g.1.toPowerSeries) ^ 3 :=
  ⟨fun ⟨_, h⟩ ↦
    let hn := prop_eleven_necessity_of_principalSubmatrix h
    ⟨hn.1, hn.2.1, hn.2.2.1⟩,
    fun ⟨hg2, hg3, hdvd⟩ ↦ prop_eleven_sufficiency hg2 hg3 hdvd⟩

/-- **Erratum 3 counterexample**: For `ω = mkStrict (X + 2 * X^2 : ℤ⟦X⟧)` and `g = ω ^ 2`, we have
`ω ^ 2 = g`, yet both explicit degree-3 and degree-4 formulas printed in Proposition 11 fail. -/
theorem erratum_prop_eleven_coeff_three_four_int :
    ∃ ω g : substitutionSubgroup ℤ,
      ω ^ 2 = g ∧
        2 * coeff 3 ω.1.toPowerSeries ≠
          coeff 3 g.1.toPowerSeries - coeff 2 g.1.toPowerSeries ∧
        16 * coeff 4 ω.1.toPowerSeries ≠
          8 * coeff 4 g.1.toPowerSeries -
            10 * coeff 2 g.1.toPowerSeries *
              (coeff 3 g.1.toPowerSeries - coeff 2 g.1.toPowerSeries) -
            (coeff 2 g.1.toPowerSeries) ^ 3 := by
  let ω : substitutionSubgroup ℤ :=
    mkStrict (X + C 2 * X ^ 2 : ℤ⟦X⟧) (by simp) (by simp [coeff_X])
  have hX2 : coeff 2 (X : ℤ⟦X⟧) = 0 := by simp [coeff_X]
  have hX3 : coeff 3 (X : ℤ⟦X⟧) = 0 := by simp [coeff_X]
  have hX4 : coeff 4 (X : ℤ⟦X⟧) = 0 := by simp [coeff_X]
  have hω2 : coeff 2 ω.1.toPowerSeries = 2 := by
    simp only [ω, toPowerSeries_coe_mkStrict, map_add, hX2, coeff_C_mul_X_pow]
    decide
  have hω3 : coeff 3 ω.1.toPowerSeries = 0 := by
    simp only [ω, toPowerSeries_coe_mkStrict, map_add, hX3, coeff_C_mul_X_pow]
    decide
  have hω4 : coeff 4 ω.1.toPowerSeries = 0 := by
    simp only [ω, toPowerSeries_coe_mkStrict, map_add, hX4, coeff_C_mul_X_pow]
    decide
  obtain ⟨hg2, hg3, hg4⟩ := coeff_two_three_four_of_sq_eq (rfl : ω ^ 2 = ω ^ 2)
  rw [hω2] at hg2
  rw [hω2, hω3] at hg3
  rw [hω2, hω3, hω4] at hg4
  refine ⟨ω, ω ^ 2, rfl, ?_, ?_⟩
  · rw [hω3, ← hg2, ← hg3]; decide
  · rw [hω4, ← hg2, ← hg3, ← hg4]; decide

end PropositionEleven

/-! ### Proposition 12: Condition $4 \mid g_k$ for Square Roots in $\mathcal{J}(\mathbb{Z})$ -/

section PropositionTwelve

private theorem four_dvd_dotProduct_rowVec_colVec_of_even
    {ψ : substitutionSubgroup ℤ} {k : ℕ}
    (heven : ∀ i, 2 ≤ i → i < k → Even (coeff i ψ.1.toPowerSeries)) :
    (4 : ℤ) ∣ dotProduct (rowVec ψ k) (colVec ψ k) := by
  rw [dotProduct]
  refine Finset.dvd_sum fun j _ ↦ ?_
  have hcol_dvd : (2 : ℤ) ∣ colVec ψ k j :=
    even_iff_two_dvd.mp (by rw [colVec_apply]; exact heven (j.1 + 2) (by omega) (by omega))
  let f : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let ψ2 : substitutionSubgroup (ZMod 2) := mapSubstitutionSubgroup f ψ
  have hcongr : ∀ i, 2 ≤ i → i < k →
      coeff i ψ2.1.toPowerSeries = coeff i (1 : substitutionSubgroup (ZMod 2)).1.toPowerSeries := by
    intro i hi2 hik
    obtain ⟨r, hr⟩ := heven i hi2 hik
    dsimp only [ψ2]
    rw [toPowerSeries_coe_mapSubstitutionSubgroup, coeff_map, hr, map_add, ← two_mul,
      show (2 : ZMod 2) = ((2 : ℕ) : ZMod 2) from rfl, ZMod.natCast_self, zero_mul,
      toPowerSeries_coe_one, coeff_X, ite_eq_right_iff.mpr fun _ ↦ by omega]
  have hrow_eq := congrFun (rowVec_congr hcongr) j
  have hrow_one : rowVec (1 : substitutionSubgroup (ZMod 2)) k j = 0 := by
    rw [rowVec_apply_eq_coeff, toPowerSeries_coe_one, coeff_X_pow]
    exact ite_eq_right_iff.mpr fun _ ↦ by omega
  have hrow_zero : f (rowVec ψ k j) = 0 := by
    calc
      f (rowVec ψ k j) = f (coeff k (ψ.1.toPowerSeries ^ (j.1 + 2))) := by
            rw [rowVec_apply_eq_coeff]
      _ = coeff k (ψ2.1.toPowerSeries ^ (j.1 + 2)) := by
            dsimp only [ψ2]
            rw [← coeff_map, map_pow, toPowerSeries_coe_mapSubstitutionSubgroup]
      _ = rowVec ψ2 k j := (rowVec_apply_eq_coeff ψ2 k j).symm
      _ = rowVec (1 : substitutionSubgroup (ZMod 2)) k j := hrow_eq
      _ = 0 := hrow_one
  have hrow_dvd : (2 : ℤ) ∣ rowVec ψ k j := by
    rcases Int.even_or_odd (rowVec ψ k j) with hx | ⟨r, hr⟩
    · exact even_iff_two_dvd.mp hx
    · exfalso
      have hbad : (1 : ZMod 2) = 0 := by
        have hmul : f (rowVec ψ k j) = 1 := by
          rw [hr, map_add, map_mul, map_one,
            show f 2 = 0 from ZMod.natCast_self 2, zero_mul, zero_add]
        exact hmul.symm.trans hrow_zero
      exact absurd hbad (by decide)
  simpa only [show (4 : ℤ) = 2 * 2 from rfl] using mul_dvd_mul hrow_dvd hcol_dvd

private noncomputable def intSqApprox (g : substitutionSubgroup ℤ) : ℕ → substitutionSubgroup ℤ
  | 0 => 1
  | 1 => 1
  | 2 =>
      let c := coeff 2 g.1.toPowerSeries / 2
      mkStrict (X + C c * X ^ 2)
        (by simp) (by rw [map_add, coeff_X, coeff_C_mul_X_pow]; simp)
  | m + 3 =>
      let k := m + 3
      let ψ := intSqApprox g (m + 2)
      let c := (coeff k g.1.toPowerSeries - dotProduct (rowVec ψ k) (colVec ψ k)) / 2
      mkStrict (PowerSeries.mk fun i ↦ if i = k then c else coeff i ψ.1.toPowerSeries)
        (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp)
        (by
          rw [coeff_mk, ite_eq_right_iff.mpr fun _ ↦ by omega]
          exact coeff_one_coe_substitutionSubgroup ψ)

private theorem coeff_intSqApprox_eq_of_le (g : substitutionSubgroup ℤ) {i m : ℕ} (him : i ≤ m) :
    coeff i (intSqApprox g m).1.toPowerSeries =
      coeff i (intSqApprox g i).1.toPowerSeries := by
  induction m, him using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
      rw [← ih]
      rcases m with _ | _ | m
      · have hi0 : i = 0 := by omega
        subst hi0
        simp [intSqApprox]
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
        · simp [intSqApprox]
        · simp only [intSqApprox, toPowerSeries_coe_mkStrict, map_add, coeff_X, coeff_C_mul_X_pow]
          simp
      · simp only [intSqApprox, toPowerSeries_coe_mkStrict, coeff_mk]
        exact ite_eq_right_iff.mpr fun _ ↦ by omega

private theorem intSqApprox_spec (g : substitutionSubgroup ℤ) :
    ∀ m : ℕ,
      (∀ i, 2 ≤ i → i ≤ m → (4 : ℤ) ∣ coeff i g.1.toPowerSeries) →
      (∀ i, 2 ≤ i → i ≤ m → Even (coeff i (intSqApprox g m).1.toPowerSeries)) ∧
        (2 ≤ m →
          (principalSubmatrix m (lagrangeStrict (intSqApprox g m))) ^ 2 =
            principalSubmatrix m (lagrangeStrict g))
  | 0 => fun _ ↦ ⟨fun _ hi2 hi0 ↦ by omega, fun hm ↦ by omega⟩
  | 1 => fun _ ↦ ⟨fun _ hi2 hi1 ↦ by omega, fun hm ↦ by omega⟩
  | 2 => fun hg ↦ by
      obtain ⟨q, hq⟩ := hg 2 le_rfl le_rfl
      have hX2 : coeff 2 (X : ℤ⟦X⟧) = 0 := by simp [coeff_X]
      have hc : coeff 2 (intSqApprox g 2).1.toPowerSeries = 2 * q := by
        simp only [intSqApprox, toPowerSeries_coe_mkStrict, map_add, coeff_C_mul_X_pow]
        rw [hX2, zero_add, hq, show (4 : ℤ) * q = 2 * (2 * q) by ring,
          Int.mul_ediv_cancel_left _ (by decide)]
        simp
      refine ⟨fun i hi2 hi ↦ ?_, fun _ ↦ ?_⟩
      · have hi_eq : i = 2 := by omega
        subst hi_eq
        exact ⟨q, by linarith⟩
      · rw [principalSubmatrix_lagrangeStrict_pow_eq_iff_coeff_equations le_rfl (by decide : 1 ≤ 2),
          Nat.cast_ofNat]
        refine ⟨by linarith, fun k hk3 hk2 ↦ by omega⟩
  | m + 3 => fun hg ↦ by
      let k := m + 3
      let ψ := intSqApprox g (m + 2)
      obtain ⟨ih_even, ih_mat⟩ :=
        intSqApprox_spec g (m + 2) (fun i hi2 him ↦ hg i hi2 (by omega))
      have hdvd_dot := four_dvd_dotProduct_rowVec_colVec_of_even (k := k)
        (fun i hi2 hik ↦ ih_even i hi2 (by omega))
      obtain ⟨q, hq⟩ := dvd_sub (hg k (by omega) le_rfl) hdvd_dot
      have hcoeff_apx (i : ℕ) :
          coeff i (intSqApprox g k).1.toPowerSeries =
            if i = k then 2 * q else coeff i ψ.1.toPowerSeries := by
        simp only [intSqApprox, k, ψ, toPowerSeries_coe_mkStrict, coeff_mk]
        rw [hq, show (4 : ℤ) * q = 2 * (2 * q) by ring, Int.mul_ediv_cancel_left _ (by decide)]
      refine ⟨fun i hi2 hik ↦ ?_, fun _ ↦ ?_⟩
      · rw [hcoeff_apx i]
        split_ifs with heq
        · exact ⟨q, two_mul q⟩
        · exact ih_even i hi2 (by omega)
      · obtain ⟨hψ2, hψj⟩ :=
          (principalSubmatrix_lagrangeStrict_pow_eq_iff_coeff_equations (by omega : 2 ≤ m + 2)
            (by decide : 1 ≤ 2)).mp (ih_mat (by omega))
        rw [principalSubmatrix_lagrangeStrict_pow_eq_iff_coeff_equations (by omega : 2 ≤ k)
          (by decide : 1 ≤ 2), Nat.cast_ofNat]
        refine ⟨?_, fun j hj3 hjk ↦ ?_⟩
        · rw [hcoeff_apx 2, ite_eq_right_iff.mpr fun _ ↦ by omega]
          simpa only [Nat.cast_ofNat] using hψ2
        · have hlt : ∀ i, 2 ≤ i → i < j →
              coeff i (intSqApprox g k).1.toPowerSeries = coeff i ψ.1.toPowerSeries :=
            fun i _ hij ↦ by rw [hcoeff_apx i, ite_eq_right_iff.mpr fun _ ↦ by omega]
          rw [iterPolyMatrix_two, Matrix.one_mulVec, rowVec_congr hlt, colVec_congr hlt]
          rcases eq_or_lt_of_le hjk with rfl | hjk_lt
          · rw [hcoeff_apx k]
            simp only [ite_true]
            dsimp only [k]
            linarith
          · rw [hcoeff_apx j, ite_eq_right_iff.mpr fun _ ↦ by omega]
            have hstep := hψj j hj3 (by omega)
            rwa [Nat.cast_ofNat, iterPolyMatrix_two, Matrix.one_mulVec] at hstep

/-- Inductive finite-truncation statement in the proof of Proposition 12: if `2 ≤ k` and
`4 ∣ g_i` for every `2 ≤ i ≤ k`, then `R_k(1, g)` admits a square root `R_k(1, ω)` with
`ω_2, …, ω_k` all even. -/
theorem exists_principalSubmatrix_sq_eq_even_of_four_dvd
    {g : substitutionSubgroup ℤ} {k : ℕ} (hk : 2 ≤ k)
    (hg : ∀ i, 2 ≤ i → i ≤ k → (4 : ℤ) ∣ coeff i g.1.toPowerSeries) :
    ∃ ω : substitutionSubgroup ℤ,
      (principalSubmatrix k (lagrangeStrict ω)) ^ 2 = principalSubmatrix k (lagrangeStrict g) ∧
        ∀ i, 2 ≤ i → i ≤ k → Even (coeff i ω.1.toPowerSeries) :=
  let h := intSqApprox_spec g k hg
  ⟨intSqApprox g k, h.2 hk, h.1⟩

/-- Strengthened Proposition 12: if `4 ∣ g_k` for every `k ≥ 2`, then `g` admits a square root
`ω ∈ substitutionSubgroup ℤ` whose higher coefficients `ω_k` (`k ≥ 2`) are all even. -/
theorem exists_sq_eq_even_of_four_dvd_coeff {g : substitutionSubgroup ℤ}
    (hg : ∀ k, 2 ≤ k → (4 : ℤ) ∣ coeff k g.1.toPowerSeries) :
    ∃ ω : substitutionSubgroup ℤ,
      ω ^ 2 = g ∧ ∀ k, 2 ≤ k → Even (coeff k ω.1.toPowerSeries) := by
  let ω : substitutionSubgroup ℤ :=
    mkStrict (PowerSeries.mk fun k ↦ coeff k (intSqApprox g k).1.toPowerSeries)
      (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp [intSqApprox])
      (by rw [coeff_mk]; simp [intSqApprox])
  have hcoeff_ω (k : ℕ) :
      coeff k ω.1.toPowerSeries = coeff k (intSqApprox g k).1.toPowerSeries := by
    rw [toPowerSeries_coe_mkStrict, coeff_mk]
  refine ⟨ω, ?_, fun k hk ↦ ?_⟩
  · rw [sq_eq_iff_coeff_equations]
    refine ⟨?_, fun k hk3 ↦ ?_⟩
    · have h2 :=
        (principalSubmatrix_lagrangeStrict_pow_eq_iff_coeff_equations le_rfl (by decide : 1 ≤ 2)).mp
          ((intSqApprox_spec g 2 (fun i hi2 _ ↦ hg i hi2)).2 le_rfl)
      rw [hcoeff_ω 2]
      simpa only [Nat.cast_ofNat] using h2.1
    · have hk :=
        (principalSubmatrix_lagrangeStrict_pow_eq_iff_coeff_equations (by omega : 2 ≤ k)
          (by decide : 1 ≤ 2)).mp ((intSqApprox_spec g k (fun i hi2 _ ↦ hg i hi2)).2 (by omega))
      have hlt : ∀ i, 2 ≤ i → i < k →
          coeff i ω.1.toPowerSeries = coeff i (intSqApprox g k).1.toPowerSeries := fun i _ hik ↦ by
        rw [hcoeff_ω i]
        exact (coeff_intSqApprox_eq_of_le g (by omega : i ≤ k)).symm
      have hstep := hk.2 k hk3 le_rfl
      rwa [Nat.cast_ofNat, iterPolyMatrix_two, Matrix.one_mulVec, ← hcoeff_ω k, ← rowVec_congr hlt,
        ← colVec_congr hlt] at hstep
  · rw [hcoeff_ω k]
    exact (intSqApprox_spec g k (fun i hi2 _ ↦ hg i hi2)).1 k hk le_rfl

/-- **Proposition 12**: If `g ∈ substitutionSubgroup ℤ` satisfies `4 ∣ g_k` for every `k ≥ 2`,
then `g` admits an iterative square root `ω` in `substitutionSubgroup ℤ`. -/
theorem exists_sq_eq_of_four_dvd_coeff {g : substitutionSubgroup ℤ}
    (hg : ∀ k, 2 ≤ k → (4 : ℤ) ∣ coeff k g.1.toPowerSeries) :
    ∃ ω : substitutionSubgroup ℤ, ω ^ 2 = g :=
  let ⟨ω, hω, _⟩ := exists_sq_eq_even_of_four_dvd_coeff hg
  ⟨ω, hω⟩

end PropositionTwelve

end Papers.arxiv_2509_25972
