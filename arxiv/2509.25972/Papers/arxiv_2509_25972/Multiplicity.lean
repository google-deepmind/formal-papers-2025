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

public import Papers.arxiv_2509_25972.Characterization

/-!
# Multiplicity Monotonicity and General Root Existence and Uniqueness

This module formalizes Proposition 2 and the general commutative-ring
multiplicity preservation, root uniqueness, and constructive root existence results in the
substitution group $\mathcal{J}(Z)$ from `arXiv:2509.25972v1`, using standard Lean axioms:

1. **Multiplicity monotonicity and group-law behavior**: if $\omega^{[n]} = g$ in
   $\mathcal{J}(Z)$, then `strictMultiplicity ω ≤ strictMultiplicity g`
   (`strictMultiplicity_le_of_pow_eq`), and multiplicity is invariant under inversion and
   non-decreasing under composition (`strictMultiplicity_inv`, `min_le_strictMultiplicity_mul`).
2. **Multiplicity preservation and root uniqueness under scalar regularity**: whenever `n ≠ 0`
   and scalar multiplication by `n` on `Z` is injective (`IsSMulRegular Z n`), the `n`-th
   compositional power map preserves `strictMultiplicity`
   (`strictMultiplicity_pow_eq_of_isSMulRegular`) and is injective
   (`pow_injective_of_isSMulRegular`). In particular, `[HasUniqueDiv Z]` makes
   `substitutionSubgroup Z` a URE-group (`hasUniqueRoots_substitutionSubgroup`,
   `instHasUniqueRootsSubstitutionSubgroup`).
3. **Constructive root existence and uniqueness when `(n : Z)` is a unit**: when `n ≠ 0` and
   `IsUnit (n : Z)`, an iterative coefficient construction (`rootApprox`) yields a unique root
   $\omega \in \mathcal{J}(Z)$ with $\omega^{[n]} = g$ (`existsUnique_pow_eq_of_isUnit_natCast`).
   Consequently, if `(n : Z)` is a unit for every `n ≠ 0`, then `substitutionSubgroup Z` is both
   algebraically complete and has unique root extraction.

## Main declarations

* `strictMultiplicity_le_of_pow_eq`, `strictMultiplicity_le_strictMultiplicity_pow`,
  `strictMultiplicity_inv`, `min_le_strictMultiplicity_mul`.
* `coeff_pow_of_le_strictMultiplicity`, `strictMultiplicity_pow_eq_of_isSMulRegular`,
  `pow_injective_of_isSMulRegular`.
* `hasUniqueRoots_substitutionSubgroup`, `instHasUniqueRootsSubstitutionSubgroup`.
* `isSMulRegular_of_isUnit_natCast`, `existsUnique_pow_eq_of_isUnit_natCast`,
  `isAlgebraicallyComplete_substitutionSubgroup_of_forall_isUnit_natCast`,
  `hasUniqueRoots_substitutionSubgroup_of_forall_isUnit_natCast`.

## Source correspondence

`arXiv:2509.25972v1`:
* Section 2, Proposition 2: `strictMultiplicity_le_of_pow_eq`,
  `strictMultiplicity_le_strictMultiplicity_pow`.
* Section 3 (general commutative-ring multiplicity preservation, unique root extraction, and
  invertible-order iterative coefficient extraction supporting Theorem `\label{theo.bg}`, the
  multiplicity-equality proposition, Corollary 7, and the $\mathcal{J}(\mathbb{Z})$
  URE-property): `coeff_pow_of_le_strictMultiplicity`,
  `strictMultiplicity_pow_eq_of_isSMulRegular`, `pow_injective_of_isSMulRegular`,
  `hasUniqueRoots_substitutionSubgroup`, `existsUnique_pow_eq_of_isUnit_natCast`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_25972

open PowerSeries
open scoped BigOperators

/-! ### Multiplicity Monotonicity and Filtration Properties -/

section MultiplicityMonotonicity

variable {Z : Type*} [CommRing Z]

/-- Proposition 2: if `ω` is an `n`-th compositional root of `g` in
`substitutionSubgroup Z` (`ω ^ n = g`), then `strictMultiplicity ω ≤ strictMultiplicity g`. -/
theorem strictMultiplicity_le_of_pow_eq {g ω : substitutionSubgroup Z} {n : ℕ}
    (h : ω ^ n = g) : strictMultiplicity ω ≤ strictMultiplicity g := by
  by_cases htop : strictMultiplicity ω = ⊤
  · have hω1 : ω = 1 := strictMultiplicity_eq_top_iff.mp htop
    have hg1 : g = 1 := by rw [← h, hω1, one_pow]
    rw [hg1, strictMultiplicity_one]
    exact le_top
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    have hω : strictMultiplicity ω = (k : ℕ∞) := hk.symm
    have hk1 : 1 ≤ k := by
      have hk2 : 2 ≤ k := Nat.cast_le.mp (hω ▸ two_le_strictMultiplicity ω)
      omega
    have hmat : principalSubmatrix (k - 1) (lagrangeStrict ω) = 1 :=
      (le_strictMultiplicity_iff_principalSubmatrix_eq_one hk1).mp (by rw [hω])
    rw [← hk, le_strictMultiplicity_iff_principalSubmatrix_eq_one hk1, ← h, ← lagrangeStrict_pow,
      principalSubmatrix_pow, hmat, _root_.one_pow]

/-- Raising an element of `substitutionSubgroup Z` to any power `n` does not decrease its
multiplicity. -/
theorem strictMultiplicity_le_strictMultiplicity_pow (ω : substitutionSubgroup Z) (n : ℕ) :
    strictMultiplicity ω ≤ strictMultiplicity (ω ^ n) :=
  strictMultiplicity_le_of_pow_eq rfl

private theorem le_strictMultiplicity_of_forall_nat {a b : ℕ∞}
    (h : ∀ k : ℕ, (k : ℕ∞) ≤ a → (k : ℕ∞) ≤ b) : a ≤ b := by
  by_cases hb : b = ⊤
  · simp [hb]
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hb
    by_cases ha : a = ⊤
    · have hnat : m + 1 ≤ m := Nat.cast_le.mp (hm ▸ h (m + 1) (ha ▸ le_top))
      omega
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp ha
      exact hn ▸ h n (by simp [hn])

private theorem le_strictMultiplicity_inv {ω : substitutionSubgroup Z} :
    strictMultiplicity ω ≤ strictMultiplicity ω⁻¹ := by
  refine le_strictMultiplicity_of_forall_nat fun k hk ↦ ?_
  by_cases hk1 : 1 ≤ k
  · have hmat : principalSubmatrix (k - 1) (lagrangeStrict ω) = 1 :=
      (le_strictMultiplicity_iff_principalSubmatrix_eq_one hk1).mp hk
    have hprod :
        principalSubmatrix (k - 1) (lagrangeStrict ω⁻¹) *
          principalSubmatrix (k - 1) (lagrangeStrict ω) = 1 := by
      rw [← principalSubmatrix_mul, lagrangeStrict_mul, mul_inv_cancel, lagrangeStrict_one,
        principalSubmatrix_one]
    rw [hmat, mul_one] at hprod
    exact (le_strictMultiplicity_iff_principalSubmatrix_eq_one hk1).mpr hprod
  · have hk0 : k = 0 := by omega
    subst hk0
    simp

/-- Inversion in `substitutionSubgroup Z` preserves `strictMultiplicity`. -/
@[simp]
theorem strictMultiplicity_inv (ω : substitutionSubgroup Z) :
    strictMultiplicity ω⁻¹ = strictMultiplicity ω :=
  le_antisymm (by simpa only [inv_inv] using le_strictMultiplicity_inv (ω := ω⁻¹))
    le_strictMultiplicity_inv

/-- Composition in `substitutionSubgroup Z` cannot decrease multiplicity below the minimum of the
factors' multiplicities. -/
theorem min_le_strictMultiplicity_mul (ω ψ : substitutionSubgroup Z) :
    min (strictMultiplicity ω) (strictMultiplicity ψ) ≤ strictMultiplicity (ω * ψ) := by
  refine le_strictMultiplicity_of_forall_nat fun k hk ↦ ?_
  by_cases hk1 : 1 ≤ k
  · rw [le_min_iff] at hk
    have hω : principalSubmatrix (k - 1) (lagrangeStrict ω) = 1 :=
      (le_strictMultiplicity_iff_principalSubmatrix_eq_one hk1).mp hk.1
    have hψ : principalSubmatrix (k - 1) (lagrangeStrict ψ) = 1 :=
      (le_strictMultiplicity_iff_principalSubmatrix_eq_one hk1).mp hk.2
    rw [le_strictMultiplicity_iff_principalSubmatrix_eq_one hk1, ← lagrangeStrict_mul,
      principalSubmatrix_mul, hψ, hω, one_mul]
  · have hk0 : k = 0 := by omega
    subst hk0
    simp

end MultiplicityMonotonicity

/-! ### Multiplicity Preservation and Root Uniqueness under Scalar Regularity -/

section ScalarRegularity

variable {Z : Type*} [CommRing Z]

/-- If `(k : ℕ∞) ≤ strictMultiplicity ω` with `2 ≤ k` and `1 ≤ n`, then the degree-`k`
coefficient of `ω ^ n` equals `(n : Z) * coeff k ω`. -/
theorem coeff_pow_of_le_strictMultiplicity {ω : substitutionSubgroup Z} {k n : ℕ}
    (hk2 : 2 ≤ k) (hn : 1 ≤ n) (hk : (k : ℕ∞) ≤ strictMultiplicity ω) :
    coeff k ((ω ^ n).1.toPowerSeries) = (n : Z) * coeff k ω.1.toPowerSeries := by
  rcases eq_or_lt_of_le hk2 with rfl | hk3
  · exact coeff_two_pow_substitutionSubgroup ω n
  · have hcol : colVec ω k = 0 := by
      ext i
      rw [colVec_apply, Pi.zero_apply]
      exact le_strictMultiplicity_iff.mp hk (i.1 + 2) (by omega) (by omega)
    rw [coeff_pow_substitutionSubgroup ω hk3 hn, hcol, Matrix.mulVec_zero, dotProduct_zero,
      add_zero]

/-- Whenever `n ≠ 0` and scalar multiplication by `n` on `Z` is injective (`IsSMulRegular Z n`),
the `n`-th power map on `substitutionSubgroup Z` preserves `strictMultiplicity`. -/
theorem strictMultiplicity_pow_eq_of_isSMulRegular {n : ℕ} (hn : n ≠ 0)
    (hreg : IsSMulRegular Z n) (ω : substitutionSubgroup Z) :
    strictMultiplicity (ω ^ n) = strictMultiplicity ω := by
  by_cases htop : strictMultiplicity ω = ⊤
  · rw [strictMultiplicity_eq_top_iff.mp htop, one_pow, strictMultiplicity_one]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    have hω : strictMultiplicity ω = (k : ℕ∞) := hk.symm
    obtain ⟨hk2, hcoeff_ne, _⟩ := strictMultiplicity_eq_coe_iff.mp hω
    have hle : (k : ℕ∞) ≤ strictMultiplicity (ω ^ n) := by
      have hpow := strictMultiplicity_le_strictMultiplicity_pow ω n
      rwa [hω] at hpow
    rw [hω]
    refine strictMultiplicity_eq_coe_iff.mpr ⟨hk2, ?_, le_strictMultiplicity_iff.mp hle⟩
    rw [coeff_pow_of_le_strictMultiplicity hk2 (Nat.one_le_iff_ne_zero.mpr hn) (by rw [hω])]
    intro hzero
    exact hcoeff_ne (hreg (by dsimp only; rw [nsmul_eq_mul, nsmul_zero, hzero]))

/-- Whenever `n ≠ 0` and scalar multiplication by `n` on `Z` is injective (`IsSMulRegular Z n`),
taking `n`-th powers in `substitutionSubgroup Z` is injective. -/
theorem pow_injective_of_isSMulRegular {n : ℕ} (hn : n ≠ 0) (hreg : IsSMulRegular Z n) :
    Function.Injective (fun ω : substitutionSubgroup Z ↦ ω ^ n) := by
  intro ω₁ ω₂ hpow
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  obtain ⟨h2₁, hk₁⟩ := (pow_eq_iff_coeff_equations_of_pos hn1).mp hpow
  obtain ⟨h2₂, hk₂⟩ := (pow_eq_iff_coeff_equations_of_pos hn1).mp (rfl : ω₂ ^ n = ω₂ ^ n)
  have hstrong :
      ∀ k : ℕ, 2 ≤ k → coeff k ω₁.1.toPowerSeries = coeff k ω₂.1.toPowerSeries := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro hk2
        rcases eq_or_lt_of_le hk2 with rfl | hk3
        · exact hreg (by dsimp only; rw [nsmul_eq_mul, nsmul_eq_mul, h2₁, h2₂])
        · have hlt : ∀ i, 2 ≤ i → i < k →
              coeff i ω₁.1.toPowerSeries = coeff i ω₂.1.toPowerSeries :=
            fun i hi2 hik ↦ ih i hik hi2
          have heq1 := hk₁ k hk3
          have heq2 := hk₂ k hk3
          rw [rowVec_congr hlt, iterPolyMatrix_congr hlt n, colVec_congr hlt] at heq1
          exact hreg (by dsimp only; rw [nsmul_eq_mul, nsmul_eq_mul, heq1, heq2])
  exact ext_coeff_of_two_le.mpr hstrong

end ScalarRegularity

/-- If `Z` has unique division by positive natural numbers (`HasUniqueDiv Z`), then
`substitutionSubgroup Z` has unique root extraction (`HasUniqueRoots`). -/
theorem hasUniqueRoots_substitutionSubgroup (Z : Type*) [CommRing Z] [HasUniqueDiv Z] :
    HasUniqueRoots (substitutionSubgroup Z) where
  pow_left_injective _ hn :=
    pow_injective_of_isSMulRegular hn (IsSMulRegular.nat_of_hasUniqueDiv hn)

/-- Scoped `HasUniqueRoots` instance on `substitutionSubgroup Z` under `[HasUniqueDiv Z]`. -/
scoped instance instHasUniqueRootsSubstitutionSubgroup (Z : Type*) [CommRing Z]
    [HasUniqueDiv Z] : HasUniqueRoots (substitutionSubgroup Z) :=
  hasUniqueRoots_substitutionSubgroup Z

/-! ### Constructive Root Existence and Uniqueness when `(n : Z)` is a Unit -/

section UnitOrder

variable {Z : Type*} [CommRing Z]

/-- If `(n : Z)` is a unit in `Z`, then scalar multiplication by `n` on `Z` is injective. -/
theorem isSMulRegular_of_isUnit_natCast {n : ℕ} (hu : IsUnit (n : Z)) : IsSMulRegular Z n :=
  fun _ _ hxy ↦ by
    simp only [nsmul_eq_mul] at hxy
    exact hu.mul_left_cancel hxy

private noncomputable def rootApprox (u : Zˣ) (n : ℕ) (g : substitutionSubgroup Z) :
    ℕ → substitutionSubgroup Z
  | 0 => 1
  | 1 => 1
  | 2 =>
      mkStrict (X + C ((↑u⁻¹ : Z) * coeff 2 g.1.toPowerSeries) * X ^ 2)
        (by simp) (by rw [map_add, coeff_X, coeff_C_mul_X_pow]; simp)
  | m + 3 =>
      let k := m + 3
      let ψ := rootApprox u n g (m + 2)
      let c := (↑u⁻¹ : Z) *
        (coeff k g.1.toPowerSeries -
          dotProduct (rowVec ψ k) ((iterPolyMatrix ψ k n).mulVec (colVec ψ k)))
      mkStrict (PowerSeries.mk fun i ↦ if i = k then c else coeff i ψ.1.toPowerSeries)
        (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp)
        (by
          rw [coeff_mk, ite_eq_right_iff.mpr fun _ ↦ by omega]
          exact coeff_one_coe_substitutionSubgroup ψ)

private theorem coeff_rootApprox_eq_of_le (u : Zˣ) (n : ℕ) (g : substitutionSubgroup Z)
    {i m : ℕ} (him : i ≤ m) :
    coeff i (rootApprox u n g m).1.toPowerSeries =
      coeff i (rootApprox u n g i).1.toPowerSeries := by
  induction m, him using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
      rw [← ih]
      rcases m with _ | _ | m
      · have hi0 : i = 0 := by omega
        subst hi0
        simp [rootApprox]
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
        · simp [rootApprox]
        · simp only [rootApprox, toPowerSeries_coe_mkStrict, map_add, coeff_X, coeff_C_mul_X_pow]
          simp
      · simp only [rootApprox, toPowerSeries_coe_mkStrict, coeff_mk]
        exact ite_eq_right_iff.mpr fun _ ↦ by omega

/-- Whenever `n ≠ 0` and `(n : Z)` is a unit in `Z`, every element `g ∈ substitutionSubgroup Z`
admits a unique `n`-th compositional root `ω` satisfying `ω ^ n = g`, constructed iteratively via
`rootApprox`. -/
theorem existsUnique_pow_eq_of_isUnit_natCast {n : ℕ} (hn : n ≠ 0) (hu : IsUnit (n : Z))
    (g : substitutionSubgroup Z) :
    ∃! ω : substitutionSubgroup Z, ω ^ n = g := by
  let u : Zˣ := hu.unit
  have hu_val : (u : Z) = (n : Z) := hu.unit_spec
  have hreg : IsSMulRegular Z n := isSMulRegular_of_isUnit_natCast hu
  let ω : substitutionSubgroup Z :=
    mkStrict (PowerSeries.mk fun k ↦ coeff k (rootApprox u n g k).1.toPowerSeries)
      (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp [rootApprox])
      (by rw [coeff_mk]; simp [rootApprox])
  have hcoeff_ω (k : ℕ) :
      coeff k ω.1.toPowerSeries = coeff k (rootApprox u n g k).1.toPowerSeries := by
    rw [toPowerSeries_coe_mkStrict, coeff_mk]
  have hω : ω ^ n = g := by
    rw [pow_eq_iff_coeff_equations_of_pos (Nat.one_le_iff_ne_zero.mpr hn)]
    refine ⟨?_, fun k hk3 ↦ ?_⟩
    · rw [hcoeff_ω 2]
      simp only [rootApprox, toPowerSeries_coe_mkStrict, map_add, coeff_C_mul_X_pow, ite_true]
      have hX2 : coeff 2 (X : Z⟦X⟧) = 0 := by simp [coeff_X]
      rw [hX2, zero_add, ← hu_val, ← mul_assoc, Units.mul_inv, one_mul]
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
      let ψ := rootApprox u n g (m + 2)
      have hlt : ∀ i, 2 ≤ i → i < m + 3 →
          coeff i ω.1.toPowerSeries = coeff i ψ.1.toPowerSeries := by
        intro i _ hik
        rw [hcoeff_ω i]
        exact (coeff_rootApprox_eq_of_le u n g (by omega : i ≤ m + 2)).symm
      rw [hcoeff_ω (m + 3)]
      simp only [rootApprox, toPowerSeries_coe_mkStrict, coeff_mk, ite_true]
      rw [rowVec_congr hlt, iterPolyMatrix_congr hlt n, colVec_congr hlt, ← hu_val, ← mul_assoc,
        Units.mul_inv, one_mul]
  exact ⟨ω, hω, fun ω' hω' ↦ pow_injective_of_isSMulRegular hn hreg (hω'.trans hω.symm)⟩

/-- If `(n : Z)` is a unit in `Z` for every nonzero natural number `n`, then
`substitutionSubgroup Z` is algebraically complete. -/
theorem isAlgebraicallyComplete_substitutionSubgroup_of_forall_isUnit_natCast
    (hZ : ∀ n : ℕ, n ≠ 0 → IsUnit (n : Z)) :
    IsAlgebraicallyComplete (substitutionSubgroup Z) :=
  (isAlgebraicallyComplete_iff _).mpr fun g _ hn ↦
    (existsUnique_pow_eq_of_isUnit_natCast hn (hZ _ hn) g).exists

/-- If `(n : Z)` is a unit in `Z` for every nonzero natural number `n`, then
`substitutionSubgroup Z` has unique root extraction (`HasUniqueRoots`). -/
theorem hasUniqueRoots_substitutionSubgroup_of_forall_isUnit_natCast
    (hZ : ∀ n : ℕ, n ≠ 0 → IsUnit (n : Z)) :
    HasUniqueRoots (substitutionSubgroup Z) where
  pow_left_injective _ hn :=
    pow_injective_of_isSMulRegular hn (isSMulRegular_of_isUnit_natCast (hZ _ hn))

end UnitOrder

end Papers.arxiv_2509_25972
