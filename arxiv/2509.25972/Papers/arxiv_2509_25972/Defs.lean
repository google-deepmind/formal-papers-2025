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

public import PaperLib.Combinatorics.RiordanGroup.Subgroups
public import Mathlib.GroupTheory.Divisible
import TauCeti.RingTheory.PowerSeries.Coordinate.Lifting
import TauCeti.RingTheory.PowerSeries.Order

/-!
# Algebraic Foundations for Roots in Substitution and Unit-Diagonal Riordan Groups

This module develops the foundational carriers, subgroups, homomorphisms, and multiplicity
invariants studied in `arXiv:2509.25972v1`, using standard Lean axioms:

1. **Algebraic completeness and unique root extraction in monoids**: `IsAlgebraicallyComplete M`
   packages Mathlib's `Nonempty (RootableBy M ℕ)` (every element admits an $n$-th root for every
   $n \neq 0$), complementing Mathlib's `HasUniqueRoots M` (unique root extraction / URE-groups).
2. **The substitution group $\mathcal{J}(Z)$ and multiplicity**: realized as the normal subgroup
   `substitutionSubgroup Z = (linearCoeff (R := Z)).ker` of strict formal coordinates
   $g(X) = X + g_2 X^2 + g_3 X^3 + \cdots$ under composition, together with functorial base change
   `mapSubstitutionSubgroup` (injective along injective ring maps and surjective along surjective
   ring maps) and the valuation-order multiplicity `strictMultiplicity` in `ℕ∞`.
3. **The unit-diagonal Riordan group $\mathcal{R}'(Z)$**: realized inside `RiordanArray Z` as
   `unitDiagSubgroup Z`, equipped with the projection `hSubstitution`, constructor `ofUnitDiag`,
   operation law `ofUnitDiag_mul`, functorial base change `mapUnitDiagSubgroup`, and membership of
   Pascal's arithmetical triangle `pascalArray_mem_unitDiagSubgroup`.

## Main declarations

* `IsAlgebraicallyComplete`, `isAlgebraicallyComplete_def`, `isAlgebraicallyComplete_iff`,
  `IsAlgebraicallyComplete.of_surjective`, `isAlgebraicallyComplete_congr`,
  `existsUnique_pow_eq_of_isAlgebraicallyComplete`,
  `isAlgebraicallyComplete_and_hasUniqueRoots_iff_existsUnique`.
* `substitutionSubgroup`, `instNormalSubstitutionSubgroup`, `mkStrict`, `ext_toPowerSeries`,
  `ext_coeff_of_two_le`, `mapSubstitutionSubgroup`, `mapSubstitutionSubgroup_injective`,
  `mapSubstitutionSubgroup_surjective`, `strictMultiplicity`, `two_le_strictMultiplicity`,
  `le_strictMultiplicity_iff`, `strictMultiplicity_eq_coe_iff`,
  `strictMultiplicity_mapSubstitutionSubgroup_of_injective`.
* `unitDiagSubgroup`, `mem_unitDiagSubgroup_iff_entry_diag`, `hSubstitution`, `ofUnitDiag`,
  `ofUnitDiag_mul`, `ofUnitDiag_d_h`, `exists_ofUnitDiag`, `pascalArray_mem_unitDiagSubgroup`,
  `mapUnitDiagSubgroup`, `mapUnitDiagSubgroup_injective`.

## Source correspondence

`arXiv:2509.25972v1`:
* Section 1.1, Definition 1 ($\mathcal{J}(Z)$): `substitutionSubgroup`.
* Section 1.1, Definition 2 ($\mathcal{R}'(Z)$): `unitDiagSubgroup`,
  `mem_unitDiagSubgroup_iff_entry_diag`, `ofUnitDiag`.
* Section 1.2, Definition 3 (URE-groups and algebraically complete / divisible groups):
  `HasUniqueRoots` (from Mathlib) and `IsAlgebraicallyComplete`.
* Section 2 (multiplicity of an element of $\mathcal{J}(Z)$): `strictMultiplicity`.
* Section 4, Equation (4.2) (Operation Law in $\mathcal{R}'(Z)$): `ofUnitDiag_mul`.
* Section 6.3 ($\mathcal{A}(\mathbb{K})$) and Section 6.4, Definition 5
  ($\mathcal{R}(\mathbb{K})$): reused directly from `TauCeti.FormalCoordinate` and `RiordanArray`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_25972

open PowerSeries
open TauCeti (FormalCoordinate)
open TauCeti.FormalCoordinate
open RiordanArray

/-! ### Algebraic Completeness and Unique Root Extraction in Monoids -/

/-- A monoid `M` is **algebraically complete** (or divisible in multiplicative notation) if every
element admits an `n`-th root for every nonzero `n : ℕ`, packaged via `Nonempty (RootableBy M ℕ)`.
-/
def IsAlgebraicallyComplete (M : Type*) [Monoid M] : Prop :=
  Nonempty (RootableBy M ℕ)

/-- Unfolding identity for `IsAlgebraicallyComplete`. -/
theorem isAlgebraicallyComplete_def (M : Type*) [Monoid M] :
    IsAlgebraicallyComplete M ↔ Nonempty (RootableBy M ℕ) :=
  Iff.rfl

/-- Any `ℕ`-rootable monoid is algebraically complete. -/
theorem isAlgebraicallyComplete_of_rootableBy (M : Type*) [Monoid M] [RootableBy M ℕ] :
    IsAlgebraicallyComplete M :=
  ⟨inferInstance⟩

/-- A monoid `M` is algebraically complete if and only if `ω ^ n = g` has a solution `ω : M` for
every `g : M` and `n ≠ 0`. -/
@[simp, grind =]
theorem isAlgebraicallyComplete_iff (M : Type*) [Monoid M] :
    IsAlgebraicallyComplete M ↔ ∀ (g : M) ⦃n : ℕ⦄, n ≠ 0 → ∃ ω : M, ω ^ n = g :=
  ⟨fun ⟨_⟩ g _ hn ↦ RootableBy.surjective_pow M ℕ hn g,
    fun h ↦ ⟨rootableByOfPowLeftSurj M ℕ fun {_} hn g ↦ h g hn⟩⟩

/-- Algebraic completeness descends along any surjective monoid homomorphism. -/
theorem IsAlgebraicallyComplete.of_surjective {M N : Type*} [Monoid M] [Monoid N]
    (hM : IsAlgebraicallyComplete M) (f : M →* N) (hf : Function.Surjective f) :
    IsAlgebraicallyComplete N := by
  obtain ⟨_⟩ := hM
  exact ⟨Function.Surjective.rootableBy f hf fun a n ↦ map_pow f a n⟩

/-- Algebraic completeness is preserved by multiplicative equivalence. -/
theorem isAlgebraicallyComplete_congr {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N) :
    IsAlgebraicallyComplete M ↔ IsAlgebraicallyComplete N :=
  ⟨fun hM ↦ hM.of_surjective e.toMonoidHom e.surjective,
    fun hN ↦ hN.of_surjective e.symm.toMonoidHom e.symm.surjective⟩

/-- In a monoid that is both algebraically complete (`IsAlgebraicallyComplete`) and has unique
root extraction (`HasUniqueRoots`), every element has a unique `n`-th root for every `n ≠ 0`. -/
theorem existsUnique_pow_eq_of_isAlgebraicallyComplete {M : Type*} [Monoid M]
    (hM : IsAlgebraicallyComplete M) [HasUniqueRoots M] (g : M) {n : ℕ} (hn : n ≠ 0) :
    ∃! ω : M, ω ^ n = g := by
  obtain ⟨ω, hω⟩ := (isAlgebraicallyComplete_iff M).mp hM g hn
  exact ⟨ω, hω, fun ω' hω' ↦ pow_left_injective hn (hω'.trans hω.symm)⟩

/-- A monoid satisfies both `IsAlgebraicallyComplete` and `HasUniqueRoots` if and only if every
element admits a unique `n`-th root for every `n ≠ 0`. -/
theorem isAlgebraicallyComplete_and_hasUniqueRoots_iff_existsUnique (M : Type*) [Monoid M] :
    (IsAlgebraicallyComplete M ∧ HasUniqueRoots M) ↔
      ∀ (g : M) ⦃n : ℕ⦄, n ≠ 0 → ∃! ω : M, ω ^ n = g := by
  refine ⟨fun ⟨hM, _⟩ g _ hn ↦ existsUnique_pow_eq_of_isAlgebraicallyComplete hM g hn,
    fun h ↦ ?_⟩
  refine ⟨(isAlgebraicallyComplete_iff M).mpr fun g _ hn ↦ (h g hn).exists,
    ⟨fun _ hn _ b hab ↦ (h (b ^ _) hn).unique hab rfl⟩⟩

/-! ### The Substitution Group $\mathcal{J}(Z)$ and Multiplicity -/

/-- The **substitution group** $\mathcal{J}(Z)$ over a commutative ring `Z`, consisting of formal
power series $g(X) = X + g_2 X^2 + g_3 X^3 + \cdots$ with zero constant term and linear
coefficient equal to `1` under formal composition, realized as the kernel of `linearCoeff`. -/
noncomputable def substitutionSubgroup (Z : Type*) [CommRing Z] : Subgroup (FormalCoordinate Z) :=
  (linearCoeff (R := Z)).ker

/-- Unfolding identity for `substitutionSubgroup`. -/
theorem substitutionSubgroup_def (Z : Type*) [CommRing Z] :
    substitutionSubgroup Z = (linearCoeff (R := Z)).ker := by
  rfl

/-- The substitution subgroup is normal in `FormalCoordinate Z`. -/
scoped instance instNormalSubstitutionSubgroup (Z : Type*) [CommRing Z] :
    (substitutionSubgroup Z).Normal := by
  rw [substitutionSubgroup_def]
  infer_instance

section SubstitutionSubgroup

variable {Z : Type*} [CommRing Z]

@[simp, grind =]
theorem mem_substitutionSubgroup_iff {φ : FormalCoordinate Z} :
    φ ∈ substitutionSubgroup Z ↔ coeff 1 φ.toPowerSeries = 1 := by
  rw [substitutionSubgroup_def, MonoidHom.mem_ker, Units.ext_iff, val_linearCoeff, Units.val_one]

/-- Membership in `substitutionSubgroup Z` expressed in terms of `linearCoeff`. -/
theorem mem_substitutionSubgroup_iff_linearCoeff {φ : FormalCoordinate Z} :
    φ ∈ substitutionSubgroup Z ↔ linearCoeff φ = 1 := by
  rw [substitutionSubgroup_def, MonoidHom.mem_ker]

/-- Coercion of `1 : substitutionSubgroup Z` to `FormalCoordinate Z`. -/
theorem coe_substitutionSubgroup_one :
    ((1 : substitutionSubgroup Z) : FormalCoordinate Z) = 1 :=
  rfl

/-- Coercion of a product in `substitutionSubgroup Z` to `FormalCoordinate Z`. -/
theorem coe_substitutionSubgroup_mul (g₁ g₂ : substitutionSubgroup Z) :
    ((g₁ * g₂ : substitutionSubgroup Z) : FormalCoordinate Z) = g₁.1 * g₂.1 :=
  rfl

/-- Coercion of an inverse in `substitutionSubgroup Z` to `FormalCoordinate Z`. -/
theorem coe_substitutionSubgroup_inv (g : substitutionSubgroup Z) :
    ((g⁻¹ : substitutionSubgroup Z) : FormalCoordinate Z) = g.1⁻¹ :=
  rfl

/-- Coercion of a power in `substitutionSubgroup Z` to `FormalCoordinate Z`. -/
theorem coe_substitutionSubgroup_pow (g : substitutionSubgroup Z) (n : ℕ) :
    ((g ^ n : substitutionSubgroup Z) : FormalCoordinate Z) = g.1 ^ n := by
  simp

/-- Construct an element of `substitutionSubgroup Z` from a formal power series `g` with zero
constant coefficient and linear coefficient `1`. -/
noncomputable def mkStrict (g : Z⟦X⟧) (h0 : constantCoeff g = 0) (h1 : coeff 1 g = 1) :
    substitutionSubgroup Z :=
  ⟨⟨g, h0, h1 ▸ isUnit_one⟩, mem_substitutionSubgroup_iff.mpr h1⟩

/-- Unfolding identity for `mkStrict`. -/
theorem mkStrict_def (g : Z⟦X⟧) (h0 : constantCoeff g = 0) (h1 : coeff 1 g = 1) :
    mkStrict g h0 h1 = ⟨⟨g, h0, h1 ▸ isUnit_one⟩, mem_substitutionSubgroup_iff.mpr h1⟩ := by
  unfold mkStrict
  rfl

/-- Coercion of `mkStrict` to `FormalCoordinate Z`. -/
theorem coe_mkStrict (g : Z⟦X⟧) (h0 : constantCoeff g = 0) (h1 : coeff 1 g = 1) :
    ((mkStrict g h0 h1 : substitutionSubgroup Z) : FormalCoordinate Z) =
      ⟨g, h0, h1 ▸ isUnit_one⟩ := by
  rw [mkStrict_def]

@[simp, grind =]
theorem toPowerSeries_coe_mkStrict (g : Z⟦X⟧) (h0 : constantCoeff g = 0) (h1 : coeff 1 g = 1) :
    ((mkStrict g h0 h1 : substitutionSubgroup Z) : FormalCoordinate Z).toPowerSeries = g := by
  rw [coe_mkStrict]

/-- Every series in `substitutionSubgroup Z` has constant coefficient `0`. -/
theorem constantCoeff_coe_substitutionSubgroup (g : substitutionSubgroup Z) :
    constantCoeff g.1.toPowerSeries = 0 :=
  g.1.constantCoeff_toPowerSeries

/-- Every series in `substitutionSubgroup Z` has degree-`0` coefficient `0`. -/
theorem coeff_zero_coe_substitutionSubgroup (g : substitutionSubgroup Z) :
    coeff 0 g.1.toPowerSeries = 0 := by
  simp

@[simp, grind =]
theorem coeff_one_coe_substitutionSubgroup (g : substitutionSubgroup Z) :
    coeff 1 g.1.toPowerSeries = 1 :=
  mem_substitutionSubgroup_iff.mp g.2

/-- The identity element of `substitutionSubgroup Z` has underlying power series `X`. -/
theorem toPowerSeries_coe_one :
    ((1 : substitutionSubgroup Z) : FormalCoordinate Z).toPowerSeries = X :=
  rfl

/-- Multiplication in `substitutionSubgroup Z` is formal power series composition. -/
theorem toPowerSeries_coe_mul (g₁ g₂ : substitutionSubgroup Z) :
    ((g₁ * g₂ : substitutionSubgroup Z) : FormalCoordinate Z).toPowerSeries =
      g₁.1.toPowerSeries.subst g₂.1.toPowerSeries :=
  rfl

/-- Two elements of `substitutionSubgroup Z` are equal if their underlying power series
coincide. -/
theorem ext_toPowerSeries {g₁ g₂ : substitutionSubgroup Z}
    (h : g₁.1.toPowerSeries = g₂.1.toPowerSeries) : g₁ = g₂ :=
  Subtype.ext (FormalCoordinate.ext h)

/-- Two elements of `substitutionSubgroup Z` are equal if and only if their coefficients agree in
all degrees `k ≥ 2`. -/
theorem ext_coeff_of_two_le {g₁ g₂ : substitutionSubgroup Z} :
    g₁ = g₂ ↔ ∀ k, 2 ≤ k → coeff k g₁.1.toPowerSeries = coeff k g₂.1.toPowerSeries := by
  refine ⟨fun h _ _ ↦ by rw [h], fun h ↦ ext_toPowerSeries (PowerSeries.ext fun k ↦ ?_)⟩
  rcases k with _ | _ | k
  · simp
  · simp
  · exact h (k + 2) (by omega)

end SubstitutionSubgroup

section MapSubstitutionSubgroup

variable {Z S : Type*} [CommRing Z] [CommRing S]

/-- Functorial base change `substitutionSubgroup Z →* substitutionSubgroup S` induced by a ring
homomorphism `f : Z →+* S` applied coefficientwise. -/
noncomputable def mapSubstitutionSubgroup (f : Z →+* S) :
    substitutionSubgroup Z →* substitutionSubgroup S where
  toFun g :=
    ⟨FormalCoordinate.map f g.1, by
      rw [mem_substitutionSubgroup_iff, toPowerSeries_map, coeff_map,
        coeff_one_coe_substitutionSubgroup, map_one]⟩
  map_one' := Subtype.ext (map_one (FormalCoordinate.map f))
  map_mul' g₁ g₂ := Subtype.ext (map_mul (FormalCoordinate.map f) g₁.1 g₂.1)

/-- Coercion identity for `mapSubstitutionSubgroup`. -/
theorem coe_mapSubstitutionSubgroup (f : Z →+* S) (g : substitutionSubgroup Z) :
    (mapSubstitutionSubgroup f g : FormalCoordinate S) = FormalCoordinate.map f g.1 := by
  rfl

@[simp, grind =]
theorem toPowerSeries_coe_mapSubstitutionSubgroup (f : Z →+* S) (g : substitutionSubgroup Z) :
    (mapSubstitutionSubgroup f g : FormalCoordinate S).toPowerSeries =
      PowerSeries.map f g.1.toPowerSeries :=
  toPowerSeries_map f g.1

@[simp]
theorem mapSubstitutionSubgroup_id :
    mapSubstitutionSubgroup (RingHom.id Z) = MonoidHom.id (substitutionSubgroup Z) :=
  MonoidHom.ext fun _ ↦ ext_toPowerSeries (by simp)

/-- Composition law for `mapSubstitutionSubgroup`. -/
theorem mapSubstitutionSubgroup_comp {T : Type*} [CommRing T] (f : Z →+* S) (g : S →+* T)
    (ω : substitutionSubgroup Z) :
    mapSubstitutionSubgroup (g.comp f) ω =
      mapSubstitutionSubgroup g (mapSubstitutionSubgroup f ω) :=
  ext_toPowerSeries (by simp [PowerSeries.map_comp])

/-- Base change on `substitutionSubgroup` preserves injectivity of the ring homomorphism. -/
theorem mapSubstitutionSubgroup_injective {f : Z →+* S} (hf : Function.Injective f) :
    Function.Injective (mapSubstitutionSubgroup f) := by
  intro g₁ g₂ h
  refine ext_toPowerSeries (PowerSeries.ext fun n ↦ hf ?_)
  have hc := congrArg (fun x : substitutionSubgroup S ↦ coeff n x.1.toPowerSeries) h
  simpa only [toPowerSeries_coe_mapSubstitutionSubgroup, coeff_map] using hc

/-- Base change on `substitutionSubgroup` is surjective whenever `f : Z →+* S` is surjective,
since higher-degree coefficients of strict coordinates lift freely without unit-lifting
obstructions. -/
theorem mapSubstitutionSubgroup_surjective {f : Z →+* S} (hf : Function.Surjective f) :
    Function.Surjective (mapSubstitutionSubgroup f) := by
  intro ψ
  obtain ⟨φ, hφ, hlin⟩ :=
    exists_strict_map_eq f hf ψ.1 (mem_substitutionSubgroup_iff_linearCoeff.mp ψ.2)
  refine ⟨⟨φ, mem_substitutionSubgroup_iff_linearCoeff.mpr hlin⟩, ext_toPowerSeries ?_⟩
  simpa only [toPowerSeries_coe_mapSubstitutionSubgroup, ← toPowerSeries_map] using
    congrArg FormalCoordinate.toPowerSeries hφ

end MapSubstitutionSubgroup

section Multiplicity

variable {Z : Type*} [CommRing Z]

/-- The **multiplicity** of an element `g ∈ substitutionSubgroup Z`, defined as the formal power
series order `(g(X) - X).order : ℕ∞`: it equals the least `k ≥ 2` with `coeff k g ≠ 0` when
`g ≠ 1`, and `⊤` when `g = 1`. -/
noncomputable def strictMultiplicity (g : substitutionSubgroup Z) : ℕ∞ :=
  (g.1.toPowerSeries - X).order

/-- Unfolding identity for `strictMultiplicity`. -/
theorem strictMultiplicity_def (g : substitutionSubgroup Z) :
    strictMultiplicity g = (g.1.toPowerSeries - X).order := by
  rfl

@[simp, grind =]
theorem strictMultiplicity_one : strictMultiplicity (1 : substitutionSubgroup Z) = ⊤ := by
  simp [strictMultiplicity_def]

/-- An element of `substitutionSubgroup Z` has multiplicity `⊤` if and only if it is `1`. -/
theorem strictMultiplicity_eq_top_iff {g : substitutionSubgroup Z} :
    strictMultiplicity g = ⊤ ↔ g = 1 := by
  rw [strictMultiplicity_def, order_eq_top, sub_eq_zero]
  exact ⟨fun h ↦ ext_toPowerSeries h, fun h ↦ by simp [h]⟩

private theorem coeff_sub_X_of_two_le (g : substitutionSubgroup Z) {i : ℕ} (hi : 2 ≤ i) :
    coeff i (g.1.toPowerSeries - X) = coeff i g.1.toPowerSeries := by
  have hX : coeff i (X : Z⟦X⟧) = 0 := by
    rw [coeff_X, ite_eq_right_iff.mpr fun _ ↦ by omega]
  rw [map_sub, hX, sub_zero]

private theorem coeff_sub_X_eq_zero_of_lt_two (g : substitutionSubgroup Z) {i : ℕ} (hi : i < 2) :
    coeff i (g.1.toPowerSeries - X) = 0 := by
  rcases i with _ | _ | i
  · simp
  · simp [coeff_X]
  · omega

/-- Every element of `substitutionSubgroup Z` has multiplicity at least `2`. -/
theorem two_le_strictMultiplicity (g : substitutionSubgroup Z) :
    (2 : ℕ∞) ≤ strictMultiplicity g := by
  rw [strictMultiplicity_def, ← Nat.cast_ofNat]
  exact nat_le_order _ 2 fun _ hi ↦ coeff_sub_X_eq_zero_of_lt_two g hi

/-- `(k : ℕ∞) ≤ strictMultiplicity g` if and only if `coeff i g = 0` for all `2 ≤ i < k`. -/
theorem le_strictMultiplicity_iff {g : substitutionSubgroup Z} {k : ℕ} :
    (k : ℕ∞) ≤ strictMultiplicity g ↔
      ∀ i, 2 ≤ i → i < k → coeff i g.1.toPowerSeries = 0 := by
  rw [strictMultiplicity_def, nat_le_order_iff]
  refine ⟨fun h i hi2 hik ↦ ?_, fun h i hik ↦ ?_⟩
  · rw [← coeff_sub_X_of_two_le g hi2]
    exact h i hik
  · by_cases hi2 : 2 ≤ i
    · rw [coeff_sub_X_of_two_le g hi2]
      exact h i hi2 hik
    · exact coeff_sub_X_eq_zero_of_lt_two g (not_le.mp hi2)

/-- `strictMultiplicity g = (k : ℕ∞)` if and only if `2 ≤ k`, `coeff k g ≠ 0`, and
`coeff i g = 0` for all `2 ≤ i < k`. -/
theorem strictMultiplicity_eq_coe_iff {g : substitutionSubgroup Z} {k : ℕ} :
    strictMultiplicity g = (k : ℕ∞) ↔
      2 ≤ k ∧ coeff k g.1.toPowerSeries ≠ 0 ∧
        ∀ i, 2 ≤ i → i < k → coeff i g.1.toPowerSeries = 0 := by
  rw [strictMultiplicity_def, order_eq_nat]
  refine ⟨fun ⟨hk_ne, hlt⟩ ↦ ?_, fun ⟨hk2, hk_ne, hlt⟩ ↦ ?_⟩
  · have hk2 : 2 ≤ k := by
      by_contra hlt2
      exact hk_ne (coeff_sub_X_eq_zero_of_lt_two g (not_le.mp hlt2))
    refine ⟨hk2, ?_, fun i hi2 hik ↦ ?_⟩
    · rwa [← coeff_sub_X_of_two_le g hk2]
    · rw [← coeff_sub_X_of_two_le g hi2]
      exact hlt i hik
  · refine ⟨?_, fun i hik ↦ ?_⟩
    · rwa [coeff_sub_X_of_two_le g hk2]
    · by_cases hi2 : 2 ≤ i
      · rw [coeff_sub_X_of_two_le g hi2]
        exact hlt i hi2 hik
      · exact coeff_sub_X_eq_zero_of_lt_two g (not_le.mp hi2)

/-- Base change along an injective ring homomorphism preserves `strictMultiplicity`. -/
theorem strictMultiplicity_mapSubstitutionSubgroup_of_injective {S : Type*} [CommRing S]
    {f : Z →+* S} (hf : Function.Injective f) (g : substitutionSubgroup Z) :
    strictMultiplicity (mapSubstitutionSubgroup f g) = strictMultiplicity g := by
  rw [strictMultiplicity_def, strictMultiplicity_def, toPowerSeries_coe_mapSubstitutionSubgroup,
    ← PowerSeries.map_X f, ← map_sub, order_map_of_injective hf]

end Multiplicity

/-! ### The Unit-Diagonal Riordan Group $\mathcal{R}'(Z)$ -/

/-- The **unit-diagonal Riordan group** $\mathcal{R}'(Z)$ over a commutative ring `Z`, consisting
of Riordan arrays $R(f, g)$ with $f(0) = 1$ and $[X^1] g(X) = 1$, i.e., lower-triangular Riordan
matrices with ones along the main diagonal. -/
noncomputable def unitDiagSubgroup (Z : Type*) [CommRing Z] : Subgroup (RiordanArray Z) :=
  normalizedSubgroup Z ⊓ (substitutionSubgroup Z).op.comap hHom

/-- Unfolding identity for `unitDiagSubgroup`. -/
theorem unitDiagSubgroup_def (Z : Type*) [CommRing Z] :
    unitDiagSubgroup Z =
      normalizedSubgroup Z ⊓ (substitutionSubgroup Z).op.comap hHom := by
  rfl

section UnitDiagSubgroup

variable {Z : Type*} [CommRing Z]

@[simp, grind =]
theorem mem_unitDiagSubgroup_iff {D : RiordanArray Z} :
    D ∈ unitDiagSubgroup Z ↔ constantCoeff D.d = 1 ∧ coeff 1 D.h.toPowerSeries = 1 := by
  rw [unitDiagSubgroup_def, Subgroup.mem_inf, mem_normalizedSubgroup_iff, Subgroup.mem_comap,
    hHom_apply, Subgroup.mem_op, MulOpposite.unop_op, mem_substitutionSubgroup_iff]

/-- A proper Riordan array belongs to `unitDiagSubgroup Z` if and only if all of its main-diagonal
entries equal `1`. -/
theorem mem_unitDiagSubgroup_iff_entry_diag {D : RiordanArray Z} :
    D ∈ unitDiagSubgroup Z ↔ ∀ k : ℕ, D.entry k k = 1 := by
  rw [mem_unitDiagSubgroup_iff]
  refine ⟨fun ⟨hd, hh⟩ k ↦ ?_, fun h ↦ ?_⟩
  · rw [entry_diag, hd, hh, one_pow, mul_one]
  · have h0 : constantCoeff D.d = 1 := by
      have := h 0
      rwa [entry_diag, pow_zero, mul_one] at this
    have h1 : coeff 1 D.h.toPowerSeries = 1 := by
      have := h 1
      rwa [entry_diag, h0, one_mul, pow_one] at this
    exact ⟨h0, h1⟩

/-- Coercion of `1 : unitDiagSubgroup Z` to `RiordanArray Z`. -/
theorem coe_unitDiagSubgroup_one :
    ((1 : unitDiagSubgroup Z) : RiordanArray Z) = 1 :=
  rfl

/-- Coercion of a product in `unitDiagSubgroup Z` to `RiordanArray Z`. -/
theorem coe_unitDiagSubgroup_mul (D₁ D₂ : unitDiagSubgroup Z) :
    ((D₁ * D₂ : unitDiagSubgroup Z) : RiordanArray Z) = D₁.1 * D₂.1 :=
  rfl

/-- Coercion of an inverse in `unitDiagSubgroup Z` to `RiordanArray Z`. -/
theorem coe_unitDiagSubgroup_inv (D : unitDiagSubgroup Z) :
    ((D⁻¹ : unitDiagSubgroup Z) : RiordanArray Z) = D.1⁻¹ :=
  rfl

/-- Coercion of a power in `unitDiagSubgroup Z` to `RiordanArray Z`. -/
theorem coe_unitDiagSubgroup_pow (D : unitDiagSubgroup Z) (n : ℕ) :
    ((D ^ n : unitDiagSubgroup Z) : RiordanArray Z) = D.1 ^ n := by
  simp

@[simp, grind =]
theorem constantCoeff_d_coe_unitDiagSubgroup (D : unitDiagSubgroup Z) :
    constantCoeff D.1.d = 1 :=
  (mem_unitDiagSubgroup_iff.mp D.2).1

@[simp, grind =]
theorem coeff_one_h_coe_unitDiagSubgroup (D : unitDiagSubgroup Z) :
    coeff 1 D.1.h.toPowerSeries = 1 :=
  (mem_unitDiagSubgroup_iff.mp D.2).2

/-- The second component `g ∈ substitutionSubgroup Z` of an element `D = R(f, g)` of
`unitDiagSubgroup Z`. -/
noncomputable def hSubstitution (D : unitDiagSubgroup Z) : substitutionSubgroup Z :=
  ⟨D.1.h, mem_substitutionSubgroup_iff.mpr (coeff_one_h_coe_unitDiagSubgroup D)⟩

/-- Unfolding identity for `hSubstitution`. -/
theorem hSubstitution_def (D : unitDiagSubgroup Z) :
    hSubstitution D =
      ⟨D.1.h, mem_substitutionSubgroup_iff.mpr (coeff_one_h_coe_unitDiagSubgroup D)⟩ := by
  rfl

@[simp, grind =]
theorem coe_hSubstitution (D : unitDiagSubgroup Z) :
    (hSubstitution D : FormalCoordinate Z) = D.1.h := by
  rfl

@[simp]
theorem hSubstitution_one : hSubstitution (1 : unitDiagSubgroup Z) = 1 :=
  Subtype.ext rfl

@[simp]
theorem hSubstitution_mul (D₁ D₂ : unitDiagSubgroup Z) :
    hSubstitution (D₁ * D₂) = hSubstitution D₂ * hSubstitution D₁ :=
  Subtype.ext rfl

@[simp]
theorem hSubstitution_inv (D : unitDiagSubgroup Z) :
    hSubstitution D⁻¹ = (hSubstitution D)⁻¹ :=
  Subtype.ext rfl

@[simp]
theorem hSubstitution_pow (D : unitDiagSubgroup Z) (n : ℕ) :
    hSubstitution (D ^ n) = (hSubstitution D) ^ n := by
  induction n with
  | zero => exact hSubstitution_one
  | succ n ih => rw [pow_succ, hSubstitution_mul, ih, ← pow_succ']

/-- Construct an element $R(f, g)$ of `unitDiagSubgroup Z` from a power series `f` with constant
coefficient `1` and an element `g ∈ substitutionSubgroup Z`. -/
noncomputable def ofUnitDiag (f : Z⟦X⟧) (hf : constantCoeff f = 1)
    (g : substitutionSubgroup Z) : unitDiagSubgroup Z :=
  ⟨⟨f, hf ▸ isUnit_one, g.1⟩,
    mem_unitDiagSubgroup_iff.mpr ⟨hf, coeff_one_coe_substitutionSubgroup g⟩⟩

/-- Unfolding identity for `ofUnitDiag`. -/
theorem ofUnitDiag_def (f : Z⟦X⟧) (hf : constantCoeff f = 1) (g : substitutionSubgroup Z) :
    ofUnitDiag f hf g =
      ⟨⟨f, hf ▸ isUnit_one, g.1⟩,
        mem_unitDiagSubgroup_iff.mpr ⟨hf, coeff_one_coe_substitutionSubgroup g⟩⟩ := by
  rfl

/-- Coercion of `ofUnitDiag f hf g` to `RiordanArray Z`. -/
theorem coe_ofUnitDiag (f : Z⟦X⟧) (hf : constantCoeff f = 1) (g : substitutionSubgroup Z) :
    ((ofUnitDiag f hf g : unitDiagSubgroup Z) : RiordanArray Z) =
      ⟨f, hf ▸ isUnit_one, g.1⟩ := by
  rfl

@[simp, grind =]
theorem d_coe_ofUnitDiag (f : Z⟦X⟧) (hf : constantCoeff f = 1) (g : substitutionSubgroup Z) :
    ((ofUnitDiag f hf g : unitDiagSubgroup Z) : RiordanArray Z).d = f := by
  rfl

@[simp, grind =]
theorem h_coe_ofUnitDiag (f : Z⟦X⟧) (hf : constantCoeff f = 1) (g : substitutionSubgroup Z) :
    ((ofUnitDiag f hf g : unitDiagSubgroup Z) : RiordanArray Z).h = g.1 := by
  rfl

@[simp]
theorem hSubstitution_ofUnitDiag (f : Z⟦X⟧) (hf : constantCoeff f = 1)
    (g : substitutionSubgroup Z) :
    hSubstitution (ofUnitDiag f hf g) = g :=
  Subtype.ext rfl

@[simp]
theorem ofUnitDiag_one : ofUnitDiag (1 : Z⟦X⟧) constantCoeff_one 1 = 1 :=
  Subtype.ext (RiordanArray.ext rfl rfl)

/-- If `d` and `f` have constant coefficient `1`, then `d * f(φ)` also has constant coefficient
`1` for any formal coordinate `φ`. -/
theorem constantCoeff_mul_subst_eq_one {d f : Z⟦X⟧} (hd : constantCoeff d = 1)
    (hf : constantCoeff f = 1) (φ : FormalCoordinate Z) :
    constantCoeff (d * f.subst φ.toPowerSeries) = 1 := by
  rw [map_mul, constantCoeff_subst_toPowerSeries, hd, hf, mul_one]

/-- Group operation law in `unitDiagSubgroup Z`:
$R(d, h) \cdot R(f, g) = R(d \cdot (f \circ h),\, g \circ h)$. -/
theorem ofUnitDiag_mul (d : Z⟦X⟧) (hd : constantCoeff d = 1) (h : substitutionSubgroup Z)
    (f : Z⟦X⟧) (hf : constantCoeff f = 1) (g : substitutionSubgroup Z) :
    ofUnitDiag d hd h * ofUnitDiag f hf g =
      ofUnitDiag (d * f.subst h.1.toPowerSeries) (constantCoeff_mul_subst_eq_one hd hf h.1)
        (g * h) :=
  Subtype.ext (RiordanArray.ext rfl rfl)

/-- Every element `D : unitDiagSubgroup Z` reconstructs as `ofUnitDiag` of its first series and
`hSubstitution D`. -/
@[simp]
theorem ofUnitDiag_d_h (D : unitDiagSubgroup Z) :
    ofUnitDiag D.1.d (constantCoeff_d_coe_unitDiagSubgroup D) (hSubstitution D) = D :=
  Subtype.ext rfl

/-- Surjective decomposition of any element of `unitDiagSubgroup Z` as `ofUnitDiag f hf g`. -/
theorem exists_ofUnitDiag (D : unitDiagSubgroup Z) :
    ∃ (f : Z⟦X⟧) (hf : constantCoeff f = 1) (g : substitutionSubgroup Z),
      D = ofUnitDiag f hf g :=
  ⟨D.1.d, constantCoeff_d_coe_unitDiagSubgroup D, hSubstitution D, rfl⟩

/-- Pascal's arithmetical triangle belongs to `unitDiagSubgroup ℤ`. -/
theorem pascalArray_mem_unitDiagSubgroup : pascalArray ∈ unitDiagSubgroup ℤ := by
  rw [mem_unitDiagSubgroup_iff_entry_diag]
  intro k
  simp

end UnitDiagSubgroup

section MapUnitDiagSubgroup

variable {Z S : Type*} [CommRing Z] [CommRing S]

/-- Functorial base change `unitDiagSubgroup Z →* unitDiagSubgroup S` induced by a ring
homomorphism `φ : Z →+* S` applied coefficientwise. -/
noncomputable def mapUnitDiagSubgroup (φ : Z →+* S) :
    unitDiagSubgroup Z →* unitDiagSubgroup S where
  toFun D :=
    ⟨RiordanArray.map φ D.1, by
      rw [mem_unitDiagSubgroup_iff_entry_diag]
      intro k
      rw [entry_map, (mem_unitDiagSubgroup_iff_entry_diag.mp D.2) k, map_one]⟩
  map_one' := Subtype.ext (map_one (RiordanArray.map φ))
  map_mul' D₁ D₂ := Subtype.ext (map_mul (RiordanArray.map φ) D₁.1 D₂.1)

/-- Coercion identity for `mapUnitDiagSubgroup`. -/
theorem coe_mapUnitDiagSubgroup (φ : Z →+* S) (D : unitDiagSubgroup Z) :
    (mapUnitDiagSubgroup φ D : RiordanArray S) = RiordanArray.map φ D.1 := by
  rfl

@[simp, grind =]
theorem d_coe_mapUnitDiagSubgroup (φ : Z →+* S) (D : unitDiagSubgroup Z) :
    (mapUnitDiagSubgroup φ D : RiordanArray S).d = PowerSeries.map φ D.1.d :=
  d_map φ D.1

@[simp, grind =]
theorem h_coe_mapUnitDiagSubgroup (φ : Z →+* S) (D : unitDiagSubgroup Z) :
    (mapUnitDiagSubgroup φ D : RiordanArray S).h = FormalCoordinate.map φ D.1.h :=
  h_map φ D.1

@[simp, grind =]
theorem entry_coe_mapUnitDiagSubgroup (φ : Z →+* S) (D : unitDiagSubgroup Z) (n k : ℕ) :
    (mapUnitDiagSubgroup φ D : RiordanArray S).entry n k = φ (D.1.entry n k) :=
  entry_map φ D.1 n k

@[simp]
theorem hSubstitution_mapUnitDiagSubgroup (φ : Z →+* S) (D : unitDiagSubgroup Z) :
    hSubstitution (mapUnitDiagSubgroup φ D) =
      mapSubstitutionSubgroup φ (hSubstitution D) :=
  Subtype.ext (h_map φ D.1)

@[simp]
theorem mapUnitDiagSubgroup_id :
    mapUnitDiagSubgroup (RingHom.id Z) = MonoidHom.id (unitDiagSubgroup Z) :=
  MonoidHom.ext fun _ ↦ Subtype.ext (by ext1 <;> simp)

/-- Composition law for `mapUnitDiagSubgroup`. -/
theorem mapUnitDiagSubgroup_comp {T : Type*} [CommRing T] (φ : Z →+* S) (ψ : S →+* T)
    (D : unitDiagSubgroup Z) :
    mapUnitDiagSubgroup (ψ.comp φ) D = mapUnitDiagSubgroup ψ (mapUnitDiagSubgroup φ D) :=
  Subtype.ext (RiordanArray.map_comp φ ψ D.1)

/-- Base change on `unitDiagSubgroup` preserves injectivity of the ring homomorphism. -/
theorem mapUnitDiagSubgroup_injective {φ : Z →+* S} (hφ : Function.Injective φ) :
    Function.Injective (mapUnitDiagSubgroup φ) := by
  intro D₁ D₂ h
  refine Subtype.ext (ext_entry fun n k ↦ hφ ?_)
  have he := congrArg (fun E : unitDiagSubgroup S ↦ E.1.entry n k) h
  simpa only [entry_coe_mapUnitDiagSubgroup] using he

end MapUnitDiagSubgroup

end Papers.arxiv_2509_25972
