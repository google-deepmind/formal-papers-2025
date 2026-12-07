module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudi Brits, Muhammad Hassen, Cheick Toure,
   "The Multiplicative Kowalski-Slodkowski Theorem for Hermitian Algebras", arXiv:2509.03663,
   https://arxiv.org/abs/2509.03663v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2509_03663.Defs

import PaperLib.Analysis.BanachAlgebra.KaplanskyAupetit
import PaperLib.Analysis.BanachAlgebra.KowalskiSlodkowski
import Papers.arxiv_2509_03663.MainTheorem
import Papers.arxiv_2509_03663.MaoucheTheorem

/-!
# Spectral Characterizations of Characters on General Banach Algebras (`arXiv:2509.03663v2`)

This module formalizes the classical, spherical, and multiplicative spectral characterizations of
characters on general unital complex Banach algebras stated in the Introduction of Rudi Brits,
Muhammad Hassen, and Cheick Touré, *"The Multiplicative Kowalski-Słodkowski Theorem for Hermitian
Algebras"* (`arXiv:2509.03663v2`), without assuming `[NormOneClass A]`:

* `Papers.arxiv_2509_03663.gleason_kahane_zelazko_iff` and
  `Papers.arxiv_2509_03663.isCharacter_iff_mem_spectrum_of_linear`: the Gleason–Kahane–Żelazko
  theorem characterizing characters among `ℂ`-linear functionals via `∀ x, φ x ∈ spectrum ℂ x`.
* `Papers.arxiv_2509_03663.kowalski_slodkowski_iff` and
  `Papers.arxiv_2509_03663.kowalski_slodkowski_add_iff`: the Kowalski–Słodkowski theorem
  (`φ 0 = 0` and `∀ x y, φ x - φ y ∈ spectrum ℂ (x - y)`) and its single-condition additive
  equivalent (`∀ x y, φ x + φ y ∈ spectrum ℂ (x + y)`).
* `Papers.arxiv_2509_03663.spherical_gleason_kahane_zelazko` and
  `Papers.arxiv_2509_03663.spherical_kowalski_slodkowski`: the spherical Gleason–Kahane–Żelazko
  and spherical Kowalski–Słodkowski theorems of Li–Peralta–Wang–Wang using `circleSpectrum`.
* `Papers.arxiv_2509_03663.maouche_existsUnique_character`,
  `Papers.arxiv_2509_03663.maouche_continuousMap_unitInterval_witness`, and
  `Papers.arxiv_2509_03663.maouche_exists_discontinuous_not_isCharacter`: Maouche's theorem
  associating a unique character on `identityComponent A` to any multiplicative spectral function,
  together with Maouche's `C([0, 1], ℂ)` witness and a `ℂ × ℂ` witness showing that without
  continuity `φ` itself need not be a character.

## Main declarations

* `Papers.arxiv_2509_03663.gleason_kahane_zelazko_iff`
* `Papers.arxiv_2509_03663.isCharacter_iff_mem_spectrum_of_linear`
* `Papers.arxiv_2509_03663.kowalski_slodkowski_iff`
* `Papers.arxiv_2509_03663.kowalski_slodkowski_add_iff`
* `Papers.arxiv_2509_03663.spherical_gleason_kahane_zelazko`
* `Papers.arxiv_2509_03663.spherical_kowalski_slodkowski`
* `Papers.arxiv_2509_03663.maouche_existsUnique_character`
* `Papers.arxiv_2509_03663.maouche_continuousMap_unitInterval_witness`
* `Papers.arxiv_2509_03663.maouche_exists_discontinuous_not_isCharacter`

## Source correspondence

* `Hermitian_star_Kowalski-Slodkowski.tex`:
  -  (lines 68–70): `gleason_kahane_zelazko_iff`,
    `isCharacter_iff_mem_spectrum_of_linear`.
  -  and additive remark (lines 78–87): `kowalski_slodkowski_iff`,
    `kowalski_slodkowski_add_iff`.
  -  (lines 94–96): `spherical_gleason_kahane_zelazko`,
    `spherical_gleason_kahane_zelazko_linearMap`.
  -  (lines 102–109): `spherical_kowalski_slodkowski`.
  -  and discontinuity remark (lines 116–120):
    `maouche_existsUnique_character`, `maouche_continuousMap_unitInterval_witness`,
    `maouche_exists_discontinuous_not_isCharacter`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_03663

/-! ### Classical Gleason–Kahane–Żelazko and Kowalski–Słodkowski characterizations -/

section ClassicalCharacterizations

/-- **Gleason–Kahane–Żelazko Theorem** (bundled `ℂ`-linear map form): a `ℂ`-linear functional
`φ : A →ₗ[ℂ] ℂ` on a unital complex Banach algebra `A` is a character of `A` if and only if
`φ x ∈ spectrum ℂ x` for every `x : A`. -/
theorem gleason_kahane_zelazko_iff {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (φ : A →ₗ[ℂ] ℂ) :
    IsCharacter (φ : A → ℂ) ↔ ∀ x : A, φ x ∈ spectrum ℂ x := by
  constructor
  · intro hφ
    exact hφ.mem_spectrum
  · intro hsp
    have hinv : φ.IsUnitalInvertibilityPreserving :=
      (LinearMap.isUnitalInvertibilityPreserving_iff_forall_mem_spectrum φ).mpr hsp
    rw [isCharacter_iff_exists_algHom]
    exact ⟨hinv.toAlgHomComplex, funext hinv.toAlgHomComplex_apply⟩

/-- **Gleason–Kahane–Żelazko Theorem** (function form): if `φ : A → ℂ` on a unital complex Banach
algebra `A` is `ℂ`-linear, then `φ` is a character of `A` if and only if `φ x ∈ spectrum ℂ x` for
every `x : A`. -/
theorem isCharacter_iff_mem_spectrum_of_linear {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {φ : A → ℂ} (hadd : ∀ x y : A, φ (x + y) = φ x + φ y)
    (hsmul : ∀ (c : ℂ) (x : A), φ (c • x) = c * φ x) :
    IsCharacter φ ↔ ∀ x : A, φ x ∈ spectrum ℂ x := by
  let L : A →ₗ[ℂ] ℂ :=
    { toFun := φ
      map_add' := hadd
      map_smul' := hsmul }
  exact gleason_kahane_zelazko_iff L

/-- **Kowalski–Słodkowski Theorem**: a complex-valued function `φ : A → ℂ` on a unital complex
Banach algebra `A` is a character of `A` if and only if `φ 0 = 0` and
`φ x - φ y ∈ spectrum ℂ (x - y)` for all `x, y : A`. -/
theorem kowalski_slodkowski_iff {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {φ : A → ℂ} :
    IsCharacter φ ↔ φ 0 = 0 ∧ ∀ x y : A, φ x - φ y ∈ spectrum ℂ (x - y) := by
  rw [isCharacter_iff_exists_algHom]
  exact NormedSpace.exists_algHom_iff_map_zero_and_sub_mem_spectrum

/-- Additive single-condition form of the Kowalski–Słodkowski theorem: a function `φ : A → ℂ` on a
unital complex Banach algebra `A` is a character of `A` if and only if
`φ x + φ y ∈ spectrum ℂ (x + y)` for all `x, y : A`. -/
theorem kowalski_slodkowski_add_iff {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {φ : A → ℂ} :
    IsCharacter φ ↔ ∀ x y : A, φ x + φ y ∈ spectrum ℂ (x + y) := by
  rw [isCharacter_iff_exists_algHom]
  exact NormedSpace.exists_algHom_iff_add_mem_spectrum

end ClassicalCharacterizations

/-! ### Spherical Gleason–Kahane–Żelazko and Kowalski–Słodkowski theorems -/

section SphericalCharacterizations

private lemma eq_of_mem_spectrum_algebraMap_survey {A : Type*} [Ring A] [Algebra ℂ A]
    {c z : ℂ} (hz : z ∈ spectrum ℂ (algebraMap ℂ A c)) : z = c := by
  by_contra hne
  have hu : IsUnit (z - c) := IsUnit.mk0 (z - c) (sub_ne_zero.mpr hne)
  have hmap : algebraMap ℂ A z - algebraMap ℂ A c = algebraMap ℂ A (z - c) :=
    (map_sub (algebraMap ℂ A) z c).symm
  exact spectrum.mem_iff.mp hz (hmap ▸ hu.map (algebraMap ℂ A))

/-- **Spherical Gleason–Kahane–Żelazko Theorem** (algebraic `ℂ`-linear functional form): if a
`ℂ`-linear functional `φ : A →ₗ[ℂ] ℂ` on a unital complex Banach algebra `A` satisfies
`φ x ∈ circleSpectrum x` for every `x : A`, then `x ↦ star (φ 1) * φ x` is a character of `A`. -/
theorem spherical_gleason_kahane_zelazko_linearMap {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (φ : A →ₗ[ℂ] ℂ) (hsp : ∀ x : A, φ x ∈ circleSpectrum x) :
    IsCharacter (fun x ↦ star (φ 1) * φ x) := by
  obtain ⟨u₁, z₁, hz₁, hφ1⟩ := mem_circleSpectrum_iff.mp (hsp 1)
  have hz₁_eq : z₁ = 1 := by
    rw [← map_one (algebraMap ℂ A)] at hz₁
    exact eq_of_mem_spectrum_algebraMap_survey hz₁
  rw [hz₁_eq, mul_one] at hφ1
  have hnorm1 : ‖φ 1‖ = 1 := by rw [hφ1, Circle.norm_coe]
  have hstar_mul : star (φ 1) * φ 1 = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1, one_pow,
      Complex.ofReal_one]
  set ψ : A →ₗ[ℂ] ℂ := star (φ 1) • φ
  have hψ_sp (x : A) : ψ x ∈ spectrum ℂ x := by
    let y : A := algebraMap ℂ A (ψ x) - x
    have hφy : φ y = 0 := by
      dsimp only [y, ψ]
      rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, smul_eq_mul,
        smul_eq_mul]
      linear_combination φ x * hstar_mul
    obtain ⟨u, z, hz, hy⟩ := mem_circleSpectrum_iff.mp (hsp y)
    rw [hφy] at hy
    have hz0 : z = 0 := (mul_eq_zero.mp hy.symm).resolve_left u.coe_ne_zero
    rw [hz0] at hz
    rw [spectrum.mem_iff, map_zero, zero_sub, IsUnit.neg_iff] at hz
    exact hz
  exact (gleason_kahane_zelazko_iff ψ).mpr hψ_sp

/-- **Spherical Gleason–Kahane–Żelazko Theorem**: if a continuous `ℂ`-linear functional
`φ : A →L[ℂ] ℂ` on a unital complex Banach algebra `A` satisfies `φ x ∈ circleSpectrum x` for
every `x : A`, then `x ↦ star (φ 1) * φ x` is a character of `A`. -/
theorem spherical_gleason_kahane_zelazko {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (φ : A →L[ℂ] ℂ) (hsp : ∀ x : A, φ x ∈ circleSpectrum x) :
    IsCharacter (fun x ↦ star (φ 1) * φ x) :=
  spherical_gleason_kahane_zelazko_linearMap φ.toLinearMap hsp

/-- **Spherical Kowalski–Słodkowski Theorem**: if `φ : A → ℂ` on a unital complex Banach algebra
`A` satisfies `φ (c • x) = c * φ x` for all `x : A` and `c : ℂ` together with
`φ x - φ y ∈ circleSpectrum (x - y)` for all `x, y : A`, then `x ↦ (u₀ : ℂ) * φ x` is a character
of `A` for some `u₀ : Circle`. -/
theorem spherical_kowalski_slodkowski {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {φ : A → ℂ} (hsmul : ∀ (x : A) (c : ℂ), φ (c • x) = c * φ x)
    (hsub : ∀ x y : A, φ x - φ y ∈ circleSpectrum (x - y)) :
    ∃ u₀ : Circle, IsCharacter (fun x ↦ (u₀ : ℂ) * φ x) := by
  have hsmul' : ∀ (c : ℂ) (x : A), φ (c • x) = c * φ x := fun c x ↦ hsmul x c
  have hsub' : ∀ x y : A, ∃ u : Circle, ∃ z ∈ spectrum ℂ (x - y), φ x - φ y = (u : ℂ) * z :=
    fun x y ↦ mem_circleSpectrum_iff.mp (hsub x y)
  obtain ⟨u₀, χ, hχ⟩ :=
    NormedSpace.exists_circle_algHom_of_map_smul_of_sub_mem_circleSpectrum hsmul' hsub'
  refine ⟨u₀, ?_⟩
  rw [isCharacter_iff_exists_algHom]
  exact ⟨χ, funext hχ⟩

end SphericalCharacterizations

/-! ### Maouche's theorem for multiplicative spectral functions -/

section MaoucheTheorem

/-- **Maouche's Theorem**: if `φ : A → ℂ` is a multiplicative function on a unital complex Banach
algebra `A` satisfying `φ x ∈ spectrum ℂ x` for every `x : A`, then there exists a unique character
`ψ : A → ℂ` of `A` that agrees with `φ` on the identity component `identityComponent A`. -/
theorem maouche_existsUnique_character {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {φ : A → ℂ} (hmul : IsMultiplicativeFunc φ)
    (hsp : ∀ x : A, φ x ∈ spectrum ℂ x) :
    ∃! ψ : A → ℂ, IsCharacter ψ ∧ ∀ u ∈ identityComponent A, ψ (u : A) = φ (u : A) := by
  obtain ⟨_, hmul_xy⟩ := isMultiplicativeFunc_iff.mp hmul
  obtain ⟨χ, hχ, huniq⟩ :=
    existsUnique_algHom_eq_on_connectedComponent_of_map_mul_of_mem_spectrum hmul_xy hsp
  refine ⟨(χ : A → ℂ), ⟨isCharacter_coe_algHom χ,
      fun u hu ↦ hχ u (mem_identityComponent_iff.mp hu)⟩, ?_⟩
  rintro ψ ⟨hψ, hψ_eq⟩
  have halg : hψ.toAlgHom = χ :=
    huniq hψ.toAlgHom (fun u hu ↦ by
      simpa only [IsCharacter.toAlgHom_apply] using hψ_eq u (mem_identityComponent_iff.mpr hu))
  ext x
  exact (IsCharacter.toAlgHom_apply hψ x).symm.trans (DFunLike.congr_fun halg x)

/-- Maouche's concrete sharpness witness on `C([0, 1], ℂ)` (`A = C[0, 1]`): there exists a
multiplicative function `φ : C(unitInterval, ℂ) → ℂ` with `∀ f, φ f ∈ spectrum ℂ f` that agrees
with a character `ψ` on `identityComponent C(unitInterval, ℂ)`, yet is discontinuous and not itself
a character. -/
theorem maouche_continuousMap_unitInterval_witness :
    ∃ φ : C(unitInterval, ℂ) → ℂ,
      IsMultiplicativeFunc φ ∧
        (∀ f : C(unitInterval, ℂ), φ f ∈ spectrum ℂ f) ∧
        (∃ ψ : C(unitInterval, ℂ) → ℂ, IsCharacter ψ ∧
          ∀ u ∈ identityComponent C(unitInterval, ℂ),
            ψ (u : C(unitInterval, ℂ)) = φ (u : C(unitInterval, ℂ))) ∧
        ¬ Continuous φ ∧
        ¬ IsCharacter φ := by
  obtain ⟨φ, hmul, hsp, hag, ⟨f₀, g₀, hnotadd⟩, _⟩ :=
    exists_map_mul_mem_spectrum_and_not_map_add_continuousMap_unitInterval
  have hne : φ ≠ 0 := by
    intro h0
    have h1 := hag 1 mem_connectedComponent
    rw [Units.val_one, map_one, h0, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have hmult : IsMultiplicativeFunc φ := isMultiplicativeFunc_iff.mpr ⟨hne, hmul⟩
  have hnotchar : ¬ IsCharacter φ := fun hch ↦ hnotadd (hch.map_add f₀ g₀)
  let _ : StarAlgebra.IsHermitianStarAlgebra C(unitInterval, ℂ) :=
    (StarAlgebra.instIsSymmetricStarAlgebraOfCStarAlgebra
      (A := C(unitInterval, ℂ))).toIsHermitianStarAlgebra
  have hnotcont : ¬ Continuous φ := fun hcont ↦
    hnotchar (isCharacter_of_isMultiplicativeFunc_of_mem_spectrum hcont hmult hsp)
  refine ⟨φ, hmult, hsp,
    ⟨(ContinuousMap.evalAlgHom ℂ ℂ (0 : unitInterval) : C(unitInterval, ℂ) → ℂ),
      isCharacter_coe_algHom _, fun u hu ↦ hag u (mem_identityComponent_iff.mp hu)⟩,
    hnotcont, hnotchar⟩

/-- Concrete sharpness witness for Maouche's theorem: on the unital commutative Banach algebra
`ℂ × ℂ`, there exists a multiplicative function `φ : ℂ × ℂ → ℂ` with `∀ x, φ x ∈ spectrum ℂ x`
that agrees with a character on `identityComponent (ℂ × ℂ)` yet is discontinuous and not itself a
character. -/
theorem maouche_exists_discontinuous_not_isCharacter :
    ∃ φ : ℂ × ℂ → ℂ,
      IsMultiplicativeFunc φ ∧
        (∀ x : ℂ × ℂ, φ x ∈ spectrum ℂ x) ∧
        ¬ Continuous φ ∧
        ¬ IsCharacter φ := by
  obtain ⟨φ, hmul, hsp, hag, hnotadd, _⟩ :=
    exists_map_mul_mem_spectrum_and_not_map_add_prod_complex
  have hne : φ ≠ 0 := by
    intro h0
    have h1 := hag 1 mem_connectedComponent
    rw [Units.val_one, map_one, h0, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have hmult : IsMultiplicativeFunc φ := isMultiplicativeFunc_iff.mpr ⟨hne, hmul⟩
  have hnotchar : ¬ IsCharacter φ := fun hch ↦ hnotadd (hch.map_add (1, 0) (0, 1))
  let _ : StarAlgebra.IsHermitianStarAlgebra (ℂ × ℂ) :=
    (StarAlgebra.instIsSymmetricStarAlgebraOfCStarAlgebra (A := ℂ × ℂ)).toIsHermitianStarAlgebra
  have hnotcont : ¬ Continuous φ := fun hcont ↦
    hnotchar (isCharacter_of_isMultiplicativeFunc_of_mem_spectrum hcont hmult hsp)
  exact ⟨φ, hmult, hsp, hnotcont, hnotchar⟩

end MaoucheTheorem

end Papers.arxiv_2509_03663
