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

public import PaperLib.Analysis.StarAlgebra.CharacterGenerating
public import Mathlib.Analysis.Complex.Circle

import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Definitions and Preliminaries for `arXiv:2509.03663v2`

This module formalizes the foundational definitions and Section 2 preliminaries of Rudi Brits,
Muhammad Hassen, and Cheick Touré, *"The Multiplicative Kowalski-Słodkowski Theorem for Hermitian
Algebras"* (`arXiv:2509.03663v2`), stated on canonical `Mathlib` and `PaperLib` Banach-algebra
and Hermitian `⋆`-algebra carriers:

* `Papers.arxiv_2509_03663.identityComponent`: the connected component `G_1(A)` of the unit group
  `Aˣ` containing `1`.
* `Papers.arxiv_2509_03663.IsMultiplicativeFunc`: nonzero multiplicative complex-valued functions
  `φ : A → ℂ` (`φ ≠ 0` and `∀ x y, φ (x * y) = φ x * φ y`).
* `Papers.arxiv_2509_03663.IsCharacter`: characters of a complex algebra `A` (nonzero `ℂ`-linear
  multiplicative functions `φ : A → ℂ`), together with unconditional equivalence to unital
  `ℂ`-algebra homomorphisms `A →ₐ[ℂ] ℂ` (`isCharacter_iff_exists_algHom`) and, on complex Banach
  algebras, continuous characters in `WeakDual.characterSpace ℂ A`
  (`isCharacter_iff_exists_characterSpace`).
* `Papers.arxiv_2509_03663.circleSpectrum`: the rotated spectrum `𝕋 σ(x)` used in the spherical
  Gleason–Kahane–Żelazko and Kowalski–Słodkowski theorems.
* `Papers.arxiv_2509_03663.IsSelfAdjointModRadical` and
  `Papers.arxiv_2509_03663.IsNormalModRadical`: self-adjointness and normality modulo the
  Jacobson radical `Ring.jacobson A` from Section 2, together with equality of the Pták and Gelfand
  radii (`IsNormalModRadical.ptakRadius_eq_gelfandRadius`).

## Main declarations

* `Papers.arxiv_2509_03663.identityComponent`
* `Papers.arxiv_2509_03663.IsMultiplicativeFunc`
* `Papers.arxiv_2509_03663.IsCharacter`
* `Papers.arxiv_2509_03663.isCharacter_iff_exists_algHom`
* `Papers.arxiv_2509_03663.circleSpectrum`
* `Papers.arxiv_2509_03663.IsSelfAdjointModRadical`
* `Papers.arxiv_2509_03663.IsNormalModRadical`
* `Papers.arxiv_2509_03663.IsNormalModRadical.ptakRadius_eq_gelfandRadius`

## Source correspondence

* `Hermitian_star_Kowalski-Slodkowski.tex`:
  - Section 1 (Introduction, lines 65–109): definitions of `G_1(A)`, multiplicative functions,
    spectrally multiplicative functions (`StarAlgebra.IsSpectrallyMultiplicative`), characters,
    and `𝕋 σ(x)`; converse of the abstract / Corollary 3.9.
  - Section 2 (Preliminaries, lines 149–160): positive and strictly positive cones
    (`StarAlgebra.spectralNonnegCone`, `StarAlgebra.spectralPosCone`), spectral order
    (`StarAlgebra.spectralLe`, `StarAlgebra.spectralLt`), Pták functional
    (`StarAlgebra.ptakRadius`), positive square root (`StarAlgebra.posSqrt`, `\eqref{sqrt}`),
    semisimple quotient `A / rad(A)` (`StarAlgebra.JacobsonQuotient`), and `s(x) = ρ(x)` for
    elements normal modulo `rad(A)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_03663

open StarAlgebra

/-! ### Identity component of the invertible group -/

section IdentityComponent

/-- The connected component `G_1(A)` of the invertible group `Aˣ` containing the multiplicative
identity `1`. -/
def identityComponent (A : Type*) [Ring A] [TopologicalSpace A] : Set Aˣ :=
  connectedComponent (1 : Aˣ)

theorem identityComponent_def (A : Type*) [Ring A] [TopologicalSpace A] :
    identityComponent A = connectedComponent (1 : Aˣ) := by
  rfl

@[simp, grind =] theorem mem_identityComponent_iff {A : Type*} [Ring A] [TopologicalSpace A]
    {u : Aˣ} : u ∈ identityComponent A ↔ u ∈ connectedComponent (1 : Aˣ) := by
  rfl

theorem one_mem_identityComponent {A : Type*} [Ring A] [TopologicalSpace A] :
    (1 : Aˣ) ∈ identityComponent A :=
  mem_connectedComponent

theorem unitExp_mem_identityComponent {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (a : A) : unitExp a ∈ identityComponent A := by
  let +nondep : NormedAlgebra ℚ A := RestrictScalars.normedAlgebra ℚ ℂ A
  exact unitExp_mem_connectedComponent_one a

theorem mem_identityComponent_of_continuousOn_Icc {A : Type*} [Ring A] [TopologicalSpace A]
    {γ : ℝ → Aˣ} (hγ : ContinuousOn γ (Set.Icc 0 1)) (h0 : γ 0 = 1) :
    γ 1 ∈ identityComponent A := by
  rw [mem_identityComponent_iff, ← h0]
  exact (isPreconnected_Icc.image γ hγ).subset_connectedComponent
    ⟨0, Set.left_mem_Icc.mpr zero_le_one, rfl⟩ ⟨1, Set.right_mem_Icc.mpr zero_le_one, rfl⟩

end IdentityComponent

/-! ### Multiplicative functions and characters -/

section Characters

/-- A complex-valued function `φ : A → ℂ` (not assumed linear) is *multiplicative* if `φ ≠ 0` and
`φ (x * y) = φ x * φ y` for all `x, y : A`. -/
def IsMultiplicativeFunc {A : Type*} [Mul A] (φ : A → ℂ) : Prop :=
  φ ≠ 0 ∧ ∀ x y : A, φ (x * y) = φ x * φ y

theorem isMultiplicativeFunc_def {A : Type*} [Mul A] (φ : A → ℂ) :
    IsMultiplicativeFunc φ = (φ ≠ 0 ∧ ∀ x y : A, φ (x * y) = φ x * φ y) := by
  rfl

@[simp, grind =] theorem isMultiplicativeFunc_iff {A : Type*} [Mul A] {φ : A → ℂ} :
    IsMultiplicativeFunc φ ↔ φ ≠ 0 ∧ ∀ x y : A, φ (x * y) = φ x * φ y := by
  rfl

/-- Every nonzero multiplicative function on a monoid sends `1` to `1`. -/
theorem IsMultiplicativeFunc.map_one {A : Type*} [Monoid A] {φ : A → ℂ}
    (hφ : IsMultiplicativeFunc φ) : φ 1 = 1 := by
  have hidem : φ 1 * (φ 1 - 1) = 0 := by
    linear_combination (hφ.2 1 1).symm + congrArg φ (one_mul (1 : A))
  rcases mul_eq_zero.mp hidem with h0 | h1
  · exfalso
    apply hφ.1
    ext x
    rw [Pi.zero_apply, ← mul_one x, hφ.2 x 1, h0, mul_zero]
  · exact sub_eq_zero.mp h1

/-- Every multiplicative function satisfying `∀ x, φ x ∈ spectrum ℂ x` is spectrally
multiplicative. -/
theorem IsMultiplicativeFunc.isSpectrallyMultiplicative {A : Type*} [Ring A] [Algebra ℂ A]
    {φ : A → ℂ} (hφ : IsMultiplicativeFunc φ) (hsp : ∀ x : A, φ x ∈ spectrum ℂ x) :
    IsSpectrallyMultiplicative φ := by
  intro x y
  rw [← hφ.2 x y]
  exact hsp (x * y)

/-- A *character* of a complex algebra `A` is a nonzero function `φ : A → ℂ` that is both
`ℂ`-linear and multiplicative. -/
def IsCharacter {A : Type*} [Ring A] [Algebra ℂ A] (φ : A → ℂ) : Prop :=
  φ ≠ 0 ∧ (∀ x y : A, φ (x + y) = φ x + φ y) ∧
    (∀ (c : ℂ) (x : A), φ (c • x) = c * φ x) ∧
    (∀ x y : A, φ (x * y) = φ x * φ y)

theorem isCharacter_def {A : Type*} [Ring A] [Algebra ℂ A] (φ : A → ℂ) :
    IsCharacter φ = (φ ≠ 0 ∧ (∀ x y : A, φ (x + y) = φ x + φ y) ∧
      (∀ (c : ℂ) (x : A), φ (c • x) = c * φ x) ∧
      (∀ x y : A, φ (x * y) = φ x * φ y)) := by
  rfl

theorem IsCharacter.ne_zero {A : Type*} [Ring A] [Algebra ℂ A] {φ : A → ℂ} (hφ : IsCharacter φ) :
    φ ≠ 0 :=
  hφ.1

theorem IsCharacter.map_add {A : Type*} [Ring A] [Algebra ℂ A] {φ : A → ℂ} (hφ : IsCharacter φ)
    (x y : A) : φ (x + y) = φ x + φ y :=
  hφ.2.1 x y

theorem IsCharacter.map_smul {A : Type*} [Ring A] [Algebra ℂ A] {φ : A → ℂ} (hφ : IsCharacter φ)
    (c : ℂ) (x : A) : φ (c • x) = c * φ x :=
  hφ.2.2.1 c x

theorem IsCharacter.map_mul {A : Type*} [Ring A] [Algebra ℂ A] {φ : A → ℂ} (hφ : IsCharacter φ)
    (x y : A) : φ (x * y) = φ x * φ y :=
  hφ.2.2.2 x y

theorem IsCharacter.isMultiplicativeFunc {A : Type*} [Ring A] [Algebra ℂ A] {φ : A → ℂ}
    (hφ : IsCharacter φ) : IsMultiplicativeFunc φ :=
  ⟨hφ.1, hφ.2.2.2⟩

theorem IsCharacter.map_one {A : Type*} [Ring A] [Algebra ℂ A] {φ : A → ℂ} (hφ : IsCharacter φ) :
    φ 1 = 1 :=
  hφ.isMultiplicativeFunc.map_one

theorem IsCharacter.map_zero {A : Type*} [Ring A] [Algebra ℂ A] {φ : A → ℂ} (hφ : IsCharacter φ) :
    φ 0 = 0 := by
  simpa only [zero_smul, zero_mul] using hφ.map_smul 0 0

theorem IsCharacter.nontrivial {A : Type*} [Ring A] [Algebra ℂ A] {φ : A → ℂ}
    (hφ : IsCharacter φ) : Nontrivial A := by
  refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
  have h1 := hφ.map_one
  rw [h10, hφ.map_zero] at h1
  exact zero_ne_one h1

/-- Canonical promotion of a character `φ : A → ℂ` satisfying `IsCharacter φ` to a unital
`ℂ`-algebra homomorphism `A →ₐ[ℂ] ℂ`. -/
def IsCharacter.toAlgHom {A : Type*} [Ring A] [Algebra ℂ A] {φ : A → ℂ} (hφ : IsCharacter φ) :
    A →ₐ[ℂ] ℂ where
  toFun := φ
  map_one' := hφ.map_one
  map_mul' := hφ.map_mul
  map_zero' := hφ.map_zero
  map_add' := hφ.map_add
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, hφ.map_smul, hφ.map_one, mul_one, Algebra.algebraMap_self,
      RingHom.id_apply]

@[simp, grind =] theorem IsCharacter.coe_toAlgHom {A : Type*} [Ring A] [Algebra ℂ A] {φ : A → ℂ}
    (hφ : IsCharacter φ) : (hφ.toAlgHom : A → ℂ) = φ := by
  rfl

@[simp, grind =] theorem IsCharacter.toAlgHom_apply {A : Type*} [Ring A] [Algebra ℂ A] {φ : A → ℂ}
    (hφ : IsCharacter φ) (x : A) : hφ.toAlgHom x = φ x := by
  rfl

/-- Every unital `ℂ`-algebra homomorphism `χ : A →ₐ[ℂ] ℂ` defines a character `(χ : A → ℂ)`. -/
theorem isCharacter_coe_algHom {A : Type*} [Ring A] [Algebra ℂ A] (χ : A →ₐ[ℂ] ℂ) :
    IsCharacter (χ : A → ℂ) := by
  refine ⟨fun h0 ↦ ?_, map_add χ, fun c x ↦ ?_, map_mul χ⟩
  · have h1 : χ 1 = 0 := congrFun h0 1
    rw [map_one] at h1
    exact one_ne_zero h1
  · rw [Algebra.smul_def, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

/-- Unconditional equivalence between `IsCharacter φ` and the existence of a unital `ℂ`-algebra
homomorphism `χ : A →ₐ[ℂ] ℂ` with underlying function `φ`. -/
@[simp] theorem isCharacter_iff_exists_algHom {A : Type*} [Ring A] [Algebra ℂ A] {φ : A → ℂ} :
    IsCharacter φ ↔ ∃ χ : A →ₐ[ℂ] ℂ, (χ : A → ℂ) = φ := by
  constructor
  · intro hφ
    exact ⟨hφ.toAlgHom, hφ.coe_toAlgHom⟩
  · rintro ⟨χ, rfl⟩
    exact isCharacter_coe_algHom χ

/-- On a unital complex Banach algebra, `IsCharacter φ` is equivalent to `φ` arising from a
continuous character in `WeakDual.characterSpace ℂ A`. -/
theorem isCharacter_iff_exists_characterSpace {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {φ : A → ℂ} :
    IsCharacter φ ↔ ∃ χ : WeakDual.characterSpace ℂ A, (χ : A → ℂ) = φ := by
  rw [isCharacter_iff_exists_algHom]
  constructor
  · rintro ⟨χ, rfl⟩
    exact ⟨WeakDual.CharacterSpace.equivAlgHom.symm χ,
      WeakDual.CharacterSpace.equivAlgHom_symm_coe χ⟩
  · rintro ⟨χ, rfl⟩
    exact ⟨WeakDual.CharacterSpace.equivAlgHom χ,
      WeakDual.CharacterSpace.equivAlgHom_coe χ⟩

/-- Every character of a unital complex Banach algebra is automatically continuous. -/
theorem IsCharacter.continuous {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {φ : A → ℂ} (hφ : IsCharacter φ) : Continuous φ := by
  obtain ⟨χ, rfl⟩ := isCharacter_iff_exists_characterSpace.mp hφ
  exact map_continuous χ

/-- Every character of a unital complex algebra takes values in the spectrum `spectrum ℂ x`. -/
theorem IsCharacter.mem_spectrum {A : Type*} [Ring A] [Algebra ℂ A] {φ : A → ℂ}
    (hφ : IsCharacter φ) (x : A) : φ x ∈ spectrum ℂ x := by
  have := hφ.nontrivial
  rw [spectrum.mem_iff]
  intro hu
  obtain ⟨v, hv⟩ := hu
  have h1 : φ (((v⁻¹ : Aˣ) : A) * (algebraMap ℂ A (φ x) - x)) = 1 := by
    rw [← hv, Units.inv_mul, hφ.map_one]
  have h2 : φ (algebraMap ℂ A (φ x) - x) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, sub_eq_add_neg, hφ.map_add, hφ.map_smul, hφ.map_one,
      mul_one, show -x = (-1 : ℂ) • x by simp, hφ.map_smul]
    ring
  rw [hφ.map_mul, h2, mul_zero] at h1
  exact zero_ne_one h1

/-- Every character `φ` of a unital complex algebra is spectrally multiplicative. -/
theorem IsCharacter.isSpectrallyMultiplicative {A : Type*} [Ring A] [Algebra ℂ A] {φ : A → ℂ}
    (hφ : IsCharacter φ) : IsSpectrallyMultiplicative φ :=
  hφ.isMultiplicativeFunc.isSpectrallyMultiplicative hφ.mem_spectrum

/-- Converse noted in the abstract of `arXiv:2509.03663v2`: if either `φ` or `-φ` is a character
of a unital complex Banach algebra `A`, then `φ` is continuous and spectrally multiplicative. -/
theorem continuous_and_isSpectrallyMultiplicative_of_isCharacter_or_neg {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {φ : A → ℂ}
    (hφ : IsCharacter φ ∨ IsCharacter (-φ)) :
    Continuous φ ∧ IsSpectrallyMultiplicative φ := by
  rcases hφ with hpos | hneg
  · exact ⟨hpos.continuous, hpos.isSpectrallyMultiplicative⟩
  · refine ⟨by simpa only [neg_neg] using hneg.continuous.neg, ?_⟩
    simpa only [neg_neg] using isSpectrallyMultiplicative_neg hneg.isSpectrallyMultiplicative

/-- Every spectrally multiplicative function `φ : A → ℂ` satisfies `φ 1 = 1` or `(-φ) 1 = 1`. -/
theorem map_one_eq_one_or_neg_map_one_eq_one_of_isSpectrallyMultiplicative {A : Type*} [Ring A]
    [Algebra ℂ A] {φ : A → ℂ} (hφ : IsSpectrallyMultiplicative φ) :
    φ 1 = 1 ∨ (-φ) 1 = 1 := by
  have : Nontrivial A := nontrivial_of_isSpectrallyMultiplicative hφ
  have hmem := hφ 1 1
  rw [mul_one, spectrum.one_eq, Set.mem_singleton_iff] at hmem
  have hsq : (φ 1 - 1) * (φ 1 + 1) = 0 := by linear_combination hmem
  rcases mul_eq_zero.mp hsq with h1 | hneg1
  · exact Or.inl (sub_eq_zero.mp h1)
  · right
    rw [Pi.neg_apply]
    linear_combination -hneg1

end Characters

/-! ### Rotated spectrum `𝕋 σ(x)` -/

section CircleSpectrum

/-- The rotated spectrum `𝕋 σ(x) = {u * z | u ∈ Circle, z ∈ spectrum ℂ x}` of an element `x` in a
complex algebra `A`. -/
def circleSpectrum {A : Type*} [Ring A] [Algebra ℂ A] (x : A) : Set ℂ :=
  {w : ℂ | ∃ u : Circle, ∃ z ∈ spectrum ℂ x, w = (u : ℂ) * z}

theorem circleSpectrum_def {A : Type*} [Ring A] [Algebra ℂ A] (x : A) :
    circleSpectrum x = {w : ℂ | ∃ u : Circle, ∃ z ∈ spectrum ℂ x, w = (u : ℂ) * z} := by
  rfl

@[simp, grind =] theorem mem_circleSpectrum_iff {A : Type*} [Ring A] [Algebra ℂ A] {x : A}
    {w : ℂ} : w ∈ circleSpectrum x ↔ ∃ u : Circle, ∃ z ∈ spectrum ℂ x, w = (u : ℂ) * z := by
  rfl

theorem mem_circleSpectrum_iff_norm_eq_one {A : Type*} [Ring A] [Algebra ℂ A] {x : A} {w : ℂ} :
    w ∈ circleSpectrum x ↔ ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ z ∈ spectrum ℂ x, w = u * z := by
  constructor
  · rintro ⟨u, z, hz, rfl⟩
    exact ⟨u, Circle.norm_coe u, z, hz, rfl⟩
  · rintro ⟨u, hu, z, hz, rfl⟩
    exact ⟨⟨u, mem_sphere_zero_iff_norm.mpr hu⟩, z, hz, rfl⟩

theorem subset_circleSpectrum {A : Type*} [Ring A] [Algebra ℂ A] (x : A) :
    spectrum ℂ x ⊆ circleSpectrum x := by
  intro z hz
  exact ⟨1, z, hz, (one_mul z).symm⟩

theorem zero_mem_circleSpectrum_iff {A : Type*} [Ring A] [Algebra ℂ A] {x : A} :
    (0 : ℂ) ∈ circleSpectrum x ↔ (0 : ℂ) ∈ spectrum ℂ x := by
  constructor
  · rintro ⟨u, z, hz, h0⟩
    rcases mul_eq_zero.mp h0.symm with hu0 | rfl
    · exact absurd hu0 (Circle.coe_ne_zero u)
    · exact hz
  · intro hz
    exact subset_circleSpectrum x hz

end CircleSpectrum

/-! ### Section 2 preliminaries: self-adjointness and normality modulo `Ring.jacobson A` -/

section RadicalPreliminaries

/-- An element `x` of a `⋆`-ring `A` is *self-adjoint modulo the Jacobson radical* `rad(A)` if
`star x - x ∈ Ring.jacobson A`. -/
def IsSelfAdjointModRadical {A : Type*} [Ring A] [StarRing A] (x : A) : Prop :=
  star x - x ∈ Ring.jacobson A

theorem isSelfAdjointModRadical_def {A : Type*} [Ring A] [StarRing A] (x : A) :
    IsSelfAdjointModRadical x = (star x - x ∈ Ring.jacobson A) := by
  rfl

@[simp, grind =] theorem isSelfAdjointModRadical_iff {A : Type*} [Ring A] [StarRing A] {x : A} :
    IsSelfAdjointModRadical x ↔ star x - x ∈ Ring.jacobson A := by
  rfl

theorem IsSelfAdjoint.isSelfAdjointModRadical {A : Type*} [Ring A] [StarRing A] {x : A}
    (hx : IsSelfAdjoint x) : IsSelfAdjointModRadical x := by
  rw [isSelfAdjointModRadical_iff, hx.star_eq, sub_self]
  exact Ideal.zero_mem _

/-- An element `x : A` is self-adjoint modulo `Ring.jacobson A` if and only if its image in the
semisimple quotient `JacobsonQuotient A` is self-adjoint. -/
theorem isSelfAdjointModRadical_iff_isSelfAdjoint_mkStarAlgHom {A : Type*} [Ring A] [StarRing A]
    [Algebra ℂ A] {x : A} :
    IsSelfAdjointModRadical x ↔ IsSelfAdjoint (JacobsonQuotient.mkStarAlgHom x) := by
  rw [isSelfAdjointModRadical_iff, IsSelfAdjoint, ← map_star,
    show (JacobsonQuotient.mkStarAlgHom (star x) : JacobsonQuotient A) =
      JacobsonQuotient.mkRingHom (star x) from rfl,
    show (JacobsonQuotient.mkStarAlgHom x : JacobsonQuotient A) =
      JacobsonQuotient.mkRingHom x from rfl,
    JacobsonQuotient.mkRingHom_eq_iff]

/-- An element `x` of a `⋆`-ring `A` is *normal modulo the Jacobson radical* `rad(A)` if
`star x * x - x * star x ∈ Ring.jacobson A`. -/
def IsNormalModRadical {A : Type*} [Ring A] [StarRing A] (x : A) : Prop :=
  star x * x - x * star x ∈ Ring.jacobson A

theorem isNormalModRadical_def {A : Type*} [Ring A] [StarRing A] (x : A) :
    IsNormalModRadical x = (star x * x - x * star x ∈ Ring.jacobson A) := by
  rfl

@[simp, grind =] theorem isNormalModRadical_iff {A : Type*} [Ring A] [StarRing A] {x : A} :
    IsNormalModRadical x ↔ star x * x - x * star x ∈ Ring.jacobson A := by
  rfl

theorem IsNormalModRadical.iff_mkStarAlgHom_commute {A : Type*} [Ring A] [StarRing A]
    [Algebra ℂ A] {x : A} :
    IsNormalModRadical x ↔
      star (JacobsonQuotient.mkStarAlgHom x) * JacobsonQuotient.mkStarAlgHom x =
        JacobsonQuotient.mkStarAlgHom x * star (JacobsonQuotient.mkStarAlgHom x) := by
  rw [isNormalModRadical_iff, ← map_star, ← map_mul, ← map_mul,
    show (JacobsonQuotient.mkStarAlgHom (star x * x) : JacobsonQuotient A) =
      JacobsonQuotient.mkRingHom (star x * x) from rfl,
    show (JacobsonQuotient.mkStarAlgHom (x * star x) : JacobsonQuotient A) =
      JacobsonQuotient.mkRingHom (x * star x) from rfl,
    JacobsonQuotient.mkRingHom_eq_iff]

theorem IsSelfAdjointModRadical.isNormalModRadical {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {x : A} (hx : IsSelfAdjointModRadical x) : IsNormalModRadical x := by
  rw [IsNormalModRadical.iff_mkStarAlgHom_commute]
  have hsa := isSelfAdjointModRadical_iff_isSelfAdjoint_mkStarAlgHom.mp hx
  rw [hsa.star_eq]

theorem IsStarNormal.isNormalModRadical {A : Type*} [Ring A] [StarRing A] (x : A)
    [hx : IsStarNormal x] : IsNormalModRadical x := by
  rw [isNormalModRadical_iff, hx.star_comm_self, sub_self]
  exact Ideal.zero_mem _

/-- If an invertible element `u` is normal modulo `Ring.jacobson A`, then so is its inverse. -/
theorem IsNormalModRadical.units_inv {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (u : Aˣ)
    (hu : IsNormalModRadical (u : A)) : IsNormalModRadical ((u⁻¹ : Aˣ) : A) := by
  rw [IsNormalModRadical.iff_mkStarAlgHom_commute] at hu ⊢
  set π : A →* JacobsonQuotient A := (JacobsonQuotient.mkStarAlgHom (A := A)).toRingHom.toMonoidHom
  set πu : (JacobsonQuotient A)ˣ := Units.map π u
  have hcoe : (πu : JacobsonQuotient A) = JacobsonQuotient.mkStarAlgHom (u : A) :=
    Units.coe_map π u
  have hinv : ((πu⁻¹ : (JacobsonQuotient A)ˣ) : JacobsonQuotient A) =
      JacobsonQuotient.mkStarAlgHom ((u⁻¹ : Aˣ) : A) := by
    rw [← map_inv (Units.map π) u]
    exact Units.coe_map π u⁻¹
  have hcomm : Commute (star πu) πu :=
    Units.ext (by simpa only [Units.val_mul, Units.coe_star, hcoe] using hu)
  have hval := congrArg (Units.val : (JacobsonQuotient A)ˣ → JacobsonQuotient A) hcomm.inv_inv.eq
  simpa only [Units.val_mul, Units.coe_star_inv, hinv] using hval

/-- If `x : A` is normal modulo `Ring.jacobson A` in a unital Hermitian Banach `⋆`-algebra
(without assuming `[ContinuousStar A]`), then its Pták functional `ptakRadius x` equals its
spectral radius `gelfandRadius x`. -/
theorem IsNormalModRadical.ptakRadius_eq_gelfandRadius {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A] [IsHermitianStarAlgebra A] {x : A}
    (hx : IsNormalModRadical x) : ptakRadius x = gelfandRadius x :=
  ptakRadius_eq_gelfandRadius_of_star_mul_sub_mul_star_mem_jacobson hx

end RadicalPreliminaries

/-! ### Section 2 preliminaries: Pták functional, positive square roots, and `A / rad(A)` -/

section Section2Preliminaries

/-- Subadditivity of the Pták functional `s(x) = √(ρ(x⋆ x))` on a unital Hermitian Banach
`⋆`-algebra without assuming continuity of the involution. -/
theorem ptakRadius_add_le_hermitian {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [StarModule ℂ A] [IsHermitianStarAlgebra A] (a b : A) :
    ptakRadius (a + b) ≤ ptakRadius a + ptakRadius b :=
  IsHermitianStarAlgebra.ptakRadius_add_le a b

/-- Submultiplicativity of the Pták functional `s(x) = √(ρ(x⋆ x))` on a unital Hermitian Banach
`⋆`-algebra without assuming continuity of the involution. -/
theorem ptakRadius_mul_le_hermitian {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [StarModule ℂ A] [IsHermitianStarAlgebra A] (a b : A) :
    ptakRadius (a * b) ≤ ptakRadius a * ptakRadius b :=
  IsHermitianStarAlgebra.ptakRadius_mul_le a b

/-- Domination of spectral values by the Pták functional (`|λ| ≤ s(x)` for `λ ∈ σ(x)`). -/
theorem norm_le_ptakRadius_of_mem_spectrum_hermitian {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A] [IsHermitianStarAlgebra A] (a : A)
    {z : ℂ} (hz : z ∈ spectrum ℂ a) : ‖z‖ ≤ ptakRadius a :=
  IsHermitianStarAlgebra.norm_le_ptakRadius_of_mem_spectrum a hz

/-- Existence and uniqueness of the strictly positive self-adjoint square root `y = √a` for
strictly positive `0 < a` in a unital Hermitian Banach `⋆`-algebra (Section 2, `\eqref{sqrt}`). -/
theorem existsUnique_posSqrt_hermitian {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A] [IsHermitianStarAlgebra A] {a : A}
    (ha : a ∈ spectralPosCone A) :
    ∃! y : A, IsSelfAdjoint y ∧ y ∈ spectralPosCone A ∧ y * y = a :=
  existsUnique_posSqrt ha

/-- The canonical quotient `A / rad(A)` is semisimple (`rad(A / rad(A)) = 0`). -/
theorem jacobsonQuotient_jacobson_eq_bot (A : Type*) [Ring A] :
    Ring.jacobson (JacobsonQuotient A) = ⊥ :=
  JacobsonQuotient.jacobson_eq_bot

/-- Spectrum preservation `σ(π(x)) = σ(x)` under the canonical quotient map
`π : A → A / rad(A)`. -/
theorem jacobsonQuotient_spectrum_eq {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (x : A) :
    spectrum ℂ (JacobsonQuotient.mkStarAlgHom x) = spectrum ℂ x :=
  JacobsonQuotient.spectrum_mkRingHom_eq x

/-- Formula `ψ_φ(x) = φ(Re(x)) + i φ(Im(x))` for the character-generating functional. -/
@[simp, grind =] theorem characterGenerating_apply {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [StarModule ℂ A] (φ : A → ℂ) (x : A) :
    characterGenerating φ x = φ (realPart x : A) + Complex.I * φ (imaginaryPart x : A) :=
  rfl

end Section2Preliminaries

end Papers.arxiv_2509_03663
