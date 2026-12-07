module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imed Basdouri, Mariem Jendoubi, Ahmed
   Zahari Abdou Damdji, "Related Hom-rhizaform algebras and Rota-Baxter Operators, Hom-Rhizaform
   Family Algebras", arXiv:2512.06798, https://arxiv.org/abs/2512.06798. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.HomAlgebra.Basic
public import PaperLib.Algebra.HomAlgebra.Bimodule

import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Hom-Anti-Associative, Hom-Rhizaform, Hom-Pre-Jacobi-Jordan, and Hom-Dendriform Algebras

This module formalizes Section 2 of Basdouri, Jendoubi, and Damdji (`arXiv:2512.06798`) over an
arbitrary commutative ring `R`, building directly on `PaperLib.Algebra.HomAlgebra.Basic` and
`PaperLib.Algebra.HomAlgebra.Bimodule`.

## Main declarations

- `HomMagma`, `IsHomJacobiJordan`, `subAdjacentMagma`, `IsHomJacobiJordanAdmissible`,
  `IsHomPreJacobiJordan`, `IsHomAntiAssociative`: non-multiplicative and multiplicative
  Hom-algebras, Hom-Jacobi-Jordan algebras, sub-adjacent Hom-algebras, Hom-pre-Jacobi-Jordan
  algebras, and Hom-anti-associative algebras.
- `HomSplitAlgebra`, `IsHomAntiAssocAdmissible`, `isHomAntiAssocAdmissible_iff`,
  `IsWeakHomRhizaform`, `IsMultiplicativeSplit`, `IsHomRhizaform`, `HomRhizaformAlgebra`,
  `IsHomDendriform`, `isHomDendriform_iff`, `dendriformWitness`, `HomSplitHom`, `HomSplitEquiv`:
  split Hom-algebras, Hom-anti-associative admissibility, Hom-rhizaform algebras, Hom-dendriform
  algebras, morphisms, and equivalences with transfer lemmas.
- `IsWeakHomRhizaform.isHomAntiAssociative_totalMagma`,
  `IsWeakHomRhizaform.isHomPreJacobiJordan_preJJMagma`,
  `HomSplitAlgebra.subAdjacentMagma_preJJMagma`,
  `not_isHomPreJacobiJordan_minusVariant`: total Hom-anti-associative algebra, repaired
  associated Hom-pre-Jacobi-Jordan algebra (`x ≻ y + y ≺ x`), shared Hom-sub-adjacent
  Jacobi-Jordan algebra, and 4-dimensional counterexample to `x ≻ y - y ≺ x`.
- `IsAlphaDerivation`, `IsAlphaDerivationMagma`, `adTotal`, `not_isAlphaDerivation_adTotal`,
  `adDiff`, `not_isAlphaDerivation_adDiff`, `not_isAlphaDerivation_adSuccPrec`,
  `isAlphaDerivation_adDiff_iff`:
  `α`-derivations of split Hom-algebras and Hom-magmas, 3-dimensional and 4-dimensional
  counterexamples to inner derivation claims (`z * x - x * z`, `z ≺ x - x ≻ z`, and
  `z ≻ x - x ≺ z`), and exact characterizations.
- `IsHomAntiAssocBimodule`, `isHomAntiAssocBimodule_regular`, `dualBimodule`,
  `isHomAntiAssocBimodule_dual`, `not_isHomAntiAssocBimodule_dual`,
  `isHomAntiAssocBimodule_dual_untwisted`, `isHomRhizaform_iff_bimodule`:
  Hom-anti-associative bimodules, regular bimodule, dual bimodule under involutive algebra
  twist (`α ∘ α = id`, arbitrary `β`), 3-dimensional counterexample to general twisted dual
  bimodules, untwisted dual bimodule specialization, and bimodule characterization of
  Hom-rhizaform algebras.

## Source correspondence

- `HomRhizaformAlgebras.tex`:
  - Section 2 definitions: `IsHomJacobiJordan`, `IsHomJacobiJordanAdmissible`,
    `IsHomPreJacobiJordan`, `IsHomAntiAssociative`, `HomSplitAlgebra`,
    `isHomAntiAssocAdmissible_iff`, `IsHomRhizaform`, `IsHomDendriform`, `HomSplitHom`.
  - Section 2 main theorem (`x * y = x ≻ y + x ≺ y`, `x ∘ y = x ≻ y + y ≺ x`, `[x, y]`):
    `IsWeakHomRhizaform.isHomAntiAssociative_totalMagma`,
    `IsWeakHomRhizaform.isHomPreJacobiJordan_preJJMagma`,
    `HomSplitAlgebra.subAdjacentMagma_preJJMagma`.
  - Section 2 inner-derivation definition and proposition: `IsAlphaDerivation`,
    `IsAlphaDerivationMagma`, `adTotal`, `not_isAlphaDerivation_adTotal`,
    `isAlphaDerivation_adDiff_iff`, `not_isAlphaDerivation_adDiff`,
    `not_isAlphaDerivation_adSuccPrec`.
  - Section 2 bimodule definitions and theorems: `IsHomAntiAssocBimodule`,
    `isHomAntiAssocBimodule_regular`, `isHomAntiAssocBimodule_dual`,
    `isHomAntiAssocBimodule_dual_untwisted`, `not_isHomAntiAssocBimodule_dual`,
    `isHomRhizaform_iff_bimodule`.

## Formalization Notes

- For `x ∘ y = x ≻ y - y ≺ x`, the Hom-pre-Jacobi-Jordan claim fails on a 4-dimensional
  rhizaform algebra over `ℚ` (`not_isHomPreJacobiJordan_minusVariant`); it holds with `+`
  (`x ≻ y + y ≺ x`, matching the proof calculation in the source).
- The inner-derivation candidates `ad_z(x) = z * x - x * z` (including `z ≻ x - x ≻ z`),
  `ad_z(x) = z ≺ x - x ≻ z`, and the proof-text variant `z ≻ x - x ≺ z` all fail in general
  to be `α`-derivations of a Hom-rhizaform algebra (`not_isAlphaDerivation_adTotal`,
  `not_isAlphaDerivation_adDiff`, `not_isAlphaDerivation_adSuccPrec`).
- The dual `(V*, r*, l*, β*)` of a Hom-anti-associative bimodule need not satisfy equivariance
  or the bimodule axioms for general `(α, β)` (`not_isHomAntiAssocBimodule_dual`); it holds
  whenever `α ∘ α = id` with `β` arbitrary (`isHomAntiAssocBimodule_dual`), and in particular
  in the untwisted setting `α = id`, `β = id` (`isHomAntiAssocBimodule_dual_untwisted`).
-/

public section

namespace Papers.arxiv_2512_06798

universe u v w

/-! ### 1. Hom-Magmas, Hom-Jacobi-Jordan, Hom-Pre-Jacobi-Jordan, Hom-Anti-Associative -/

section HomMagmaDefs

/-- A possibly non-multiplicative Hom-algebra `(A, μ, α)` over `R`: a Hom-module `(A, α)`
equipped with an `R`-bilinear multiplication `mul : A →ₗ[R] A →ₗ[R] A`. -/
@[ext]
structure HomMagma (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A] [Module R A]
    extends HomModule R A where
  /-- The `R`-bilinear multiplication map `A →ₗ[R] A →ₗ[R] A`. -/
  mul : A →ₗ[R] A →ₗ[R] A

namespace HomMagma

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- View a multiplicative `HomAlgebra R A` as a `HomMagma R A`. -/
@[expose] def ofHomAlgebra (H : HomAlgebra R A) : HomMagma R A where
  toHomModule := H.toHomModule
  mul := H.mul

/-- Twisting map of `ofHomAlgebra H`. -/
@[simp, grind =]
theorem ofHomAlgebra_twist (H : HomAlgebra R A) (x : A) :
    (ofHomAlgebra H).twist x = H.twist x := rfl

/-- Multiplication of `ofHomAlgebra H`. -/
@[simp, grind =]
theorem ofHomAlgebra_mul (H : HomAlgebra R A) (x y : A) :
    (ofHomAlgebra H).mul x y = H.mul x y := rfl

/-- A `HomMagma` is *multiplicative* if `α (x * y) = α x * α y` for all `x, y`. -/
@[expose] def IsMultiplicative (H : HomMagma R A) : Prop :=
  ∀ x y : A, H.twist (H.mul x y) = H.mul (H.twist x) (H.twist y)

/-- Definitional characterization of `HomMagma.IsMultiplicative`. -/
theorem isMultiplicative_def (H : HomMagma R A) :
    H.IsMultiplicative =
      (∀ x y : A, H.twist (H.mul x y) = H.mul (H.twist x) (H.twist y)) := rfl

/-- Characterization of `HomMagma.IsMultiplicative`. -/
@[simp, grind =]
theorem isMultiplicative_iff (H : HomMagma R A) :
    H.IsMultiplicative ↔ ∀ x y : A, H.twist (H.mul x y) = H.mul (H.twist x) (H.twist y) :=
  Iff.rfl

/-- Upgrade a multiplicative `HomMagma` to a `HomAlgebra`. -/
@[expose] def toHomAlgebra (H : HomMagma R A) (h : H.IsMultiplicative) : HomAlgebra R A where
  toHomModule := H.toHomModule
  mul := H.mul
  map_mul' := h

/-- Twisting map of `toHomAlgebra`. -/
@[simp, grind =]
theorem toHomAlgebra_twist (H : HomMagma R A) (h : H.IsMultiplicative) (x : A) :
    (H.toHomAlgebra h).twist x = H.twist x := rfl

/-- Multiplication of `toHomAlgebra`. -/
@[simp, grind =]
theorem toHomAlgebra_mul (H : HomMagma R A) (h : H.IsMultiplicative) (x y : A) :
    (H.toHomAlgebra h).mul x y = H.mul x y := rfl

/-- Every `HomAlgebra` yields a multiplicative `HomMagma`. -/
theorem isMultiplicative_ofHomAlgebra (H : HomAlgebra R A) :
    (ofHomAlgebra H).IsMultiplicative :=
  H.map_mul

/-- A Hom-magma `(A, *, α)` is a *Hom-Jacobi-Jordan algebra* if `*` is commutative and satisfies
`α(x) * (y * z) + α(y) * (z * x) + α(z) * (x * y) = 0` for all `x, y, z`. -/
class IsHomJacobiJordan (H : HomMagma R A) : Prop where
  /-- Commutativity `x * y = y * x`. -/
  mul_comm : ∀ x y : A, H.mul x y = H.mul y x
  /-- Hom-Jacobi-Jordan identity. -/
  jacobi_jordan : ∀ x y z : A,
    H.mul (H.twist x) (H.mul y z) + H.mul (H.twist y) (H.mul z x) +
      H.mul (H.twist z) (H.mul x y) = 0

/-- Characterization of `IsHomJacobiJordan`. -/
@[simp, grind =]
theorem isHomJacobiJordan_iff (H : HomMagma R A) :
    H.IsHomJacobiJordan ↔
      (∀ x y : A, H.mul x y = H.mul y x) ∧
      (∀ x y z : A, H.mul (H.twist x) (H.mul y z) + H.mul (H.twist y) (H.mul z x) +
        H.mul (H.twist z) (H.mul x y) = 0) :=
  ⟨fun h ↦ ⟨h.mul_comm, h.jacobi_jordan⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Anticommutator (Jacobi-Jordan sub-adjacent) bracket `[x, y] = x ∘ y + y ∘ x` on `H`. -/
@[expose] def subAdjacentMagma (H : HomMagma R A) : HomMagma R A where
  toHomModule := H.toHomModule
  mul :=
    { toFun := fun x ↦
        { toFun := fun y ↦ H.mul x y + H.mul y x
          map_add' := fun y₁ y₂ ↦ by simp only [map_add, LinearMap.add_apply]; abel
          map_smul' := fun r y ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add]; rfl }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; abel
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
        simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_add]; rfl }

/-- Twisting map of `subAdjacentMagma`. -/
@[simp, grind =]
theorem subAdjacentMagma_twist (H : HomMagma R A) (x : A) :
    H.subAdjacentMagma.twist x = H.twist x := rfl

/-- Evaluation of the sub-adjacent bracket `[x, y] = x ∘ y + y ∘ x`. -/
@[simp, grind =]
theorem subAdjacentMagma_mul (H : HomMagma R A) (x y : A) :
    H.subAdjacentMagma.mul x y = H.mul x y + H.mul y x := rfl

/-- A Hom-magma `H` is *Hom-Jacobi-Jordan-admissible* if its sub-adjacent algebra
`(A, [x, y] = x ∘ y + y ∘ x, α)` is a Hom-Jacobi-Jordan algebra. -/
class IsHomJacobiJordanAdmissible (H : HomMagma R A) : Prop where
  /-- The sub-adjacent algebra is Hom-Jacobi-Jordan. -/
  toIsHomJacobiJordan : H.subAdjacentMagma.IsHomJacobiJordan

attribute [instance] IsHomJacobiJordanAdmissible.toIsHomJacobiJordan

/-- Characterization of `IsHomJacobiJordanAdmissible`. -/
@[simp, grind =]
theorem isHomJacobiJordanAdmissible_iff (H : HomMagma R A) :
    H.IsHomJacobiJordanAdmissible ↔ H.subAdjacentMagma.IsHomJacobiJordan :=
  ⟨fun h ↦ h.toIsHomJacobiJordan, fun h ↦ ⟨h⟩⟩

/-- A Hom-magma `(A, ·, α)` is a *Hom-pre-Jacobi-Jordan algebra* if
`(xy)α(z) + α(x)(yz) + (yx)α(z) + α(y)(xz) = 0` for all `x, y, z`. -/
class IsHomPreJacobiJordan (H : HomMagma R A) : Prop where
  /-- The Hom-pre-Jacobi-Jordan identity. -/
  pre_jacobi_jordan : ∀ x y z : A,
    H.mul (H.mul x y) (H.twist z) + H.mul (H.twist x) (H.mul y z) +
      H.mul (H.mul y x) (H.twist z) + H.mul (H.twist y) (H.mul x z) = 0

/-- Characterization of `IsHomPreJacobiJordan`. -/
@[simp, grind =]
theorem isHomPreJacobiJordan_iff (H : HomMagma R A) :
    H.IsHomPreJacobiJordan ↔
      ∀ x y z : A, H.mul (H.mul x y) (H.twist z) + H.mul (H.twist x) (H.mul y z) +
        H.mul (H.mul y x) (H.twist z) + H.mul (H.twist y) (H.mul x z) = 0 :=
  ⟨fun h ↦ h.pre_jacobi_jordan, fun h ↦ ⟨h⟩⟩

/-- Every Hom-pre-Jacobi-Jordan algebra is Hom-Jacobi-Jordan-admissible. -/
instance (priority := 100) IsHomPreJacobiJordan.toIsHomJacobiJordanAdmissible
    (H : HomMagma R A) [H.IsHomPreJacobiJordan] : H.IsHomJacobiJordanAdmissible where
  toIsHomJacobiJordan :=
    { mul_comm := fun x y ↦ by simp only [subAdjacentMagma_mul, add_comm]
      jacobi_jordan := fun x y z ↦ by
        have h1 := IsHomPreJacobiJordan.pre_jacobi_jordan (H := H) x y z
        have h2 := IsHomPreJacobiJordan.pre_jacobi_jordan (H := H) y z x
        have h3 := IsHomPreJacobiJordan.pre_jacobi_jordan (H := H) z x y
        simp only [subAdjacentMagma_mul, subAdjacentMagma_twist, map_add]
        calc
          _ = (H.mul (H.mul x y) (H.twist z) + H.mul (H.twist x) (H.mul y z) +
                H.mul (H.mul y x) (H.twist z) + H.mul (H.twist y) (H.mul x z)) +
              (H.mul (H.mul y z) (H.twist x) + H.mul (H.twist y) (H.mul z x) +
                H.mul (H.mul z y) (H.twist x) + H.mul (H.twist z) (H.mul y x)) +
              (H.mul (H.mul z x) (H.twist y) + H.mul (H.twist z) (H.mul x y) +
                H.mul (H.mul x z) (H.twist y) + H.mul (H.twist x) (H.mul z y)) := by abel
          _ = 0 := by rw [h1, h2, h3, add_zero, add_zero] }

/-- A Hom-magma `(A, ·, α)` is *Hom-anti-associative* if
`α(x) · (y · z) = -((x · y) · α(z))` for all `x, y, z`. -/
class IsHomAntiAssociative (H : HomMagma R A) : Prop where
  /-- The Hom-anti-associativity identity. -/
  twist_mul_assoc : ∀ x y z : A,
    H.mul (H.twist x) (H.mul y z) = -H.mul (H.mul x y) (H.twist z)

/-- Characterization of `IsHomAntiAssociative`. -/
@[simp, grind =]
theorem isHomAntiAssociative_iff (H : HomMagma R A) :
    H.IsHomAntiAssociative ↔
      ∀ x y z : A, H.mul (H.twist x) (H.mul y z) = -H.mul (H.mul x y) (H.twist z) :=
  ⟨fun h ↦ h.twist_mul_assoc, fun h ↦ ⟨h⟩⟩

/-- Sum form of Hom-anti-associativity: `(x · y) · α(z) + α(x) · (y · z) = 0`. -/
theorem IsHomAntiAssociative.mul_twist_add_twist_mul {H : HomMagma R A}
    [H.IsHomAntiAssociative] (x y z : A) :
    H.mul (H.mul x y) (H.twist z) + H.mul (H.twist x) (H.mul y z) = 0 := by
  rw [IsHomAntiAssociative.twist_mul_assoc, add_neg_cancel]

/-- Every Hom-anti-associative algebra is Hom-Jacobi-Jordan-admissible via `[x, y] = x*y + y*x`. -/
instance (priority := 100) IsHomAntiAssociative.toIsHomJacobiJordanAdmissible
    (H : HomMagma R A) [H.IsHomAntiAssociative] : H.IsHomJacobiJordanAdmissible where
  toIsHomJacobiJordan :=
    { mul_comm := fun x y ↦ by simp only [subAdjacentMagma_mul, add_comm]
      jacobi_jordan := fun x y z ↦ by
        have ha := IsHomAntiAssociative.mul_twist_add_twist_mul (H := H)
        simp only [subAdjacentMagma_mul, subAdjacentMagma_twist, map_add]
        calc
          _ = (H.mul (H.mul x y) (H.twist z) + H.mul (H.twist x) (H.mul y z)) +
              (H.mul (H.mul x z) (H.twist y) + H.mul (H.twist x) (H.mul z y)) +
              (H.mul (H.mul y z) (H.twist x) + H.mul (H.twist y) (H.mul z x)) +
              (H.mul (H.mul y x) (H.twist z) + H.mul (H.twist y) (H.mul x z)) +
              (H.mul (H.mul z x) (H.twist y) + H.mul (H.twist z) (H.mul x y)) +
              (H.mul (H.mul z y) (H.twist x) + H.mul (H.twist z) (H.mul y x)) := by abel
          _ = 0 := by
            rw [ha x y z, ha x z y, ha y z x, ha y x z, ha z x y, ha z y x]
            simp only [add_zero] }

end HomMagma

end HomMagmaDefs

/-! ### 2. Split Hom-Algebras, Hom-Rhizaform Algebras, and Hom-Dendriform Algebras -/

section HomSplit

/-- A split Hom-algebra `(A, ≺, ≻, α)` over `R`: a Hom-module `(A, α)` equipped with two
`R`-bilinear operations `prec` (`≺`) and `succ` (`≻`). -/
@[ext]
structure HomSplitAlgebra (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A] [Module R A]
    extends HomModule R A where
  /-- Left operation `x ≺ y`. -/
  prec : A →ₗ[R] A →ₗ[R] A
  /-- Right operation `x ≻ y`. -/
  succ : A →ₗ[R] A →ₗ[R] A

namespace HomSplitAlgebra

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- The total multiplication `x * y = x ≻ y + x ≺ y` on a split Hom-algebra. -/
@[expose] def totalMul (D : HomSplitAlgebra R A) : A →ₗ[R] A →ₗ[R] A := D.succ + D.prec

/-- Definitional formula for `totalMul`. -/
theorem totalMul_def (D : HomSplitAlgebra R A) (x y : A) :
    D.totalMul x y = D.succ x y + D.prec x y := rfl

/-- Evaluation of `totalMul`. -/
@[simp, grind =]
theorem totalMul_apply (D : HomSplitAlgebra R A) (x y : A) :
    D.totalMul x y = D.succ x y + D.prec x y := rfl

/-- The associated Hom-magma `(A, *, α)` of a split Hom-algebra `D`. -/
@[expose] def totalMagma (D : HomSplitAlgebra R A) : HomMagma R A where
  toHomModule := D.toHomModule
  mul := D.totalMul

/-- Twisting map of `totalMagma`. -/
@[simp, grind =]
theorem totalMagma_twist (D : HomSplitAlgebra R A) (x : A) :
    D.totalMagma.twist x = D.twist x := rfl

/-- Multiplication of `totalMagma`. -/
@[simp, grind =]
theorem totalMagma_mul (D : HomSplitAlgebra R A) (x y : A) :
    D.totalMagma.mul x y = D.succ x y + D.prec x y := rfl

/-- A split Hom-algebra `D` is *Hom-anti-associative admissible* if `(A, *, α)` is
Hom-anti-associative. -/
abbrev IsHomAntiAssocAdmissible (D : HomSplitAlgebra R A) : Prop :=
  D.totalMagma.IsHomAntiAssociative

/-- Expanded equivalence for Hom-anti-associative admissibility. -/
theorem isHomAntiAssocAdmissible_iff (D : HomSplitAlgebra R A) :
    D.IsHomAntiAssocAdmissible ↔
      ∀ x y z : A,
        D.succ (D.succ x y) (D.twist z) + D.succ (D.prec x y) (D.twist z) +
          D.prec (D.succ x y) (D.twist z) + D.prec (D.prec x y) (D.twist z) =
        -(D.succ (D.twist x) (D.succ y z) + D.succ (D.twist x) (D.prec y z) +
          D.prec (D.twist x) (D.succ y z) + D.prec (D.twist x) (D.prec y z)) := by
  simp only [IsHomAntiAssocAdmissible, HomMagma.isHomAntiAssociative_iff, totalMagma_mul,
    totalMagma_twist, map_add, LinearMap.add_apply]
  constructor
  · intro h x y z
    have hx := h x y z
    apply eq_neg_of_add_eq_zero_left
    calc
      _ = ((D.succ (D.twist x) (D.succ y z) + D.prec (D.twist x) (D.succ y z)) +
            (D.succ (D.twist x) (D.prec y z) + D.prec (D.twist x) (D.prec y z))) +
          ((D.succ (D.succ x y) (D.twist z) + D.prec (D.succ x y) (D.twist z)) +
            (D.succ (D.prec x y) (D.twist z) + D.prec (D.prec x y) (D.twist z))) := by abel
      _ = 0 := by rw [hx, neg_add_cancel]
  · intro h x y z
    have hx := h x y z
    apply eq_neg_of_add_eq_zero_left
    calc
      _ = (D.succ (D.succ x y) (D.twist z) + D.succ (D.prec x y) (D.twist z) +
            D.prec (D.succ x y) (D.twist z) + D.prec (D.prec x y) (D.twist z)) +
          (D.succ (D.twist x) (D.succ y z) + D.succ (D.twist x) (D.prec y z) +
            D.prec (D.twist x) (D.succ y z) + D.prec (D.twist x) (D.prec y z)) := by abel
      _ = 0 := by rw [hx, neg_add_cancel]

/-- Multiplicativity of the twisting map `α` with respect to both `prec` and `succ`. -/
class IsMultiplicativeSplit (D : HomSplitAlgebra R A) : Prop where
  /-- `α(x ≺ y) = α(x) ≺ α(y)`. -/
  map_prec : ∀ x y : A, D.twist (D.prec x y) = D.prec (D.twist x) (D.twist y)
  /-- `α(x ≻ y) = α(x) ≻ α(y)`. -/
  map_succ : ∀ x y : A, D.twist (D.succ x y) = D.succ (D.twist x) (D.twist y)

/-- Characterization of `IsMultiplicativeSplit`. -/
@[simp, grind =]
theorem isMultiplicativeSplit_iff (D : HomSplitAlgebra R A) :
    D.IsMultiplicativeSplit ↔
      (∀ x y : A, D.twist (D.prec x y) = D.prec (D.twist x) (D.twist y)) ∧
      (∀ x y : A, D.twist (D.succ x y) = D.succ (D.twist x) (D.twist y)) :=
  ⟨fun h ↦ ⟨h.map_prec, h.map_succ⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- When `D` has multiplicative twist, `totalMagma` is multiplicative. -/
theorem IsMultiplicativeSplit.totalMagma_isMultiplicative (D : HomSplitAlgebra R A)
    [D.IsMultiplicativeSplit] : D.totalMagma.IsMultiplicative := by
  intro x y
  simp only [totalMagma_twist, totalMagma_mul, map_add, IsMultiplicativeSplit.map_succ,
    IsMultiplicativeSplit.map_prec]

/-- Bundled multiplicative total Hom-algebra `(A, *, α)` of a multiplicative split Hom-algebra. -/
@[expose]
def totalHomAlgebra (D : HomSplitAlgebra R A) [D.IsMultiplicativeSplit] : HomAlgebra R A :=
  D.totalMagma.toHomAlgebra (IsMultiplicativeSplit.totalMagma_isMultiplicative D)

/-- Twisting map of `totalHomAlgebra`. -/
@[simp, grind =]
theorem totalHomAlgebra_twist (D : HomSplitAlgebra R A) [D.IsMultiplicativeSplit] (x : A) :
    D.totalHomAlgebra.twist x = D.twist x := rfl

/-- Multiplication of `totalHomAlgebra`. -/
@[simp, grind =]
theorem totalHomAlgebra_mul (D : HomSplitAlgebra R A) [D.IsMultiplicativeSplit] (x y : A) :
    D.totalHomAlgebra.mul x y = D.succ x y + D.prec x y := rfl

/-- Non-multiplicative Hom-rhizaform identities on a split Hom-algebra `(A, ≺, ≻, α)`:
1. `(x ≻ y + x ≺ y) ≻ α(z) = -α(x) ≻ (y ≻ z)`
2. `α(x) ≺ (y ≻ z + y ≺ z) = -(x ≺ y) ≺ α(z)`
3. `α(x) ≻ (y ≺ z) = -(x ≻ y) ≺ α(z)`. -/
class IsWeakHomRhizaform (D : HomSplitAlgebra R A) : Prop where
  /-- First Hom-rhizaform axiom: `(x ≻ y + x ≺ y) ≻ α(z) = -α(x) ≻ (y ≻ z)`. -/
  total_succ : ∀ x y z : A,
    D.succ (D.succ x y + D.prec x y) (D.twist z) = -D.succ (D.twist x) (D.succ y z)
  /-- Second Hom-rhizaform axiom: `α(x) ≺ (y ≻ z + y ≺ z) = -(x ≺ y) ≺ α(z)`. -/
  prec_total : ∀ x y z : A,
    D.prec (D.twist x) (D.succ y z + D.prec y z) = -D.prec (D.prec x y) (D.twist z)
  /-- Third Hom-rhizaform axiom: `α(x) ≻ (y ≺ z) = -(x ≻ y) ≺ α(z)`. -/
  succ_prec : ∀ x y z : A,
    D.succ (D.twist x) (D.prec y z) = -D.prec (D.succ x y) (D.twist z)

/-- Characterization of `IsWeakHomRhizaform`. -/
@[simp, grind =]
theorem isWeakHomRhizaform_iff (D : HomSplitAlgebra R A) :
    D.IsWeakHomRhizaform ↔
      (∀ x y z : A,
        D.succ (D.succ x y + D.prec x y) (D.twist z) = -D.succ (D.twist x) (D.succ y z)) ∧
      (∀ x y z : A,
        D.prec (D.twist x) (D.succ y z + D.prec y z) = -D.prec (D.prec x y) (D.twist z)) ∧
      (∀ x y z : A,
        D.succ (D.twist x) (D.prec y z) = -D.prec (D.succ x y) (D.twist z)) :=
  ⟨fun h ↦ ⟨h.total_succ, h.prec_total, h.succ_prec⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- A *Hom-rhizaform algebra* `(A, ≺, ≻, α)` is a multiplicative split Hom-algebra satisfying the
three Hom-rhizaform identities. -/
class IsHomRhizaform (D : HomSplitAlgebra R A) : Prop extends
    D.IsMultiplicativeSplit, D.IsWeakHomRhizaform

/-- Characterization of `IsHomRhizaform`. -/
theorem isHomRhizaform_iff (D : HomSplitAlgebra R A) :
    D.IsHomRhizaform ↔ D.IsMultiplicativeSplit ∧ D.IsWeakHomRhizaform :=
  ⟨fun h ↦ ⟨h.toIsMultiplicativeSplit, h.toIsWeakHomRhizaform⟩,
   fun ⟨hm, hw⟩ ↦ { hm, hw with }⟩

/-- A *Hom-dendriform algebra* `(A, ≺, ≻, α)` is a multiplicative split Hom-algebra satisfying
Loday's twisted dendriform identities. -/
class IsHomDendriform (D : HomSplitAlgebra R A) : Prop extends D.IsMultiplicativeSplit where
  /-- First Hom-dendriform identity: `(x ≺ y) ≺ α(z) = α(x) ≺ (y ≺ z + y ≻ z)`. -/
  prec_prec : ∀ x y z : A,
    D.prec (D.prec x y) (D.twist z) = D.prec (D.twist x) (D.prec y z + D.succ y z)
  /-- Second Hom-dendriform identity: `(x ≻ y) ≺ α(z) = α(x) ≻ (y ≺ z)`. -/
  succ_prec : ∀ x y z : A,
    D.prec (D.succ x y) (D.twist z) = D.succ (D.twist x) (D.prec y z)
  /-- Third Hom-dendriform identity: `(x ≺ y + x ≻ y) ≻ α(z) = α(x) ≻ (y ≻ z)`. -/
  total_succ : ∀ x y z : A,
    D.succ (D.prec x y + D.succ x y) (D.twist z) = D.succ (D.twist x) (D.succ y z)

/-- Characterization of `IsHomDendriform`. -/
theorem isHomDendriform_iff (D : HomSplitAlgebra R A) :
    D.IsHomDendriform ↔
      D.IsMultiplicativeSplit ∧
      (∀ x y z : A,
        D.prec (D.prec x y) (D.twist z) = D.prec (D.twist x) (D.prec y z + D.succ y z)) ∧
      (∀ x y z : A,
        D.prec (D.succ x y) (D.twist z) = D.succ (D.twist x) (D.prec y z)) ∧
      (∀ x y z : A,
        D.succ (D.prec x y + D.succ x y) (D.twist z) = D.succ (D.twist x) (D.succ y z)) :=
  ⟨fun h ↦ ⟨h.toIsMultiplicativeSplit, h.prec_prec, h.succ_prec, h.total_succ⟩,
   fun ⟨hm, h1, h2, h3⟩ ↦ { hm with prec_prec := h1, succ_prec := h2, total_succ := h3 }⟩

end HomSplitAlgebra

/-- Nontrivial 3-dimensional Hom-dendriform algebra over `ℚ` induced by integration on `ℚ[x]/(x³)`
(`x ≺ y = x * R(y)`, `x ≻ y = R(x) * y`, `α = id`), witnessing joint satisfiability of
`IsHomDendriform`. -/
def dendriformWitness : HomSplitAlgebra ℚ (Fin 3 → ℚ) where
  twist := LinearMap.id
  prec :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ![0, x 0 * y 0, x 0 * y 1 / 2 + x 1 * y 0]
          map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun r y ↦ by ext i; fin_cases i <;> simp <;> ring }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring }
  succ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ![0, x 0 * y 0, x 0 * y 1 + x 1 * y 0 / 2]
          map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun r y ↦ by ext i; fin_cases i <;> simp <;> ring }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- `dendriformWitness` is a genuine Hom-dendriform algebra over `ℚ`. -/
instance instIsHomDendriform_dendriformWitness : dendriformWitness.IsHomDendriform where
  map_prec _ _ := rfl
  map_succ _ _ := rfl
  prec_prec x y z := by
    ext i
    fin_cases i <;> first | (simp [dendriformWitness]; done) | (simp [dendriformWitness]; ring)
  succ_prec x y z := by
    ext i
    fin_cases i <;> first | (simp [dendriformWitness]; done) | (simp [dendriformWitness]; ring)
  total_succ x y z := by
    ext i
    fin_cases i <;> first | (simp [dendriformWitness]; done) | (simp [dendriformWitness]; ring)

/-- Bundled Hom-rhizaform algebra over `R` on an `R`-module `A`. -/
@[ext]
structure HomRhizaformAlgebra (R : Type u) (A : Type v)
    [CommRing R] [AddCommGroup A] [Module R A] extends HomSplitAlgebra R A where
  /-- Multiplicativity of `α` with respect to `≺`. -/
  map_prec' : ∀ x y : A, twist (prec x y) = prec (twist x) (twist y)
  /-- Multiplicativity of `α` with respect to `≻`. -/
  map_succ' : ∀ x y : A, twist (succ x y) = succ (twist x) (twist y)
  /-- First Hom-rhizaform axiom. -/
  total_succ' : ∀ x y z : A,
    succ (succ x y + prec x y) (twist z) = -succ (twist x) (succ y z)
  /-- Second Hom-rhizaform axiom. -/
  prec_total' : ∀ x y z : A,
    prec (twist x) (succ y z + prec y z) = -prec (prec x y) (twist z)
  /-- Third Hom-rhizaform axiom. -/
  succ_prec' : ∀ x y z : A,
    succ (twist x) (prec y z) = -prec (succ x y) (twist z)

namespace HomRhizaformAlgebra

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- Instance of `IsHomRhizaform` on the underlying `HomSplitAlgebra` of a `HomRhizaformAlgebra`. -/
instance instIsHomRhizaform (H : HomRhizaformAlgebra R A) :
    H.toHomSplitAlgebra.IsHomRhizaform where
  map_prec := H.map_prec'
  map_succ := H.map_succ'
  total_succ := H.total_succ'
  prec_total := H.prec_total'
  succ_prec := H.succ_prec'

/-- Package a `HomSplitAlgebra` satisfying `[D.IsHomRhizaform]` as a `HomRhizaformAlgebra`. -/
def ofIsHomRhizaform (D : HomSplitAlgebra R A) [D.IsHomRhizaform] :
    HomRhizaformAlgebra R A where
  toHomSplitAlgebra := D
  map_prec' := HomSplitAlgebra.IsMultiplicativeSplit.map_prec
  map_succ' := HomSplitAlgebra.IsMultiplicativeSplit.map_succ
  total_succ' := HomSplitAlgebra.IsWeakHomRhizaform.total_succ
  prec_total' := HomSplitAlgebra.IsWeakHomRhizaform.prec_total
  succ_prec' := HomSplitAlgebra.IsWeakHomRhizaform.succ_prec

end HomRhizaformAlgebra

/-- Morphism of split Hom-algebras `D₁ → D₂`: a Hom-module morphism preserving `prec` and `succ`. -/
@[ext]
structure HomSplitHom {R : Type u} [CommRing R]
    {A : Type v} [AddCommGroup A] [Module R A]
    {B : Type w} [AddCommGroup B] [Module R B]
    (D₁ : HomSplitAlgebra R A) (D₂ : HomSplitAlgebra R B) extends
    HomModuleHom D₁.toHomModule D₂.toHomModule where
  /-- Preservation of `prec`. -/
  map_prec' : ∀ x y : A, toLinearMap (D₁.prec x y) = D₂.prec (toLinearMap x) (toLinearMap y)
  /-- Preservation of `succ`. -/
  map_succ' : ∀ x y : A, toLinearMap (D₁.succ x y) = D₂.succ (toLinearMap x) (toLinearMap y)

namespace HomSplitHom

variable {R : Type u} [CommRing R]
  {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type w} [AddCommGroup B] [Module R B]
  {C : Type*} [AddCommGroup C] [Module R C]
  {D₁ : HomSplitAlgebra R A} {D₂ : HomSplitAlgebra R B} {D₃ : HomSplitAlgebra R C}

/-- Coercion of `HomSplitHom` to a function `A → B`. -/
instance : FunLike (HomSplitHom D₁ D₂) A B where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr
    exact HomModuleHom.ext (LinearMap.ext fun x ↦ congrFun h x)

@[simp, grind =]
theorem coe_toHomModuleHom (f : HomSplitHom D₁ D₂) (x : A) : f.toHomModuleHom x = f x := rfl

@[simp]
theorem map_add (f : HomSplitHom D₁ D₂) (x y : A) : f (x + y) = f x + f y :=
  f.toLinearMap.map_add x y

@[simp]
theorem map_zero (f : HomSplitHom D₁ D₂) : f 0 = 0 :=
  f.toLinearMap.map_zero

@[simp]
theorem map_neg (f : HomSplitHom D₁ D₂) (x : A) : f (-x) = -f x :=
  f.toLinearMap.map_neg x

@[simp]
theorem map_sub (f : HomSplitHom D₁ D₂) (x y : A) : f (x - y) = f x - f y :=
  f.toLinearMap.map_sub x y

@[simp]
theorem map_smul (f : HomSplitHom D₁ D₂) (r : R) (x : A) : f (r • x) = r • f x :=
  f.toLinearMap.map_smul r x

@[simp, grind =]
theorem map_twist (f : HomSplitHom D₁ D₂) (x : A) : f (D₁.twist x) = D₂.twist (f x) :=
  f.map_twist' x

@[simp, grind =]
theorem map_prec (f : HomSplitHom D₁ D₂) (x y : A) : f (D₁.prec x y) = D₂.prec (f x) (f y) :=
  f.map_prec' x y

@[simp, grind =]
theorem map_succ (f : HomSplitHom D₁ D₂) (x y : A) : f (D₁.succ x y) = D₂.succ (f x) (f y) :=
  f.map_succ' x y

/-- Preservation of the total multiplication `x * y = x ≻ y + x ≺ y`. -/
theorem map_totalMul (f : HomSplitHom D₁ D₂) (x y : A) :
    f (D₁.totalMul x y) = D₂.totalMul (f x) (f y) := by
  simp only [HomSplitAlgebra.totalMul_apply, map_add, f.map_prec, f.map_succ]

/-- Identity morphism of a split Hom-algebra. -/
@[expose] def id (D : HomSplitAlgebra R A) : HomSplitHom D D where
  toHomModuleHom := HomModuleHom.id D.toHomModule
  map_prec' _ _ := rfl
  map_succ' _ _ := rfl

@[simp, grind =]
theorem id_apply (D : HomSplitAlgebra R A) (x : A) : HomSplitHom.id D x = x := rfl

/-- Composition of split Hom-algebra morphisms. -/
@[expose] def comp (g : HomSplitHom D₂ D₃) (f : HomSplitHom D₁ D₂) : HomSplitHom D₁ D₃ where
  toHomModuleHom := g.toHomModuleHom.comp f.toHomModuleHom
  map_prec' x y := by change g (f (D₁.prec x y)) = _; simp
  map_succ' x y := by change g (f (D₁.succ x y)) = _; simp

@[simp, grind =]
theorem comp_apply (g : HomSplitHom D₂ D₃) (f : HomSplitHom D₁ D₂) (x : A) :
    (g.comp f) x = g (f x) := rfl

end HomSplitHom

/-- Isomorphism of split Hom-algebras `D₁ ≃ D₂`. -/
@[ext]
structure HomSplitEquiv {R : Type u} [CommRing R]
    {A : Type v} [AddCommGroup A] [Module R A]
    {B : Type w} [AddCommGroup B] [Module R B]
    (D₁ : HomSplitAlgebra R A) (D₂ : HomSplitAlgebra R B) extends
    HomModuleEquiv D₁.toHomModule D₂.toHomModule where
  /-- Preservation of `prec`. -/
  map_prec' : ∀ x y : A, toLinearEquiv (D₁.prec x y) = D₂.prec (toLinearEquiv x) (toLinearEquiv y)
  /-- Preservation of `succ`. -/
  map_succ' : ∀ x y : A, toLinearEquiv (D₁.succ x y) = D₂.succ (toLinearEquiv x) (toLinearEquiv y)

namespace HomSplitEquiv

variable {R : Type u} [CommRing R]
  {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type w} [AddCommGroup B] [Module R B]
  {D₁ : HomSplitAlgebra R A} {D₂ : HomSplitAlgebra R B}

/-- Coercion of `HomSplitEquiv` to a function `A → B`. -/
instance : FunLike (HomSplitEquiv D₁ D₂) A B where
  coe e := e.toLinearEquiv
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂; congr
    exact HomModuleEquiv.ext (LinearEquiv.ext fun x ↦ congrFun h x)

@[simp, grind =]
theorem coe_toLinearEquiv (e : HomSplitEquiv D₁ D₂) (x : A) : e.toLinearEquiv x = e x := rfl

@[simp, grind =]
theorem map_twist (e : HomSplitEquiv D₁ D₂) (x : A) : e (D₁.twist x) = D₂.twist (e x) :=
  e.map_twist' x

@[simp, grind =]
theorem map_prec (e : HomSplitEquiv D₁ D₂) (x y : A) : e (D₁.prec x y) = D₂.prec (e x) (e y) :=
  e.map_prec' x y

@[simp, grind =]
theorem map_succ (e : HomSplitEquiv D₁ D₂) (x y : A) : e (D₁.succ x y) = D₂.succ (e x) (e y) :=
  e.map_succ' x y

/-- Underlying `HomSplitHom` of a `HomSplitEquiv`. -/
@[expose] def toHomSplitHom (e : HomSplitEquiv D₁ D₂) : HomSplitHom D₁ D₂ where
  toHomModuleHom := e.toHomModuleEquiv.toHomModuleHom
  map_prec' := e.map_prec'
  map_succ' := e.map_succ'

@[simp, grind =]
theorem toHomSplitHom_apply (e : HomSplitEquiv D₁ D₂) (x : A) : e.toHomSplitHom x = e x := rfl

/-- Inverse equivalence of `HomSplitEquiv`. -/
@[expose] def symm (e : HomSplitEquiv D₁ D₂) : HomSplitEquiv D₂ D₁ where
  toHomModuleEquiv := e.toHomModuleEquiv.symm
  map_prec' x y := e.toLinearEquiv.injective (by
    change e.toLinearEquiv (e.toLinearEquiv.symm (D₂.prec x y)) =
      e.toLinearEquiv (D₁.prec (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [e.toLinearEquiv.apply_symm_apply, e.map_prec', e.toLinearEquiv.apply_symm_apply,
      e.toLinearEquiv.apply_symm_apply])
  map_succ' x y := e.toLinearEquiv.injective (by
    change e.toLinearEquiv (e.toLinearEquiv.symm (D₂.succ x y)) =
      e.toLinearEquiv (D₁.succ (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [e.toLinearEquiv.apply_symm_apply, e.map_succ', e.toLinearEquiv.apply_symm_apply,
      e.toLinearEquiv.apply_symm_apply])

@[simp, grind =]
theorem symm_apply_apply (e : HomSplitEquiv D₁ D₂) (x : A) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

@[simp, grind =]
theorem apply_symm_apply (e : HomSplitEquiv D₁ D₂) (y : B) : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

@[simp]
theorem map_add (e : HomSplitEquiv D₁ D₂) (x y : A) : e (x + y) = e x + e y :=
  e.toLinearEquiv.map_add x y

@[simp]
theorem map_zero (e : HomSplitEquiv D₁ D₂) : e 0 = 0 :=
  e.toLinearEquiv.map_zero

@[simp]
theorem map_neg (e : HomSplitEquiv D₁ D₂) (x : A) : e (-x) = -e x :=
  e.toLinearEquiv.map_neg x

@[simp]
theorem map_sub (e : HomSplitEquiv D₁ D₂) (x y : A) : e (x - y) = e x - e y :=
  e.toLinearEquiv.map_sub x y

@[simp]
theorem map_smul (e : HomSplitEquiv D₁ D₂) (r : R) (x : A) : e (r • x) = r • e x :=
  e.toLinearEquiv.map_smul r x

/-- `IsMultiplicativeSplit` is preserved and reflected by `HomSplitEquiv`. -/
theorem isMultiplicativeSplit_iff (e : HomSplitEquiv D₁ D₂) :
    D₁.IsMultiplicativeSplit ↔ D₂.IsMultiplicativeSplit := by
  constructor
  · intro h
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · apply e.symm.toLinearEquiv.injective
      simpa [e.symm.map_twist, e.symm.map_prec] using h.map_prec (e.symm x) (e.symm y)
    · apply e.symm.toLinearEquiv.injective
      simpa [e.symm.map_twist, e.symm.map_succ] using h.map_succ (e.symm x) (e.symm y)
  · intro h
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · apply e.toLinearEquiv.injective
      simpa [e.map_twist, e.map_prec] using h.map_prec (e x) (e y)
    · apply e.toLinearEquiv.injective
      simpa [e.map_twist, e.map_succ] using h.map_succ (e x) (e y)

/-- `IsWeakHomRhizaform` is preserved and reflected by `HomSplitEquiv`. -/
theorem isWeakHomRhizaform_iff (e : HomSplitEquiv D₁ D₂) :
    D₁.IsWeakHomRhizaform ↔ D₂.IsWeakHomRhizaform := by
  constructor
  · intro h
    refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
    · apply e.symm.toLinearEquiv.injective
      simpa [e.symm.map_twist, e.symm.map_succ, e.symm.map_prec] using
        h.total_succ (e.symm x) (e.symm y) (e.symm z)
    · apply e.symm.toLinearEquiv.injective
      simpa [e.symm.map_twist, e.symm.map_succ, e.symm.map_prec] using
        h.prec_total (e.symm x) (e.symm y) (e.symm z)
    · apply e.symm.toLinearEquiv.injective
      simpa [e.symm.map_twist, e.symm.map_succ, e.symm.map_prec] using
        h.succ_prec (e.symm x) (e.symm y) (e.symm z)
  · intro h
    refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
    · apply e.toLinearEquiv.injective
      simpa [e.map_twist, e.map_succ, e.map_prec] using h.total_succ (e x) (e y) (e z)
    · apply e.toLinearEquiv.injective
      simpa [e.map_twist, e.map_succ, e.map_prec] using h.prec_total (e x) (e y) (e z)
    · apply e.toLinearEquiv.injective
      simpa [e.map_twist, e.map_succ, e.map_prec] using h.succ_prec (e x) (e y) (e z)

/-- `IsHomRhizaform` is preserved and reflected by `HomSplitEquiv`. -/
theorem isHomRhizaform_iff (e : HomSplitEquiv D₁ D₂) :
    D₁.IsHomRhizaform ↔ D₂.IsHomRhizaform := by
  simp only [HomSplitAlgebra.isHomRhizaform_iff, e.isMultiplicativeSplit_iff,
    e.isWeakHomRhizaform_iff]

end HomSplitEquiv

end HomSplit

/-! ### 3. Main Structural Theorem of Section 2 and Counterexample to `x ≻ y - y ≺ x` -/

section Section2Theorem

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

namespace HomSplitAlgebra

/-- **(i)** The associated total algebra `(A, *, α)` with `x * y = x ≻ y + x ≺ y` of a
(weak) Hom-rhizaform algebra is Hom-anti-associative. -/
instance (priority := 100) isHomAntiAssociative_totalMagma (D : HomSplitAlgebra R A)
    [D.IsWeakHomRhizaform] : D.totalMagma.IsHomAntiAssociative where
  twist_mul_assoc x y z := by
    simp only [totalMagma_mul, totalMagma_twist, map_add, LinearMap.add_apply]
    have h1 : D.succ (D.succ x y) (D.twist z) + D.succ (D.prec x y) (D.twist z) +
        D.succ (D.twist x) (D.succ y z) = 0 := by
      have h := HomSplitAlgebra.IsWeakHomRhizaform.total_succ (D := D) x y z
      rw [map_add, LinearMap.add_apply] at h
      rw [h, neg_add_cancel]
    have h2 : D.prec (D.prec x y) (D.twist z) + D.prec (D.twist x) (D.succ y z) +
        D.prec (D.twist x) (D.prec y z) = 0 := by
      have h := HomSplitAlgebra.IsWeakHomRhizaform.prec_total (D := D) x y z
      rw [map_add] at h
      rw [add_assoc, h, add_neg_cancel]
    have h3 : D.prec (D.succ x y) (D.twist z) + D.succ (D.twist x) (D.prec y z) = 0 := by
      rw [HomSplitAlgebra.IsWeakHomRhizaform.succ_prec (D := D) x y z, add_neg_cancel]
    apply eq_neg_of_add_eq_zero_left
    calc
      _ = (D.succ (D.succ x y) (D.twist z) + D.succ (D.prec x y) (D.twist z) +
            D.succ (D.twist x) (D.succ y z)) +
          (D.prec (D.prec x y) (D.twist z) + D.prec (D.twist x) (D.succ y z) +
            D.prec (D.twist x) (D.prec y z)) +
          (D.prec (D.succ x y) (D.twist z) + D.succ (D.twist x) (D.prec y z)) := by abel
      _ = 0 := by rw [h1, h2, h3, add_zero, add_zero]

/-- For a multiplicative Hom-rhizaform algebra `D`, the bundled total `HomAlgebra` is
Hom-anti-associative. -/
theorem isHomAntiAssociative_totalHomAlgebra (D : HomSplitAlgebra R A) [D.IsHomRhizaform] :
    (HomMagma.ofHomAlgebra D.totalHomAlgebra).IsHomAntiAssociative :=
  ⟨fun x y z ↦ (D.isHomAntiAssociative_totalMagma).twist_mul_assoc x y z⟩

/-- The associated product `x ∘ y = x ≻ y + y ≺ x` (correcting the sign typo `x ≻ y - y ≺ x`)
defining the Hom-pre-Jacobi-Jordan magma of `D`. -/
@[expose] def preJJMagma (D : HomSplitAlgebra R A) : HomMagma R A where
  toHomModule := D.toHomModule
  mul :=
    { toFun := fun x ↦
        { toFun := fun y ↦ D.succ x y + D.prec y x
          map_add' := fun y₁ y₂ ↦ by simp only [map_add, LinearMap.add_apply]; abel
          map_smul' := fun r y ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add]; rfl }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; abel
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
        simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_add]; rfl }

/-- Twisting map of `preJJMagma`. -/
@[simp, grind =]
theorem preJJMagma_twist (D : HomSplitAlgebra R A) (x : A) :
    D.preJJMagma.twist x = D.twist x := rfl

/-- Evaluation of `preJJMagma`: `x ∘ y = x ≻ y + y ≺ x`. -/
@[simp, grind =]
theorem preJJMagma_mul (D : HomSplitAlgebra R A) (x y : A) :
    D.preJJMagma.mul x y = D.succ x y + D.prec y x := rfl

/-- **(ii)** With `x ∘ y = x ≻ y + y ≺ x`, `(A, ∘, α)` is a Hom-pre-Jacobi-Jordan algebra. -/
instance (priority := 100) isHomPreJacobiJordan_preJJMagma (D : HomSplitAlgebra R A)
    [D.IsWeakHomRhizaform] : D.preJJMagma.IsHomPreJacobiJordan where
  pre_jacobi_jordan x y z := by
    simp only [preJJMagma_mul, preJJMagma_twist, map_add, LinearMap.add_apply]
    have h1 : D.succ (D.succ x y) (D.twist z) + D.succ (D.prec x y) (D.twist z) +
        D.succ (D.twist x) (D.succ y z) = 0 := by
      have h := HomSplitAlgebra.IsWeakHomRhizaform.total_succ (D := D) x y z
      rw [map_add, LinearMap.add_apply] at h
      rw [h, neg_add_cancel]
    have h2 : D.succ (D.succ y x) (D.twist z) + D.succ (D.prec y x) (D.twist z) +
        D.succ (D.twist y) (D.succ x z) = 0 := by
      have h := HomSplitAlgebra.IsWeakHomRhizaform.total_succ (D := D) y x z
      rw [map_add, LinearMap.add_apply] at h
      rw [h, neg_add_cancel]
    have h3 : D.prec (D.twist z) (D.succ y x) + D.prec (D.twist z) (D.prec y x) +
        D.prec (D.prec z y) (D.twist x) = 0 := by
      have h := HomSplitAlgebra.IsWeakHomRhizaform.prec_total (D := D) z y x
      rw [map_add] at h
      rw [h, neg_add_cancel]
    have h4 : D.prec (D.twist z) (D.succ x y) + D.prec (D.twist z) (D.prec x y) +
        D.prec (D.prec z x) (D.twist y) = 0 := by
      have h := HomSplitAlgebra.IsWeakHomRhizaform.prec_total (D := D) z x y
      rw [map_add] at h
      rw [h, neg_add_cancel]
    have h5 : D.succ (D.twist x) (D.prec z y) + D.prec (D.succ x z) (D.twist y) = 0 := by
      rw [HomSplitAlgebra.IsWeakHomRhizaform.succ_prec (D := D) x z y, neg_add_cancel]
    have h6 : D.succ (D.twist y) (D.prec z x) + D.prec (D.succ y z) (D.twist x) = 0 := by
      rw [HomSplitAlgebra.IsWeakHomRhizaform.succ_prec (D := D) y z x, neg_add_cancel]
    calc
      _ = (D.succ (D.succ x y) (D.twist z) + D.succ (D.prec x y) (D.twist z) +
            D.succ (D.twist x) (D.succ y z)) +
          (D.succ (D.succ y x) (D.twist z) + D.succ (D.prec y x) (D.twist z) +
            D.succ (D.twist y) (D.succ x z)) +
          (D.prec (D.twist z) (D.succ y x) + D.prec (D.twist z) (D.prec y x) +
            D.prec (D.prec z y) (D.twist x)) +
          (D.prec (D.twist z) (D.succ x y) + D.prec (D.twist z) (D.prec x y) +
            D.prec (D.prec z x) (D.twist y)) +
          (D.succ (D.twist x) (D.prec z y) + D.prec (D.succ x z) (D.twist y)) +
          (D.succ (D.twist y) (D.prec z x) + D.prec (D.succ y z) (D.twist x)) := by abel
      _ = 0 := by rw [h1, h2, h3, h4, h5, h6]; simp only [add_zero]

/-- **(iii)** Both `(A, *, α)` and `(A, ∘, α)` share the same sub-adjacent Hom-Jacobi-Jordan
algebra: `x ∘ y + y ∘ x = x * y + y * x`. -/
theorem subAdjacentMagma_preJJMagma (D : HomSplitAlgebra R A) :
    D.preJJMagma.subAdjacentMagma = D.totalMagma.subAdjacentMagma := by
  ext x
  · rfl
  · simp only [HomMagma.subAdjacentMagma_mul, D.preJJMagma_mul, D.totalMagma_mul]
    abel

end HomSplitAlgebra

/-- The 4-dimensional untwisted rhizaform `ℚ`-algebra (`e₀ ≻ e₀ = e₁`, `e₀ ≺ e₀ = e₂`,
`e₁ ≻ e₀ = e₃`, `e₀ ≻ e₁ = -e₃`, `e₀ ≺ e₁ = e₃`, `e₂ ≺ e₀ = -e₃`, `α = id`), used to witness
counterexamples for `x ≻ y - y ≺ x` and `ad_z`. -/
@[expose] def fourDimWitness : HomSplitAlgebra ℚ (Fin 4 → ℚ) where
  twist := LinearMap.id
  prec :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ![0, 0, x 0 * y 0, x 0 * y 1 - x 2 * y 0]
          map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun r y ↦ by ext i; fin_cases i <;> simp <;> ring }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring }
  succ :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ![0, x 0 * y 0, 0, x 1 * y 0 - x 0 * y 1]
          map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun r y ↦ by ext i; fin_cases i <;> simp <;> ring }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- `fourDimWitness` is a genuine multiplicative Hom-rhizaform algebra over `ℚ`. -/
instance instIsHomRhizaform_fourDimWitness : fourDimWitness.IsHomRhizaform where
  map_prec _ _ := rfl
  map_succ _ _ := rfl
  total_succ x y z := by
    ext i
    fin_cases i <;> first | (simp [fourDimWitness]; done) | (simp [fourDimWitness]; ring)
  prec_total x y z := by
    ext i
    fin_cases i <;> first | (simp [fourDimWitness]; done) | (simp [fourDimWitness]; ring)
  succ_prec x y z := by
    ext i
    fin_cases i <;> simp [fourDimWitness]

/-- Counterexample to the signed formula `x ∘ y = x ≻ y - y ≺ x` from the paper statement: on the
4-dimensional rhizaform `ℚ`-algebra `fourDimWitness`, `x ∘ y = x ≻ y - y ≺ x` fails the
Hom-pre-Jacobi-Jordan identity on `e₀`. -/
theorem not_isHomPreJacobiJordan_minusVariant :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℚ A) (D : HomSplitAlgebra ℚ A),
      D.IsHomRhizaform ∧
      ¬ (HomMagma.IsHomPreJacobiJordan
          { toHomModule := D.toHomModule
            mul :=
              { toFun := fun x ↦
                  { toFun := fun y ↦ D.succ x y - D.prec y x
                    map_add' := fun y₁ y₂ ↦ by
                      simp only [map_add, LinearMap.add_apply]; abel
                    map_smul' := fun r y ↦ by
                      simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_sub] }
                map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
                  simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; abel
                map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
                  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
                    RingHom.id_apply, map_smul, smul_sub] } }) := by
  refine ⟨Fin 4 → ℚ, inferInstance, inferInstance, fourDimWitness,
    instIsHomRhizaform_fourDimWitness, fun h ↦ ?_⟩
  have h0 := h.pre_jacobi_jordan ![1, 0, 0, 0] ![1, 0, 0, 0] ![1, 0, 0, 0]
  have h3 := congrFun h0 3
  simp [fourDimWitness] at h3

end Section2Theorem

/-! ### 4. Derivations and Counterexample to `ad_z(x) = z ≺ x - x ≻ z` -/

section Derivations

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- An `R`-linear map `f : A →ₗ[R] A` is an *`α`-derivation* of a split Hom-algebra
`(A, ≺, ≻, α)` if `f(x ≺ y) = f(x) ≺ α(y) + α(x) ≺ f(y)` and
`f(x ≻ y) = f(x) ≻ α(y) + α(x) ≻ f(y)` for all `x, y`. -/
@[expose] def IsAlphaDerivation (D : HomSplitAlgebra R A) (f : A →ₗ[R] A) : Prop :=
  (∀ x y : A, f (D.prec x y) = D.prec (f x) (D.twist y) + D.prec (D.twist x) (f y)) ∧
  (∀ x y : A, f (D.succ x y) = D.succ (f x) (D.twist y) + D.succ (D.twist x) (f y))

/-- Characterization of `IsAlphaDerivation`. -/
@[simp, grind =]
theorem isAlphaDerivation_iff (D : HomSplitAlgebra R A) (f : A →ₗ[R] A) :
    IsAlphaDerivation D f ↔
      (∀ x y : A, f (D.prec x y) = D.prec (f x) (D.twist y) + D.prec (D.twist x) (f y)) ∧
      (∀ x y : A, f (D.succ x y) = D.succ (f x) (D.twist y) + D.succ (D.twist x) (f y)) := by
  cases D
  exact Iff.rfl

/-- The candidate inner map `ad_z(x) = z ≺ x - x ≻ z` of a split Hom-algebra. -/
@[expose] def adDiff (D : HomSplitAlgebra R A) (z : A) : A →ₗ[R] A where
  toFun x := D.prec z x - D.succ x z
  map_add' x y := by simp only [map_add, LinearMap.add_apply]; abel
  map_smul' r x := by simp only [map_smul, LinearMap.smul_apply, smul_sub]; rfl

@[simp, grind =]
theorem adDiff_apply (D : HomSplitAlgebra R A) (z x : A) :
    adDiff D z x = D.prec z x - D.succ x z := rfl

/-- Exact characterization of when `adDiff D z` is an `α`-derivation of `D`. -/
theorem isAlphaDerivation_adDiff_iff (D : HomSplitAlgebra R A) (z : A) :
    IsAlphaDerivation D (adDiff D z) ↔
      (∀ x y : A, D.prec z (D.prec x y) - D.succ (D.prec x y) z =
        D.prec (D.prec z x - D.succ x z) (D.twist y) +
          D.prec (D.twist x) (D.prec z y - D.succ y z)) ∧
      (∀ x y : A, D.prec z (D.succ x y) - D.succ (D.succ x y) z =
        D.succ (D.prec z x - D.succ x z) (D.twist y) +
          D.succ (D.twist x) (D.prec z y - D.succ y z)) := by
  cases D
  exact Iff.rfl

/-- On any 2-nilpotent Hom-rhizaform algebra with `α = id` (i.e. all 3-fold products vanish),
`adDiff D z` is trivially an `α`-derivation. -/
theorem isAlphaDerivation_adDiff_of_vanish_triple (D : HomSplitAlgebra R A)
    (htw : D.twist = LinearMap.id)
    (hvan : ∀ x y w : A,
      D.prec x (D.prec y w) = 0 ∧ D.prec (D.prec x y) w = 0 ∧
      D.prec x (D.succ y w) = 0 ∧ D.prec (D.succ x y) w = 0 ∧
      D.succ x (D.prec y w) = 0 ∧ D.succ (D.prec x y) w = 0 ∧
      D.succ x (D.succ y w) = 0 ∧ D.succ (D.succ x y) w = 0)
    (z : A) : IsAlphaDerivation D (adDiff D z) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩ <;>
  · simp only [adDiff_apply, htw, LinearMap.id_apply, map_sub, LinearMap.sub_apply]
    simp only [(hvan _ _ _).1, (hvan _ _ _).2.1, (hvan _ _ _).2.2.1, (hvan _ _ _).2.2.2.1,
      (hvan _ _ _).2.2.2.2.1, (hvan _ _ _).2.2.2.2.2.1, (hvan _ _ _).2.2.2.2.2.2.1,
      (hvan _ _ _).2.2.2.2.2.2.2, sub_zero, add_zero]

/-- Counterexample showing that `ad_z(x) = z ≺ x - x ≻ z` is not in general an `α`-derivation of
a Hom-rhizaform algebra: on `fourDimWitness` (`α = id`), `adDiff` for `z = e₀` fails the
`α`-derivation identity for `≺` on `(e₀, e₀)`. -/
theorem not_isAlphaDerivation_adDiff :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℚ A) (D : HomSplitAlgebra ℚ A) (z : A),
      D.IsHomRhizaform ∧ ¬ IsAlphaDerivation D (adDiff D z) := by
  refine ⟨Fin 4 → ℚ, inferInstance, inferInstance, fourDimWitness, ![1, 0, 0, 0],
    instIsHomRhizaform_fourDimWitness, fun h ↦ ?_⟩
  have heq := h.1 ![1, 0, 0, 0] ![1, 0, 0, 0]
  have h3 := congrFun heq 3
  simp [fourDimWitness, adDiff] at h3
  norm_num at h3

/-- An `R`-linear map `f : A →ₗ[R] A` is an *`α`-derivation* of a Hom-magma `(A, *, α)` if
`f(x * y) = f(x) * α(y) + α(x) * f(y)` for all `x, y`. -/
@[expose] def IsAlphaDerivationMagma (H : HomMagma R A) (f : A →ₗ[R] A) : Prop :=
  ∀ x y : A, f (H.mul x y) = H.mul (f x) (H.twist y) + H.mul (H.twist x) (f y)

/-- Every `α`-derivation of a split Hom-algebra is an `α`-derivation of `D.totalMagma`. -/
theorem IsAlphaDerivation.toTotalMagma {D : HomSplitAlgebra R A} {f : A →ₗ[R] A}
    (hf : IsAlphaDerivation D f) : IsAlphaDerivationMagma D.totalMagma f := by
  intro x y
  simp only [HomSplitAlgebra.totalMagma_mul, HomSplitAlgebra.totalMagma_twist, map_add,
    hf.1 x y, hf.2 x y]
  abel

/-- The commutator-type candidate inner map `ad_z(x) = z * x - x * z` on a split Hom-algebra. -/
@[expose] def adTotal (D : HomSplitAlgebra R A) (z : A) : A →ₗ[R] A where
  toFun x := D.totalMul z x - D.totalMul x z
  map_add' x y := by simp only [map_add, LinearMap.add_apply]; abel
  map_smul' r x := by simp only [map_smul, LinearMap.smul_apply, smul_sub]; rfl

@[simp, grind =]
theorem adTotal_apply (D : HomSplitAlgebra R A) (z x : A) :
    adTotal D z x = D.totalMul z x - D.totalMul x z := rfl

/-- Counterexample showing that `ad_z(x) = z * x - x * z` (and likewise `z ≻ x - x ≻ z`) is not
in general an `α`-derivation of a Hom-rhizaform algebra or of its total Hom-anti-associative
algebra: on the 3-dimensional untwisted rhizaform `ℚ`-algebra `e₀ ≻ e₀ = e₁`, `e₁ ≻ e₀ = e₂`,
`e₀ ≻ e₁ = -e₂` (`≺ = 0`, `α = id`), `adTotal D e₀` fails the derivation rule on `(e₀, e₀)`. -/
theorem not_isAlphaDerivation_adTotal :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℚ A) (D : HomSplitAlgebra ℚ A) (z : A),
      D.IsHomRhizaform ∧ ¬ IsAlphaDerivation D (adTotal D z) ∧
        ¬ IsAlphaDerivationMagma D.totalMagma (adTotal D z) := by
  let D : HomSplitAlgebra ℚ (Fin 3 → ℚ) :=
    { twist := LinearMap.id
      prec := 0
      succ :=
        { toFun := fun x ↦
            { toFun := fun y ↦ ![0, x 0 * y 0, x 1 * y 0 - x 0 * y 1]
              map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring
              map_smul' := fun r y ↦ by ext i; fin_cases i <;> simp <;> ring }
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring } }
  have hD : D.IsHomRhizaform :=
    { map_prec := fun _ _ ↦ rfl
      map_succ := fun _ _ ↦ rfl
      total_succ := fun x y z ↦ by
        ext i
        fin_cases i <;> first | (simp [D]; done) | (simp [D]; ring)
      prec_total := fun _ _ _ ↦ by simp [D]
      succ_prec := fun _ _ _ ↦ by simp [D] }
  refine ⟨Fin 3 → ℚ, inferInstance, inferInstance, D, ![1, 0, 0], hD, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm := (IsAlphaDerivation.toTotalMagma h) ![1, 0, 0] ![1, 0, 0]
    have h2 := congrFun hm 2
    simp [D, adTotal] at h2
    norm_num at h2
  · have hm := h ![1, 0, 0] ![1, 0, 0]
    have h2 := congrFun hm 2
    simp [D, adTotal] at h2
    norm_num at h2

/-- Counterexample showing that the proof-text variant `ad_z(x) = z ≻ x - x ≺ z` also fails
in general to be an `α`-derivation of a Hom-rhizaform algebra (`fourDimWitness`, `z = e₀`). -/
theorem not_isAlphaDerivation_adSuccPrec :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℚ A) (D : HomSplitAlgebra ℚ A) (z : A),
      D.IsHomRhizaform ∧
      ¬ IsAlphaDerivation D
          { toFun := fun x ↦ D.succ z x - D.prec x z
            map_add' := fun x₁ x₂ ↦ by simp only [map_add, LinearMap.add_apply]; abel
            map_smul' := fun r x ↦ by
              simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_sub] } := by
  refine ⟨Fin 4 → ℚ, inferInstance, inferInstance, fourDimWitness, ![1, 0, 0, 0],
    instIsHomRhizaform_fourDimWitness, fun h ↦ ?_⟩
  have heq := h.1 ![1, 0, 0, 0] ![1, 0, 0, 0]
  have h3 := congrFun heq 3
  simp [fourDimWitness] at h3

end Derivations

/-! ### 5. Hom-Anti-Associative Bimodules, Dual Counterexample, and Characterization -/

section Bimodules

variable {R : Type u} [CommRing R]
  {A : Type v} [AddCommGroup A] [Module R A]
  {V : Type w} [AddCommGroup V] [Module R V]

/-- A bimodule action `(V, l, r, β)` (`HomAlgebra.BimoduleAction H M`) over a multiplicative
Hom-anti-associative algebra `H = (A, *, α)` is a *Hom-anti-associative bimodule* if:
1. `l(α(a))(l(b)(m)) = -l(a * b)(β(m))`
2. `r(α(b))(r(a)(m)) = -r(a * b)(β(m))`
3. `l(α(a))(r(b)(m)) = -r(α(b))(l(a)(m))`.
Equivariance `β(l(a)(m)) = l(α(a))(β(m))` and `β(r(a)(m)) = r(α(a))(β(m))` are already built into
`HomAlgebra.LeftAction` and `HomAlgebra.RightAction`. -/
class IsHomAntiAssocBimodule {H : HomAlgebra R A} {M : HomModule R V}
    (B : HomAlgebra.BimoduleAction H M) : Prop where
  /-- Left-left bimodule anti-associativity: `l(α(a))(l(b)(m)) = -l(a * b)(β(m))`. -/
  left_left : ∀ (a b : A) (m : V),
    B.left.act (H.twist a) (B.left.act b m) = -B.left.act (H.mul a b) (M.twist m)
  /-- Right-right bimodule anti-associativity: `r(α(b))(r(a)(m)) = -r(a * b)(β(m))`. -/
  right_right : ∀ (a b : A) (m : V),
    B.right.act (B.right.act m a) (H.twist b) = -B.right.act (M.twist m) (H.mul a b)
  /-- Left-right bimodule anti-commutation: `l(α(a))(r(b)(m)) = -r(α(b))(l(a)(m))`. -/
  left_right : ∀ (a b : A) (m : V),
    B.left.act (H.twist a) (B.right.act m b) = -B.right.act (B.left.act a m) (H.twist b)

/-- Characterization of `IsHomAntiAssocBimodule`. -/
@[simp, grind =]
theorem isHomAntiAssocBimodule_iff {H : HomAlgebra R A} {M : HomModule R V}
    (B : HomAlgebra.BimoduleAction H M) :
    IsHomAntiAssocBimodule B ↔
      (∀ (a b : A) (m : V),
        B.left.act (H.twist a) (B.left.act b m) = -B.left.act (H.mul a b) (M.twist m)) ∧
      (∀ (a b : A) (m : V),
        B.right.act (B.right.act m a) (H.twist b) = -B.right.act (M.twist m) (H.mul a b)) ∧
      (∀ (a b : A) (m : V),
        B.left.act (H.twist a) (B.right.act m b) = -B.right.act (B.left.act a m) (H.twist b)) :=
  ⟨fun h ↦ ⟨h.left_left, h.right_right, h.left_right⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Every multiplicative Hom-anti-associative algebra is a bimodule over itself via
`HomAlgebra.BimoduleAction.regular H`. -/
instance isHomAntiAssocBimodule_regular (H : HomAlgebra R A)
    [(HomMagma.ofHomAlgebra H).IsHomAntiAssociative] :
    IsHomAntiAssocBimodule (HomAlgebra.BimoduleAction.regular H) where
  left_left a b m :=
    (HomMagma.ofHomAlgebra H).isHomAntiAssociative_iff.mp inferInstance a b m
  right_right a b m := by
    have h := (HomMagma.ofHomAlgebra H).isHomAntiAssociative_iff.mp inferInstance m a b
    simp only [HomAlgebra.BimoduleAction.regular_right_act]
    simp only [HomMagma.ofHomAlgebra_mul, HomMagma.ofHomAlgebra_twist] at h
    rw [h, neg_neg]
  left_right a b m :=
    (HomMagma.ofHomAlgebra H).isHomAntiAssociative_iff.mp inferInstance a m b

/-- Dual Hom-module `(V*, β*)` where `(β* u*)(v) = u*(β v)`. -/
@[expose] def dualHomModule (M : HomModule R V) : HomModule R (Module.Dual R V) where
  twist := M.twist.dualMap

@[simp, grind =]
theorem dualHomModule_twist (M : HomModule R V) (u : Module.Dual R V) (v : V) :
    (dualHomModule M).twist u v = u (M.twist v) := rfl

/-- Left dual action `l_dual(a)(u*) = r*(a)(u*)` defined by `v ↦ u*(r(v)(a))`, whenever
`α ∘ α = id` (with `β` arbitrary). -/
@[expose] def dualLeftAction {H : HomAlgebra R A} {M : HomModule R V}
    (B : HomAlgebra.BimoduleAction H M) (hA : H.twist.comp H.twist = LinearMap.id) :
    HomAlgebra.LeftAction H (dualHomModule M) where
  act :=
    { toFun := fun a ↦ (B.right.act.flip a).dualMap
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ by
        simp [map_add]
      map_smul' := fun r a ↦ LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ by
        simp [map_smul] }
  map_twist' a u := LinearMap.ext fun v ↦ by
    have ha : H.twist (H.twist a) = a := LinearMap.congr_fun hA a
    simp only [dualHomModule_twist, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.dualMap_apply,
      LinearMap.flip_apply, B.right.map_twist, ha]

/-- Right dual action `r_dual(a)(u*) = l*(a)(u*)` defined by `v ↦ u*(l(a)(v))`, whenever
`α ∘ α = id` (with `β` arbitrary). -/
@[expose] def dualRightAction {H : HomAlgebra R A} {M : HomModule R V}
    (B : HomAlgebra.BimoduleAction H M) (hA : H.twist.comp H.twist = LinearMap.id) :
    HomAlgebra.RightAction H (dualHomModule M) where
  act :=
    { toFun := fun u ↦
        { toFun := fun a ↦ (B.left.act a).dualMap u
          map_add' := fun a₁ a₂ ↦ LinearMap.ext fun v ↦ by simp [map_add]
          map_smul' := fun r a ↦ LinearMap.ext fun v ↦ by simp [map_smul] }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun a ↦ LinearMap.ext fun v ↦ by simp
      map_smul' := fun r u ↦ LinearMap.ext fun a ↦ LinearMap.ext fun v ↦ by simp }
  map_twist' u a := LinearMap.ext fun v ↦ by
    have ha : H.twist (H.twist a) = a := LinearMap.congr_fun hA a
    simp only [dualHomModule_twist, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.dualMap_apply,
      B.left.map_twist, ha]

/-- Dual bimodule `(V*, r*, l*, β*)` whenever `α ∘ α = id` (with `β` arbitrary). -/
@[expose] def dualBimodule {H : HomAlgebra R A} {M : HomModule R V}
    (B : HomAlgebra.BimoduleAction H M) (hA : H.twist.comp H.twist = LinearMap.id) :
    HomAlgebra.BimoduleAction H (dualHomModule M) where
  left := dualLeftAction B hA
  right := dualRightAction B hA

@[simp, grind =]
theorem dualBimodule_left_apply {H : HomAlgebra R A} {M : HomModule R V}
    (B : HomAlgebra.BimoduleAction H M) (hA : H.twist.comp H.twist = LinearMap.id)
    (a : A) (u : Module.Dual R V) (v : V) :
    (dualBimodule B hA).left.act a u v = u (B.right.act v a) := rfl

@[simp, grind =]
theorem dualBimodule_right_apply {H : HomAlgebra R A} {M : HomModule R V}
    (B : HomAlgebra.BimoduleAction H M) (hA : H.twist.comp H.twist = LinearMap.id)
    (u : Module.Dual R V) (a : A) (v : V) :
    (dualBimodule B hA).right.act u a v = u (B.left.act a v) := rfl

/-- Repaired dual bimodule theorem: whenever `α ∘ α = id_A` (with `β : V →ₗ[R] V` arbitrary),
`(V*, r*, l*, β*)` is a Hom-anti-associative bimodule over `(A, *, α)`. -/
theorem isHomAntiAssocBimodule_dual {H : HomAlgebra R A} {M : HomModule R V}
    (B : HomAlgebra.BimoduleAction H M) [IsHomAntiAssocBimodule B]
    (hA : H.twist.comp H.twist = LinearMap.id) :
    IsHomAntiAssocBimodule (dualBimodule B hA) where
  left_left a b u := LinearMap.ext fun v ↦ by
    have hb : H.twist (H.twist b) = b := LinearMap.congr_fun hA b
    have h := IsHomAntiAssocBimodule.right_right (B := B) (H.twist a) (H.twist b) v
    rw [hb, ← H.map_mul, ← B.right.map_twist] at h
    simp only [dualBimodule_left_apply, dualHomModule_twist, LinearMap.neg_apply]
    rw [h, map_neg]
  right_right a b u := LinearMap.ext fun v ↦ by
    have ha : H.twist (H.twist a) = a := LinearMap.congr_fun hA a
    have h := IsHomAntiAssocBimodule.left_left (B := B) (H.twist a) (H.twist b) v
    rw [ha, ← H.map_mul, ← B.left.map_twist] at h
    simp only [dualBimodule_right_apply, dualHomModule_twist, LinearMap.neg_apply]
    rw [h, map_neg]
  left_right a b u := LinearMap.ext fun v ↦ by
    have ha : H.twist (H.twist a) = a := LinearMap.congr_fun hA a
    have hb : H.twist (H.twist b) = b := LinearMap.congr_fun hA b
    have h := IsHomAntiAssocBimodule.left_right (B := B) (H.twist b) (H.twist a) v
    rw [ha, hb] at h
    simp only [dualBimodule_left_apply, dualBimodule_right_apply, LinearMap.neg_apply]
    rw [h, map_neg]

/-- Non-vacuity witness for `isHomAntiAssocBimodule_dual` with a non-identity involutive algebra
twist (`α ≠ id`, `α ∘ α = id`), a non-involutive module twist (`β ≠ id`, `β ∘ β ≠ id`), and
non-zero algebra multiplication and bimodule actions. -/
theorem isHomAntiAssocBimodule_dual_witness :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℚ A) (H : HomAlgebra ℚ A)
      (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (M : HomModule ℚ V)
      (B : HomAlgebra.BimoduleAction H M) (hA : H.twist.comp H.twist = LinearMap.id),
      H.twist ≠ LinearMap.id ∧ M.twist ≠ LinearMap.id ∧ M.twist.comp M.twist ≠ LinearMap.id ∧
        H.mul ≠ 0 ∧ B.left.act ≠ 0 ∧ B.right.act ≠ 0 ∧
        IsHomAntiAssocBimodule B ∧ IsHomAntiAssocBimodule (dualBimodule B hA) := by
  let H : HomAlgebra ℚ (Fin 2 → ℚ) :=
    { twist :=
        { toFun := fun x ↦ ![-x 0, x 1]
          map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring
          map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
      mul :=
        { toFun := fun x ↦
            { toFun := fun y ↦ ![0, x 0 * y 0]
              map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring
              map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext i; fin_cases i <;> simp; ring
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext i; fin_cases i <;> simp; ring }
      map_mul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  let M : HomModule ℚ (Fin 3 → ℚ) :=
    { twist :=
        { toFun := fun v ↦ ![v 0, -v 1, 2 * v 2]
          map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring } }
  let B : HomAlgebra.BimoduleAction H M :=
    { left :=
        { act :=
            { toFun := fun x ↦
                { toFun := fun v ↦ ![0, x 0 * v 0, 0]
                  map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring
                  map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring }
              map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext i; fin_cases i <;> simp; ring
              map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
                ext i; fin_cases i <;> simp; ring }
          map_twist' := fun _ _ ↦ by ext i; fin_cases i <;> simp [H, M] }
      right :=
        { act :=
            { toFun := fun v ↦
                { toFun := fun x ↦ ![0, -v 0 * x 0, 0]
                  map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring
                  map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring }
              map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext i; fin_cases i <;> simp; ring
              map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
                ext i; fin_cases i <;> simp; ring }
          map_twist' := fun _ _ ↦ by ext i; fin_cases i <;> simp [H, M] } }
  have hA : H.twist.comp H.twist = LinearMap.id := LinearMap.ext fun _ ↦ by
    ext i; fin_cases i <;> simp [H]
  have hB : IsHomAntiAssocBimodule B :=
    { left_left := fun _ _ _ ↦ by ext i; fin_cases i <;> simp [H, M, B]
      right_right := fun _ _ _ ↦ by ext i; fin_cases i <;> simp [H, M, B]
      left_right := fun _ _ _ ↦ by ext i; fin_cases i <;> simp [H, B] }
  refine ⟨Fin 2 → ℚ, inferInstance, inferInstance, H, Fin 3 → ℚ, inferInstance, inferInstance,
    M, B, hA, ?_, ?_, ?_, ?_, ?_, ?_, hB, isHomAntiAssocBimodule_dual B hA⟩
  · intro h
    have hv := congrFun (LinearMap.congr_fun h ![1, 0]) 0; simp [H] at hv; norm_num at hv
  · intro h
    have hv := congrFun (LinearMap.congr_fun h ![0, 0, 1]) 2; simp [M] at hv
  · intro h
    have hv := congrFun (LinearMap.congr_fun h ![0, 0, 1]) 2; simp [M] at hv; norm_num at hv
  · intro h
    have hv := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h ![1, 0]) ![1, 0]) 1
    simp [H] at hv
  · intro h
    have hv := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h ![1, 0]) ![1, 0, 0]) 1
    simp [B] at hv
  · intro h
    have hv := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h ![1, 0, 0]) ![1, 0]) 1
    simp [B] at hv

/-- Left dual action `l_dual(a)(u*) = r*(a)(u*)` defined by `v ↦ u*(r(v)(a))`, when `α = id` and
`β = id`. -/
@[expose] def dualUntwistedLeftAction {H : HomAlgebra R A} {M : HomModule R V}
    (B : HomAlgebra.BimoduleAction H M) (hA : H.twist = LinearMap.id)
    (_ : M.twist = LinearMap.id) : HomAlgebra.LeftAction H (dualHomModule M) :=
  dualLeftAction B (by rw [hA, LinearMap.id_comp])

/-- Right dual action `r_dual(a)(u*) = l*(a)(u*)` defined by `v ↦ u*(l(a)(v))`, when `α = id` and
`β = id`. -/
@[expose] def dualUntwistedRightAction {H : HomAlgebra R A} {M : HomModule R V}
    (B : HomAlgebra.BimoduleAction H M) (hA : H.twist = LinearMap.id)
    (_ : M.twist = LinearMap.id) : HomAlgebra.RightAction H (dualHomModule M) :=
  dualRightAction B (by rw [hA, LinearMap.id_comp])

/-- Untwisted dual bimodule `(V*, r*, l*, id)` when `α = id` and `β = id`. -/
@[expose] def dualUntwistedBimodule {H : HomAlgebra R A} {M : HomModule R V}
    (B : HomAlgebra.BimoduleAction H M) (hA : H.twist = LinearMap.id)
    (hV : M.twist = LinearMap.id) : HomAlgebra.BimoduleAction H (dualHomModule M) where
  left := dualUntwistedLeftAction B hA hV
  right := dualUntwistedRightAction B hA hV

@[simp, grind =]
theorem dualUntwistedBimodule_left_apply {H : HomAlgebra R A} {M : HomModule R V}
    (B : HomAlgebra.BimoduleAction H M) (hA : H.twist = LinearMap.id)
    (hV : M.twist = LinearMap.id) (a : A) (u : Module.Dual R V) (v : V) :
    (dualUntwistedBimodule B hA hV).left.act a u v = u (B.right.act v a) := rfl

@[simp, grind =]
theorem dualUntwistedBimodule_right_apply {H : HomAlgebra R A} {M : HomModule R V}
    (B : HomAlgebra.BimoduleAction H M) (hA : H.twist = LinearMap.id)
    (hV : M.twist = LinearMap.id) (u : Module.Dual R V) (a : A) (v : V) :
    (dualUntwistedBimodule B hA hV).right.act u a v = u (B.left.act a v) := rfl

/-- Untwisted specialization of `isHomAntiAssocBimodule_dual`: when `α = id_A` and `β = id_V`,
`(V*, r*, l*, id)` is an anti-associative bimodule over `(A, *, id)`. -/
theorem isHomAntiAssocBimodule_dual_untwisted {H : HomAlgebra R A} {M : HomModule R V}
    (B : HomAlgebra.BimoduleAction H M) [IsHomAntiAssocBimodule B]
    (hA : H.twist = LinearMap.id) (hV : M.twist = LinearMap.id) :
    IsHomAntiAssocBimodule (dualUntwistedBimodule B hA hV) :=
  isHomAntiAssocBimodule_dual B (by rw [hA, LinearMap.id_comp])

/-- 3-dimensional multiplicative Hom-anti-associative algebra over `ℚ` (`e₀*e₀ = e₁`,
`e₁*e₀ = e₂`, `e₀*e₁ = -e₂`, `α(e_i) = 2^(i+1) e_i`) witnessing failure of the dual bimodule
equivariance in general Hom-anti-associative algebras when `α ≠ id`, `β ≠ id`. -/
@[expose] def threeDimTwistedAntiAssoc : HomAlgebra ℚ (Fin 3 → ℚ) where
  twist :=
    { toFun := fun x ↦ ![2 * x 0, 4 * x 1, 8 * x 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring }
  mul :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ![0, x 0 * y 0, x 1 * y 0 - x 0 * y 1]
          map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun r y ↦ by ext i; fin_cases i <;> simp <;> ring }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_mul' x y := by
    ext i
    fin_cases i <;> first | (simp; done) | (simp; ring)

/-- `threeDimTwistedAntiAssoc` is Hom-anti-associative. -/
instance instIsHomAntiAssociative_threeDimTwistedAntiAssoc :
    (HomMagma.ofHomAlgebra threeDimTwistedAntiAssoc).IsHomAntiAssociative where
  twist_mul_assoc x y z := by
    ext i
    fin_cases i <;>
      first | (simp [threeDimTwistedAntiAssoc]; done) | (simp [threeDimTwistedAntiAssoc]; ring)

/-- Counterexample showing that for a general Hom-anti-associative bimodule `(V, l, r, β)` over
`(A, *, α)`, the dual `(V*, r*, l*, β*)` fails equivariance `β*(r*(a)(u*)) = r*(α(a))(β*(u*))`. -/
theorem not_isHomAntiAssocBimodule_dual :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℚ A) (H : HomAlgebra ℚ A),
      (HomMagma.ofHomAlgebra H).IsHomAntiAssociative ∧
      (let B := HomAlgebra.BimoduleAction.regular H
       IsHomAntiAssocBimodule B ∧
       ¬ ∃ L : HomAlgebra.LeftAction H (dualHomModule H.toHomModule),
          ∀ (a : A) (u : Module.Dual ℚ A) (v : A), L.act a u v = u (B.right.act v a)) := by
  refine ⟨Fin 3 → ℚ, inferInstance, inferInstance, threeDimTwistedAntiAssoc,
    instIsHomAntiAssociative_threeDimTwistedAntiAssoc, ?_⟩
  refine ⟨isHomAntiAssocBimodule_regular threeDimTwistedAntiAssoc, fun ⟨L, hL⟩ ↦ ?_⟩
  let u : Module.Dual ℚ (Fin 3 → ℚ) :=
    { toFun := fun v ↦ v 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have heq := L.map_twist ![1, 0, 0] u
  have hval := LinearMap.congr_fun heq ![1, 0, 0]
  rw [dualHomModule_twist, hL, hL, dualHomModule_twist] at hval
  simp [threeDimTwistedAntiAssoc, u] at hval

/-- Left and right multiplication operators `L_≻(x)(y) = x ≻ y` and `R_≺(x)(y) = y ≺ x` as a
`HomAlgebra.BimoduleAction` on `D.totalHomAlgebra` whenever `D.IsMultiplicativeSplit`. -/
@[expose] def HomSplitAlgebra.splitBimodule (D : HomSplitAlgebra R A) [D.IsMultiplicativeSplit] :
    HomAlgebra.BimoduleAction D.totalHomAlgebra D.toHomModule where
  left :=
    { act := D.succ
      map_twist' := fun a v ↦ by
        simp only [HomSplitAlgebra.totalHomAlgebra_twist]
        exact HomSplitAlgebra.IsMultiplicativeSplit.map_succ a v }
  right :=
    { act := D.prec
      map_twist' := fun v a ↦ by
        simp only [HomSplitAlgebra.totalHomAlgebra_twist]
        exact HomSplitAlgebra.IsMultiplicativeSplit.map_prec v a }

@[simp, grind =]
theorem HomSplitAlgebra.splitBimodule_left (D : HomSplitAlgebra R A) [D.IsMultiplicativeSplit]
    (x y : A) : D.splitBimodule.left.act x y = D.succ x y := rfl

@[simp, grind =]
theorem HomSplitAlgebra.splitBimodule_right (D : HomSplitAlgebra R A) [D.IsMultiplicativeSplit]
    (x y : A) : D.splitBimodule.right.act x y = D.prec x y := rfl

/-- **Characterization via bimodules**: `(A, ≻, ≺, α)` is a Hom-rhizaform algebra if and only if
`α` is multiplicative wrt `≺, ≻`, the total algebra `(A, *, α)` is Hom-anti-associative, and
`(A, L_≻, R_≺, α)` is a Hom-anti-associative bimodule over `(A, *, α)`. -/
theorem isHomRhizaform_iff_bimodule (D : HomSplitAlgebra R A) :
    D.IsHomRhizaform ↔
      ∃ (_ : D.IsMultiplicativeSplit),
        (HomMagma.ofHomAlgebra D.totalHomAlgebra).IsHomAntiAssociative ∧
        IsHomAntiAssocBimodule D.splitBimodule := by
  constructor
  · intro h
    let _ := h.toIsMultiplicativeSplit
    let _ := h.toIsWeakHomRhizaform
    refine ⟨h.toIsMultiplicativeSplit, ?_, ?_⟩
    · refine ⟨fun x y z ↦ ?_⟩
      exact (HomSplitAlgebra.isHomAntiAssociative_totalMagma D).twist_mul_assoc x y z
    · refine ⟨fun a b m ↦ ?_, fun a b m ↦ ?_, fun a b m ↦ ?_⟩
      · simp only [HomSplitAlgebra.splitBimodule_left, HomSplitAlgebra.totalHomAlgebra_twist,
          HomSplitAlgebra.totalHomAlgebra_mul]
        rw [HomSplitAlgebra.IsWeakHomRhizaform.total_succ a b m, neg_neg]
      · simp only [HomSplitAlgebra.splitBimodule_right, HomSplitAlgebra.totalHomAlgebra_twist,
          HomSplitAlgebra.totalHomAlgebra_mul]
        rw [HomSplitAlgebra.IsWeakHomRhizaform.prec_total m a b, neg_neg]
      · simp only [HomSplitAlgebra.splitBimodule_left, HomSplitAlgebra.splitBimodule_right,
          HomSplitAlgebra.totalHomAlgebra_twist]
        exact HomSplitAlgebra.IsWeakHomRhizaform.succ_prec a m b
  · rintro ⟨hm, _, hb⟩
    refine { hm with
      total_succ := fun x y z ↦ by
        have h1 := hb.left_left x y z
        simp only [HomSplitAlgebra.splitBimodule_left, HomSplitAlgebra.totalHomAlgebra_twist,
          HomSplitAlgebra.totalHomAlgebra_mul] at h1
        rw [h1, neg_neg]
      prec_total := fun x y z ↦ by
        have h2 := hb.right_right y z x
        simp only [HomSplitAlgebra.splitBimodule_right, HomSplitAlgebra.totalHomAlgebra_twist,
          HomSplitAlgebra.totalHomAlgebra_mul] at h2
        rw [h2, neg_neg]
      succ_prec := fun x y z ↦ by
        have h3 := hb.left_right x z y
        simp only [HomSplitAlgebra.splitBimodule_left, HomSplitAlgebra.splitBimodule_right,
          HomSplitAlgebra.totalHomAlgebra_twist] at h3
        exact h3 }

end Bimodules

end Papers.arxiv_2512_06798
