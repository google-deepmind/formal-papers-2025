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

public import Papers.arxiv_2512_06798.Basic
public import Papers.arxiv_2512_06798.OOperatorsAndConnes
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.TensorProduct.Map

import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Hom-Rhizaform Family Algebras, Hom-Anti-Associative Family Algebras, and Rota-Baxter Families

This module formalizes Section 6 of Basdouri, Jendoubi, and Damdji (`arXiv:2512.06798`) over an
arbitrary commutative ring `R` and arbitrary semigroup `Ω`, building on
`Papers.arxiv_2512_06798.Basic`.

## Main declarations

- `HomSplitFamilyAlgebra`, `HomSplitFamilyAlgebra.IsMultiplicativeSplitFamily`,
  `HomSplitFamilyAlgebra.IsWeakHomRhizaformFamily`,
  `HomSplitFamilyAlgebra.IsHomRhizaformFamily`: `Ω`-indexed split Hom-algebras and
  multiplicative / weak Hom-rhizaform family algebras, with specialization equivalences over
  `Unit`.
- `HomFamilyMagma`, `HomFamilyMagma.IsMultiplicativeFamily`,
  `HomFamilyMagma.IsHomAntiAssocFamily`: `(Ω × Ω)`-indexed Hom-family magmas and
  Hom-anti-associative family algebras, with specialization equivalences over `Unit`.
- `HomSplitFamilyAlgebra.totalMul`, `HomSplitFamilyAlgebra.totalFamilyMagma`,
  `HomSplitFamilyAlgebra.isHomAntiAssocFamily_totalFamilyMagma`,
  `HomSplitFamilyAlgebra.isMultiplicativeFamily_totalFamilyMagma`: associated Hom-anti-associative
  family algebra `x *_{λ,ω} y = x ≺_ω y + x ≻_λ y` of a Hom-rhizaform family algebra.
- `IsRotaBaxterFamily`, `RotaBaxterFamilyHom`: weight-`0` Rota-Baxter families on a Hom-algebra
  and their morphisms.
- `HomAlgebra.tensorMonoidAlgebra`, `HomAlgebra.isHomAntiAssociative_tensorMonoidAlgebra`,
  `rotaBaxterTensorMap`, `rotaBaxterTensorMap_twist`, `rotaBaxterTensorMap_mul`: tensor-product
  Hom-algebra on `A ⊗[R] MonoidAlgebra R Ω` and lifted Rota-Baxter operator.
- `HomSplitFamilyAlgebra.ofRotaBaxterFamily`, `isHomRhizaformFamily_ofRotaBaxterFamily`:
  Hom-rhizaform family algebra induced by a weight-`0` Rota-Baxter family on a Hom-anti-associative
  algebra, illustrated by a nontrivial twisted 3-dimensional `ℚ`-algebra and `Multiplicative ℕ`.

## Source correspondence

- `HomRhizaformAlgebras.tex` (Section 6, lines 748–866):
  - Hom-rhizaform family algebras and `Unit` specialization:
    `HomSplitFamilyAlgebra`, `HomSplitFamilyAlgebra.IsHomRhizaformFamily`,
    `HomSplitFamilyAlgebra.ofSplitAlgebra`,
    `HomSplitFamilyAlgebra.isHomRhizaformFamily_ofSplitAlgebra_iff`.
  - Hom-anti-associative family algebras and `Unit` specialization:
    `HomFamilyMagma`, `HomFamilyMagma.IsHomAntiAssocFamily`, `HomFamilyMagma.ofHomMagma`,
    `HomFamilyMagma.isHomAntiAssocFamily_ofHomMagma_iff`.
  - Associated Hom-anti-associative family algebra: `HomSplitFamilyAlgebra.totalFamilyMagma`,
    `HomSplitFamilyAlgebra.isHomAntiAssocFamily_totalFamilyMagma`.
  - Weight-`0` Rota-Baxter families, morphisms, and tensor-product lift:
    `IsRotaBaxterFamily`, `RotaBaxterFamilyHom`, `HomAlgebra.tensorMonoidAlgebra`,
    `HomAlgebra.isHomAntiAssociative_tensorMonoidAlgebra`, `rotaBaxterTensorMap`,
    `rotaBaxterTensorMap_twist`, `rotaBaxterTensorMap_mul`.
  - Induced Hom-rhizaform family algebra from a Rota-Baxter family:
    `HomSplitFamilyAlgebra.ofRotaBaxterFamily`, `isHomRhizaformFamily_ofRotaBaxterFamily`.

## Formalization Notes

- In Section 6, the morphism condition for Rota-Baxter family homomorphisms is printed as
  `f ∘ R_λ = R_λ ∘ f`; between two families `T₁` and `T₂`, this is `f ∘ T₁ λ = T₂ λ ∘ f`
  (`RotaBaxterFamilyHom.map_rb`).
- In Section 6, the second remark states that `α = id` reduces a Hom-anti-associative family
  algebra to a family of classical associative algebras; because of the negative sign in the
  defining identity and the semigroup multiplication on `Ω`, `α = id` actually gives an
  anti-associative family algebra (over `Unit`, an anti-associative algebra rather than an
  associative one).
-/

public section

namespace Papers.arxiv_2512_06798

universe u v w

/-! ### 1. Hom-Split Family Algebras and Hom-Rhizaform Family Algebras -/

section HomSplitFamily

/-- An `Ω`-indexed split Hom-algebra `(A, {≺_ω, ≻_ω | ω ∈ Ω}, α)` over `R`: a Hom-module
`(A, α)` equipped with families of `R`-bilinear operations `prec` (`≺_ω`) and `succ` (`≻_ω`). -/
@[ext]
structure HomSplitFamilyAlgebra (R : Type u) (Ω : Type*) (A : Type v)
    [CommRing R] [AddCommGroup A] [Module R A] extends HomModule R A where
  /-- Left family operations `x ≺_ω y`. -/
  prec : Ω → A →ₗ[R] A →ₗ[R] A
  /-- Right family operations `x ≻_ω y`. -/
  succ : Ω → A →ₗ[R] A →ₗ[R] A

namespace HomSplitFamilyAlgebra

variable {R : Type u} [CommRing R] {Ω : Type*} {A : Type v} [AddCommGroup A] [Module R A]

/-- Multiplicativity of the twisting map `α` with respect to every `≺_ω` and `≻_ω`. -/
class IsMultiplicativeSplitFamily (F : HomSplitFamilyAlgebra R Ω A) : Prop where
  /-- `α(x ≺_ω y) = α(x) ≺_ω α(y)` for all `ω, x, y`. -/
  map_prec : ∀ (ω : Ω) (x y : A), F.twist (F.prec ω x y) = F.prec ω (F.twist x) (F.twist y)
  /-- `α(x ≻_ω y) = α(x) ≻_ω α(y)` for all `ω, x, y`. -/
  map_succ : ∀ (ω : Ω) (x y : A), F.twist (F.succ ω x y) = F.succ ω (F.twist x) (F.twist y)

/-- Definitional unfolding of `IsMultiplicativeSplitFamily`. -/
theorem isMultiplicativeSplitFamily_def (F : HomSplitFamilyAlgebra R Ω A) :
    F.IsMultiplicativeSplitFamily ↔
      (∀ (ω : Ω) (x y : A), F.twist (F.prec ω x y) = F.prec ω (F.twist x) (F.twist y)) ∧
      (∀ (ω : Ω) (x y : A), F.twist (F.succ ω x y) = F.succ ω (F.twist x) (F.twist y)) :=
  ⟨fun h ↦ ⟨h.map_prec, h.map_succ⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Characterization of `IsMultiplicativeSplitFamily`. -/
@[simp, grind =]
theorem isMultiplicativeSplitFamily_iff (F : HomSplitFamilyAlgebra R Ω A) :
    F.IsMultiplicativeSplitFamily ↔
      (∀ (ω : Ω) (x y : A), F.twist (F.prec ω x y) = F.prec ω (F.twist x) (F.twist y)) ∧
      (∀ (ω : Ω) (x y : A), F.twist (F.succ ω x y) = F.succ ω (F.twist x) (F.twist y)) :=
  isMultiplicativeSplitFamily_def F

/-- When `F.twist = LinearMap.id`, `F` is automatically a multiplicative split family. -/
theorem isMultiplicativeSplitFamily_of_twist_eq_id (F : HomSplitFamilyAlgebra R Ω A)
    (htw : F.twist = LinearMap.id) : F.IsMultiplicativeSplitFamily :=
  ⟨fun _ _ _ ↦ by simp [htw], fun _ _ _ ↦ by simp [htw]⟩

/-- Non-multiplicative Hom-rhizaform family axioms on an `Ω`-indexed split Hom-algebra over a
semigroup `Ω`:
1. `(x ≺_λ y) ≺_ω α(z) = -α(x) ≺_{λ * ω} (y ≺_ω z + y ≻_λ z)`
2. `(x ≻_λ y) ≺_ω α(z) = -α(x) ≻_λ (y ≺_ω z)`
3. `(x ≺_ω y + x ≻_λ y) ≻_{λ * ω} α(z) = -α(x) ≻_λ (y ≻_ω z)`. -/
class IsWeakHomRhizaformFamily [Semigroup Ω] (F : HomSplitFamilyAlgebra R Ω A) : Prop where
  /-- First Hom-rhizaform family axiom. -/
  prec_prec : ∀ (l w : Ω) (x y z : A),
    F.prec w (F.prec l x y) (F.twist z) =
      -F.prec (l * w) (F.twist x) (F.prec w y z + F.succ l y z)
  /-- Second Hom-rhizaform family axiom. -/
  succ_prec : ∀ (l w : Ω) (x y z : A),
    F.prec w (F.succ l x y) (F.twist z) = -F.succ l (F.twist x) (F.prec w y z)
  /-- Third Hom-rhizaform family axiom. -/
  total_succ : ∀ (l w : Ω) (x y z : A),
    F.succ (l * w) (F.prec w x y + F.succ l x y) (F.twist z) =
      -F.succ l (F.twist x) (F.succ w y z)

/-- Definitional unfolding of `IsWeakHomRhizaformFamily`. -/
theorem isWeakHomRhizaformFamily_def [Semigroup Ω] (F : HomSplitFamilyAlgebra R Ω A) :
    F.IsWeakHomRhizaformFamily ↔
      (∀ (l w : Ω) (x y z : A),
        F.prec w (F.prec l x y) (F.twist z) =
          -F.prec (l * w) (F.twist x) (F.prec w y z + F.succ l y z)) ∧
      (∀ (l w : Ω) (x y z : A),
        F.prec w (F.succ l x y) (F.twist z) = -F.succ l (F.twist x) (F.prec w y z)) ∧
      (∀ (l w : Ω) (x y z : A),
        F.succ (l * w) (F.prec w x y + F.succ l x y) (F.twist z) =
          -F.succ l (F.twist x) (F.succ w y z)) :=
  ⟨fun h ↦ ⟨h.prec_prec, h.succ_prec, h.total_succ⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Characterization of `IsWeakHomRhizaformFamily`. -/
@[simp, grind =]
theorem isWeakHomRhizaformFamily_iff [Semigroup Ω] (F : HomSplitFamilyAlgebra R Ω A) :
    F.IsWeakHomRhizaformFamily ↔
      (∀ (l w : Ω) (x y z : A),
        F.prec w (F.prec l x y) (F.twist z) =
          -F.prec (l * w) (F.twist x) (F.prec w y z + F.succ l y z)) ∧
      (∀ (l w : Ω) (x y z : A),
        F.prec w (F.succ l x y) (F.twist z) = -F.succ l (F.twist x) (F.prec w y z)) ∧
      (∀ (l w : Ω) (x y z : A),
        F.succ (l * w) (F.prec w x y + F.succ l x y) (F.twist z) =
          -F.succ l (F.twist x) (F.succ w y z)) :=
  isWeakHomRhizaformFamily_def F

/-- A *Hom-rhizaform family algebra* `(A, {≺_ω, ≻_ω | ω ∈ Ω}, α)` over a semigroup `Ω` is a
multiplicative split family Hom-algebra satisfying the three Hom-rhizaform family identities. -/
class IsHomRhizaformFamily [Semigroup Ω] (F : HomSplitFamilyAlgebra R Ω A) : Prop extends
    F.IsMultiplicativeSplitFamily, F.IsWeakHomRhizaformFamily

/-- Characterization of `IsHomRhizaformFamily`. -/
theorem isHomRhizaformFamily_iff [Semigroup Ω] (F : HomSplitFamilyAlgebra R Ω A) :
    F.IsHomRhizaformFamily ↔ F.IsMultiplicativeSplitFamily ∧ F.IsWeakHomRhizaformFamily :=
  ⟨fun h ↦ ⟨h.toIsMultiplicativeSplitFamily, h.toIsWeakHomRhizaformFamily⟩,
   fun ⟨hm, hw⟩ ↦ { hm, hw with }⟩

/-- View a split Hom-algebra `D` as a constant `Unit`-indexed split family Hom-algebra. -/
@[expose] def ofSplitAlgebra (D : HomSplitAlgebra R A) : HomSplitFamilyAlgebra R Unit A where
  toHomModule := D.toHomModule
  prec _ := D.prec
  succ _ := D.succ

/-- Twisting map of `ofSplitAlgebra D`. -/
@[simp, grind =]
theorem ofSplitAlgebra_twist (D : HomSplitAlgebra R A) (x : A) :
    (ofSplitAlgebra D).twist x = D.twist x := rfl

/-- Left operation of `ofSplitAlgebra D`. -/
@[simp, grind =]
theorem ofSplitAlgebra_prec (D : HomSplitAlgebra R A) (u : Unit) (x y : A) :
    (ofSplitAlgebra D).prec u x y = D.prec x y := rfl

/-- Right operation of `ofSplitAlgebra D`. -/
@[simp, grind =]
theorem ofSplitAlgebra_succ (D : HomSplitAlgebra R A) (u : Unit) (x y : A) :
    (ofSplitAlgebra D).succ u x y = D.succ x y := rfl

/-- Extract the underlying split Hom-algebra of a `Unit`-indexed split family Hom-algebra. -/
@[expose] def toSplitAlgebra (F : HomSplitFamilyAlgebra R Unit A) : HomSplitAlgebra R A where
  toHomModule := F.toHomModule
  prec := F.prec ()
  succ := F.succ ()

/-- Twisting map of `toSplitAlgebra F`. -/
@[simp, grind =]
theorem toSplitAlgebra_twist (F : HomSplitFamilyAlgebra R Unit A) (x : A) :
    (toSplitAlgebra F).twist x = F.twist x := rfl

/-- Left operation of `toSplitAlgebra F`. -/
@[simp, grind =]
theorem toSplitAlgebra_prec (F : HomSplitFamilyAlgebra R Unit A) (x y : A) :
    (toSplitAlgebra F).prec x y = F.prec () x y := rfl

/-- Right operation of `toSplitAlgebra F`. -/
@[simp, grind =]
theorem toSplitAlgebra_succ (F : HomSplitFamilyAlgebra R Unit A) (x y : A) :
    (toSplitAlgebra F).succ x y = F.succ () x y := rfl

/-- Every `Unit`-indexed split family Hom-algebra equals `ofSplitAlgebra (toSplitAlgebra F)`. -/
@[simp]
theorem ofSplitAlgebra_toSplitAlgebra (F : HomSplitFamilyAlgebra R Unit A) :
    ofSplitAlgebra (toSplitAlgebra F) = F := by
  cases F
  ext u x y <;> rfl

/-- Extracting `toSplitAlgebra` recovers `D` from `ofSplitAlgebra D`. -/
@[simp]
theorem toSplitAlgebra_ofSplitAlgebra (D : HomSplitAlgebra R A) :
    toSplitAlgebra (ofSplitAlgebra D) = D := by
  cases D
  ext x y <;> rfl

/-- `ofSplitAlgebra D` has multiplicative twist iff `D` has multiplicative twist. -/
theorem isMultiplicativeSplitFamily_ofSplitAlgebra_iff (D : HomSplitAlgebra R A) :
    (ofSplitAlgebra D).IsMultiplicativeSplitFamily ↔ D.IsMultiplicativeSplit := by
  simp only [isMultiplicativeSplitFamily_iff, HomSplitAlgebra.isMultiplicativeSplit_iff,
    ofSplitAlgebra_twist, ofSplitAlgebra_prec, ofSplitAlgebra_succ, forall_const]

/-- `ofSplitAlgebra D` is a weak Hom-rhizaform family iff `D` is weak Hom-rhizaform. -/
theorem isWeakHomRhizaformFamily_ofSplitAlgebra_iff (D : HomSplitAlgebra R A) :
    (ofSplitAlgebra D).IsWeakHomRhizaformFamily ↔ D.IsWeakHomRhizaform := by
  simp only [isWeakHomRhizaformFamily_iff, HomSplitAlgebra.isWeakHomRhizaform_iff,
    ofSplitAlgebra_twist, ofSplitAlgebra_prec, ofSplitAlgebra_succ, forall_const]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
    · simpa [add_comm] using h3 x y z
    · rw [← neg_inj, neg_neg]
      simpa [add_comm] using (h1 x y z).symm
    · rw [← neg_inj, neg_neg]
      exact (h2 x y z).symm
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
    · rw [← neg_inj, neg_neg, add_comm]
      exact (h2 x y z).symm
    · rw [← neg_inj, neg_neg]
      exact (h3 x y z).symm
    · simpa [add_comm] using h1 x y z

/-- `ofSplitAlgebra D` is a Hom-rhizaform family iff `D` is a Hom-rhizaform algebra. -/
theorem isHomRhizaformFamily_ofSplitAlgebra_iff (D : HomSplitAlgebra R A) :
    (ofSplitAlgebra D).IsHomRhizaformFamily ↔ D.IsHomRhizaform := by
  simp only [isHomRhizaformFamily_iff, HomSplitAlgebra.isHomRhizaform_iff,
    isMultiplicativeSplitFamily_ofSplitAlgebra_iff D,
    isWeakHomRhizaformFamily_ofSplitAlgebra_iff D]

/-- Any `Unit`-indexed Hom-rhizaform family algebra is equivalent to an ordinary Hom-rhizaform
algebra via `toSplitAlgebra`. -/
theorem isHomRhizaformFamily_unit_iff (F : HomSplitFamilyAlgebra R Unit A) :
    F.IsHomRhizaformFamily ↔ (toSplitAlgebra F).IsHomRhizaform := by
  have h := isHomRhizaformFamily_ofSplitAlgebra_iff (toSplitAlgebra F)
  rwa [ofSplitAlgebra_toSplitAlgebra] at h

end HomSplitFamilyAlgebra

end HomSplitFamily

/-! ### 2. Hom-Family Magmas and Hom-Anti-Associative Family Algebras -/

section HomFamilyMagmaDefs

/-- An `(Ω × Ω)`-indexed Hom-family magma `(A, {*_{λ,ω} | λ, ω ∈ Ω}, α)` over `R`: a Hom-module
`(A, α)` equipped with an `(Ω × Ω)`-indexed family of `R`-bilinear multiplications. -/
@[ext]
structure HomFamilyMagma (R : Type u) (Ω : Type*) (A : Type v)
    [CommRing R] [AddCommGroup A] [Module R A] extends HomModule R A where
  /-- The `(Ω × Ω)`-indexed `R`-bilinear multiplication `x *_{λ,ω} y`. -/
  mul : Ω → Ω → A →ₗ[R] A →ₗ[R] A

namespace HomFamilyMagma

variable {R : Type u} [CommRing R] {Ω : Type*} {A : Type v} [AddCommGroup A] [Module R A]

/-- A Hom-family magma is *multiplicative* if `α(x *_{λ,ω} y) = α(x) *_{λ,ω} α(y)` for all
`λ, ω, x, y`. -/
class IsMultiplicativeFamily (H : HomFamilyMagma R Ω A) : Prop where
  /-- Multiplicativity of `α` with respect to each `mul l w`. -/
  map_mul : ∀ (l w : Ω) (x y : A), H.twist (H.mul l w x y) = H.mul l w (H.twist x) (H.twist y)

/-- Definitional unfolding of `IsMultiplicativeFamily`. -/
theorem isMultiplicativeFamily_def (H : HomFamilyMagma R Ω A) :
    H.IsMultiplicativeFamily ↔
      ∀ (l w : Ω) (x y : A), H.twist (H.mul l w x y) = H.mul l w (H.twist x) (H.twist y) :=
  ⟨fun h ↦ h.map_mul, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsMultiplicativeFamily`. -/
@[simp, grind =]
theorem isMultiplicativeFamily_iff (H : HomFamilyMagma R Ω A) :
    H.IsMultiplicativeFamily ↔
      ∀ (l w : Ω) (x y : A), H.twist (H.mul l w x y) = H.mul l w (H.twist x) (H.twist y) :=
  isMultiplicativeFamily_def H

/-- A Hom-family magma `(A, {*_{λ,ω}}, α)` over a semigroup `Ω` is a
*Hom-anti-associative family algebra* if
`(x *_{λ,ω} y) *_{λ * ω, γ} α(z) = -α(x) *_{λ, ω * γ} (y *_{ω,γ} z)`
for all `λ, ω, γ ∈ Ω` and `x, y, z ∈ A`. -/
class IsHomAntiAssocFamily [Semigroup Ω] (H : HomFamilyMagma R Ω A) : Prop where
  /-- Family Hom-anti-associativity identity. -/
  mul_twist_assoc : ∀ (l w g : Ω) (x y z : A),
    H.mul (l * w) g (H.mul l w x y) (H.twist z) =
      -H.mul l (w * g) (H.twist x) (H.mul w g y z)

/-- Definitional unfolding of `IsHomAntiAssocFamily`. -/
theorem isHomAntiAssocFamily_def [Semigroup Ω] (H : HomFamilyMagma R Ω A) :
    H.IsHomAntiAssocFamily ↔
      ∀ (l w g : Ω) (x y z : A),
        H.mul (l * w) g (H.mul l w x y) (H.twist z) =
          -H.mul l (w * g) (H.twist x) (H.mul w g y z) :=
  ⟨fun h ↦ h.mul_twist_assoc, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsHomAntiAssocFamily`. -/
@[simp, grind =]
theorem isHomAntiAssocFamily_iff [Semigroup Ω] (H : HomFamilyMagma R Ω A) :
    H.IsHomAntiAssocFamily ↔
      ∀ (l w g : Ω) (x y z : A),
        H.mul (l * w) g (H.mul l w x y) (H.twist z) =
          -H.mul l (w * g) (H.twist x) (H.mul w g y z) :=
  isHomAntiAssocFamily_def H

/-- View a `HomMagma` as a constant `Unit`-indexed `HomFamilyMagma`. -/
@[expose] def ofHomMagma (H : HomMagma R A) : HomFamilyMagma R Unit A where
  toHomModule := H.toHomModule
  mul _ _ := H.mul

/-- Twisting map of `ofHomMagma H`. -/
@[simp, grind =]
theorem ofHomMagma_twist (H : HomMagma R A) (x : A) :
    (ofHomMagma H).twist x = H.twist x := rfl

/-- Multiplication of `ofHomMagma H`. -/
@[simp, grind =]
theorem ofHomMagma_mul (H : HomMagma R A) (u v : Unit) (x y : A) :
    (ofHomMagma H).mul u v x y = H.mul x y := rfl

/-- Extract the underlying `HomMagma` of a `Unit`-indexed `HomFamilyMagma`. -/
@[expose] def toHomMagma (H : HomFamilyMagma R Unit A) : HomMagma R A where
  toHomModule := H.toHomModule
  mul := H.mul () ()

/-- Twisting map of `toHomMagma H`. -/
@[simp, grind =]
theorem toHomMagma_twist (H : HomFamilyMagma R Unit A) (x : A) :
    (toHomMagma H).twist x = H.twist x := rfl

/-- Multiplication of `toHomMagma H`. -/
@[simp, grind =]
theorem toHomMagma_mul (H : HomFamilyMagma R Unit A) (x y : A) :
    (toHomMagma H).mul x y = H.mul () () x y := rfl

/-- Every `Unit`-indexed `HomFamilyMagma` equals `ofHomMagma (toHomMagma H)`. -/
@[simp]
theorem ofHomMagma_toHomMagma (H : HomFamilyMagma R Unit A) :
    ofHomMagma (toHomMagma H) = H := by
  ext u v x y <;> rfl

/-- Extracting `toHomMagma` recovers `H` from `ofHomMagma H`. -/
@[simp]
theorem toHomMagma_ofHomMagma (H : HomMagma R A) :
    toHomMagma (ofHomMagma H) = H := by
  ext x y <;> rfl

/-- `ofHomMagma H` is multiplicative iff `H` is multiplicative. -/
theorem isMultiplicativeFamily_ofHomMagma_iff (H : HomMagma R A) :
    (ofHomMagma H).IsMultiplicativeFamily ↔ H.IsMultiplicative := by
  simp only [isMultiplicativeFamily_iff, HomMagma.isMultiplicative_iff,
    ofHomMagma_twist, ofHomMagma_mul, forall_const]

/-- `ofHomMagma H` is a Hom-anti-associative family iff `H` is Hom-anti-associative. -/
theorem isHomAntiAssocFamily_ofHomMagma_iff (H : HomMagma R A) :
    (ofHomMagma H).IsHomAntiAssocFamily ↔ H.IsHomAntiAssociative := by
  simp only [isHomAntiAssocFamily_iff, HomMagma.isHomAntiAssociative_iff,
    ofHomMagma_twist, ofHomMagma_mul, forall_const]
  constructor
  · intro h x y z
    rw [← neg_inj, neg_neg]
    exact (h x y z).symm
  · intro h x y z
    rw [← neg_inj, neg_neg]
    exact (h x y z).symm

/-- Any `Unit`-indexed Hom-anti-associative family magma is equivalent to an ordinary
Hom-anti-associative magma via `toHomMagma`. -/
theorem isHomAntiAssocFamily_unit_iff (H : HomFamilyMagma R Unit A) :
    H.IsHomAntiAssocFamily ↔ (toHomMagma H).IsHomAntiAssociative := by
  have h := isHomAntiAssocFamily_ofHomMagma_iff (toHomMagma H)
  rwa [ofHomMagma_toHomMagma] at h

end HomFamilyMagma

end HomFamilyMagmaDefs

/-! ### 3. Associated Hom-Anti-Associative Family Algebra -/

section TotalFamily

variable {R : Type u} [CommRing R] {Ω : Type*} {A : Type v} [AddCommGroup A] [Module R A]

namespace HomSplitFamilyAlgebra

/-- The associated family multiplication `x *_{λ,ω} y = x ≺_ω y + x ≻_λ y` on a split family
Hom-algebra. -/
@[expose] def totalMul (F : HomSplitFamilyAlgebra R Ω A) (l w : Ω) : A →ₗ[R] A →ₗ[R] A :=
  F.prec w + F.succ l

/-- Definitional formula for `totalMul`. -/
theorem totalMul_def (F : HomSplitFamilyAlgebra R Ω A) (l w : Ω) (x y : A) :
    F.totalMul l w x y = F.prec w x y + F.succ l x y := rfl

/-- Evaluation of `totalMul`. -/
@[simp, grind =]
theorem totalMul_apply (F : HomSplitFamilyAlgebra R Ω A) (l w : Ω) (x y : A) :
    F.totalMul l w x y = F.prec w x y + F.succ l x y := rfl

/-- The associated Hom-family magma `(A, {*_{λ,ω}}, α)` of a split family Hom-algebra `F`. -/
@[expose] def totalFamilyMagma (F : HomSplitFamilyAlgebra R Ω A) : HomFamilyMagma R Ω A where
  toHomModule := F.toHomModule
  mul := F.totalMul

/-- Twisting map of `totalFamilyMagma`. -/
@[simp, grind =]
theorem totalFamilyMagma_twist (F : HomSplitFamilyAlgebra R Ω A) (x : A) :
    F.totalFamilyMagma.twist x = F.twist x := rfl

/-- Multiplication of `totalFamilyMagma`. -/
@[simp, grind =]
theorem totalFamilyMagma_mul (F : HomSplitFamilyAlgebra R Ω A) (l w : Ω) (x y : A) :
    F.totalFamilyMagma.mul l w x y = F.prec w x y + F.succ l x y := rfl

/-- Multiplicativity of `F` with respect to `≺_ω, ≻_ω` transfers to `F.totalFamilyMagma`. -/
instance (priority := 100) isMultiplicativeFamily_totalFamilyMagma
    (F : HomSplitFamilyAlgebra R Ω A) [F.IsMultiplicativeSplitFamily] :
    F.totalFamilyMagma.IsMultiplicativeFamily where
  map_mul l w x y := by
    simp only [totalFamilyMagma_twist, totalFamilyMagma_mul, map_add,
      IsMultiplicativeSplitFamily.map_prec, IsMultiplicativeSplitFamily.map_succ]

/-- The associated family algebra `(A, {*_{λ,ω}}, α)` of a weak Hom-rhizaform family algebra is a
Hom-anti-associative family algebra. -/
instance (priority := 100) isHomAntiAssocFamily_totalFamilyMagma [Semigroup Ω]
    (F : HomSplitFamilyAlgebra R Ω A) [F.IsWeakHomRhizaformFamily] :
    F.totalFamilyMagma.IsHomAntiAssocFamily where
  mul_twist_assoc l w g x y z := by
    simp only [totalFamilyMagma_mul, totalFamilyMagma_twist, map_add, LinearMap.add_apply]
    have h1 : F.prec g (F.prec w x y) (F.twist z) +
        (F.prec (w * g) (F.twist x) (F.prec g y z) +
          F.prec (w * g) (F.twist x) (F.succ w y z)) = 0 := by
      have h := IsWeakHomRhizaformFamily.prec_prec (F := F) w g x y z
      rw [map_add] at h
      rw [h, neg_add_cancel]
    have h2 : F.prec g (F.succ l x y) (F.twist z) +
        F.succ l (F.twist x) (F.prec g y z) = 0 := by
      rw [IsWeakHomRhizaformFamily.succ_prec (F := F) l g x y z, neg_add_cancel]
    have h3 : F.succ (l * w) (F.prec w x y) (F.twist z) +
        F.succ (l * w) (F.succ l x y) (F.twist z) +
        F.succ l (F.twist x) (F.succ w y z) = 0 := by
      have h := IsWeakHomRhizaformFamily.total_succ (F := F) l w x y z
      rw [map_add, LinearMap.add_apply] at h
      rw [h, neg_add_cancel]
    apply eq_neg_of_add_eq_zero_left
    calc
      _ = (F.prec g (F.prec w x y) (F.twist z) +
            (F.prec (w * g) (F.twist x) (F.prec g y z) +
              F.prec (w * g) (F.twist x) (F.succ w y z))) +
          (F.prec g (F.succ l x y) (F.twist z) +
            F.succ l (F.twist x) (F.prec g y z)) +
          (F.succ (l * w) (F.prec w x y) (F.twist z) +
            F.succ (l * w) (F.succ l x y) (F.twist z) +
            F.succ l (F.twist x) (F.succ w y z)) := by abel
      _ = 0 := by rw [h1, h2, h3, add_zero, add_zero]

end HomSplitFamilyAlgebra

end TotalFamily

/-! ### 4. Rota-Baxter Families, Morphisms, and the Tensor-Product Bridge -/

section RotaBaxterFamily

variable {R : Type u} [CommRing R] {Ω : Type*}
  {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type w} [AddCommGroup B] [Module R B]

/-- A *Rota-Baxter family of weight `0`* on a Hom-algebra `(A, *, α)` indexed by a semigroup `Ω`
is a family of `R`-linear operators `T : Ω → A →ₗ[R] A` commuting with `α` and satisfying
`T_λ(a) * T_ω(b) = T_{λ * ω}(T_λ(a) * b + a * T_ω(b))` for all `λ, ω ∈ Ω` and `a, b ∈ A`. -/
@[expose] def IsRotaBaxterFamily (H : HomAlgebra R A) [Semigroup Ω] (T : Ω → A →ₗ[R] A) : Prop :=
  (∀ (ω : Ω) (x : A), H.twist (T ω x) = T ω (H.twist x)) ∧
  (∀ (l w : Ω) (a b : A),
    H.mul (T l a) (T w b) = T (l * w) (H.mul (T l a) b + H.mul a (T w b)))

/-- Definitional unfolding of `IsRotaBaxterFamily`. -/
theorem isRotaBaxterFamily_def (H : HomAlgebra R A) [Semigroup Ω] (T : Ω → A →ₗ[R] A) :
    IsRotaBaxterFamily H T =
      ((∀ (ω : Ω) (x : A), H.twist (T ω x) = T ω (H.twist x)) ∧
       (∀ (l w : Ω) (a b : A),
         H.mul (T l a) (T w b) = T (l * w) (H.mul (T l a) b + H.mul a (T w b)))) := rfl

/-- Characterization of `IsRotaBaxterFamily`. -/
@[simp, grind =]
theorem isRotaBaxterFamily_iff (H : HomAlgebra R A) [Semigroup Ω] (T : Ω → A →ₗ[R] A) :
    IsRotaBaxterFamily H T ↔
      (∀ (ω : Ω) (x : A), H.twist (T ω x) = T ω (H.twist x)) ∧
      (∀ (l w : Ω) (a b : A),
        H.mul (T l a) (T w b) = T (l * w) (H.mul (T l a) b + H.mul a (T w b))) :=
  Iff.rfl

/-- Commutation with `twist` extracted from `IsRotaBaxterFamily`. -/
theorem IsRotaBaxterFamily.map_twist {H : HomAlgebra R A} [Semigroup Ω] {T : Ω → A →ₗ[R] A}
    (hT : IsRotaBaxterFamily H T) (ω : Ω) (x : A) :
    H.twist (T ω x) = T ω (H.twist x) :=
  hT.1 ω x

/-- Rota-Baxter family identity extracted from `IsRotaBaxterFamily`. -/
theorem IsRotaBaxterFamily.mul_rb {H : HomAlgebra R A} [Semigroup Ω] {T : Ω → A →ₗ[R] A}
    (hT : IsRotaBaxterFamily H T) (l w : Ω) (a b : A) :
    H.mul (T l a) (T w b) = T (l * w) (H.mul (T l a) b + H.mul a (T w b)) :=
  hT.2 l w a b

/-- Over `Unit`, a Rota-Baxter family reduces to a single weight-`0` Rota-Baxter operator on `H`. -/
theorem isRotaBaxterFamily_unit_iff (H : HomAlgebra R A) (T : Unit → A →ₗ[R] A) :
    IsRotaBaxterFamily H T ↔ IsRotaBaxterOp H (T ()) := by
  rw [isRotaBaxterOp_iff]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨fun x ↦ (h1 () x).symm, fun a b ↦ h2 () () a b⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun ω x ↦ ?_, fun l w a b ↦ ?_⟩
    · cases ω; exact (h1 x).symm
    · cases l; cases w; exact h2 a b

/-- A morphism of Rota-Baxter family Hom-algebras `(H₁, T₁) → (H₂, T₂)` is a Hom-algebra
morphism `f : H₁ → H₂` intertwining the operator families: `f ∘ T₁ ω = T₂ ω ∘ f` for all
`ω ∈ Ω`. -/
@[ext]
structure RotaBaxterFamilyHom (H₁ : HomAlgebra R A) (H₂ : HomAlgebra R B)
    (T₁ : Ω → A →ₗ[R] A) (T₂ : Ω → B →ₗ[R] B) extends HomAlgebraHom H₁ H₂ where
  /-- Equivariance with respect to the Rota-Baxter operator families: `f (T₁ ω x) = T₂ ω (f x)`. -/
  map_rb' : ∀ (ω : Ω) (x : A), toLinearMap (T₁ ω x) = T₂ ω (toLinearMap x)

namespace RotaBaxterFamilyHom

variable {C : Type*} [AddCommGroup C] [Module R C]
  {H₁ : HomAlgebra R A} {H₂ : HomAlgebra R B} {H₃ : HomAlgebra R C}
  {T₁ : Ω → A →ₗ[R] A} {T₂ : Ω → B →ₗ[R] B} {T₃ : Ω → C →ₗ[R] C}

/-- Coercion of `RotaBaxterFamilyHom` to a function `A → B`. -/
instance : FunLike (RotaBaxterFamilyHom H₁ H₂ T₁ T₂) A B where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr
    exact HomAlgebraHom.ext (LinearMap.ext fun x ↦ congrFun h x)

/-- Coercion to `HomAlgebraHom`. -/
@[simp, grind =]
theorem coe_toHomAlgebraHom (f : RotaBaxterFamilyHom H₁ H₂ T₁ T₂) (x : A) :
    f.toHomAlgebraHom x = f x := rfl

@[simp]
theorem map_add (f : RotaBaxterFamilyHom H₁ H₂ T₁ T₂) (x y : A) : f (x + y) = f x + f y :=
  f.toLinearMap.map_add x y

@[simp]
theorem map_zero (f : RotaBaxterFamilyHom H₁ H₂ T₁ T₂) : f 0 = 0 :=
  f.toLinearMap.map_zero

@[simp]
theorem map_neg (f : RotaBaxterFamilyHom H₁ H₂ T₁ T₂) (x : A) : f (-x) = -f x :=
  f.toLinearMap.map_neg x

@[simp]
theorem map_sub (f : RotaBaxterFamilyHom H₁ H₂ T₁ T₂) (x y : A) : f (x - y) = f x - f y :=
  f.toLinearMap.map_sub x y

@[simp]
theorem map_smul (f : RotaBaxterFamilyHom H₁ H₂ T₁ T₂) (r : R) (x : A) : f (r • x) = r • f x :=
  f.toLinearMap.map_smul r x

/-- Commutation with the twisting maps. -/
@[simp, grind =]
theorem map_twist (f : RotaBaxterFamilyHom H₁ H₂ T₁ T₂) (x : A) :
    f (H₁.twist x) = H₂.twist (f x) :=
  f.map_twist' x

/-- Preservation of multiplication. -/
@[simp, grind =]
theorem map_mul (f : RotaBaxterFamilyHom H₁ H₂ T₁ T₂) (x y : A) :
    f (H₁.mul x y) = H₂.mul (f x) (f y) :=
  f.map_mul' x y

/-- Intertwining of the Rota-Baxter family operators. -/
@[simp]
theorem map_rb (f : RotaBaxterFamilyHom H₁ H₂ T₁ T₂) (ω : Ω) (x : A) :
    f (T₁ ω x) = T₂ ω (f x) :=
  f.map_rb' ω x

/-- Identity Rota-Baxter family Hom-algebra morphism. -/
@[expose] def id (H : HomAlgebra R A) (T : Ω → A →ₗ[R] A) : RotaBaxterFamilyHom H H T T where
  toHomAlgebraHom := HomAlgebraHom.id H
  map_rb' _ _ := rfl

/-- Evaluation of the identity Rota-Baxter family morphism. -/
@[simp, grind =]
theorem id_apply (H : HomAlgebra R A) (T : Ω → A →ₗ[R] A) (x : A) :
    RotaBaxterFamilyHom.id H T x = x := rfl

/-- Composition of Rota-Baxter family Hom-algebra morphisms. -/
@[expose] def comp (g : RotaBaxterFamilyHom H₂ H₃ T₂ T₃) (f : RotaBaxterFamilyHom H₁ H₂ T₁ T₂) :
    RotaBaxterFamilyHom H₁ H₃ T₁ T₃ where
  toHomAlgebraHom := g.toHomAlgebraHom.comp f.toHomAlgebraHom
  map_rb' ω x := by change g (f (T₁ ω x)) = _; simp

/-- Evaluation of composed Rota-Baxter family morphisms. -/
@[simp, grind =]
theorem comp_apply (g : RotaBaxterFamilyHom H₂ H₃ T₂ T₃) (f : RotaBaxterFamilyHom H₁ H₂ T₁ T₂)
    (x : A) : (g.comp f) x = g (f x) := rfl

end RotaBaxterFamilyHom

namespace HomAlgebra

/-- The tensor-product Hom-algebra `(A ⊗[R] R[Ω], •, α̃)` induced by a Hom-algebra `(A, ·, α)`
and a semigroup `Ω`, with `α̃(a ⊗ p) = α(a) ⊗ p` and `(a ⊗ p) • (b ⊗ q) = (a · b) ⊗ (p * q)`. -/
@[expose]
noncomputable def tensorMonoidAlgebra (H : _root_.HomAlgebra R A) (Ω : Type*) [Semigroup Ω] :
    _root_.HomAlgebra R (TensorProduct R A (MonoidAlgebra R Ω)) where
  twist := TensorProduct.map H.twist LinearMap.id
  mul := TensorProduct.map₂ H.mul (LinearMap.mul R (MonoidAlgebra R Ω))
  map_mul' x y := by
    refine TensorProduct.inductionOn x (fun a p ↦ ?_) (fun x₁ x₂ hx₁ hx₂ ↦ ?_)
    · refine TensorProduct.inductionOn y (fun b q ↦ ?_) (fun y₁ y₂ hy₁ hy₂ ↦ ?_)
      · simp only [TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearMap.mul_apply', _root_.HomAlgebra.map_mul]
      · simp only [map_add, hy₁, hy₂]
    · simp only [map_add, LinearMap.add_apply, hx₁, hx₂]

/-- Action of `tensorMonoidAlgebra`'s twist on an arbitrary pure tensor `a ⊗ₜ p`. -/
theorem tensorMonoidAlgebra_twist_tmul (H : _root_.HomAlgebra R A) (Ω : Type*) [Semigroup Ω]
    (a : A) (p : MonoidAlgebra R Ω) :
    (tensorMonoidAlgebra H Ω).twist (a ⊗ₜ[R] p) = H.twist a ⊗ₜ[R] p := rfl

/-- Action of `tensorMonoidAlgebra`'s twist on a basis pure tensor `a ⊗ₜ single ω r`. -/
@[simp, grind =]
theorem tensorMonoidAlgebra_twist_single (H : _root_.HomAlgebra R A) (Ω : Type*) [Semigroup Ω]
    (a : A) (ω : Ω) (r : R) :
    (tensorMonoidAlgebra H Ω).twist (a ⊗ₜ[R] MonoidAlgebra.single ω r) =
      H.twist a ⊗ₜ[R] MonoidAlgebra.single ω r := rfl

/-- Action of `tensorMonoidAlgebra`'s multiplication on arbitrary pure tensors. -/
theorem tensorMonoidAlgebra_mul_tmul (H : _root_.HomAlgebra R A) (Ω : Type*) [Semigroup Ω]
    (a b : A) (p q : MonoidAlgebra R Ω) :
    (tensorMonoidAlgebra H Ω).mul (a ⊗ₜ[R] p) (b ⊗ₜ[R] q) = H.mul a b ⊗ₜ[R] (p * q) := rfl

/-- Action of `tensorMonoidAlgebra`'s multiplication on basis pure tensors
`(a ⊗ₜ single l r₁)` and `(b ⊗ₜ single w r₂)`. -/
@[simp, grind =]
theorem tensorMonoidAlgebra_mul_single (H : _root_.HomAlgebra R A) (Ω : Type*) [Semigroup Ω]
    (a b : A) (l w : Ω) (r₁ r₂ : R) :
    (tensorMonoidAlgebra H Ω).mul (a ⊗ₜ[R] MonoidAlgebra.single l r₁)
        (b ⊗ₜ[R] MonoidAlgebra.single w r₂) =
      H.mul a b ⊗ₜ[R] MonoidAlgebra.single (l * w) (r₁ * r₂) := by
  change H.mul a b ⊗ₜ[R] (MonoidAlgebra.single l r₁ * MonoidAlgebra.single w r₂) = _
  rw [MonoidAlgebra.single_mul_single]

/-- If `H` is Hom-anti-associative, then its tensor-product extension `tensorMonoidAlgebra H Ω`
with any semigroup `Ω` is also Hom-anti-associative. -/
instance (priority := 100) isHomAntiAssociative_tensorMonoidAlgebra
    (H : _root_.HomAlgebra R A) (Ω : Type*) [Semigroup Ω]
    [(HomMagma.ofHomAlgebra H).IsHomAntiAssociative] :
    (HomMagma.ofHomAlgebra (tensorMonoidAlgebra H Ω)).IsHomAntiAssociative where
  twist_mul_assoc x y z := by
    refine TensorProduct.inductionOn x (fun a p ↦ ?_) (fun x₁ x₂ hx₁ hx₂ ↦ ?_)
    · refine TensorProduct.inductionOn y (fun b q ↦ ?_) (fun y₁ y₂ hy₁ hy₂ ↦ ?_)
      · refine TensorProduct.inductionOn z (fun c s ↦ ?_) (fun z₁ z₂ hz₁ hz₂ ↦ ?_)
        · simp only [HomMagma.ofHomAlgebra_mul, HomMagma.ofHomAlgebra_twist,
            tensorMonoidAlgebra_twist_tmul, tensorMonoidAlgebra_mul_tmul]
          have ha := (HomMagma.ofHomAlgebra H).isHomAntiAssociative_iff.mp inferInstance a b c
          simp only [HomMagma.ofHomAlgebra_mul, HomMagma.ofHomAlgebra_twist] at ha
          rw [ha, TensorProduct.neg_tmul, mul_assoc]
        · simp only [HomMagma.ofHomAlgebra_mul, HomMagma.ofHomAlgebra_twist] at hz₁ hz₂ ⊢
          simp only [map_add, neg_add, hz₁, hz₂]
      · simp only [HomMagma.ofHomAlgebra_mul, HomMagma.ofHomAlgebra_twist] at hy₁ hy₂ ⊢
        simp only [map_add, LinearMap.add_apply, neg_add, hy₁, hy₂]
    · simp only [HomMagma.ofHomAlgebra_mul, HomMagma.ofHomAlgebra_twist] at hx₁ hx₂ ⊢
      simp only [map_add, LinearMap.add_apply, neg_add, hx₁, hx₂]

end HomAlgebra

/-- The `R`-linear operator `R̃ : A ⊗[R] R[Ω] →ₗ[R] A ⊗[R] R[Ω]` induced by an `Ω`-indexed
family `T : Ω → A →ₗ[R] A`, sending `a ⊗ₜ single ω 1 ↦ (T ω a) ⊗ₜ single ω 1`, constructed
via `MonoidAlgebra.basis` and `TensorProduct.lift`. -/
@[expose] noncomputable def rotaBaxterTensorMap (T : Ω → A →ₗ[R] A) :
    TensorProduct R A (MonoidAlgebra R Ω) →ₗ[R] TensorProduct R A (MonoidAlgebra R Ω) :=
  let φ : A →ₗ[R] (Ω → TensorProduct R A (MonoidAlgebra R Ω)) :=
    { toFun := fun a ω ↦ (T ω a) ⊗ₜ[R] MonoidAlgebra.single ω (1 : R)
      map_add' := fun a₁ a₂ ↦ by
        funext ω; simp only [map_add, TensorProduct.add_tmul, Pi.add_apply]
      map_smul' := fun r a ↦ by
        funext ω; simp only [map_smul, TensorProduct.smul_tmul', RingHom.id_apply, Pi.smul_apply] }
  TensorProduct.lift (((MonoidAlgebra.basis Ω R).constr R).toLinearMap.comp φ)

/-- Evaluation of `rotaBaxterTensorMap` on basis pure tensors `a ⊗ₜ MonoidAlgebra.single ω 1`. -/
@[simp, grind =]
theorem rotaBaxterTensorMap_single_one (T : Ω → A →ₗ[R] A) (a : A) (ω : Ω) :
    rotaBaxterTensorMap T (a ⊗ₜ[R] MonoidAlgebra.single ω (1 : R)) =
      (T ω a) ⊗ₜ[R] MonoidAlgebra.single ω (1 : R) := by
  change TensorProduct.lift _ (a ⊗ₜ[R] MonoidAlgebra.single ω (1 : R)) = _
  rw [TensorProduct.lift.tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ← MonoidAlgebra.basis_apply, Module.Basis.constr_basis]
  rfl

/-- Evaluation of `rotaBaxterTensorMap` on `a ⊗ₜ MonoidAlgebra.single ω r`. -/
theorem rotaBaxterTensorMap_single (T : Ω → A →ₗ[R] A) (a : A) (ω : Ω) (r : R) :
    rotaBaxterTensorMap T (a ⊗ₜ[R] MonoidAlgebra.single ω r) =
      (T ω a) ⊗ₜ[R] MonoidAlgebra.single ω r := by
  have hs : MonoidAlgebra.single ω r = r • MonoidAlgebra.single ω (1 : R) := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hs, TensorProduct.tmul_smul, LinearMap.map_smul, rotaBaxterTensorMap_single_one,
    ← TensorProduct.tmul_smul]

/-- When `T` is a Rota-Baxter family on `H`, `rotaBaxterTensorMap T` commutes with the
tensor-product twist `α̃`. -/
theorem rotaBaxterTensorMap_twist {H : HomAlgebra R A} [Semigroup Ω] {T : Ω → A →ₗ[R] A}
    (hT : IsRotaBaxterFamily H T) (x : TensorProduct R A (MonoidAlgebra R Ω)) :
    (HomAlgebra.tensorMonoidAlgebra H Ω).twist (rotaBaxterTensorMap T x) =
      rotaBaxterTensorMap T ((HomAlgebra.tensorMonoidAlgebra H Ω).twist x) := by
  refine TensorProduct.inductionOn x (fun a p ↦ ?_) (fun x₁ x₂ hx₁ hx₂ ↦ ?_)
  · refine MonoidAlgebra.induction_linear p ?_ (fun p₁ p₂ hp₁ hp₂ ↦ ?_) (fun ω r ↦ ?_)
    · simp only [TensorProduct.tmul_zero, map_zero]
    · simp only [TensorProduct.tmul_add, map_add, hp₁, hp₂]
    · simp only [rotaBaxterTensorMap_single, HomAlgebra.tensorMonoidAlgebra_twist_single,
        hT.map_twist]
  · simp only [map_add, hx₁, hx₂]

/-- When `T` is a Rota-Baxter family on `H`, `rotaBaxterTensorMap T` satisfies the weight-`0`
Rota-Baxter identity on `HomAlgebra.tensorMonoidAlgebra H Ω`. -/
theorem rotaBaxterTensorMap_mul {H : HomAlgebra R A} [Semigroup Ω] {T : Ω → A →ₗ[R] A}
    (hT : IsRotaBaxterFamily H T) (x y : TensorProduct R A (MonoidAlgebra R Ω)) :
    (HomAlgebra.tensorMonoidAlgebra H Ω).mul
        (rotaBaxterTensorMap T x) (rotaBaxterTensorMap T y) =
      rotaBaxterTensorMap T
        ((HomAlgebra.tensorMonoidAlgebra H Ω).mul (rotaBaxterTensorMap T x) y +
         (HomAlgebra.tensorMonoidAlgebra H Ω).mul x (rotaBaxterTensorMap T y)) := by
  refine TensorProduct.inductionOn x (fun a p ↦ ?_) (fun x₁ x₂ hx₁ hx₂ ↦ ?_)
  · refine TensorProduct.inductionOn y (fun b q ↦ ?_) (fun y₁ y₂ hy₁ hy₂ ↦ ?_)
    · refine MonoidAlgebra.induction_linear p ?_ (fun p₁ p₂ hp₁ hp₂ ↦ ?_) (fun l r₁ ↦ ?_)
      · simp only [TensorProduct.tmul_zero, map_zero, LinearMap.zero_apply, add_zero]
      · simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hp₁, hp₂]
        abel
      · refine MonoidAlgebra.induction_linear q ?_ (fun q₁ q₂ hq₁ hq₂ ↦ ?_) (fun w r₂ ↦ ?_)
        · simp only [TensorProduct.tmul_zero, map_zero, add_zero]
        · simp only [TensorProduct.tmul_add, map_add, hq₁, hq₂]
          abel
        · simp only [rotaBaxterTensorMap_single, HomAlgebra.tensorMonoidAlgebra_mul_single]
          rw [← TensorProduct.add_tmul, rotaBaxterTensorMap_single, hT.mul_rb]
    · simp only [map_add, hy₁, hy₂]
      abel
  · simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
    abel

/-- If `T` is a weight-`0` Rota-Baxter family on `H`, then `rotaBaxterTensorMap T` is a
weight-`0` Rota-Baxter operator on `HomAlgebra.tensorMonoidAlgebra H Ω`. -/
theorem isRotaBaxterOp_rotaBaxterTensorMap {H : HomAlgebra R A} [Semigroup Ω]
    {T : Ω → A →ₗ[R] A} (hT : IsRotaBaxterFamily H T) :
    IsRotaBaxterOp (HomAlgebra.tensorMonoidAlgebra H Ω) (rotaBaxterTensorMap T) :=
  (isRotaBaxterOp_iff _ _).mpr ⟨fun x ↦ (rotaBaxterTensorMap_twist hT x).symm,
    rotaBaxterTensorMap_mul hT⟩

end RotaBaxterFamily

/-! ### 5. Hom-Rhizaform Family Algebra Induced by a Rota-Baxter Family -/

section InducedRhizaformFamily

variable {R : Type u} [CommRing R] {Ω : Type*} {A : Type v} [AddCommGroup A] [Module R A]

namespace HomSplitFamilyAlgebra

/-- The split family Hom-algebra `(A, {≺_ω, ≻_ω | ω ∈ Ω}, α)` induced by a Hom-algebra
`H = (A, *, α)` and a family of `R`-linear operators `T : Ω → A →ₗ[R] A`, given by
`a ≺_ω b = a * T_ω(b)` and `a ≻_ω b = T_ω(a) * b`. -/
@[expose] def ofRotaBaxterFamily (H : HomAlgebra R A) (T : Ω → A →ₗ[R] A) :
    HomSplitFamilyAlgebra R Ω A where
  toHomModule := H.toHomModule
  prec ω := H.mul.compl₂ (T ω)
  succ ω := H.mul.comp (T ω)

/-- Twisting map of `ofRotaBaxterFamily H T`. -/
@[simp, grind =]
theorem ofRotaBaxterFamily_twist (H : HomAlgebra R A) (T : Ω → A →ₗ[R] A) (x : A) :
    (ofRotaBaxterFamily H T).twist x = H.twist x := rfl

/-- Left operation `a ≺_ω b = a * T_ω(b)` of `ofRotaBaxterFamily H T`. -/
@[simp, grind =]
theorem ofRotaBaxterFamily_prec (H : HomAlgebra R A) (T : Ω → A →ₗ[R] A) (ω : Ω) (a b : A) :
    (ofRotaBaxterFamily H T).prec ω a b = H.mul a (T ω b) := rfl

/-- Right operation `a ≻_ω b = T_ω(a) * b` of `ofRotaBaxterFamily H T`. -/
@[simp, grind =]
theorem ofRotaBaxterFamily_succ (H : HomAlgebra R A) (T : Ω → A →ₗ[R] A) (ω : Ω) (a b : A) :
    (ofRotaBaxterFamily H T).succ ω a b = H.mul (T ω a) b := rfl

end HomSplitFamilyAlgebra

/-- A weight-`0` Rota-Baxter family `T` on a multiplicative Hom-anti-associative algebra `H`
induces a Hom-rhizaform family algebra via `a ≺_ω b = a * T_ω(b)` and
`a ≻_ω b = T_ω(a) * b`. -/
theorem isHomRhizaformFamily_ofRotaBaxterFamily {H : HomAlgebra R A} {Ω : Type*} [Semigroup Ω]
    [(HomMagma.ofHomAlgebra H).IsHomAntiAssociative] {T : Ω → A →ₗ[R] A}
    (hT : IsRotaBaxterFamily H T) :
    (HomSplitFamilyAlgebra.ofRotaBaxterFamily H T).IsHomRhizaformFamily where
  map_prec ω x y := by
    simp only [HomSplitFamilyAlgebra.ofRotaBaxterFamily_twist,
      HomSplitFamilyAlgebra.ofRotaBaxterFamily_prec, H.map_mul, hT.map_twist]
  map_succ ω x y := by
    simp only [HomSplitFamilyAlgebra.ofRotaBaxterFamily_twist,
      HomSplitFamilyAlgebra.ofRotaBaxterFamily_succ, H.map_mul, hT.map_twist]
  prec_prec l w x y z := by
    have ha := (HomMagma.ofHomAlgebra H).isHomAntiAssociative_iff.mp inferInstance
      x (T l y) (T w z)
    simp only [HomMagma.ofHomAlgebra_mul, HomMagma.ofHomAlgebra_twist] at ha
    have ha' : H.mul (H.mul x (T l y)) (H.twist (T w z)) =
        -H.mul (H.twist x) (H.mul (T l y) (T w z)) := by rw [ha, neg_neg]
    simp only [HomSplitFamilyAlgebra.ofRotaBaxterFamily_prec,
      HomSplitFamilyAlgebra.ofRotaBaxterFamily_succ,
      HomSplitFamilyAlgebra.ofRotaBaxterFamily_twist]
    rw [← hT.map_twist w z, ha', add_comm (H.mul y (T w z)), hT.mul_rb]
  succ_prec l w x y z := by
    have ha := (HomMagma.ofHomAlgebra H).isHomAntiAssociative_iff.mp inferInstance
      (T l x) y (T w z)
    simp only [HomMagma.ofHomAlgebra_mul, HomMagma.ofHomAlgebra_twist] at ha
    have ha' : H.mul (H.mul (T l x) y) (H.twist (T w z)) =
        -H.mul (H.twist (T l x)) (H.mul y (T w z)) := by rw [ha, neg_neg]
    simp only [HomSplitFamilyAlgebra.ofRotaBaxterFamily_prec,
      HomSplitFamilyAlgebra.ofRotaBaxterFamily_succ,
      HomSplitFamilyAlgebra.ofRotaBaxterFamily_twist]
    rw [← hT.map_twist w z, ha', hT.map_twist]
  total_succ l w x y z := by
    have ha := (HomMagma.ofHomAlgebra H).isHomAntiAssociative_iff.mp inferInstance
      (T l x) (T w y) z
    simp only [HomMagma.ofHomAlgebra_mul, HomMagma.ofHomAlgebra_twist] at ha
    have ha' : H.mul (H.mul (T l x) (T w y)) (H.twist z) =
        -H.mul (H.twist (T l x)) (H.mul (T w y) z) := by rw [ha, neg_neg]
    simp only [HomSplitFamilyAlgebra.ofRotaBaxterFamily_prec,
      HomSplitFamilyAlgebra.ofRotaBaxterFamily_succ,
      HomSplitFamilyAlgebra.ofRotaBaxterFamily_twist]
    rw [add_comm (H.mul x (T w y)), ← hT.mul_rb, ha', hT.map_twist]

end InducedRhizaformFamily

/-! ### 6. Concrete Nontrivial Witness Over `ℚ` and `Multiplicative ℕ` -/

section Witness

private lemma threeDim_twist_apply (x : Fin 3 → ℚ) :
    threeDimTwistedAntiAssoc.twist x = ![2 * x 0, 4 * x 1, 8 * x 2] := rfl

private lemma threeDim_mul_apply (x y : Fin 3 → ℚ) :
    threeDimTwistedAntiAssoc.mul x y = ![0, x 0 * y 0, x 1 * y 0 - x 0 * y 1] := rfl

/-- A non-constant Rota-Baxter family `T : Multiplicative ℕ → (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)`
on `threeDimTwistedAntiAssoc`, given on coordinates by
`T_n(x₀, x₁, x₂) = (x₀ / (n + 1), x₁ / (n + 2), x₂ / (n + 3))`. -/
@[expose] def witnessRBFamily (ω : Multiplicative ℕ) : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun x := ![x 0 / ((ω.toAdd : ℚ) + 1), x 1 / ((ω.toAdd : ℚ) + 2),
    x 2 / ((ω.toAdd : ℚ) + 3)]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [add_div]
  map_smul' r x := by
    ext i
    fin_cases i <;> simp [mul_div_assoc]

/-- Evaluation of `witnessRBFamily` on a vector `x : Fin 3 → ℚ`. -/
@[simp]
theorem witnessRBFamily_apply (ω : Multiplicative ℕ) (x : Fin 3 → ℚ) :
    witnessRBFamily ω x = ![x 0 / ((ω.toAdd : ℚ) + 1), x 1 / ((ω.toAdd : ℚ) + 2),
      x 2 / ((ω.toAdd : ℚ) + 3)] := rfl

/-- `witnessRBFamily` is a genuine weight-`0` Rota-Baxter family on the twisted
Hom-anti-associative algebra `threeDimTwistedAntiAssoc`. -/
theorem isRotaBaxterFamily_witnessRBFamily :
    IsRotaBaxterFamily threeDimTwistedAntiAssoc witnessRBFamily where
  left ω x := by
    ext i
    rw [threeDim_twist_apply, witnessRBFamily_apply, witnessRBFamily_apply, threeDim_twist_apply]
    fin_cases i <;> dsimp <;> ring
  right l w a b := by
    have hm1 : (l.toAdd : ℚ) + 1 ≠ 0 := by positivity
    have hm2 : (l.toAdd : ℚ) + 2 ≠ 0 := by positivity
    have hn1 : (w.toAdd : ℚ) + 1 ≠ 0 := by positivity
    have hn2 : (w.toAdd : ℚ) + 2 ≠ 0 := by positivity
    have hmn2 : (l.toAdd : ℚ) + (w.toAdd : ℚ) + 2 ≠ 0 := by positivity
    have hmn3 : (l.toAdd : ℚ) + (w.toAdd : ℚ) + 3 ≠ 0 := by positivity
    ext i
    rw [threeDim_mul_apply, witnessRBFamily_apply, threeDim_mul_apply, threeDim_mul_apply,
      witnessRBFamily_apply, witnessRBFamily_apply]
    simp only [toAdd_mul, Nat.cast_add]
    fin_cases i
    · dsimp; ring
    · dsimp; field_simp; ring
    · dsimp; field_simp; ring

/-- The induced Hom-split family algebra on `Fin 3 → ℚ` over `Multiplicative ℕ` is a genuine
nontrivial Hom-rhizaform family algebra. -/
instance instIsHomRhizaformFamily_witness :
    (HomSplitFamilyAlgebra.ofRotaBaxterFamily
      threeDimTwistedAntiAssoc witnessRBFamily).IsHomRhizaformFamily :=
  isHomRhizaformFamily_ofRotaBaxterFamily isRotaBaxterFamily_witnessRBFamily

/-- Joint non-degeneracy of the `ℚ` witness: twisted (`α ≠ id`), non-constant in `ω`, with
non-vanishing `prec`, `succ`, and associated Hom-anti-associative product. -/
theorem witness_nontrivial :
    (HomSplitFamilyAlgebra.ofRotaBaxterFamily threeDimTwistedAntiAssoc witnessRBFamily).twist ≠
        LinearMap.id ∧
      (HomSplitFamilyAlgebra.ofRotaBaxterFamily threeDimTwistedAntiAssoc witnessRBFamily).prec
        (Multiplicative.ofAdd 0) ![1, 0, 0] ![1, 0, 0] ≠
      (HomSplitFamilyAlgebra.ofRotaBaxterFamily threeDimTwistedAntiAssoc witnessRBFamily).prec
        (Multiplicative.ofAdd 1) ![1, 0, 0] ![1, 0, 0] ∧
      (HomSplitFamilyAlgebra.ofRotaBaxterFamily threeDimTwistedAntiAssoc
          witnessRBFamily).totalFamilyMagma.mul
        (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1) ![1, 0, 0] ![1, 0, 0] ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv := LinearMap.congr_fun h ![1, 0, 0]
    have hv0 := congrFun hv 0
    rw [HomSplitFamilyAlgebra.ofRotaBaxterFamily_twist, threeDim_twist_apply] at hv0
    norm_num at hv0
  · have hv1 := congrFun h 1
    simp only [HomSplitFamilyAlgebra.ofRotaBaxterFamily_prec, threeDim_mul_apply,
      witnessRBFamily_apply] at hv1
    norm_num at hv1
  · have hv1 := congrFun h 1
    simp only [HomSplitFamilyAlgebra.totalFamilyMagma_mul,
      HomSplitFamilyAlgebra.ofRotaBaxterFamily_prec,
      HomSplitFamilyAlgebra.ofRotaBaxterFamily_succ,
      threeDim_mul_apply, witnessRBFamily_apply] at hv1
    norm_num at hv1

/-- End-to-end check on the tensor-product Hom-algebra `threeDimTwistedAntiAssoc ⊗ ℚ[ℕ]`:
it is Hom-anti-associative, and `rotaBaxterTensorMap witnessRBFamily` is a weight-`0`
Rota-Baxter operator on it (`IsRotaBaxterOp`). -/
theorem witness_tensor_rotaBaxter :
    (HomMagma.ofHomAlgebra
      (HomAlgebra.tensorMonoidAlgebra threeDimTwistedAntiAssoc
        (Multiplicative ℕ))).IsHomAntiAssociative ∧
      IsRotaBaxterOp
        (HomAlgebra.tensorMonoidAlgebra threeDimTwistedAntiAssoc (Multiplicative ℕ))
        (rotaBaxterTensorMap witnessRBFamily) :=
  ⟨inferInstance, isRotaBaxterOp_rotaBaxterTensorMap isRotaBaxterFamily_witnessRBFamily⟩

/-- Counterexample for the prose remark on `α = id`: even over `Unit`, a multiplicative
Hom-anti-associative family algebra with `α = id` is anti-associative rather than associative. -/
theorem not_associative_of_untwisted_isHomAntiAssocFamily :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℚ A) (H : HomFamilyMagma ℚ Unit A),
      H.twist = LinearMap.id ∧ H.IsMultiplicativeFamily ∧ H.IsHomAntiAssocFamily ∧
      ∃ x y z : A, H.mul () () (H.mul () () x y) z ≠ H.mul () () x (H.mul () () y z) := by
  let M : HomMagma ℚ (Fin 3 → ℚ) :=
    { twist := LinearMap.id
      mul := threeDimTwistedAntiAssoc.mul }
  have hM : M.IsHomAntiAssociative := ⟨fun x y z ↦ by
    ext i
    change threeDimTwistedAntiAssoc.mul x (threeDimTwistedAntiAssoc.mul y z) i =
      -(threeDimTwistedAntiAssoc.mul (threeDimTwistedAntiAssoc.mul x y) z) i
    rw [threeDim_mul_apply, threeDim_mul_apply, threeDim_mul_apply, threeDim_mul_apply]
    fin_cases i <;> dsimp <;> ring⟩
  refine ⟨Fin 3 → ℚ, inferInstance, inferInstance, HomFamilyMagma.ofHomMagma M, rfl,
    ⟨fun _ _ _ _ ↦ rfl⟩,
    (HomFamilyMagma.isHomAntiAssocFamily_ofHomMagma_iff M).mpr hM,
    ![1, 0, 0], ![1, 0, 0], ![1, 0, 0], fun h ↦ ?_⟩
  have h2 := congrFun h 2
  change threeDimTwistedAntiAssoc.mul (threeDimTwistedAntiAssoc.mul ![1, 0, 0] ![1, 0, 0])
      ![1, 0, 0] 2 =
    threeDimTwistedAntiAssoc.mul ![1, 0, 0]
      (threeDimTwistedAntiAssoc.mul ![1, 0, 0] ![1, 0, 0]) 2 at h2
  simp only [threeDim_mul_apply] at h2
  norm_num at h2

end Witness

end Papers.arxiv_2512_06798
