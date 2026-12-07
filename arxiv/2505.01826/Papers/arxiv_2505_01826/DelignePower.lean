module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Noah Lanier, "Anomalous Actions of Groups on Tensor Categories", arXiv:2505.01826v2 (2025),
https://arxiv.org/abs/2505.01826. Original paper copyright (c) 2025 Noah Lanier, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.CategoryTheory.Monoidal.CrossedProduct
public import PaperLib.CategoryTheory.Monoidal.PointedFusion.Defs
public import PaperLib.CategoryTheory.Monoidal.PointedFusion.Rigid
public import Mathlib.Algebra.Module.Injective
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Preadditive.Mat
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import TauCeti.CategoryTheory.Linear.Mat
public import TauCeti.CategoryTheory.Monoidal.Envelope.Mat.Basic
public import TauCeti.CategoryTheory.Monoidal.Grading.Classification
public import TauCeti.CategoryTheory.Monoidal.Grading.Universal
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.CategoryTheory.Monoidal.Linear
import TauCeti.CategoryTheory.Preadditive.Mat

/-!
# Deligne Tensor Powers, Permutation Actions, and Grading Characters

Formalizes the categorical Deligne tensor power $\mathcal{C}^{\boxtimes n}$, the standard
permutation action of $S_n = \mathrm{Equiv.Perm}(\mathrm{Fin}\,n)$, diagonal lifts of monoidal
automorphisms of the identity functor, and the universal grading character extension bridge used
for Example 4.2 and the Section 4.2 generalization of Noah Lanier, "Anomalous Actions of Groups
on Tensor Categories" (`arXiv:2505.01826v2`).

## Main declarations

* `PureBoxPower`, `DelignePower`: the $n$-fold pure box product (with `PiTensorProduct` morphism
  spaces) and its additive envelope `Mat_ (PureBoxPower k n C)` carrying `Category`, `Preadditive`,
  `Linear k`, `MonoidalCategory`, `MonoidalPreadditive`, and scoped `MonoidalLinear k`.
* `permPureFunctor`, `permFunctor`, `permMonoidalAction`: standard $S_n$ categorical permutation
  action on `DelignePower k n C`.
* `diagMonoidalAut`, `diagMonoidalAutHom`, `permMonoidalAction_map_diagMonoidalAut`,
  `diagMonoidalAutHom_injective`: diagonal lift of `Aut (LaxMonoidalFunctor.of (𝟭 C))` to an
  $S_n$-invariant monoidal automorphism of `𝟭 (DelignePower k n C)`.
* `exists_char_extension`, `exists_zmodChar_of_injective`, `zmod2SignChar`,
  `exists_zmod2SignChar_of_injective`, `zmodPrimitiveChar`, `exists_zmodPrimitiveChar_of_injective`:
  Baer divisibility character extension to `ℂˣ`.
* `monoidalAutOfGradingChar`, `pointedGradedVecUniversalGradingEquiv`: EGNO Prop 4.14.3 bridge
  and canonical isomorphism `TauCeti.universalGradingGroup (PointedGradedVec k G ω) ≃* G`.

## Source correspondence

* `Anomalous_Actions_of_Groups_on_Tensor_Categories.tex`
  (`arXiv:2505.01826v2`): Section 4.2 (Example 4.2 and general finite-group construction).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace Papers.arxiv_2505_01826

universe w u v u₁ u₂

/-! ### Pure Deligne Box Power and Matrix Additive Envelope -/

section PureBoxPower

/-- An object of the pure $n$-fold Deligne box product of `C` over `k`: an `n`-tuple of objects
of `C`, with morphism spaces given by `n`-fold `k`-tensor products of Hom-spaces. -/
@[ext]
structure PureBoxPower (k : Type w) (n : ℕ) (C : Type u) where
  /-- The underlying `n`-tuple of objects of `C`. -/
  obj : Fin n → C

namespace PureBoxPower

section LinearCat

variable {k : Type w} [CommRing k] {n : ℕ}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- Bilinear composition map on `n`-fold `k`-tensor products of Hom-spaces. -/
def compBilin (X Y Z : PureBoxPower k n C) :
    (⨂[k] i, (X.obj i ⟶ Y.obj i)) →ₗ[k]
      (⨂[k] i, (Y.obj i ⟶ Z.obj i)) →ₗ[k]
      (⨂[k] i, (X.obj i ⟶ Z.obj i)) :=
  PiTensorProduct.map₂ fun i ↦ Linear.comp (S := k) (X.obj i) (Y.obj i) (Z.obj i)

@[simp]
theorem compBilin_tprod_tprod {X Y Z : PureBoxPower k n C}
    (f : ∀ i : Fin n, X.obj i ⟶ Y.obj i) (g : ∀ i : Fin n, Y.obj i ⟶ Z.obj i) :
    compBilin X Y Z (PiTensorProduct.tprod k f) (PiTensorProduct.tprod k g) =
      PiTensorProduct.tprod k fun i ↦ f i ≫ g i := by
  rw [compBilin, PiTensorProduct.map₂_tprod_tprod]
  simp

/-- Category structure on `PureBoxPower k n C` with `PiTensorProduct k` morphism spaces. -/
instance instCategory : Category.{max w v} (PureBoxPower k n C) where
  Hom X Y := ⨂[k] i : Fin n, (X.obj i ⟶ Y.obj i)
  id X := PiTensorProduct.tprod k fun i ↦ 𝟙 (X.obj i)
  comp {X Y Z} f g := compBilin X Y Z f g
  id_comp {X Y} f := PiTensorProduct.induction_on f
    (fun r g ↦ by rw [map_smul, compBilin_tprod_tprod]; simp)
    (fun _ _ hx hy ↦ by rw [map_add, hx, hy])
  comp_id {X Y} f := PiTensorProduct.induction_on f
    (fun r g ↦ by rw [map_smul, LinearMap.smul_apply, compBilin_tprod_tprod]; simp)
    (fun _ _ hx hy ↦ by rw [map_add, LinearMap.add_apply, hx, hy])
  assoc {W X Y Z} f g h := PiTensorProduct.induction_on f
    (fun r₁ f' ↦ PiTensorProduct.induction_on g
      (fun r₂ g' ↦ PiTensorProduct.induction_on h
        (fun r₃ h' ↦ by
          simp only [map_smul, LinearMap.smul_apply, compBilin_tprod_tprod, Category.assoc])
        (fun _ _ hx hy ↦ by simp only [map_add, hx, hy]))
      (fun _ _ hx hy ↦ by simp only [map_add, LinearMap.add_apply, hx, hy]))
    (fun _ _ hx hy ↦ by simp only [map_add, LinearMap.add_apply, hx, hy])

/-- Pure tensor morphism in `PureBoxPower k n C` from an `n`-tuple of morphisms in `C`. -/
def tprodHom {X Y : PureBoxPower k n C} (f : ∀ i : Fin n, X.obj i ⟶ Y.obj i) : X ⟶ Y :=
  PiTensorProduct.tprod k f

/-- Explicit formula for the identity morphism on `PureBoxPower k n C`. -/
theorem id_def (X : PureBoxPower k n C) :
    (𝟙 X : X ⟶ X) = tprodHom fun i ↦ 𝟙 (X.obj i) := rfl

/-- Explicit formula for composition on `PureBoxPower k n C`. -/
theorem comp_def {X Y Z : PureBoxPower k n C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = compBilin X Y Z f g := rfl

/-- Composition of pure tensor morphisms in `PureBoxPower k n C`. -/
@[simp]
theorem tprodHom_comp {X Y Z : PureBoxPower k n C}
    (f : ∀ i : Fin n, X.obj i ⟶ Y.obj i) (g : ∀ i : Fin n, Y.obj i ⟶ Z.obj i) :
    tprodHom f ≫ tprodHom g = tprodHom fun i ↦ f i ≫ g i :=
  compBilin_tprod_tprod f g

/-- Preadditive structure on `PureBoxPower k n C` inherited from `PiTensorProduct k`. -/
instance instPreadditive : Preadditive (PureBoxPower k n C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (⨂[k] i : Fin n, (X.obj i ⟶ Y.obj i)))
  add_comp _ _ _ f f' g := by rw [comp_def, map_add, LinearMap.add_apply]; rfl
  comp_add _ _ _ f g g' := by rw [comp_def, map_add]; rfl

/-- `k`-linear structure on `PureBoxPower k n C`. -/
instance instLinear : Linear k (PureBoxPower k n C) where
  homModule X Y := inferInstanceAs (Module k (⨂[k] i : Fin n, (X.obj i ⟶ Y.obj i)))
  smul_comp _ _ _ r f g := by rw [comp_def, map_smul, LinearMap.smul_apply]; rfl
  comp_smul _ _ _ f r g := by rw [comp_def, map_smul]; rfl

/-- Induction principle on morphisms in `PureBoxPower k n C` generated by pure tensors. -/
theorem hom_induction {X Y : PureBoxPower k n C} {motive : (X ⟶ Y) → Prop} (f : X ⟶ Y)
    (smul_tprod : ∀ (r : k) (g : ∀ i : Fin n, X.obj i ⟶ Y.obj i), motive (r • tprodHom g))
    (add : ∀ x y : X ⟶ Y, motive x → motive y → motive (x + y)) : motive f :=
  PiTensorProduct.induction_on f smul_tprod add

end LinearCat

section MonoidalCat

variable {k : Type w} [CommRing k] {n : ℕ}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Bilinear tensor product of morphisms in `C`. -/
def tensorHomBilin (X₁ Y₁ X₂ Y₂ : C) :
    (X₁ ⟶ Y₁) →ₗ[k] (X₂ ⟶ Y₂) →ₗ[k] (X₁ ⊗ X₂ ⟶ Y₁ ⊗ Y₂) where
  toFun f :=
    { toFun := fun g ↦ f ⊗ₘ g
      map_add' := fun g₁ g₂ ↦ MonoidalPreadditive.tensor_add f g₁ g₂
      map_smul' := fun r g ↦ CategoryTheory.tensorHom_smul r f g }
  map_add' f₁ f₂ := LinearMap.ext fun g ↦ MonoidalPreadditive.add_tensor f₁ f₂ g
  map_smul' r f := LinearMap.ext fun g ↦ CategoryTheory.smul_tensorHom r f g

/-- Bilinear tensor product of morphisms on `PureBoxPower k n C`. -/
def tensorHomBilinPure (X₁ Y₁ X₂ Y₂ : PureBoxPower k n C) :
    (X₁ ⟶ Y₁) →ₗ[k] (X₂ ⟶ Y₂) →ₗ[k]
      (PureBoxPower.mk (k := k) (fun i ↦ X₁.obj i ⊗ X₂.obj i) ⟶
        PureBoxPower.mk (k := k) (fun i ↦ Y₁.obj i ⊗ Y₂.obj i)) :=
  PiTensorProduct.map₂ fun i ↦ tensorHomBilin (k := k) (X₁.obj i) (Y₁.obj i) (X₂.obj i) (Y₂.obj i)

/-- Monoidal structure data on `PureBoxPower k n C`, taken componentwise. -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct (PureBoxPower k n C) where
  tensorObj X Y := ⟨fun i ↦ X.obj i ⊗ Y.obj i⟩
  tensorUnit := ⟨fun _ ↦ 𝟙_ C⟩
  tensorHom {X₁ Y₁ X₂ Y₂} f g := tensorHomBilinPure X₁ Y₁ X₂ Y₂ f g
  whiskerLeft X {Y₁ Y₂} g := tensorHomBilinPure X X Y₁ Y₂ (𝟙 X) g
  whiskerRight {X₁ X₂} f Y := tensorHomBilinPure X₁ X₂ Y Y f (𝟙 Y)
  associator X Y Z :=
    { hom := tprodHom fun i ↦ (α_ (X.obj i) (Y.obj i) (Z.obj i)).hom
      inv := tprodHom fun i ↦ (α_ (X.obj i) (Y.obj i) (Z.obj i)).inv
      hom_inv_id := by rw [tprodHom_comp]; simp [id_def]
      inv_hom_id := by rw [tprodHom_comp]; simp [id_def] }
  leftUnitor X :=
    { hom := tprodHom fun i ↦ (λ_ (X.obj i)).hom
      inv := tprodHom fun i ↦ (λ_ (X.obj i)).inv
      hom_inv_id := by rw [tprodHom_comp]; simp [id_def]
      inv_hom_id := by rw [tprodHom_comp]; simp [id_def] }
  rightUnitor X :=
    { hom := tprodHom fun i ↦ (ρ_ (X.obj i)).hom
      inv := tprodHom fun i ↦ (ρ_ (X.obj i)).inv
      hom_inv_id := by rw [tprodHom_comp]; simp [id_def]
      inv_hom_id := by rw [tprodHom_comp]; simp [id_def] }

@[simp] theorem tensorObj_obj (X Y : PureBoxPower k n C) (i : Fin n) :
    (X ⊗ Y).obj i = X.obj i ⊗ Y.obj i := rfl

@[simp] theorem tensorUnit_obj (i : Fin n) : (𝟙_ (PureBoxPower k n C)).obj i = 𝟙_ C := rfl

/-- Tensor product of pure tensor morphisms in `PureBoxPower k n C`. -/
@[simp]
theorem tprodHom_tensorHom {X₁ Y₁ X₂ Y₂ : PureBoxPower k n C}
    (f : ∀ i : Fin n, X₁.obj i ⟶ Y₁.obj i) (g : ∀ i : Fin n, X₂.obj i ⟶ Y₂.obj i) :
    tprodHom f ⊗ₘ tprodHom g =
      tprodHom (X := X₁ ⊗ X₂) (Y := Y₁ ⊗ Y₂) fun i ↦ f i ⊗ₘ g i :=
  PiTensorProduct.map₂_tprod_tprod _ f g

@[simp] theorem associator_hom (X Y Z : PureBoxPower k n C) :
    (α_ X Y Z).hom = tprodHom fun i ↦ (α_ (X.obj i) (Y.obj i) (Z.obj i)).hom := rfl

@[simp] theorem leftUnitor_hom (X : PureBoxPower k n C) :
    (λ_ X).hom = tprodHom fun i ↦ (λ_ (X.obj i)).hom := rfl

@[simp] theorem rightUnitor_hom (X : PureBoxPower k n C) :
    (ρ_ X).hom = tprodHom fun i ↦ (ρ_ (X.obj i)).hom := rfl

private theorem tensorHom_add_left {X₁ Y₁ X₂ Y₂ : PureBoxPower k n C}
    (f₁ f₂ : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : (f₁ + f₂) ⊗ₘ g = f₁ ⊗ₘ g + f₂ ⊗ₘ g := by
  change tensorHomBilinPure X₁ Y₁ X₂ Y₂ (f₁ + f₂) g = _; rw [map_add, LinearMap.add_apply]; rfl

private theorem tensorHom_add_right {X₁ Y₁ X₂ Y₂ : PureBoxPower k n C}
    (f : X₁ ⟶ Y₁) (g₁ g₂ : X₂ ⟶ Y₂) : f ⊗ₘ (g₁ + g₂) = f ⊗ₘ g₁ + f ⊗ₘ g₂ := by
  change tensorHomBilinPure X₁ Y₁ X₂ Y₂ f (g₁ + g₂) = _; rw [map_add]; rfl

private theorem tensorHom_smul_left {X₁ Y₁ X₂ Y₂ : PureBoxPower k n C}
    (r : k) (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : (r • f) ⊗ₘ g = r • (f ⊗ₘ g) := by
  change tensorHomBilinPure X₁ Y₁ X₂ Y₂ (r • f) g = _; rw [map_smul, LinearMap.smul_apply]; rfl

private theorem tensorHom_smul_right {X₁ Y₁ X₂ Y₂ : PureBoxPower k n C}
    (f : X₁ ⟶ Y₁) (r : k) (g : X₂ ⟶ Y₂) : f ⊗ₘ (r • g) = r • (f ⊗ₘ g) := by
  change tensorHomBilinPure X₁ Y₁ X₂ Y₂ f (r • g) = _; rw [map_smul]; rfl

/-- Monoidal category structure on `PureBoxPower k n C`. -/
instance instMonoidalCategory : MonoidalCategory (PureBoxPower k n C) :=
  .ofTensorHom
    (id_tensorHom_id := fun X Y ↦ by
      simp only [id_def, tprodHom_tensorHom, CategoryTheory.MonoidalCategory.id_tensorHom_id]
      rfl)
    (id_tensorHom := fun _ _ _ _ ↦ rfl)
    (tensorHom_id := fun _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦ by
      induction f₁ using hom_induction with
      | smul_tprod r₁ a₁ =>
        induction f₂ using hom_induction with
        | smul_tprod r₂ a₂ =>
          induction g₁ using hom_induction with
          | smul_tprod r₃ b₁ =>
            induction g₂ using hom_induction with
            | smul_tprod r₄ b₂ =>
              simp only [tensorHom_smul_left, tensorHom_smul_right, Linear.smul_comp,
                Linear.comp_smul, tprodHom_tensorHom, tprodHom_comp,
                CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom, smul_smul]
              congr 1; ring
            | add _ _ hx hy => simp only [tensorHom_add_right, Preadditive.comp_add, hx, hy]
          | add _ _ hx hy => simp only [tensorHom_add_left, Preadditive.comp_add, hx, hy]
        | add _ _ hx hy => simp only [tensorHom_add_right, Preadditive.add_comp, hx, hy]
      | add _ _ hx hy => simp only [tensorHom_add_left, Preadditive.add_comp, hx, hy])
    (associator_naturality := fun f₁ f₂ f₃ ↦ by
      induction f₁ using hom_induction with
      | smul_tprod r₁ a₁ =>
        induction f₂ using hom_induction with
        | smul_tprod r₂ a₂ =>
          induction f₃ using hom_induction with
          | smul_tprod r₃ a₃ =>
            simp only [tensorHom_smul_left, tensorHom_smul_right, Linear.smul_comp,
              Linear.comp_smul, associator_hom, tprodHom_tensorHom, tprodHom_comp,
              CategoryTheory.MonoidalCategory.associator_naturality]
          | add _ _ hx hy =>
            simp only [tensorHom_add_right, Preadditive.add_comp, Preadditive.comp_add, hx, hy]
        | add _ _ hx hy =>
          simp only [tensorHom_add_left, tensorHom_add_right, Preadditive.add_comp,
            Preadditive.comp_add, hx, hy]
      | add _ _ hx hy =>
        simp only [tensorHom_add_left, Preadditive.add_comp, Preadditive.comp_add, hx, hy])
    (leftUnitor_naturality := fun f ↦ by
      induction f using hom_induction with
      | smul_tprod r a =>
        change (𝟙 _ ⊗ₘ (r • tprodHom a)) ≫ (λ_ _).hom = (λ_ _).hom ≫ (r • tprodHom a)
        simp only [tensorHom_smul_right, Linear.smul_comp, Linear.comp_smul, id_def,
          leftUnitor_hom, tprodHom_tensorHom, tprodHom_comp]
        congr 2; ext i; simp
      | add x y hx hy =>
        change (𝟙 _ ⊗ₘ (x + y)) ≫ (λ_ _).hom = (λ_ _).hom ≫ (x + y)
        rw [tensorHom_add_right, Preadditive.add_comp, Preadditive.comp_add]
        exact congrArg₂ (· + ·) hx hy)
    (rightUnitor_naturality := fun f ↦ by
      induction f using hom_induction with
      | smul_tprod r a =>
        change ((r • tprodHom a) ⊗ₘ 𝟙 _) ≫ (ρ_ _).hom = (ρ_ _).hom ≫ (r • tprodHom a)
        simp only [tensorHom_smul_left, Linear.smul_comp, Linear.comp_smul, id_def,
          rightUnitor_hom, tprodHom_tensorHom, tprodHom_comp]
        congr 2; ext i; simp
      | add x y hx hy =>
        change ((x + y) ⊗ₘ 𝟙 _) ≫ (ρ_ _).hom = (ρ_ _).hom ≫ (x + y)
        rw [tensorHom_add_left, Preadditive.add_comp, Preadditive.comp_add]
        exact congrArg₂ (· + ·) hx hy)
    (pentagon := fun W X Y Z ↦ by
      change ((α_ W X Y).hom ⊗ₘ 𝟙 Z) ≫ (α_ W (X ⊗ Y) Z).hom ≫ (𝟙 W ⊗ₘ (α_ X Y Z).hom) =
        (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom
      simp only [id_def, associator_hom, tprodHom_tensorHom, tprodHom_comp]
      congr 1; ext i; simp)
    (triangle := fun X Y ↦ by
      change (α_ X (𝟙_ _) Y).hom ≫ (𝟙 X ⊗ₘ (λ_ Y).hom) = (ρ_ X).hom ⊗ₘ 𝟙 Y
      simp only [id_def, associator_hom, leftUnitor_hom, rightUnitor_hom,
        tprodHom_tensorHom, tprodHom_comp]
      congr 1; ext i; simp)

/-- Monoidal preadditive structure on `PureBoxPower k n C`. -/
instance instMonoidalPreadditive : MonoidalPreadditive (PureBoxPower k n C) where
  whiskerLeft_zero {X Y Z} := by change tensorHomBilinPure X X Y Z (𝟙 X) 0 = 0; simp
  zero_whiskerRight {X Y Z} := by change tensorHomBilinPure Y Z X X 0 (𝟙 X) = 0; simp
  whiskerLeft_add {X _ _} g₁ g₂ := by
    rw [← id_tensorHom, ← id_tensorHom, ← id_tensorHom]; exact tensorHom_add_right (𝟙 X) g₁ g₂
  add_whiskerRight {X _ _} f₁ f₂ := by
    rw [← tensorHom_id, ← tensorHom_id, ← tensorHom_id]; exact tensorHom_add_left f₁ f₂ (𝟙 X)

/-- Monoidal `k`-linear structure on `PureBoxPower k n C`. -/
instance instMonoidalLinear : MonoidalLinear k (PureBoxPower k n C) where
  whiskerLeft_smul X {_ _} r g := by
    rw [← id_tensorHom, ← id_tensorHom]; exact tensorHom_smul_right (𝟙 X) r g
  smul_whiskerRight r {_ _} f Z := by
    rw [← tensorHom_id, ← tensorHom_id]; exact tensorHom_smul_left r f (𝟙 Z)

end MonoidalCat

end PureBoxPower

/-- Scoped `MonoidalLinear` instance on the additive matrix envelope `Mat_ D` of a `k`-linear
monoidal category `D`. -/
scoped instance instMonoidalLinearMat {k : Type w} [CommRing k]
    {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] :
    MonoidalLinear k (Mat_ D) where
  whiskerLeft_smul M N₁ N₂ r g := by
    ext p q; simp [Mat_.whiskerLeft_apply, Mat_.smul_apply, CategoryTheory.tensorHom_smul]
  smul_whiskerRight r M₁ M₂ f N := by
    ext p q; simp [Mat_.whiskerRight_apply, Mat_.smul_apply, CategoryTheory.smul_tensorHom]

/-- The $n$-fold Deligne tensor power $\mathcal{C}^{\boxtimes n}$ of a `k`-linear category `C`,
constructed as the additive matrix envelope `Mat_` of the pure $n$-fold box product
`PureBoxPower k n C`. -/
abbrev DelignePower (k : Type w) (n : ℕ) (C : Type u) :=
  Mat_ (PureBoxPower k n C)

end PureBoxPower

/-! ### Standard Categorical Permutation Action of $S_n$ on `DelignePower k n C` -/

section PermAction

variable (k : Type w) [CommRing k] (n : ℕ)
  (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

/-- The permutation endofunctor of `PureBoxPower k n C` induced by `σ : Equiv.Perm (Fin n)` via
left coordinate permutation `i ↦ X.obj (σ.symm i)` and `PiTensorProduct.reindex`. -/
def permPureFunctor (σ : Equiv.Perm (Fin n)) :
    PureBoxPower k n C ⥤ PureBoxPower k n C where
  obj X := ⟨fun i ↦ X.obj (σ.symm i)⟩
  map {X Y} f := PiTensorProduct.reindex k (fun i ↦ X.obj i ⟶ Y.obj i) σ f
  map_id X := by
    change PiTensorProduct.reindex k _ σ (PureBoxPower.tprodHom fun i ↦ 𝟙 (X.obj i)) = _
    rw [PureBoxPower.tprodHom, PiTensorProduct.reindex_tprod]; rfl
  map_comp {X Y Z} f g := by
    let F : PureBoxPower k n C → PureBoxPower k n C := fun W ↦ ⟨fun i ↦ W.obj (σ.symm i)⟩
    have hadd : ∀ {A B : PureBoxPower k n C} (u v : A ⟶ B),
        (PiTensorProduct.reindex k (fun i ↦ A.obj i ⟶ B.obj i) σ (u + v) : F A ⟶ F B) =
        (PiTensorProduct.reindex k (fun i ↦ A.obj i ⟶ B.obj i) σ u : F A ⟶ F B) +
        (PiTensorProduct.reindex k (fun i ↦ A.obj i ⟶ B.obj i) σ v : F A ⟶ F B) :=
      fun u v ↦ (PiTensorProduct.reindex k (fun i ↦ _ ⟶ _) σ).map_add u v
    have hsmul : ∀ {A B : PureBoxPower k n C} (r : k) (u : A ⟶ B),
        (PiTensorProduct.reindex k (fun i ↦ A.obj i ⟶ B.obj i) σ (r • u) : F A ⟶ F B) =
        r • (PiTensorProduct.reindex k (fun i ↦ A.obj i ⟶ B.obj i) σ u : F A ⟶ F B) :=
      fun r u ↦ (PiTensorProduct.reindex k (fun i ↦ _ ⟶ _) σ).map_smul r u
    have htp : ∀ {A B : PureBoxPower k n C} (u : ∀ i, A.obj i ⟶ B.obj i),
        (PiTensorProduct.reindex k (fun i ↦ A.obj i ⟶ B.obj i) σ (PureBoxPower.tprodHom u) :
          F A ⟶ F B) =
        PureBoxPower.tprodHom (X := F A) (Y := F B) fun i ↦ u (σ.symm i) :=
      fun u ↦ PiTensorProduct.reindex_tprod σ u
    induction f using PureBoxPower.hom_induction with
    | smul_tprod r₁ a =>
      induction g using PureBoxPower.hom_induction with
      | smul_tprod r₂ b =>
        rw [Linear.smul_comp, Linear.comp_smul, hsmul, hsmul, hsmul, hsmul,
          Linear.smul_comp, Linear.comp_smul, PureBoxPower.tprodHom_comp, htp, htp, htp,
          PureBoxPower.tprodHom_comp]
      | add _ _ hx hy =>
        rw [Preadditive.comp_add, hadd, hadd, hx, hy]
        exact (Preadditive.comp_add _ _ _ _ _ _).symm
    | add _ _ hx hy =>
      rw [Preadditive.add_comp, hadd, hadd, hx, hy]
      exact (Preadditive.add_comp _ _ _ _ _ _).symm

@[simp] theorem permPureFunctor_obj (σ : Equiv.Perm (Fin n)) (X : PureBoxPower k n C) (i : Fin n) :
    ((permPureFunctor k n C σ).obj X).obj i = X.obj (σ.symm i) := rfl

@[simp] theorem permPureFunctor_map_tprodHom (σ : Equiv.Perm (Fin n)) {X Y : PureBoxPower k n C}
    (f : ∀ i : Fin n, X.obj i ⟶ Y.obj i) :
    (permPureFunctor k n C σ).map (PureBoxPower.tprodHom f) =
      PureBoxPower.tprodHom (X := (permPureFunctor k n C σ).obj X)
        (Y := (permPureFunctor k n C σ).obj Y) fun i ↦ f (σ.symm i) :=
  PiTensorProduct.reindex_tprod σ f

/-- Each permutation functor on `PureBoxPower k n C` is additive. -/
instance instAdditivePermPureFunctor (σ : Equiv.Perm (Fin n)) :
    (permPureFunctor k n C σ).Additive where
  map_add {X Y} f g := (PiTensorProduct.reindex k (fun i ↦ X.obj i ⟶ Y.obj i) σ).map_add f g

/-- Each permutation functor on `PureBoxPower k n C` is `k`-linear. -/
instance instLinearPermPureFunctor (σ : Equiv.Perm (Fin n)) :
    (permPureFunctor k n C σ).Linear k where
  map_smul {X Y} f r := (PiTensorProduct.reindex k (fun i ↦ X.obj i ⟶ Y.obj i) σ).map_smul r f

private theorem permPureFunctor_map_tensorHom
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (σ : Equiv.Perm (Fin n)) {X₁ Y₁ X₂ Y₂ : PureBoxPower k n C}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (permPureFunctor k n C σ).map (f ⊗ₘ g) =
      (permPureFunctor k n C σ).map f ⊗ₘ (permPureFunctor k n C σ).map g := by
  induction f using PureBoxPower.hom_induction with
  | smul_tprod r₁ a =>
    induction g using PureBoxPower.hom_induction with
    | smul_tprod r₂ b =>
      simp only [CategoryTheory.smul_tensorHom, CategoryTheory.tensorHom_smul,
        Functor.Linear.map_smul, PureBoxPower.tprodHom_tensorHom, permPureFunctor_map_tprodHom]
      exact congrArg (fun u ↦ r₂ • r₁ • u)
        (PureBoxPower.tprodHom_tensorHom
          (X₁ := (permPureFunctor k n C σ).obj X₁) (Y₁ := (permPureFunctor k n C σ).obj Y₁)
          (X₂ := (permPureFunctor k n C σ).obj X₂) (Y₂ := (permPureFunctor k n C σ).obj Y₂)
          (fun i ↦ a (σ.symm i)) (fun i ↦ b (σ.symm i))).symm
    | add _ _ hx hy =>
      simp only [MonoidalPreadditive.tensor_add, Functor.map_add, hx, hy]; rfl
  | add _ _ hx hy =>
    simp only [MonoidalPreadditive.add_tensor, Functor.map_add, hx, hy]; rfl

/-- Strict strong monoidal structure on `permPureFunctor k n C σ`. -/
instance instMonoidalPermPureFunctor
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (σ : Equiv.Perm (Fin n)) :
    (permPureFunctor k n C σ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun f Z ↦ by
        exact (Category.comp_id _).trans <|
          (tensorHom_id _ _).symm.trans <|
            (congrArg ((permPureFunctor k n C σ).map f ⊗ₘ ·)
              ((permPureFunctor k n C σ).map_id Z).symm).trans <|
              (permPureFunctor_map_tensorHom k n C σ f (𝟙 Z)).symm.trans <|
                (congrArg (permPureFunctor k n C σ).map (tensorHom_id f Z)).trans
                  (Category.id_comp _).symm
      μIso_hom_natural_right := fun X g ↦ by
        exact (Category.comp_id _).trans <|
          (id_tensorHom _ _).symm.trans <|
            (congrArg (· ⊗ₘ (permPureFunctor k n C σ).map g)
              ((permPureFunctor k n C σ).map_id X).symm).trans <|
              (permPureFunctor_map_tensorHom k n C σ (𝟙 X) g).symm.trans <|
                (congrArg (permPureFunctor k n C σ).map (id_tensorHom X g)).trans
                  (Category.id_comp _).symm
      associativity := fun X Y Z ↦ by
        have h1 : (permPureFunctor k n C σ).map (α_ X Y Z).hom =
            (α_ ((permPureFunctor k n C σ).obj X) ((permPureFunctor k n C σ).obj Y)
              ((permPureFunctor k n C σ).obj Z)).hom :=
          permPureFunctor_map_tprodHom k n C σ (X := (X ⊗ Y) ⊗ Z) (Y := X ⊗ Y ⊗ Z)
            fun i ↦ (α_ (X.obj i) (Y.obj i) (Z.obj i)).hom
        exact (congrArg (· ≫ _) (id_whiskerRight _ _)).trans <|
          (Category.id_comp _).trans <|
            (Category.id_comp _).trans <|
              h1.trans <|
                (Category.comp_id _).symm.trans <|
                  congrArg (_ ≫ ·) <|
                    (Category.comp_id _).symm.trans
                      (congrArg (· ≫ _) (whiskerLeft_id ((permPureFunctor k n C σ).obj X)
                        ((permPureFunctor k n C σ).obj Y ⊗ (permPureFunctor k n C σ).obj Z)).symm)
      left_unitality := fun X ↦ by
        have h1 : (λ_ ((permPureFunctor k n C σ).obj X)).hom =
            (permPureFunctor k n C σ).map (λ_ X).hom :=
          (permPureFunctor_map_tprodHom k n C σ (X := 𝟙_ _ ⊗ X) (Y := X)
            fun i ↦ (λ_ (X.obj i)).hom).symm
        exact h1.trans <|
          (Category.id_comp _).symm.trans <|
            (Category.id_comp _).symm.trans
              (congrArg (· ≫ _)
                (id_whiskerRight (𝟙_ (PureBoxPower k n C)) ((permPureFunctor k n C σ).obj X)).symm)
      right_unitality := fun X ↦ by
        have h1 : (ρ_ ((permPureFunctor k n C σ).obj X)).hom =
            (permPureFunctor k n C σ).map (ρ_ X).hom :=
          (permPureFunctor_map_tprodHom k n C σ (X := X ⊗ 𝟙_ _) (Y := X)
            fun i ↦ (ρ_ (X.obj i)).hom).symm
        exact h1.trans <|
          (Category.id_comp _).symm.trans <|
            (Category.id_comp _).symm.trans
              (congrArg (· ≫ _)
                (whiskerLeft_id ((permPureFunctor k n C σ).obj X) (𝟙_ (PureBoxPower k n C))).symm) }

private theorem permPureFunctor_comp_map (σ τ : Equiv.Perm (Fin n))
    {X Y : PureBoxPower k n C} (f : X ⟶ Y) :
    (permPureFunctor k n C σ).map ((permPureFunctor k n C τ).map f) =
      (permPureFunctor k n C (σ * τ)).map f :=
  PiTensorProduct.reindex_reindex τ σ f

private theorem permPureFunctor_one_map {X Y : PureBoxPower k n C} (f : X ⟶ Y) :
    (permPureFunctor k n C 1).map f = f := by
  change PiTensorProduct.reindex k _ (Equiv.refl (Fin n)) f = f
  rw [PiTensorProduct.reindex_refl]; rfl

/-- The permutation endofunctor of `DelignePower k n C` induced by `σ : Equiv.Perm (Fin n)`. -/
def permFunctor (σ : Equiv.Perm (Fin n)) :
    DelignePower k n C ⥤ DelignePower k n C :=
  (permPureFunctor k n C σ).mapMat_

@[simp] theorem permFunctor_obj_ι (σ : Equiv.Perm (Fin n)) (M : DelignePower k n C) :
    ((permFunctor k n C σ).obj M).ι = M.ι := rfl

@[simp] theorem permFunctor_obj_X (σ : Equiv.Perm (Fin n)) (M : DelignePower k n C) (j : M.ι) :
    ((permFunctor k n C σ).obj M).X j = (permPureFunctor k n C σ).obj (M.X j) := rfl

@[simp] theorem permFunctor_map_apply (σ : Equiv.Perm (Fin n)) {M N : DelignePower k n C}
    (f : M ⟶ N) (i : M.ι) (j : N.ι) :
    (permFunctor k n C σ).map f i j = (permPureFunctor k n C σ).map (f i j) := rfl

/-- Each permutation functor on `DelignePower k n C` is additive. -/
instance instAdditivePermFunctor (σ : Equiv.Perm (Fin n)) :
    (permFunctor k n C σ).Additive where
  map_add {M N} f g := by ext i j; exact (permPureFunctor k n C σ).map_add

/-- Each permutation functor on `DelignePower k n C` is `k`-linear. -/
instance instLinearPermFunctor (σ : Equiv.Perm (Fin n)) :
    (permFunctor k n C σ).Linear k :=
  inferInstanceAs ((permPureFunctor k n C σ).mapMat_.Linear k)

private theorem mat_associator_hom_self
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (M N P : DelignePower k n C) (p : (M.ι × N.ι) × P.ι) :
    (α_ M N P).hom p (Equiv.prodAssoc M.ι N.ι P.ι p) =
      (α_ (M.X p.1.1) (N.X p.1.2) (P.X p.2)).hom :=
  (congrArg (fun e ↦ e.hom p (Equiv.prodAssoc M.ι N.ι P.ι p)) (Mat_.associator_eq M N P)).trans
    (Mat_.isoOfEquiv_hom_apply_self (M := (M ⊗ N) ⊗ P) (N := M ⊗ N ⊗ P)
      (Equiv.prodAssoc M.ι N.ι P.ι) (fun p ↦ α_ (M.X p.1.1) (N.X p.1.2) (P.X p.2)) p)

private theorem mat_associator_hom_of_ne
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (M N P : DelignePower k n C) (p : (M.ι × N.ι) × P.ι) (q : M.ι × N.ι × P.ι)
    (h : Equiv.prodAssoc M.ι N.ι P.ι p ≠ q) :
    (α_ M N P).hom p q = 0 := by
  have h1 := (congrArg (fun e ↦ e.hom p q) (Mat_.associator_eq M N P)).trans
    (Mat_.isoOfEquiv_hom_apply (M := (M ⊗ N) ⊗ P) (N := M ⊗ N ⊗ P)
      (Equiv.prodAssoc M.ι N.ι P.ι) (fun p ↦ α_ (M.X p.1.1) (N.X p.1.2) (P.X p.2)) p q)
  exact h1.trans (by split_ifs with hc <;> first | exact absurd hc h | rfl)

private theorem mat_leftUnitor_hom_self
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (M : DelignePower k n C) (p : PUnit × M.ι) :
    (λ_ M).hom p (Equiv.punitProd M.ι p) = (λ_ (M.X p.2)).hom :=
  (congrArg (fun e ↦ e.hom p (Equiv.punitProd M.ι p)) (Mat_.leftUnitor_eq M)).trans
    (Mat_.isoOfEquiv_hom_apply_self (M := 𝟙_ _ ⊗ M) (N := M)
      (Equiv.punitProd M.ι) (fun p ↦ λ_ (M.X p.2)) p)

private theorem mat_leftUnitor_hom_of_ne
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (M : DelignePower k n C) (p : PUnit × M.ι) (q : M.ι) (h : Equiv.punitProd M.ι p ≠ q) :
    (λ_ M).hom p q = 0 := by
  have h1 := (congrArg (fun e ↦ e.hom p q) (Mat_.leftUnitor_eq M)).trans
    (Mat_.isoOfEquiv_hom_apply (M := 𝟙_ _ ⊗ M) (N := M)
      (Equiv.punitProd M.ι) (fun p ↦ λ_ (M.X p.2)) p q)
  exact h1.trans (by split_ifs with hc <;> first | exact absurd hc h | rfl)

private theorem mat_rightUnitor_hom_self
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (M : DelignePower k n C) (p : M.ι × PUnit) :
    (ρ_ M).hom p (Equiv.prodPUnit M.ι p) = (ρ_ (M.X p.1)).hom :=
  (congrArg (fun e ↦ e.hom p (Equiv.prodPUnit M.ι p)) (Mat_.rightUnitor_eq M)).trans
    (Mat_.isoOfEquiv_hom_apply_self (M := M ⊗ 𝟙_ _) (N := M)
      (Equiv.prodPUnit M.ι) (fun p ↦ ρ_ (M.X p.1)) p)

private theorem mat_rightUnitor_hom_of_ne
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (M : DelignePower k n C) (p : M.ι × PUnit) (q : M.ι) (h : Equiv.prodPUnit M.ι p ≠ q) :
    (ρ_ M).hom p q = 0 := by
  have h1 := (congrArg (fun e ↦ e.hom p q) (Mat_.rightUnitor_eq M)).trans
    (Mat_.isoOfEquiv_hom_apply (M := M ⊗ 𝟙_ _) (N := M)
      (Equiv.prodPUnit M.ι) (fun p ↦ ρ_ (M.X p.1)) p q)
  exact h1.trans (by split_ifs with hc <;> first | exact absurd hc h | rfl)

/-- Strict strong monoidal structure on `permFunctor k n C σ`. -/
instance instMonoidalPermFunctor
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (σ : Equiv.Perm (Fin n)) :
    (permFunctor k n C σ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun {M₁ M₂} f N ↦ by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        apply Mat_.hom_ext
        intro (p : M₁.ι × N.ι) (q : M₂.ι × N.ι)
        have hL := Mat_.whiskerRight_apply
          ((permFunctor k n C σ).map f) ((permFunctor k n C σ).obj N) p q
        have hR : (permFunctor k n C σ).map (f ▷ N) p q =
            (permPureFunctor k n C σ).map (f p.1 q.1 ⊗ₘ (𝟙 N : N ⟶ N) p.2 q.2) :=
          congrArg (permPureFunctor k n C σ).map (Mat_.whiskerRight_apply f N p q)
        have hid : (𝟙 ((permFunctor k n C σ).obj N) : _ ⟶ _) p.2 q.2 =
            (permPureFunctor k n C σ).map ((𝟙 N : N ⟶ N) p.2 q.2) :=
          (congrArg
            (fun u : (permFunctor k n C σ).obj N ⟶ (permFunctor k n C σ).obj N ↦ u p.2 q.2)
            ((permFunctor k n C σ).map_id N)).symm
        exact hL.trans ((congrArg₂ (· ⊗ₘ ·) rfl hid).trans
          ((permPureFunctor_map_tensorHom k n C σ _ _).symm.trans hR.symm))
      μIso_hom_natural_right := fun {N₁ N₂} M g ↦ by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        apply Mat_.hom_ext
        intro (p : M.ι × N₁.ι) (q : M.ι × N₂.ι)
        have hL := Mat_.whiskerLeft_apply
          ((permFunctor k n C σ).obj M) ((permFunctor k n C σ).map g) p q
        have hR : (permFunctor k n C σ).map (M ◁ g) p q =
            (permPureFunctor k n C σ).map ((𝟙 M : M ⟶ M) p.1 q.1 ⊗ₘ g p.2 q.2) :=
          congrArg (permPureFunctor k n C σ).map (Mat_.whiskerLeft_apply M g p q)
        have hid : (𝟙 ((permFunctor k n C σ).obj M) : _ ⟶ _) p.1 q.1 =
            (permPureFunctor k n C σ).map ((𝟙 M : M ⟶ M) p.1 q.1) :=
          (congrArg
            (fun u : (permFunctor k n C σ).obj M ⟶ (permFunctor k n C σ).obj M ↦ u p.1 q.1)
            ((permFunctor k n C σ).map_id M)).symm
        exact hL.trans ((congrArg₂ (· ⊗ₘ ·) hid rfl).trans
          ((permPureFunctor_map_tensorHom k n C σ _ _).symm.trans hR.symm))
      associativity := fun M N P ↦ by
        refine (congrArg (· ≫ _) (id_whiskerRight _ _)).trans <|
          (Category.id_comp _).trans <| (Category.id_comp _).trans <| Eq.trans ?_
            ((Category.comp_id _).symm.trans <| congrArg (_ ≫ ·) <|
              (Category.comp_id _).symm.trans (congrArg (· ≫ _)
                (whiskerLeft_id ((permFunctor k n C σ).obj M)
                  ((permFunctor k n C σ).obj N ⊗ (permFunctor k n C σ).obj P)).symm))
        apply Mat_.hom_ext
        intro (p : (M.ι × N.ι) × P.ι) (q : M.ι × N.ι × P.ι)
        by_cases h : Equiv.prodAssoc M.ι N.ι P.ι p = q
        · subst h
          have hL := mat_associator_hom_self k n C M N P p
          have hR := mat_associator_hom_self k n C
            ((permFunctor k n C σ).obj M) ((permFunctor k n C σ).obj N)
            ((permFunctor k n C σ).obj P) p
          exact (congrArg (permPureFunctor k n C σ).map hL).trans
            ((permPureFunctor_map_tprodHom k n C σ _).trans hR.symm)
        · have hL := mat_associator_hom_of_ne k n C M N P p q h
          have hR := mat_associator_hom_of_ne k n C
            ((permFunctor k n C σ).obj M) ((permFunctor k n C σ).obj N)
            ((permFunctor k n C σ).obj P) p q h
          exact (congrArg (permPureFunctor k n C σ).map hL).trans
            (((permPureFunctor k n C σ).map_zero _ _).trans hR.symm)
      left_unitality := fun M ↦ by
        refine Eq.trans ?_ ((Category.id_comp _).symm.trans <|
          (Category.id_comp _).symm.trans (congrArg (· ≫ _)
            (id_whiskerRight (𝟙_ (DelignePower k n C)) ((permFunctor k n C σ).obj M)).symm))
        apply Mat_.hom_ext
        intro (p : PUnit × M.ι) (q : M.ι)
        by_cases h : Equiv.punitProd M.ι p = q
        · subst h
          have hL := mat_leftUnitor_hom_self k n C ((permFunctor k n C σ).obj M) p
          have hR := mat_leftUnitor_hom_self k n C M p
          exact hL.trans ((permPureFunctor_map_tprodHom k n C σ _).symm.trans
            (congrArg (permPureFunctor k n C σ).map hR).symm)
        · have hL := mat_leftUnitor_hom_of_ne k n C ((permFunctor k n C σ).obj M) p q h
          have hR := mat_leftUnitor_hom_of_ne k n C M p q h
          exact hL.trans (((permPureFunctor k n C σ).map_zero _ _).symm.trans
            (congrArg (permPureFunctor k n C σ).map hR).symm)
      right_unitality := fun M ↦ by
        refine Eq.trans ?_ ((Category.id_comp _).symm.trans <|
          (Category.id_comp _).symm.trans (congrArg (· ≫ _)
            (whiskerLeft_id ((permFunctor k n C σ).obj M) (𝟙_ (DelignePower k n C))).symm))
        apply Mat_.hom_ext
        intro (p : M.ι × PUnit) (q : M.ι)
        by_cases h : Equiv.prodPUnit M.ι p = q
        · subst h
          have hL := mat_rightUnitor_hom_self k n C ((permFunctor k n C σ).obj M) p
          have hR := mat_rightUnitor_hom_self k n C M p
          exact hL.trans ((permPureFunctor_map_tprodHom k n C σ _).symm.trans
            (congrArg (permPureFunctor k n C σ).map hR).symm)
        · have hL := mat_rightUnitor_hom_of_ne k n C ((permFunctor k n C σ).obj M) p q h
          have hR := mat_rightUnitor_hom_of_ne k n C M p q h
          exact hL.trans (((permPureFunctor k n C σ).map_zero _ _).symm.trans
            (congrArg (permPureFunctor k n C σ).map hR).symm) }

private theorem permFunctor_ε [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (σ : Equiv.Perm (Fin n)) :
    Functor.LaxMonoidal.ε (permFunctor k n C σ) = 𝟙 (𝟙_ (DelignePower k n C)) := rfl

private theorem permFunctor_μ [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (σ : Equiv.Perm (Fin n)) (M N : DelignePower k n C) :
    Functor.LaxMonoidal.μ (permFunctor k n C σ) M N =
      𝟙 ((permFunctor k n C σ).obj M ⊗ (permFunctor k n C σ).obj N) := rfl

/-- The standard categorical permutation action of the symmetric group `S_n = Equiv.Perm (Fin n)`
on the $n$-fold Deligne tensor power `DelignePower k n C`. -/
def permMonoidalAction
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] :
    MonoidalGroupAction k (Equiv.Perm (Fin n)) (DelignePower k n C) where
  act := permFunctor k n C
  actAdditive := instAdditivePermFunctor k n C
  actLinear := instLinearPermFunctor k n C
  actMonoidal := instMonoidalPermFunctor k n C
  mulIso σ τ := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {M N} f ↦ by
    have h : (permFunctor k n C τ ⋙ permFunctor k n C σ).map f =
        (permFunctor k n C (σ * τ)).map f :=
      Mat_.hom_ext _ _ fun (i : M.ι) (j : N.ι) ↦ permPureFunctor_comp_map k n C σ τ (f i j)
    exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm)
  mulIsoMonoidal σ τ :=
    { unit := by
        exact (congrArg (· ≫ _) (Functor.LaxMonoidal.comp_ε _ _)).trans <|
          (Category.comp_id _).trans <|
            (Category.id_comp _).trans ((permFunctor k n C σ).map_id _)
      tensor := fun M N ↦ by
        exact (congrArg (· ≫ _) (Functor.LaxMonoidal.comp_μ _ _ M N)).trans <|
          (Category.comp_id _).trans <|
            (Category.id_comp _).trans <|
              ((permFunctor k n C σ).map_id _).trans <|
                (Category.comp_id _).symm.trans
                  (congrArg (· ≫ _)
                    (id_tensorHom_id ((permFunctor k n C (σ * τ)).obj M)
                      ((permFunctor k n C (σ * τ)).obj N)).symm) }
  oneIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {M N} f ↦ by
    have h : (permFunctor k n C 1).map f = f :=
      Mat_.hom_ext _ _ fun (i : M.ι) (j : N.ι) ↦ permPureFunctor_one_map k n C (f i j)
    exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm)
  oneIsoMonoidal :=
    { unit := Category.comp_id _
      tensor := fun M N ↦
        (Category.comp_id _).trans <|
          (Category.comp_id _).symm.trans (congrArg (· ≫ _) (id_tensorHom_id M N).symm) }
  assoc σ _ _ _ :=
    (congrArg (· ≫ _) ((permFunctor k n C σ).map_id _)).trans <|
      (Category.id_comp _).trans <|
        (Category.id_comp _).trans <|
          (eqToHom_refl _ _).trans (Category.id_comp _).symm
  left_unit _ _ := (Category.id_comp _).trans (eqToHom_refl _ _)
  right_unit σ _ :=
    (Category.id_comp _).trans <| (eqToHom_refl _ _).trans ((permFunctor k n C σ).map_id _).symm

@[simp] theorem permMonoidalAction_act
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (σ : Equiv.Perm (Fin n)) :
    (permMonoidalAction k n C).act σ = permFunctor k n C σ := rfl

@[simp] theorem permMonoidalAction_mulIso_hom_app
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (σ τ : Equiv.Perm (Fin n)) (M : DelignePower k n C) :
    ((permMonoidalAction k n C).mulIso σ τ).hom.app M =
      𝟙 ((permFunctor k n C (σ * τ)).obj M) := rfl

@[simp] theorem permMonoidalAction_oneIso_hom_app
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (M : DelignePower k n C) :
    (permMonoidalAction k n C).oneIso.hom.app M = 𝟙 M := rfl

end PermAction

/-! ### Diagonal Lift of Monoidal Automorphisms and $S_n$-Invariance -/

section DiagonalLift

variable (k : Type w) [CommRing k] (n : ℕ)
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Component isomorphism of the diagonal lift of `a : Aut (LaxMonoidalFunctor.of (𝟭 C))` on a
pure box-product object `X : PureBoxPower k n C`. -/
def diagPureIso (a : Aut (LaxMonoidalFunctor.of (𝟭 C))) (X : PureBoxPower k n C) : X ≅ X where
  hom := PureBoxPower.tprodHom fun i ↦
    (LaxMonoidalFunctor.forgetAut (𝟭 C) a).asIso.hom.app (X.obj i)
  inv := PureBoxPower.tprodHom fun i ↦
    (LaxMonoidalFunctor.forgetAut (𝟭 C) a).asIso.inv.app (X.obj i)
  hom_inv_id := by rw [PureBoxPower.tprodHom_comp]; simp [PureBoxPower.id_def]
  inv_hom_id := by rw [PureBoxPower.tprodHom_comp]; simp [PureBoxPower.id_def]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
private theorem diagPureIso_naturality (a : Aut (LaxMonoidalFunctor.of (𝟭 C)))
    {X Y : PureBoxPower k n C} (f : X ⟶ Y) :
    f ≫ (diagPureIso k n a Y).hom = (diagPureIso k n a X).hom ≫ f := by
  induction f using PureBoxPower.hom_induction with
  | smul_tprod r g =>
    simp only [Linear.smul_comp, Linear.comp_smul, diagPureIso, PureBoxPower.tprodHom_comp]
    congr 2; ext i
    exact (LaxMonoidalFunctor.forgetAut (𝟭 C) a).asIso.hom.naturality (g i)
  | add _ _ hx hy => rw [Preadditive.add_comp, Preadditive.comp_add, hx, hy]

private theorem diagPureIso_unit (a : Aut (LaxMonoidalFunctor.of (𝟭 C))) :
    (diagPureIso k n a (𝟙_ (PureBoxPower k n C))).hom = 𝟙 (𝟙_ (PureBoxPower k n C)) := by
  have hunit : (LaxMonoidalFunctor.forgetAut (𝟭 C) a).asIso.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) := by
    simpa using NatTrans.IsMonoidal.unit
      (τ := (LaxMonoidalFunctor.forgetAut (𝟭 C) a).asIso.hom)
  simp [diagPureIso, PureBoxPower.id_def, hunit]

private theorem diagPureIso_tensor (a : Aut (LaxMonoidalFunctor.of (𝟭 C)))
    (X Y : PureBoxPower k n C) :
    (diagPureIso k n a (X ⊗ Y)).hom =
      (diagPureIso k n a X).hom ⊗ₘ (diagPureIso k n a Y).hom := by
  change PureBoxPower.tprodHom _ = PureBoxPower.tprodHom _ ⊗ₘ PureBoxPower.tprodHom _
  rw [PureBoxPower.tprodHom_tensorHom]
  congr 1; funext i
  simpa using NatTrans.IsMonoidal.tensor
    (τ := (LaxMonoidalFunctor.forgetAut (𝟭 C) a).asIso.hom) (X.obj i) (Y.obj i)

/-- Component isomorphism of the diagonal lift of `a : Aut (LaxMonoidalFunctor.of (𝟭 C))` on an
object `M : DelignePower k n C`. -/
def diagMatIso (a : Aut (LaxMonoidalFunctor.of (𝟭 C))) (M : DelignePower k n C) : M ≅ M :=
  Mat_.isoOfEquiv (Equiv.refl M.ι) fun j ↦ diagPureIso k n a (M.X j)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
@[simp] theorem diagMatIso_hom_apply_self (a : Aut (LaxMonoidalFunctor.of (𝟭 C)))
    (M : DelignePower k n C) (j : M.ι) :
    (diagMatIso k n a M).hom j j = (diagPureIso k n a (M.X j)).hom :=
  Mat_.isoOfEquiv_hom_apply_self (Equiv.refl M.ι) (fun l ↦ diagPureIso k n a (M.X l)) j

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
@[simp] theorem diagMatIso_hom_apply_of_ne (a : Aut (LaxMonoidalFunctor.of (𝟭 C)))
    (M : DelignePower k n C) {i j : M.ι} (h : i ≠ j) :
    (diagMatIso k n a M).hom i j = 0 := by
  have h1 := Mat_.isoOfEquiv_hom_apply (Equiv.refl M.ι) (fun l ↦ diagPureIso k n a (M.X l)) i j
  simpa [diagMatIso, h] using h1

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
private theorem diagMatIso_hom_comp_apply (a : Aut (LaxMonoidalFunctor.of (𝟭 C)))
    {M N : DelignePower k n C} (f : M ⟶ N) (i : M.ι) (j : N.ι) :
    ((diagMatIso k n a M).hom ≫ f) i j = (diagPureIso k n a (M.X i)).hom ≫ f i j :=
  Mat_.isoOfEquiv_hom_comp_apply (Equiv.refl M.ι) (fun l ↦ diagPureIso k n a (M.X l)) f i j

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
private theorem comp_diagMatIso_hom_apply (a : Aut (LaxMonoidalFunctor.of (𝟭 C)))
    {M N : DelignePower k n C} (f : M ⟶ N) (i : M.ι) (j : N.ι) :
    (f ≫ (diagMatIso k n a N).hom) i j = f i j ≫ (diagPureIso k n a (N.X j)).hom := by
  rw [Mat_.comp_apply, Finset.sum_eq_single j]
  · rw [diagMatIso_hom_apply_self]
  · intro l _ hl; rw [diagMatIso_hom_apply_of_ne k n a N hl, Limits.comp_zero]
  · simp

/-- Natural automorphism of `𝟭 (DelignePower k n C)` lifting `a` diagonally across all `n`
tensor factors. -/
def diagMatNatIso (a : Aut (LaxMonoidalFunctor.of (𝟭 C))) :
    𝟭 (DelignePower k n C) ≅ 𝟭 (DelignePower k n C) :=
  NatIso.ofComponents (diagMatIso k n a) fun {M N} f ↦ by
    ext i j
    dsimp only [Functor.id_obj, Functor.id_map]
    rw [comp_diagMatIso_hom_apply, diagMatIso_hom_comp_apply]
    exact diagPureIso_naturality k n a (f i j)

/-- Monoidality of the diagonal natural automorphism `diagMatNatIso k n a`. -/
instance instIsMonoidalDiagMatNatIso (a : Aut (LaxMonoidalFunctor.of (𝟭 C))) :
    NatTrans.IsMonoidal (diagMatNatIso k n a).hom where
  unit := by
    change 𝟙 _ ≫ (diagMatIso k n a (𝟙_ (DelignePower k n C))).hom = 𝟙 _
    rw [Category.id_comp]
    ext u v
    have huv : u = v := Subsingleton.elim u v
    subst huv
    rw [diagMatIso_hom_apply_self, Mat_.id_apply_self]
    exact diagPureIso_unit k n a
  tensor M N := by
    change 𝟙 _ ≫ (diagMatIso k n a (M ⊗ N)).hom =
      ((diagMatIso k n a M).hom ⊗ₘ (diagMatIso k n a N).hom) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    ext p q
    rw [Mat_.tensorHom_apply]
    by_cases h₁ : p.1 = q.1
    · by_cases h₂ : p.2 = q.2
      · have hpq : p = q := Prod.ext h₁ h₂
        subst hpq
        rw [diagMatIso_hom_apply_self, diagMatIso_hom_apply_self, diagMatIso_hom_apply_self]
        exact diagPureIso_tensor k n a (M.X p.1) (N.X p.2)
      · have hpq : p ≠ q := fun h ↦ h₂ (congrArg Prod.snd h)
        rw [diagMatIso_hom_apply_of_ne k n a (M ⊗ N) hpq,
          diagMatIso_hom_apply_of_ne k n a N h₂, MonoidalPreadditive.tensor_zero]
    · have hpq : p ≠ q := fun h ↦ h₁ (congrArg Prod.fst h)
      rw [diagMatIso_hom_apply_of_ne k n a (M ⊗ N) hpq,
        diagMatIso_hom_apply_of_ne k n a M h₁, MonoidalPreadditive.zero_tensor]

/-- Diagonal lift of a monoidal automorphism `a : Aut (LaxMonoidalFunctor.of (𝟭 C))` to a
monoidal automorphism of the identity functor on `DelignePower k n C`. -/
def diagMonoidalAut (a : Aut (LaxMonoidalFunctor.of (𝟭 C))) :
    Aut (LaxMonoidalFunctor.of (𝟭 (DelignePower k n C))) :=
  Aut.of (@LaxMonoidalFunctor.isoMk _ _ _ _ _ _ _ _ (diagMatNatIso k n a)
    (instIsMonoidalDiagMatNatIso k n a))

@[simp]
theorem forgetAut_diagMonoidalAut_asIso_hom_app (a : Aut (LaxMonoidalFunctor.of (𝟭 C)))
    (M : DelignePower k n C) :
    (LaxMonoidalFunctor.forgetAut (𝟭 (DelignePower k n C))
      (diagMonoidalAut k n a)).asIso.hom.app M = (diagMatIso k n a M).hom := by
  rw [LaxMonoidalFunctor.forgetAut_apply_asIso_hom]
  rfl

@[simp]
theorem forgetAut_diagMonoidalAut_asIso_hom_app_self (a : Aut (LaxMonoidalFunctor.of (𝟭 C)))
    (M : DelignePower k n C) (j : M.ι) :
    (LaxMonoidalFunctor.forgetAut (𝟭 (DelignePower k n C))
      (diagMonoidalAut k n a)).asIso.hom.app M j j = (diagPureIso k n a (M.X j)).hom := by
  rw [forgetAut_diagMonoidalAut_asIso_hom_app, diagMatIso_hom_apply_self]

end DiagonalLift

section DiagonalLiftHom

variable (k : Type w) [CommRing k] (n : ℕ)
  (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The diagonal lift `a ↦ diagMonoidalAut k n a` as a group homomorphism. -/
def diagMonoidalAutHom :
    Aut (LaxMonoidalFunctor.of (𝟭 C)) →*
      Aut (LaxMonoidalFunctor.of (𝟭 (DelignePower k n C))) where
  toFun := diagMonoidalAut k n
  map_one' := by
    apply LaxMonoidalFunctor.forgetAut_injective (𝟭 (DelignePower k n C))
    apply Aut.isoEquiv.injective
    apply Iso.ext
    apply NatTrans.ext
    funext M
    simp only [Aut.isoEquiv_apply, map_one, Aut.one_asIso, Iso.refl_hom, NatTrans.id_app,
      Functor.id_obj, forgetAut_diagMonoidalAut_asIso_hom_app]
    ext i j
    by_cases h : i = j
    · subst h
      rw [diagMatIso_hom_apply_self, Mat_.id_apply_self]
      simp [diagPureIso, PureBoxPower.id_def]
    · rw [diagMatIso_hom_apply_of_ne k n 1 M h, Mat_.id_apply_of_ne _ _ _ h]
  map_mul' a b := by
    apply LaxMonoidalFunctor.forgetAut_injective (𝟭 (DelignePower k n C))
    apply Aut.isoEquiv.injective
    apply Iso.ext
    apply NatTrans.ext
    funext M
    simp only [Aut.isoEquiv_apply, map_mul, Aut.mul_asIso, Iso.trans_hom, NatTrans.comp_app,
      Functor.id_obj, forgetAut_diagMonoidalAut_asIso_hom_app]
    ext i j
    rw [diagMatIso_hom_comp_apply]
    by_cases h : i = j
    · subst h
      rw [diagMatIso_hom_apply_self, diagMatIso_hom_apply_self]
      simp [diagPureIso, Aut.mul_asIso]
    · rw [diagMatIso_hom_apply_of_ne k n (a * b) M h, diagMatIso_hom_apply_of_ne k n a M h,
        Limits.comp_zero]

end DiagonalLiftHom

section DiagonalLiftProps

variable (k : Type w) [CommRing k] (n : ℕ)
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

@[simp] theorem diagMonoidalAutHom_apply (a : Aut (LaxMonoidalFunctor.of (𝟭 C))) :
    diagMonoidalAutHom k n C a = diagMonoidalAut k n a := rfl

/-- Every diagonal lift `diagMonoidalAut k n a` is invariant under the standard $S_n$ permutation
action `permMonoidalAction k n C`, matching the invariance condition required by
`MonoidalGroupAction.twist`. -/
theorem permMonoidalAction_map_diagMonoidalAut (σ : Equiv.Perm (Fin n))
    (a : Aut (LaxMonoidalFunctor.of (𝟭 C))) (M : DelignePower k n C) :
    ((permMonoidalAction k n C).act σ).map
        ((LaxMonoidalFunctor.forgetAut (𝟭 (DelignePower k n C))
          (diagMonoidalAut k n a)).asIso.hom.app M) =
      (LaxMonoidalFunctor.forgetAut (𝟭 (DelignePower k n C))
        (diagMonoidalAut k n a)).asIso.hom.app
        (((permMonoidalAction k n C).act σ).obj M) := by
  rw [forgetAut_diagMonoidalAut_asIso_hom_app, forgetAut_diagMonoidalAut_asIso_hom_app]
  simp only [permMonoidalAction_act]
  change (permFunctor k n C σ).map (diagMatIso k n a M).hom =
    (diagMatIso k n a ((permFunctor k n C σ).obj M)).hom
  apply Mat_.hom_ext
  intro (i : M.ι) (j : M.ι)
  by_cases h : i = j
  · subst h
    have hL := diagMatIso_hom_apply_self k n a M i
    have hR := diagMatIso_hom_apply_self k n a ((permFunctor k n C σ).obj M) i
    exact (congrArg (permPureFunctor k n C σ).map hL).trans
      ((permPureFunctor_map_tprodHom k n C σ _).trans hR.symm)
  · have hL := diagMatIso_hom_apply_of_ne k n a M h
    have hR := diagMatIso_hom_apply_of_ne k n a ((permFunctor k n C σ).obj M) h
    exact (congrArg (permPureFunctor k n C σ).map hL).trans
      (((permPureFunctor k n C σ).map_zero _ _).trans hR.symm)

end DiagonalLiftProps

/-! ### Nondegeneracy and Injectivity of the Diagonal Lift -/

section DiagonalInjective

/-- Construct a pure box-product object `(X, 𝟙_ C, …, 𝟙_ C)` placing `X` in slot `0` and the
tensor unit in all other slots. -/
def pureSingle (k : Type w) (n : ℕ) [NeZero n] {C : Type u} [Category.{v} C]
    [MonoidalCategoryStruct C] (X : C) : PureBoxPower k n C where
  obj i := if i = 0 then X else 𝟙_ C

private theorem exists_linearFunctional_eq_one {k : Type w} [Field k]
    {V : Type v} [AddCommGroup V] [Module k V] {v : V} (hv : v ≠ 0) :
    ∃ φ : V →ₗ[k] k, φ v = 1 := by
  let b := Module.Basis.ofVectorSpace k V
  have hrepr : b.repr v ≠ 0 := fun h ↦ hv (b.repr.injective (by simpa using h))
  obtain ⟨i, hi⟩ : ∃ i, b.repr v i ≠ 0 := by
    by_contra h; push Not at h
    exact hrepr (Finsupp.ext fun i ↦ by simpa using h i)
  exact ⟨(b.repr v i)⁻¹ • b.coord i, by simp [inv_mul_cancel₀ hi]⟩

private def prodLinearFunctional {k : Type w} [CommRing k] {n : ℕ}
    {V : Fin n → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (φ : ∀ i : Fin n, V i →ₗ[k] k) : (∀ i : Fin n, V i) →ₘₗ[k] k where
  toFun f := ∏ i : Fin n, φ i (f i)
  map_update_add' f i x y := by
    classical
    simp only [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self, map_add, add_mul]
    congr 1 <;> congr 1 <;> apply Finset.prod_congr rfl <;> intro j hj <;>
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  map_update_smul' f i r x := by
    classical
    simp only [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self]
    rw [map_smul, smul_eq_mul, mul_assoc]
    congr 2; apply Finset.prod_congr rfl; intro j hj
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Over a field `k`, scalar multiples of the identity on a pure box-product object whose factors
all have nonzero identity morphisms are pairwise distinct. -/
theorem pureBoxPower_smul_id_injective {k : Type w} [Field k] {n : ℕ}
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    (X : PureBoxPower k n C) (hX : ∀ i : Fin n, 𝟙 (X.obj i) ≠ 0) :
    Function.Injective fun r : k ↦ r • (𝟙 X : X ⟶ X) := by
  have hex : ∀ i : Fin n, ∃ φ : (X.obj i ⟶ X.obj i) →ₗ[k] k, φ (𝟙 (X.obj i)) = 1 :=
    fun i ↦ exists_linearFunctional_eq_one (hX i)
  choose φ hφ using hex
  let ψ : (X ⟶ X) →ₗ[k] k := PiTensorProduct.lift (prodLinearFunctional φ)
  have hψ_id : ψ (𝟙 X) = 1 := by
    change PiTensorProduct.lift (prodLinearFunctional φ)
      (PiTensorProduct.tprod k fun i ↦ 𝟙 (X.obj i)) = 1
    rw [PiTensorProduct.lift.tprod]; simp [prodLinearFunctional, hφ]
  intro r₁ r₂ h
  simpa [map_smul, hψ_id] using congrArg ψ h

/-- On an embedded object `(X, 𝟙_ C, …, 𝟙_ C)` with `X` simple, the diagonal lift of
`TauCeti.characterMonoidalAut k χ` acts as scalar multiplication by `χ (degree [X])`. -/
theorem diagMonoidalAut_characterMonoidalAut_app_pureSingle {k : Type w} [Field k]
    (n : ℕ) [NeZero n] {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]
    [TauCeti.IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)]
    (χ : TauCeti.universalGradingGroup C →* kˣ) (X : C) [Simple X] :
    (LaxMonoidalFunctor.forgetAut (𝟭 (DelignePower k n C))
        (diagMonoidalAut k n (TauCeti.characterMonoidalAut k χ))).asIso.hom.app
        ((Mat_.embedding (PureBoxPower k n C)).obj (pureSingle k n X)) =
      (χ (TauCeti.universalGradingGroup.degree (TauCeti.SimpleClasses.classOf X)) : k) •
        𝟙 ((Mat_.embedding (PureBoxPower k n C)).obj (pureSingle k n X)) := by
  rw [forgetAut_diagMonoidalAut_asIso_hom_app]
  ext u v
  have huv : u = v := Subsingleton.elim (α := PUnit) u v
  subst huv
  rw [diagMatIso_hom_apply_self, Mat_.smul_apply, Mat_.id_apply_self]
  have hmain : (diagPureIso k n (TauCeti.characterMonoidalAut k χ) (pureSingle k n X)).hom =
      (χ (TauCeti.universalGradingGroup.degree (TauCeti.SimpleClasses.classOf X)) : k) •
        𝟙 (pureSingle k n X) := by
    let g₀ : ∀ i : Fin n, (pureSingle k n X).obj i ⟶ (pureSingle k n X).obj i := fun i ↦ 𝟙 _
    let c : k := χ (TauCeti.universalGradingGroup.degree (TauCeti.SimpleClasses.classOf X))
    change PiTensorProduct.tprod k (fun i : Fin n ↦
      (LaxMonoidalFunctor.forgetAut (𝟭 C) (TauCeti.characterMonoidalAut k χ)).asIso.hom.app
        ((pureSingle k n X).obj i)) = c • PiTensorProduct.tprod k g₀
    have hfun : (fun i : Fin n ↦
        (LaxMonoidalFunctor.forgetAut (𝟭 C) (TauCeti.characterMonoidalAut k χ)).asIso.hom.app
          ((pureSingle k n X).obj i)) =
        Function.update g₀ (0 : Fin n) (c • g₀ 0) := by
      funext i
      by_cases hi : i = 0
      · subst hi
        rw [Function.update_self]
        change (LaxMonoidalFunctor.forgetAut (𝟭 C)
          (TauCeti.characterMonoidalAut k χ)).asIso.hom.app X = c • 𝟙 X
        exact TauCeti.characterMonoidalAut_app_of_simple χ X
      · rw [Function.update_of_ne hi]
        dsimp only [g₀]
        have hobj : 𝟙_ C = (pureSingle k n X).obj i := by simp [pureSingle, hi]
        have hunit :
            (LaxMonoidalFunctor.forgetAut (𝟭 C) (TauCeti.characterMonoidalAut k χ)).asIso.hom.app
              (𝟙_ C) = 𝟙 (𝟙_ C) := by simp
        exact hobj ▸ hunit
    rw [hfun, MultilinearMap.map_update_smul, Function.update_eq_self, RingHom.id_apply]
  exact Eq.ndrec
    (motive := fun Y : PureBoxPower k n C ↦
      (diagPureIso k n (TauCeti.characterMonoidalAut k χ) Y).hom =
        (χ (TauCeti.universalGradingGroup.degree (TauCeti.SimpleClasses.classOf X)) : k) • 𝟙 Y)
    hmain (Mat_.embedding_obj_X (PureBoxPower k n C) (pureSingle k n X) u).symm

/-- Over any field `k` and `n ≥ 1`, the composite of `TauCeti.characterMonoidalAut k` with the
diagonal lift `diagMonoidalAutHom k n C` is injective. -/
theorem diagMonoidalAutHom_comp_characterMonoidalAut_injective {k : Type w} [Field k]
    (n : ℕ) [NeZero n] {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]
    [TauCeti.IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)] :
    Function.Injective
      ((diagMonoidalAutHom k n C).comp (TauCeti.characterMonoidalAut k)) := by
  intro χ₁ χ₂ h
  apply TauCeti.universalGradingGroup.hom_ext
  intro S
  apply Units.ext
  let M : DelignePower k n C := (Mat_.embedding (PureBoxPower k n C)).obj (pureSingle k n S.repr)
  let u : M.ι := PUnit.unit
  have hM := congrArg (fun a ↦ (LaxMonoidalFunctor.forgetAut (𝟭 (DelignePower k n C))
      a).asIso.hom.app M) h
  simp only [MonoidHom.comp_apply, diagMonoidalAutHom_apply, M,
    diagMonoidalAut_characterMonoidalAut_app_pureSingle, TauCeti.SimpleClasses.classOf_repr] at hM
  have hentry :
      ((χ₁ (TauCeti.universalGradingGroup.degree S) : k) • 𝟙 (M.X u)) =
      ((χ₂ (TauCeti.universalGradingGroup.degree S) : k) • 𝟙 (M.X u)) := by
    have h0 := congrArg (fun f : M ⟶ M ↦ f u u) hM
    rw [Mat_.smul_apply, Mat_.smul_apply, Mat_.id_apply_self] at h0
    exact h0
  have hMX : M.X u = pureSingle k n S.repr :=
    Mat_.embedding_obj_X (PureBoxPower k n C) (pureSingle k n S.repr) u
  refine pureBoxPower_smul_id_injective (M.X u) (fun i ↦ ?_) hentry
  generalize M.X u = Y at hMX ⊢
  subst hMX
  by_cases hi : i = 0
  · have hobj : S.repr = (pureSingle k n S.repr).obj i := by simp [pureSingle, hi]
    exact hobj ▸ CategoryTheory.id_ne_zero S.repr
  · have hobj : 𝟙_ C = (pureSingle k n S.repr).obj i := by simp [pureSingle, hi]
    exact hobj ▸ CategoryTheory.id_ne_zero (𝟙_ C)

/-- Over an algebraically closed field `k` and `n ≥ 1`, the diagonal lift homomorphism
`diagMonoidalAutHom k n C` is injective on `Aut (LaxMonoidalFunctor.of (𝟭 C))`. -/
theorem diagMonoidalAutHom_injective {k : Type w} [Field k] [IsAlgClosed k]
    (n : ℕ) [NeZero n] {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]
    [hfin : ∀ (X : C) [Simple X], FiniteDimensional k (X ⟶ X)]
    [TauCeti.IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)] :
    Function.Injective (diagMonoidalAutHom k n C) := by
  intro a b hab
  have h := diagMonoidalAutHom_comp_characterMonoidalAut_injective (k := k) (C := C) n
    (a₁ := TauCeti.monoidalAutCharacter (hfin := hfin) k a)
    (a₂ := TauCeti.monoidalAutCharacter (hfin := hfin) k b)
    (by simp [hab])
  exact TauCeti.monoidalAutCharacter_injective (hfin := hfin) k h

end DiagonalInjective

/-! ### Divisibility of `ℂˣ` and Baer Character Extension -/

section CharacterExtension

private theorem complex_exp_int_mul (d : ℤ) (w : ℂ) :
    Complex.exp ((d : ℂ) * w) = (Complex.exp w) ^ d := by
  cases d with
  | ofNat m => simp [Complex.exp_nat_mul]
  | negSucc m => rw [Int.cast_negSucc, zpow_negSucc, neg_mul, Complex.exp_neg, Complex.exp_nat_mul]

/-- The additive group `Additive ℂˣ` satisfies Baer's criterion as a `ℤ`-module, because `ℂˣ` is
divisible via `z ↦ exp (log z / d)`. -/
theorem baer_int_additive_complex_units : Module.Baer ℤ (Additive ℂˣ) := by
  intro I g
  let d : ℤ := Submodule.IsPrincipal.generator I
  have hd_mem : d ∈ I := Submodule.IsPrincipal.generator_mem I
  by_cases hd : d = 0
  · refine ⟨0, fun x hx ↦ ?_⟩
    have hspan : x ∈ Ideal.span ({d} : Set ℤ) := by
      simpa [d, Submodule.IsPrincipal.span_singleton_generator] using hx
    rw [hd, Ideal.span_singleton_zero] at hspan
    have hx0 : x = 0 := by simpa using hspan
    subst hx0
    change 0 = g 0
    simp
  · let z : ℂˣ := Additive.toMul (g ⟨d, hd_mem⟩)
    let w : ℂˣ := Units.mk0 (Complex.exp (Complex.log (z : ℂ) / (d : ℂ))) (Complex.exp_ne_zero _)
    have hw_pow : w ^ d = z := by
      apply Units.ext
      rw [Units.val_zpow_eq_zpow_val]
      change (Complex.exp (Complex.log (z : ℂ) / (d : ℂ))) ^ d = (z : ℂ)
      rw [← complex_exp_int_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hd),
        Complex.exp_log z.ne_zero]
    have hw_smul : d • Additive.ofMul w = g ⟨d, hd_mem⟩ := by
      apply Additive.toMul.injective
      change (d • Additive.ofMul w).toMul = z
      rw [toMul_zsmul, toMul_ofMul, hw_pow]
    refine ⟨LinearMap.toSpanSingleton ℤ (Additive ℂˣ) (Additive.ofMul w), fun x hx ↦ ?_⟩
    obtain ⟨m, rfl⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp hx
    have hsub : (⟨d * m, hx⟩ : I) = m • (⟨d, hd_mem⟩ : I) := by ext; simp [mul_comm]
    rw [hsub, map_zsmul, ← hw_smul]
    simp only [LinearMap.toSpanSingleton_apply]
    change (d * m) • Additive.ofMul w = m • (d • Additive.ofMul w)
    rw [mul_comm, mul_zsmul]

/-- Every character `χ₀ : K →* ℂˣ` on a subgroup `ι : K →* H` of a commutative group `H` extends
to a character `χ : H →* ℂˣ` satisfying `χ.comp ι = χ₀`. -/
theorem exists_char_extension {K : Type u₁} {H : Type u₂} [CommGroup K] [CommGroup H]
    (ι : K →* H) (hι : Function.Injective ι) (χ₀ : K →* ℂˣ) :
    ∃ χ : H →* ℂˣ, χ.comp ι = χ₀ := by
  let ιA : Additive K →+ Additive H :=
    { toFun := fun x ↦ Additive.ofMul (ι x.toMul)
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp }
  let χ₀A : Additive K →+ Additive ℂˣ :=
    { toFun := fun x ↦ Additive.ofMul (χ₀ x.toMul)
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp }
  have hιA : Function.Injective ιA := fun _ _ hxy ↦
    Additive.toMul.injective (hι (Additive.ofMul.injective hxy))
  obtain ⟨χA, hχA⟩ :=
    Module.Baer.extension_property_addMonoidHom baer_int_additive_complex_units ιA hιA χ₀A
  refine ⟨{ toFun := fun h ↦ (χA (Additive.ofMul h)).toMul
            map_one' := by simp
            map_mul' := fun _ _ ↦ by simp [ofMul_mul, map_add, toMul_add] }, ?_⟩
  apply MonoidHom.ext; intro k
  exact congrArg Additive.toMul (DFunLike.congr_fun hχA (Additive.ofMul k))

/-- Character extension for an embedded finite cyclic subgroup `Multiplicative (ZMod d) →* H`
of any commutative group `H`. -/
theorem exists_zmodChar_of_injective (d : ℕ) {H : Type u₁} [CommGroup H]
    (ι : Multiplicative (ZMod d) →* H) (hι : Function.Injective ι)
    (χ₀ : Multiplicative (ZMod d) →* ℂˣ) :
    ∃ χ : H →* ℂˣ, χ.comp ι = χ₀ :=
  exists_char_extension ι hι χ₀

/-- The nontrivial sign character `Multiplicative (ZMod 2) →* ℂˣ` sending `ofAdd 1` to `-1`. -/
def zmod2SignChar : Multiplicative (ZMod 2) →* ℂˣ where
  toFun x := (-1 : ℂˣ) ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' x y := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_neg, Units.val_one,
      toAdd_mul, ZMod.val_add]
    have ha : (Multiplicative.toAdd x).val = 0 ∨ (Multiplicative.toAdd x).val = 1 := by
      have := ZMod.val_lt (Multiplicative.toAdd x); omega
    have hb : (Multiplicative.toAdd y).val = 0 ∨ (Multiplicative.toAdd y).val = 1 := by
      have := ZMod.val_lt (Multiplicative.toAdd y); omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> norm_num [ha, hb]

@[simp] theorem zmod2SignChar_ofAdd_one :
    zmod2SignChar (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := by
  have h1 : (1 : ZMod 2).val = 1 := by decide
  simp [zmod2SignChar, h1]

/-- Every injective homomorphism `ι : Multiplicative (ZMod 2) →* H` into a commutative group `H`
admits a character `χ : H →* ℂˣ` sending `ι (Multiplicative.ofAdd 1)` to `-1`. -/
theorem exists_zmod2SignChar_of_injective {H : Type u₁} [CommGroup H]
    (ι : Multiplicative (ZMod 2) →* H) (hι : Function.Injective ι) :
    ∃ χ : H →* ℂˣ, χ (ι (Multiplicative.ofAdd (1 : ZMod 2))) = -1 := by
  obtain ⟨χ, hχ⟩ := exists_zmodChar_of_injective 2 ι hι zmod2SignChar
  exact ⟨χ, by simpa using DFunLike.congr_fun hχ (Multiplicative.ofAdd (1 : ZMod 2))⟩

/-- The canonical faithful primitive character `Multiplicative (ZMod d) →* ℂˣ` sending
`ofAdd a` to `exp (2π i a / d)`. -/
def zmodPrimitiveChar (d : ℕ) [NeZero d] : Multiplicative (ZMod d) →* ℂˣ where
  toFun x :=
    Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * ((Multiplicative.toAdd x).val : ℂ) / d))
      (Complex.exp_ne_zero _)
  map_one' := by apply Units.ext; simp
  map_mul' x y := by
    apply Units.ext
    have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    set q : ℕ := ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) / d
    have hdiv : ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % d + d * q =
        (Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val :=
      Nat.mod_add_div _ _
    have hcast : ((((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % d : ℕ) : ℂ) +
        (d : ℂ) * (q : ℂ) =
        ((Multiplicative.toAdd x).val : ℂ) + ((Multiplicative.toAdd y).val : ℂ) := by
      exact_mod_cast hdiv
    have hval : ((Multiplicative.toAdd (x * y)).val : ℂ) =
        ((Multiplicative.toAdd x).val : ℂ) + ((Multiplicative.toAdd y).val : ℂ) -
          (q : ℂ) * (d : ℂ) := by
      rw [toAdd_mul, ZMod.val_add]; linear_combination hcast
    change Complex.exp (2 * Real.pi * Complex.I * ((Multiplicative.toAdd (x * y)).val : ℂ) / d) =
      Complex.exp (2 * Real.pi * Complex.I * ((Multiplicative.toAdd x).val : ℂ) / d) *
      Complex.exp (2 * Real.pi * Complex.I * ((Multiplicative.toAdd y).val : ℂ) / d)
    rw [← Complex.exp_add, hval]
    have harg :
        2 * (Real.pi : ℂ) * Complex.I *
            (((Multiplicative.toAdd x).val : ℂ) + ((Multiplicative.toAdd y).val : ℂ) -
              (q : ℂ) * (d : ℂ)) / (d : ℂ) =
          (2 * (Real.pi : ℂ) * Complex.I * ((Multiplicative.toAdd x).val : ℂ) / (d : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * ((Multiplicative.toAdd y).val : ℂ) / (d : ℂ)) +
          (((-(q : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      push_cast; field_simp [hd]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The primitive character `zmodPrimitiveChar d` is injective for every `d ≥ 1`. -/
theorem zmodPrimitiveChar_injective (d : ℕ) [NeZero d] :
    Function.Injective (zmodPrimitiveChar d) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have hval : Complex.exp (2 * Real.pi * Complex.I * ((Multiplicative.toAdd x).val : ℂ) / d) = 1 :=
    congrArg Units.val hx
  rw [Complex.exp_eq_one_iff] at hval
  obtain ⟨k, hk⟩ := hval
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hrat : ((Multiplicative.toAdd x).val : ℂ) = (k : ℂ) * (d : ℂ) := by
    have h1 : (2 * (Real.pi : ℂ) * Complex.I) * (((Multiplicative.toAdd x).val : ℂ) / (d : ℂ)) =
        (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by
      calc (2 * (Real.pi : ℂ) * Complex.I) * (((Multiplicative.toAdd x).val : ℂ) / (d : ℂ))
          = 2 * (Real.pi : ℂ) * Complex.I * ((Multiplicative.toAdd x).val : ℂ) / (d : ℂ) := by
              ring
        _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
        _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by ring
    exact (div_eq_iff hd).mp (mul_left_cancel₀ hpi h1)
  have hint : ((Multiplicative.toAdd x).val : ℤ) = k * (d : ℤ) := by exact_mod_cast hrat
  have hlt : (Multiplicative.toAdd x).val < d := ZMod.val_lt (Multiplicative.toAdd x)
  have hdpos : (0 : ℤ) < d := Int.natCast_pos.mpr (NeZero.pos d)
  have hk0 : 0 ≤ k := nonneg_of_mul_nonneg_left (by omega) hdpos
  have hklt : k < 1 := by nlinarith
  have hkeq : k = 0 := by omega
  rw [hkeq, zero_mul] at hint
  have hzero : (Multiplicative.toAdd x).val = 0 := by omega
  have hx0 : Multiplicative.toAdd x = 0 := by
    rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x), hzero]; simp
  exact Multiplicative.toAdd.injective (by simpa using hx0)

/-- Every injective homomorphism `ι : Multiplicative (ZMod d) →* H` into a commutative group `H`
admits a character `χ : H →* ℂˣ` extending `zmodPrimitiveChar d`. -/
theorem exists_zmodPrimitiveChar_of_injective (d : ℕ) [NeZero d] {H : Type u₁} [CommGroup H]
    (ι : Multiplicative (ZMod d) →* H) (hι : Function.Injective ι) :
    ∃ χ : H →* ℂˣ, χ.comp ι = zmodPrimitiveChar d :=
  exists_zmodChar_of_injective d ι hι (zmodPrimitiveChar d)

end CharacterExtension

/-! ### Universal Grading Group Automorphism Bridge and `PointedGradedVec` Grading -/

section GradingBridge

section MonoidalAutOfGradingChar

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [Linear ℂ C] [MonoidalLinear ℂ C]
  [hfin : ∀ (X : C) [Simple X], FiniteDimensional ℂ (X ⟶ X)]
  [TauCeti.IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)]

/-- The group homomorphism assigning to each character of the universal grading group of `C` the
corresponding monoidal natural automorphism of `𝟭 C`, via `TauCeti.monoidalAutCharacterEquiv ℂ`. -/
def monoidalAutOfGradingChar :
    (TauCeti.universalGradingGroup C →* ℂˣ) →* Aut (LaxMonoidalFunctor.of (𝟭 C)) :=
  (TauCeti.monoidalAutCharacterEquiv (hfin := hfin) ℂ).symm.toMonoidHom

@[simp]
theorem monoidalAutOfGradingChar_apply (χ : TauCeti.universalGradingGroup C →* ℂˣ) :
    (monoidalAutOfGradingChar (hfin := hfin)) χ =
      (TauCeti.monoidalAutCharacterEquiv (hfin := hfin) ℂ).symm χ := rfl

/-- `monoidalAutOfGradingChar` is injective. -/
theorem monoidalAutOfGradingChar_injective :
    Function.Injective (monoidalAutOfGradingChar (C := C) (hfin := hfin)) :=
  (TauCeti.monoidalAutCharacterEquiv (hfin := hfin) ℂ).symm.injective

/-- `monoidalAutOfGradingChar` preserves element orders. -/
theorem monoidalAutOfGradingChar_orderOf (χ : TauCeti.universalGradingGroup C →* ℂˣ) :
    orderOf ((monoidalAutOfGradingChar (hfin := hfin)) χ) = orderOf χ :=
  (TauCeti.monoidalAutCharacterEquiv (hfin := hfin) ℂ).symm.orderOf_eq χ

/-- `monoidalAutOfGradingChar χ` is nontrivial if and only if `χ` is nontrivial. -/
theorem monoidalAutOfGradingChar_ne_one_iff (χ : TauCeti.universalGradingGroup C →* ℂˣ) :
    (monoidalAutOfGradingChar (hfin := hfin)) χ ≠ 1 ↔ χ ≠ 1 :=
  ⟨fun h h1 ↦ h (by rw [h1, map_one]),
   fun h h1 ↦ h (monoidalAutOfGradingChar_injective (hfin := hfin) (by simpa using h1))⟩

/-- Action of `monoidalAutOfGradingChar χ` on a simple object `X : C`. -/
theorem monoidalAutOfGradingChar_app_of_simple (χ : TauCeti.universalGradingGroup C →* ℂˣ)
    (X : C) [Simple X] :
    (LaxMonoidalFunctor.forgetAut (𝟭 C)
        ((monoidalAutOfGradingChar (hfin := hfin)) χ)).asIso.hom.app X =
      (χ (TauCeti.universalGradingGroup.degree (TauCeti.SimpleClasses.classOf X)) : ℂ) • 𝟙 X := by
  simp [monoidalAutOfGradingChar]

end MonoidalAutOfGradingChar

section PointedGradedVecGrading

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]
  (ω : NormalizedThreeCocycle G k)

/-- Multiplicativity of `PointedGradedVec.simpleClassesEquiv` on nonzero morphisms into a tensor
product of simple objects. -/
theorem pointedGradedVec_simpleClasses_mul
    (S T U : TauCeti.SimpleClasses (PointedGradedVec k G ω))
    (f : U.repr ⟶ S.repr ⊗ T.repr) (hf : f ≠ 0) :
    PointedGradedVec.simpleClassesEquiv U =
      PointedGradedVec.simpleClassesEquiv S * PointedGradedVec.simpleClassesEquiv T := by
  set u := PointedGradedVec.simpleClassesEquiv (k := k) (ω := ω) U
  set g := PointedGradedVec.simpleClassesEquiv (k := k) (ω := ω) S
  set h := PointedGradedVec.simpleClassesEquiv (k := k) (ω := ω) T
  have hIso : ∀ W : TauCeti.SimpleClasses (PointedGradedVec k G ω),
      Nonempty (W.repr ≅ PointedGradedVec.simpleObj (k := k) (ω := ω)
        (PointedGradedVec.simpleClassesEquiv W)) := fun W ↦
    (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp <| by
      rw [TauCeti.SimpleClasses.classOf_repr, ← PointedGradedVec.simpleClassesEquiv_symm_apply,
        Equiv.symm_apply_apply]
  obtain ⟨eU⟩ := hIso U
  obtain ⟨eS⟩ := hIso S
  obtain ⟨eT⟩ := hIso T
  let f' : PointedGradedVec.simpleObj (k := k) (ω := ω) u ⟶ PointedGradedVec.simpleObj (g * h) :=
    eU.inv ≫ f ≫ (eS.hom ⊗ₘ eT.hom) ≫ (PointedGradedVec.simpleObjTensorIso g h).hom
  have hf' : f' ≠ 0 := by
    intro h0
    apply hf
    have h1 : eU.hom ≫ f' ≫ (PointedGradedVec.simpleObjTensorIso g h).inv ≫
        (eS.inv ⊗ₘ eT.inv) = 0 := by simp [h0]
    have h2 : eU.hom ≫ f' ≫ (PointedGradedVec.simpleObjTensorIso g h).inv ≫
        (eS.inv ⊗ₘ eT.inv) = f := by
      dsimp [f']
      simp only [Iso.hom_inv_id_assoc, Category.assoc]
      rw [tensorHom_comp_tensorHom]
      simp
    exact h2.symm.trans h1
  have hcl : TauCeti.SimpleClasses.classOf (PointedGradedVec.simpleObj (k := k) (ω := ω) u) =
      TauCeti.SimpleClasses.classOf (PointedGradedVec.simpleObj (g * h)) :=
    TauCeti.SimpleClasses.classOf_eq_iff_exists_ne_zero.mpr ⟨f', hf'⟩
  simpa [PointedGradedVec.simpleClassesEquiv_classOf_simpleObj] using
    congrArg (PointedGradedVec.simpleClassesEquiv (k := k) (ω := ω)) hcl

/-- Canonical group isomorphism between the universal grading group of `PointedGradedVec k G ω`
and the grading group `G`. -/
def pointedGradedVecUniversalGradingEquiv :
    TauCeti.universalGradingGroup (PointedGradedVec k G ω) ≃* G :=
  let toHom : TauCeti.universalGradingGroup (PointedGradedVec k G ω) →* G :=
    TauCeti.universalGradingGroup.lift
      (PointedGradedVec.simpleClassesEquiv (k := k) (ω := ω))
      (pointedGradedVec_simpleClasses_mul ω)
  let invHom : G →* TauCeti.universalGradingGroup (PointedGradedVec k G ω) :=
    { toFun := fun g ↦ TauCeti.universalGradingGroup.degree
        (TauCeti.SimpleClasses.classOf (PointedGradedVec.simpleObj (k := k) (ω := ω) g))
      map_one' := TauCeti.universalGradingGroup.degree_unit
      map_mul' := fun g h ↦ by
        have hne : (PointedGradedVec.simpleObjTensorIso (k := k) (ω := ω) g h).inv ≠ 0 := by
          intro h0
          have h1 := (PointedGradedVec.simpleObjTensorIso (k := k) (ω := ω) g h).inv_hom_id
          rw [h0, Limits.zero_comp] at h1
          exact CategoryTheory.id_ne_zero (PointedGradedVec.simpleObj (k := k) (ω := ω) (g * h))
            h1.symm
        exact TauCeti.universalGradingGroup.degree_classOf_eq_mul
          (PointedGradedVec.simpleObjTensorIso (k := k) (ω := ω) g h).inv hne }
  { toFun := toHom
    invFun := invHom
    left_inv := DFunLike.congr_fun <|
      TauCeti.universalGradingGroup.hom_ext (f := invHom.comp toHom) (g := MonoidHom.id _)
        fun S ↦ by
          simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toHom, invHom,
            TauCeti.universalGradingGroup.lift_degree, MonoidHom.coe_mk, OneHom.coe_mk,
            ← PointedGradedVec.simpleClassesEquiv_symm_apply, Equiv.symm_apply_apply]
    right_inv := fun g ↦ by
      simp [toHom, invHom, TauCeti.universalGradingGroup.lift_degree,
        PointedGradedVec.simpleClassesEquiv_classOf_simpleObj]
    map_mul' := toHom.map_mul }

@[simp]
theorem pointedGradedVecUniversalGradingEquiv_degree
    (S : TauCeti.SimpleClasses (PointedGradedVec k G ω)) :
    pointedGradedVecUniversalGradingEquiv ω (TauCeti.universalGradingGroup.degree S) =
      PointedGradedVec.simpleClassesEquiv S :=
  TauCeti.universalGradingGroup.lift_degree _ _ S

@[simp]
theorem pointedGradedVecUniversalGradingEquiv_symm_apply (g : G) :
    (pointedGradedVecUniversalGradingEquiv ω).symm g =
      TauCeti.universalGradingGroup.degree
        (TauCeti.SimpleClasses.classOf (PointedGradedVec.simpleObj (k := k) (ω := ω) g)) := rfl

end PointedGradedVecGrading

end GradingBridge

end Papers.arxiv_2505_01826
