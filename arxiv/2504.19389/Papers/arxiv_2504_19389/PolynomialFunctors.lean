module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Lynch, Markus Lohmayer, "Directories:
   A Convenient and Well-Behaved Formalism for Hierarchical Organization in Categorical Systems
   Theory", arXiv:2504.19389, https://arxiv.org/abs/2504.19389v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Data.Finmap
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.PFunctor.Univariate.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Finset.Card

/-!
# Polynomial Functors and Basic Examples

Formalization of Section 2.1 of Owen Lynch and Markus Lohmayer, *"Directories: A Convenient and
Well-Behaved Formalism for Hierarchical Organization in Categorical Systems Theory"*
(`arXiv:2504.19389v2`): representables $y^A$, polynomial functors over `Type u` via
`PFunctor.{u, u}`, container Yoneda equivalence, uniqueness of direction families, finite
polynomials, shapely types, `List`, `Record`, and naive path maps `Dtry₀`.

## Main declarations

* `toFunctor`, `polyOfFamily`, `representablePFunctor`, `representableFunctor`,
  `representableFunctorIsoToFunctor`, `representableFunctorIsoCoyoneda`,
  `representableFunctorOpFunctor`: representables $y^A$ and polynomial container functors.
* `IsPolynomialFunctor`, `PolyFunctor`, `PFunctorHom`, `pFunctorNatTransEquiv`, `pFunctorToPoly`,
  `polyDirectionsEquiv`, `polyDirectionsIso`, `polyDirectionsEquiv_of_unitIso_eq_id`.
* `samplePoly₁`, `samplePoly₂`, `samplePoly₃`, `IsShapelyType`, `listPFunctor`, `listPFunctorIso`,
  `recordPFunctor`, `Record`, `FinitePartialMap`, `recordEquivFinitePartialMap`,
  `recordEquivFinmap`, `Path`, `Dtry0`, `flattenDtry0`, `flattenDtry0_not_injective`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_19389

universe u v

open CategoryTheory

/-! ### Polynomial functors and representables -/

/-- Realizes `P : PFunctor.{u, u}` as an endofunctor `Type u ⥤ Type u`. -/
@[expose] def toFunctor (P : PFunctor.{u, u}) : Type u ⥤ Type u where
  obj X := P.Obj X
  map {X Y} (f : X ⟶ Y) := TypeCat.ofHom (P.map f)
  map_id X := by ext x; simp [types_id]
  map_comp {X Y Z} f g := by ext x; simp [types_comp]

/-- Unfolding of `(toFunctor P).obj X` to `P.Obj X`. -/
theorem toFunctor_obj (P : PFunctor.{u, u}) (X : Type u) : (toFunctor P).obj X = P.Obj X := rfl
@[simp] theorem toFunctor_map_apply (P : PFunctor.{u, u}) {X Y : Type u} (f : X ⟶ Y)
    (x : P.Obj X) : (toFunctor P).map f x = P.map f x := rfl

/-- Builds the polynomial container $\sum_{i : I} y^{F_i}$ from a family of direction types. -/
@[expose] def polyOfFamily {I : Type u} (F : I → Type u) : PFunctor.{u, u} := ⟨I, F⟩

/-- Container presentation of $y^A$ with position type `PUnit` and direction type `A`. -/
@[expose] def representablePFunctor (A : Type u) : PFunctor.{u, u} := ⟨PUnit, fun _ ↦ A⟩

/-- Representable functor $y^A : \mathrm{Type}\ u \to \mathrm{Type}\ u$ sending $X$ to $A \to X$. -/
@[expose] def representableFunctor (A : Type u) : Type u ⥤ Type u where
  obj X := A → X
  map {X Y} (f : X ⟶ Y) := TypeCat.ofHom fun (x : A → X) ↦ (f : X → Y) ∘ x
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

/-- Unfolding of `(representableFunctor A).obj X` to `A → X`. -/
theorem representableFunctor_obj (A X : Type u) : (representableFunctor A).obj X = (A → X) := rfl
@[simp] theorem representableFunctor_map_apply (A : Type u) {X Y : Type u}
    (f : X ⟶ Y) (x : A → X) : (representableFunctor A).map f x = f ∘ x := rfl

/-- Natural isomorphism `representableFunctor A ≅ toFunctor (representablePFunctor A)`. -/
def representableFunctorIsoToFunctor (A : Type u) :
    representableFunctor A ≅ toFunctor (representablePFunctor A) :=
  NatIso.ofComponents
    (fun _ ↦ { hom := TypeCat.ofHom fun x ↦ PFunctor.Obj.mk PUnit.unit x
               inv := TypeCat.ofHom fun p ↦ p.snd
               hom_inv_id := by ext x; rfl
               inv_hom_id := by ext ⟨u₀, f⟩; cases u₀; rfl }) (fun _ ↦ by ext x; rfl)

/-- Natural isomorphism `representableFunctor A ≅ coyoneda.obj (Opposite.op A)`. -/
def representableFunctorIsoCoyoneda (A : Type u) :
    representableFunctor A ≅ coyoneda.obj (Opposite.op A) :=
  NatIso.ofComponents
    (fun X ↦ { hom := TypeCat.ofHom (TypeCat.homEquiv (X := A) (Y := X)).symm
               inv := TypeCat.ofHom (TypeCat.homEquiv (X := A) (Y := X))
               hom_inv_id := by ext x; rfl
               inv_hom_id := by ext g; rfl }) (fun _ ↦ by ext x; rfl)

/-- Contravariant Yoneda embedding $A \mapsto y^A$ as `(Type u)ᵒᵖ ⥤ (Type u ⥤ Type u)`. -/
def representableFunctorOpFunctor : (Type u)ᵒᵖ ⥤ (Type u ⥤ Type u) where
  obj A := representableFunctor A.unop
  map {A B} (f : A ⟶ B) :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ x ∘ (f.unop : B.unop → A.unop)
      naturality := fun _ _ _ ↦ by ext x; rfl }
  map_id _ := by ext X x; rfl
  map_comp _ _ := by ext X x; rfl

/-- Natural isomorphism identifying `representableFunctorOpFunctor` with `coyoneda`. -/
def representableFunctorOpFunctorIsoCoyoneda : representableFunctorOpFunctor.{u} ≅ coyoneda :=
  NatIso.ofComponents (fun A ↦ representableFunctorIsoCoyoneda A.unop) fun _ ↦ by ext X x; rfl

/-! ### The category of univariate polynomial functors -/

/-- `F : Type u ⥤ Type u` is polynomial if `F ≅ toFunctor (polyOfFamily dir)` for some
direction family `dir : F.obj PUnit → Type u`. -/
@[expose] def IsPolynomialFunctor (F : Type u ⥤ Type u) : Prop :=
  ∃ dir : F.obj PUnit → Type u, Nonempty (F ≅ toFunctor (polyOfFamily dir))

/-- Every container `P : PFunctor.{u, u}` yields a polynomial functor `toFunctor P`. -/
theorem isPolynomialFunctor_toFunctor (P : PFunctor.{u, u}) : IsPolynomialFunctor (toFunctor P) :=
  ⟨fun i ↦ P.B i.fst, ⟨NatIso.ofComponents
    (fun _ ↦ { hom := TypeCat.ofHom fun x ↦
                 PFunctor.Obj.mk (PFunctor.Obj.mk x.fst fun _ ↦ PUnit.unit) x.snd
               inv := TypeCat.ofHom fun y ↦ PFunctor.Obj.mk y.fst.fst y.snd
               hom_inv_id := by ext x; rfl
               inv_hom_id := by
                 ext ⟨⟨a, g⟩, f⟩; have hg : g = fun _ ↦ PUnit.unit := funext fun _ ↦ rfl
                 subst hg; rfl }) (fun _ ↦ by ext x; rfl)⟩⟩

/-- `F` is polynomial iff it is naturally isomorphic to `toFunctor P` for some `P`. -/
theorem isPolynomialFunctor_iff_exists_pFunctor (F : Type u ⥤ Type u) :
    IsPolynomialFunctor F ↔ ∃ P : PFunctor.{u, u}, Nonempty (F ≅ toFunctor P) := by
  constructor
  · rintro ⟨dir, ⟨e⟩⟩; exact ⟨polyOfFamily dir, ⟨e⟩⟩
  · rintro ⟨P, ⟨e⟩⟩; obtain ⟨dir, ⟨eP⟩⟩ := isPolynomialFunctor_toFunctor P
    let q : (toFunctor P).obj PUnit ≃ F.obj PUnit := (e.app PUnit).toEquiv.symm
    have mk_eq : ∀ {A : Type u} {B : A → Type u} {X : Type u} {a₁ a₂ : A} (h : a₁ = a₂)
        (f : B a₂ → X), PFunctor.Obj.mk (P := ⟨A, B⟩) a₁ (fun d ↦ f (cast (congrArg B h) d)) =
          PFunctor.Obj.mk (P := ⟨A, B⟩) a₂ f := by rintro A B X a₁ _ rfl f; rfl
    exact ⟨fun i ↦ dir (q.symm i), ⟨e ≪≫ eP ≪≫ NatIso.ofComponents
      (fun _ ↦ { hom := TypeCat.ofHom fun x ↦ PFunctor.Obj.mk (q x.fst)
                   (fun d ↦ x.snd (cast (congrArg dir (q.symm_apply_apply x.fst)) d))
                 inv := TypeCat.ofHom fun y ↦ PFunctor.Obj.mk (q.symm y.fst) y.snd
                 hom_inv_id := by
                   apply ConcreteCategory.hom_ext; rintro ⟨i, f⟩
                   exact mk_eq (B := dir) (q.symm_apply_apply i) f
                 inv_hom_id := by
                   apply ConcreteCategory.hom_ext; rintro ⟨j, g⟩
                   exact mk_eq (B := fun k ↦ dir (q.symm k)) (q.apply_symm_apply j) g })
      (fun _ ↦ by ext x; rfl)⟩⟩

/-- Every representable functor `representableFunctor A` is polynomial. -/
theorem isPolynomialFunctor_representable (A : Type u) :
    IsPolynomialFunctor (representableFunctor A) :=
  (isPolynomialFunctor_iff_exists_pFunctor _).mpr
    ⟨representablePFunctor A, ⟨representableFunctorIsoToFunctor A⟩⟩

/-- Polynomial functors are closed under natural isomorphism. -/
theorem isPolynomialFunctor_of_iso {F G : Type u ⥤ Type u}
    (e : F ≅ G) (hF : IsPolynomialFunctor F) : IsPolynomialFunctor G := by
  rw [isPolynomialFunctor_iff_exists_pFunctor] at hF ⊢
  rcases hF with ⟨P, ⟨eP⟩⟩; exact ⟨P, ⟨e.symm ≪≫ eP⟩⟩

/-- Full subcategory `PolyFunctor` of `Type u ⥤ Type u` spanned by `IsPolynomialFunctor`. -/
abbrev PolyFunctor : Type (u + 1) := ObjectProperty.FullSubcategory (IsPolynomialFunctor.{u})

/-- Morphisms of polynomial containers (`PFunctor.{u, u}`): forward map `toPos` on positions
and contravariant map `back` on directions. -/
structure PFunctorHom (P Q : PFunctor.{u, u}) : Type u where
  /-- Forward map on positions. -/
  toPos : P.A → Q.A
  /-- Contravariant map on directions. -/
  back : ∀ a : P.A, Q.B (toPos a) → P.B a

@[ext (iff := false)]
theorem PFunctorHom.ext {P Q : PFunctor.{u, u}} {φ ψ : PFunctorHom P Q}
    (hto : ∀ a, φ.toPos a = ψ.toPos a)
    (hback : ∀ a b, φ.back a b = ψ.back a (cast (congrArg Q.B (hto a)) b)) : φ = ψ := by
  rcases φ with ⟨to₁, back₁⟩; rcases ψ with ⟨to₂, back₂⟩
  have hto' : to₁ = to₂ := funext hto; subst hto'; congr 1; exact funext fun a ↦ funext (hback a)

/-- Equivalence `PFunctorHom P Q ≃ (toPos : P.A → Q.A) × (∀ a, Q.B (toPos a) → P.B a)`. -/
def pFunctorHomEquivSigma (P Q : PFunctor.{u, u}) :
    PFunctorHom P Q ≃ (toPos : P.A → Q.A) × (∀ a : P.A, Q.B (toPos a) → P.B a) where
  toFun φ := ⟨φ.toPos, φ.back⟩; invFun p := ⟨p.1, p.2⟩; left_inv _ := rfl; right_inv _ := rfl

/-- Scoped category structure on `PFunctor.{u, u}` with container morphisms `PFunctorHom`. -/
scoped instance instCategoryPFunctor : Category.{u} PFunctor.{u, u} where
  Hom P Q := PFunctorHom P Q
  id _ := ⟨_root_.id, fun _ ↦ _root_.id⟩
  comp φ ψ := ⟨fun a ↦ ψ.toPos (φ.toPos a), fun a c ↦ φ.back a (ψ.back (φ.toPos a) c)⟩
  id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl

@[simp] theorem pFunctorHom_id_toPos (P : PFunctor.{u, u}) (a : P.A) :
    PFunctorHom.toPos (𝟙 P) a = a := rfl
@[simp] theorem pFunctorHom_id_back (P : PFunctor.{u, u}) (a : P.A) (b : P.B a) :
    PFunctorHom.back (𝟙 P) a b = b := rfl
@[simp] theorem pFunctorHom_comp_toPos {P Q R : PFunctor.{u, u}} (φ : P ⟶ Q) (ψ : Q ⟶ R)
    (a : P.A) : PFunctorHom.toPos (φ ≫ ψ) a = PFunctorHom.toPos ψ (PFunctorHom.toPos φ a) := rfl
@[simp] theorem pFunctorHom_comp_back {P Q R : PFunctor.{u, u}} (φ : P ⟶ Q) (ψ : Q ⟶ R)
    (a : P.A) (c : R.B (PFunctorHom.toPos ψ (PFunctorHom.toPos φ a))) :
    PFunctorHom.back (φ ≫ ψ) a c =
      PFunctorHom.back φ a (PFunctorHom.back ψ (PFunctorHom.toPos φ a) c) := rfl

/-- Realizes a container morphism `φ : P ⟶ Q` as `toFunctor P ⟶ toFunctor Q`. -/
@[expose] def pFunctorHomToNatTrans {P Q : PFunctor.{u, u}} (φ : P ⟶ Q) :
    toFunctor P ⟶ toFunctor Q where
  app _ := TypeCat.ofHom fun x ↦
    PFunctor.Obj.mk (PFunctorHom.toPos φ x.fst) (x.snd ∘ PFunctorHom.back φ x.fst)
  naturality _ _ _ := rfl

@[simp] theorem pFunctorHomToNatTrans_app_apply {P Q : PFunctor.{u, u}} (φ : P ⟶ Q) (X : Type u)
    (x : P.Obj X) : (pFunctorHomToNatTrans φ).app X x =
      PFunctor.Obj.mk (PFunctorHom.toPos φ x.fst) (x.snd ∘ PFunctorHom.back φ x.fst) := rfl
@[simp] theorem pFunctorHomToNatTrans_id (P : PFunctor.{u, u}) :
    pFunctorHomToNatTrans (𝟙 P) = 𝟙 (toFunctor P) := by ext X x; rfl
@[simp] theorem pFunctorHomToNatTrans_comp {P Q R : PFunctor.{u, u}} (φ : P ⟶ Q) (ψ : Q ⟶ R) :
    pFunctorHomToNatTrans (φ ≫ ψ) = pFunctorHomToNatTrans φ ≫ pFunctorHomToNatTrans ψ := by
  ext X x; rfl

/-- Extracts a container morphism `P ⟶ Q` from `toFunctor P ⟶ toFunctor Q` by Yoneda. -/
def natTransToPFunctorHom {P Q : PFunctor.{u, u}} (η : toFunctor P ⟶ toFunctor Q) : P ⟶ Q where
  toPos a := (η.app PUnit (PFunctor.Obj.mk a fun _ ↦ PUnit.unit)).fst
  back a b :=
    (η.app (P.B a) (PFunctor.Obj.mk a (_root_.id : P.B a → P.B a))).snd
      (cast (congrArg Q.B (by
        let t : (P.B a : Type u) ⟶ PUnit.{u + 1} := TypeCat.ofHom fun _ ↦ PUnit.unit
        exact congrArg PFunctor.Obj.fst
          (types_congr_hom (η.naturality t) (PFunctor.Obj.mk a (_root_.id : P.B a → P.B a))))) b)

/-- Yoneda equivalence `(P ⟶ Q) ≃ (toFunctor P ⟶ toFunctor Q)`. -/
def pFunctorNatTransEquiv (P Q : PFunctor.{u, u}) : (P ⟶ Q) ≃ (toFunctor P ⟶ toFunctor Q) where
  toFun := pFunctorHomToNatTrans
  invFun := natTransToPFunctorHom
  left_inv _ := PFunctorHom.ext (fun _ ↦ rfl) fun _ _ ↦ rfl
  right_inv η := by
    ext X ⟨a, f⟩
    have hnat := types_congr_hom (η.naturality (TypeCat.ofHom f))
      (PFunctor.Obj.mk a (_root_.id : P.B a → P.B a))
    have hfst : PFunctorHom.toPos (natTransToPFunctorHom η) a =
        (η.app (P.B a) (PFunctor.Obj.mk a _root_.id)).fst := by
      let t : (P.B a : Type u) ⟶ PUnit.{u + 1} := TypeCat.ofHom fun _ ↦ PUnit.unit
      exact congrArg PFunctor.Obj.fst
        (types_congr_hom (η.naturality t) (PFunctor.Obj.mk a (_root_.id : P.B a → P.B a)))
    have hmk : ∀ (q₁ q₂ : Q.A) (hq : q₁ = q₂) (g : Q.B q₂ → P.B a),
        PFunctor.Obj.mk q₁ (fun b ↦ f (g (cast (congrArg Q.B hq) b))) =
          PFunctor.Obj.mk q₂ (f ∘ g) := by rintro q₁ _ rfl g; rfl
    exact (hmk (PFunctorHom.toPos (natTransToPFunctorHom η) a)
      (η.app (P.B a) (PFunctor.Obj.mk a _root_.id)).fst hfst
      (η.app (P.B a) (PFunctor.Obj.mk a _root_.id)).snd).trans hnat.symm

/-- Embedding functor `PFunctor.{u, u} ⥤ PolyFunctor.{u}`. -/
@[expose] def pFunctorToPoly : PFunctor.{u, u} ⥤ PolyFunctor.{u} where
  obj P := ⟨toFunctor P, isPolynomialFunctor_toFunctor P⟩
  map φ := ObjectProperty.homMk (pFunctorHomToNatTrans φ)
  map_id P := ObjectProperty.hom_ext IsPolynomialFunctor (pFunctorHomToNatTrans_id P)
  map_comp φ ψ := ObjectProperty.hom_ext IsPolynomialFunctor (pFunctorHomToNatTrans_comp φ ψ)

/-- `pFunctorToPoly` is fully faithful via `pFunctorNatTransEquiv`. -/
def fullyFaithfulPFunctorToPoly : pFunctorToPoly.{u}.FullyFaithful where
  preimage {P Q} f := (pFunctorNatTransEquiv P Q).symm f.hom
  map_preimage {P Q} f :=
    ObjectProperty.hom_ext IsPolynomialFunctor ((pFunctorNatTransEquiv P Q).apply_symm_apply f.hom)
  preimage_map {P Q} φ := (pFunctorNatTransEquiv P Q).symm_apply_apply φ

instance full_pFunctorToPoly : pFunctorToPoly.{u}.Full := fullyFaithfulPFunctorToPoly.full
instance faithful_pFunctorToPoly : pFunctorToPoly.{u}.Faithful :=
  fullyFaithfulPFunctorToPoly.faithful
instance essSurj_pFunctorToPoly : pFunctorToPoly.{u}.EssSurj where
  mem_essImage F := by
    obtain ⟨P, ⟨e⟩⟩ := (isPolynomialFunctor_iff_exists_pFunctor F.obj).mp F.property
    exact ⟨P, ⟨ObjectProperty.isoMk IsPolynomialFunctor e.symm⟩⟩

/-! ### Uniqueness of direction families -/

/-- Uniqueness of direction families up to equivalence: if `α` is a natural isomorphism between
polynomial functors associated to `F, F' : I → Type u` whose `PUnit` component preserves
positions, then `F i ≃ F' i` constructively for every `i : I`. -/
def polyDirectionsEquiv {I : Type u} {F F' : I → Type u}
    (α : toFunctor (polyOfFamily F) ≅ toFunctor (polyOfFamily F'))
    (hpos : ∀ i : I, (α.hom.app PUnit (PFunctor.Obj.mk i fun _ ↦ PUnit.unit)).fst = i)
    (i : I) : F i ≃ F' i :=
  let φ : polyOfFamily F ⟶ polyOfFamily F' := (pFunctorNatTransEquiv _ _).symm α.hom
  let ψ : polyOfFamily F' ⟶ polyOfFamily F := (pFunctorNatTransEquiv _ _).symm α.inv
  have hcomp₁ : φ ≫ ψ = 𝟙 (polyOfFamily F) := (pFunctorNatTransEquiv _ _).injective <| by
    change pFunctorHomToNatTrans (φ ≫ ψ) = pFunctorHomToNatTrans (𝟙 (polyOfFamily F))
    rw [pFunctorHomToNatTrans_comp, pFunctorHomToNatTrans_id]
    have h₁ : pFunctorHomToNatTrans φ = α.hom := (pFunctorNatTransEquiv _ _).apply_symm_apply α.hom
    have h₂ : pFunctorHomToNatTrans ψ = α.inv := (pFunctorNatTransEquiv _ _).apply_symm_apply α.inv
    rw [h₁, h₂, α.hom_inv_id]
  have hcomp₂ : ψ ≫ φ = 𝟙 (polyOfFamily F') := (pFunctorNatTransEquiv _ _).injective <| by
    change pFunctorHomToNatTrans (ψ ≫ φ) = pFunctorHomToNatTrans (𝟙 (polyOfFamily F'))
    rw [pFunctorHomToNatTrans_comp, pFunctorHomToNatTrans_id]
    have h₁ : pFunctorHomToNatTrans φ = α.hom := (pFunctorNatTransEquiv _ _).apply_symm_apply α.hom
    have h₂ : pFunctorHomToNatTrans ψ = α.inv := (pFunctorNatTransEquiv _ _).apply_symm_apply α.inv
    rw [h₂, h₁, α.inv_hom_id]
  have hφ : PFunctorHom.toPos φ i = i := hpos i
  have hψ : PFunctorHom.toPos ψ i = i := by
    have h := congrArg (fun χ ↦ PFunctorHom.toPos χ i) hcomp₁
    change PFunctorHom.toPos ψ (PFunctorHom.toPos φ i) = i at h; rw [hφ] at h; exact h
  have hinv : ∀ {A B : I → Type u}
      (u : polyOfFamily A ⟶ polyOfFamily B) (v : polyOfFamily B ⟶ polyOfFamily A),
      u ≫ v = 𝟙 (polyOfFamily A) →
      ∀ (hu : PFunctorHom.toPos u i = i) (hv : PFunctorHom.toPos v i = i) (x : A i),
      PFunctorHom.back u i (cast (congrArg B hu.symm)
        (PFunctorHom.back v i (cast (congrArg A hv.symm) x))) = x := by
    intro A B u v huv hu hv x
    have heq : PFunctorHom.toPos (u ≫ v) i = i := by rw [huv]; rfl
    have happ := congrArg (fun (χ : polyOfFamily A ⟶ polyOfFamily A) ↦
      (pFunctorHomToNatTrans χ).app (A i) (PFunctor.Obj.mk i _root_.id)) huv
    have h1 : PFunctorHom.back u i
        (PFunctorHom.back v (PFunctorHom.toPos u i) (cast (congrArg A heq.symm) x)) = x := by
      have hsnd : ∀ {a₁ a₂ : I} {g₁ : A a₁ → A i} {g₂ : A a₂ → A i} (ha : a₁ = a₂),
          PFunctor.Obj.mk (P := polyOfFamily A) a₁ g₁ =
            PFunctor.Obj.mk (P := polyOfFamily A) a₂ g₂ →
          ∀ z : A a₂, g₁ (cast (congrArg A ha.symm) z) = g₂ z := by
        rintro a₁ _ g₁ g₂ rfl hobj z; cases hobj; rfl
      exact hsnd heq happ x
    have hback : ∀ {j : I} (hj : j = i) (y : A i),
        PFunctorHom.back v j (cast (congrArg A (by rw [hj, hv] : i = PFunctorHom.toPos v j)) y) =
          cast (congrArg B hj.symm) (PFunctorHom.back v i (cast (congrArg A hv.symm) y)) := by
      rintro j rfl y; rfl
    conv_rhs => rw [← h1]
    congr 1; exact (hback hu x).symm
  { toFun := fun x ↦ PFunctorHom.back ψ i (cast (congrArg F hψ.symm) x)
    invFun := fun y ↦ PFunctorHom.back φ i (cast (congrArg F' hφ.symm) y)
    left_inv := fun x ↦ hinv φ ψ hcomp₁ hφ hψ x
    right_inv := fun y ↦ hinv ψ φ hcomp₂ hψ hφ y }

/-- Isomorphism version of `polyDirectionsEquiv` in `Type u`. -/
def polyDirectionsIso {I : Type u} {F F' : I → Type u}
    (α : toFunctor (polyOfFamily F) ≅ toFunctor (polyOfFamily F'))
    (hpos : ∀ i : I, (α.hom.app PUnit (PFunctor.Obj.mk i fun _ ↦ PUnit.unit)).fst = i)
    (i : I) : F i ≅ F' i := (polyDirectionsEquiv α hpos i).toIso

/-- Canonical isomorphism `(toFunctor (polyOfFamily F)).obj PUnit ≅ Σ _ : I, PUnit`. -/
def polyUnitIso {I : Type u} (F : I → Type u) :
    (toFunctor (polyOfFamily F)).obj PUnit ≅ Σ _ : I, PUnit.{u + 1} where
  hom := TypeCat.ofHom fun x ↦ ⟨x.fst, PUnit.unit⟩
  inv := TypeCat.ofHom fun x ↦ PFunctor.Obj.mk x.1 fun _ ↦ PUnit.unit
  hom_inv_id := by
    apply ConcreteCategory.hom_ext; rintro ⟨i, g⟩
    have hg : g = fun _ ↦ PUnit.unit := funext fun _ ↦ rfl; subst hg; rfl
  inv_hom_id := by apply ConcreteCategory.hom_ext; rintro ⟨_, ⟨⟩⟩; rfl

/-- Uniqueness of direction families under the condition that $\alpha_1$ induces the identity
automorphism on $\sum_{i : I} 1$. -/
def polyDirectionsEquiv_of_unitIso_eq_id {I : Type u} {F F' : I → Type u}
    (α : toFunctor (polyOfFamily F) ≅ toFunctor (polyOfFamily F'))
    (hunit : (polyUnitIso F).inv ≫ α.hom.app PUnit ≫ (polyUnitIso F').hom =
      𝟙 (Σ _ : I, PUnit.{u + 1}))
    (i : I) : F i ≃ F' i :=
  polyDirectionsEquiv α (fun j ↦ congrArg Sigma.fst (types_congr_hom hunit ⟨j, PUnit.unit⟩)) i

/-- Isomorphism version of `polyDirectionsEquiv_of_unitIso_eq_id` in `Type u`. -/
def polyDirectionsIso_of_unitIso_eq_id {I : Type u} {F F' : I → Type u}
    (α : toFunctor (polyOfFamily F) ≅ toFunctor (polyOfFamily F'))
    (hunit : (polyUnitIso F).inv ≫ α.hom.app PUnit ≫ (polyUnitIso F').hom =
      𝟙 (Σ _ : I, PUnit.{u + 1}))
    (i : I) : F i ≅ F' i := (polyDirectionsEquiv_of_unitIso_eq_id α hunit i).toIso

/-! ### Finite polynomials, shapely types, and lists -/

/-- Sum (coproduct) of two polynomial containers `P` and `Q`. -/
@[expose] def sumPFunctor (P Q : PFunctor.{u, u}) : PFunctor.{u, u} := ⟨P.A ⊕ Q.A, Sum.elim P.B Q.B⟩

/-- Equivalence `(sumPFunctor P Q).Obj X ≃ P.Obj X ⊕ Q.Obj X`. -/
@[expose] def sumPFunctorObjEquiv (P Q : PFunctor.{u, u}) (X : Type u) :
    (sumPFunctor P Q).Obj X ≃ P.Obj X ⊕ Q.Obj X where
  toFun | ⟨.inl a, f⟩ => .inl (PFunctor.Obj.mk a f) | ⟨.inr b, f⟩ => .inr (PFunctor.Obj.mk b f)
  invFun | .inl x => PFunctor.Obj.mk (.inl x.fst) x.snd
         | .inr x => PFunctor.Obj.mk (.inr x.fst) x.snd
  left_inv | ⟨Sum.inl _, _⟩ | ⟨Sum.inr _, _⟩ => rfl
  right_inv | .inl _ | .inr _ => rfl

/-- Monomial container $m y^n = \sum_{i : \mathrm{Fin}\ m} y^{\mathrm{Fin}\ n}$ in `u`. -/
@[expose] def monomialPFunctor (m n : ℕ) : PFunctor.{u, u} :=
  ⟨ULift.{u} (Fin m), fun _ ↦ ULift.{u} (Fin n)⟩

/-- Equivalence `(monomialPFunctor m n).Obj X ≃ Fin m × (Fin n → X)`. -/
def monomialPFunctorObjEquiv (m n : ℕ) (X : Type u) :
    (monomialPFunctor.{u} m n).Obj X ≃ Fin m × (Fin n → X) where
  toFun x := (x.fst.down, fun i ↦ x.snd ⟨i⟩)
  invFun p := PFunctor.Obj.mk (ULift.up p.1) fun i ↦ p.2 i.down
  left_inv | ⟨⟨_⟩, _⟩ => rfl
  right_inv | ⟨_, _⟩ => rfl

/-- Polynomial container representing $y + 1$. -/
@[expose] def samplePoly₁ : PFunctor.{u, u} :=
  sumPFunctor (monomialPFunctor 1 1) (monomialPFunctor 1 0)
/-- Polynomial container representing $y^2 + 2y + 1$. -/
@[expose] def samplePoly₂ : PFunctor.{u, u} :=
  sumPFunctor (monomialPFunctor 1 2) (sumPFunctor (monomialPFunctor 2 1) (monomialPFunctor 1 0))
/-- Polynomial container representing $3y^4 + 4y^3$. -/
@[expose] def samplePoly₃ : PFunctor.{u, u} :=
  sumPFunctor (monomialPFunctor 3 4) (monomialPFunctor 4 3)

/-- Equivalence `(samplePoly₁.{u}).Obj X ≃ X ⊕ PUnit.{u + 1}` matching $y + 1$. -/
def samplePoly₁ObjEquiv (X : Type u) : (samplePoly₁.{u}).Obj X ≃ X ⊕ PUnit.{u + 1} :=
  (sumPFunctorObjEquiv _ _ X).trans (Equiv.sumCongr
    ((monomialPFunctorObjEquiv 1 1 X).trans
      { toFun := fun p ↦ p.2 0, invFun := fun x ↦ (0, fun _ ↦ x),
        left_inv := fun p ↦ Prod.ext (Subsingleton.elim _ _)
          (funext fun i ↦ congrArg p.2 (Subsingleton.elim _ i)), right_inv := fun _ ↦ rfl })
    ((monomialPFunctorObjEquiv 1 0 X).trans
      { toFun := fun _ ↦ PUnit.unit, invFun := fun _ ↦ (0, Fin.elim0),
        left_inv := fun _ ↦ Prod.ext (Subsingleton.elim _ _) (funext fun i ↦ Fin.elim0 i),
        right_inv := fun ⟨⟩ ↦ rfl }))

/-- Equivalence `(samplePoly₂.{u}).Obj X ≃ (X × X) ⊕ (Fin 2 × X) ⊕ PUnit.{u + 1}` matching
$y^2 + 2y + 1$. -/
def samplePoly₂ObjEquiv (X : Type u) :
    (samplePoly₂.{u}).Obj X ≃ (X × X) ⊕ (Fin 2 × X) ⊕ PUnit.{u + 1} :=
  (sumPFunctorObjEquiv _ _ X).trans (Equiv.sumCongr
    ((monomialPFunctorObjEquiv 1 2 X).trans
      { toFun := fun p ↦ (p.2 0, p.2 1),
        invFun := fun xy ↦ (0, fun i ↦ if i = 0 then xy.1 else xy.2),
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (Subsingleton.elim _ _)
          (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl), right_inv := fun ⟨_, _⟩ ↦ rfl })
    ((sumPFunctorObjEquiv _ _ X).trans (Equiv.sumCongr
      ((monomialPFunctorObjEquiv 2 1 X).trans
        { toFun := fun p ↦ (p.1, p.2 0), invFun := fun p ↦ (p.1, fun _ ↦ p.2),
          left_inv := fun ⟨_, f⟩ ↦ Prod.ext rfl (funext fun i ↦ congrArg f (Subsingleton.elim _ i)),
          right_inv := fun ⟨_, _⟩ ↦ rfl })
      ((monomialPFunctorObjEquiv 1 0 X).trans
        { toFun := fun _ ↦ PUnit.unit, invFun := fun _ ↦ (0, Fin.elim0),
          left_inv := fun _ ↦ Prod.ext (Subsingleton.elim _ _) (funext fun i ↦ Fin.elim0 i),
          right_inv := fun ⟨⟩ ↦ rfl }))))

/-- Equivalence `(samplePoly₃.{u}).Obj X ≃ (Fin 3 × (Fin 4 → X)) ⊕ (Fin 4 × (Fin 3 → X))`
matching $3y^4 + 4y^3$. -/
def samplePoly₃ObjEquiv (X : Type u) :
    (samplePoly₃.{u}).Obj X ≃ (Fin 3 × (Fin 4 → X)) ⊕ (Fin 4 × (Fin 3 → X)) :=
  (sumPFunctorObjEquiv _ _ X).trans
    (Equiv.sumCongr (monomialPFunctorObjEquiv 3 4 X) (monomialPFunctorObjEquiv 4 3 X))

/-- A polynomial container `P` is a shapely type (finitary) if every `P.B a` is finite. -/
@[expose] def IsShapelyType (P : PFunctor.{u, u}) : Prop := ∀ a : P.A, Finite (P.B a)

/-- `samplePoly₁`, `samplePoly₂`, and `samplePoly₃` are shapely types. -/
theorem isShapelyType_samplePolys :
    IsShapelyType samplePoly₁.{u} ∧ IsShapelyType samplePoly₂.{u} ∧
      IsShapelyType samplePoly₃.{u} := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [IsShapelyType, samplePoly₁, sumPFunctor, monomialPFunctor]
    rintro (_ | _) <;> dsimp [Sum.elim] <;> infer_instance
  · simp only [IsShapelyType, samplePoly₂, sumPFunctor, monomialPFunctor]
    rintro (_ | _ | _) <;> dsimp [Sum.elim] <;> infer_instance
  · simp only [IsShapelyType, samplePoly₃, sumPFunctor, monomialPFunctor]
    rintro (_ | _) <;> dsimp [Sum.elim] <;> infer_instance

/-- Polynomial container $\mathrm{List} = \sum_{n : \mathbb{N}} y^n$. -/
@[expose, reducible] def listPFunctor : PFunctor.{u, u} where
  A := ULift.{u} ℕ
  B n := ULift.{u} (Fin n.down)

/-- Equivalence `listPFunctor.{u}.Obj X ≃ List X` matching shape `n : ℕ` and data `Fin n → X`. -/
def listPFunctorObjEquiv (X : Type u) : listPFunctor.{u}.Obj X ≃ List X where
  toFun x := List.ofFn fun i : Fin x.fst.down ↦ x.snd (ULift.up i)
  invFun l := PFunctor.Obj.mk (ULift.up l.length) fun i ↦ l[i.down]
  left_inv := fun ⟨⟨n⟩, f⟩ ↦ by
    let l := List.ofFn fun i : Fin n ↦ f (ULift.up i)
    have hget : ∀ (m : ℕ) (hm : m = n) (g : ULift.{u} (Fin m) → X),
        (∀ i : Fin m, g (ULift.up i) = f (ULift.up ⟨i.1, hm ▸ i.2⟩)) →
        PFunctor.Obj.mk (P := listPFunctor.{u}) (ULift.up m) g =
          PFunctor.Obj.mk (P := listPFunctor.{u}) (ULift.up n) f := by
      rintro m rfl g hg; congr 1; funext ⟨i⟩; exact hg i
    exact hget l.length List.length_ofFn (fun i ↦ l[i.down]) fun i ↦ by
      simp [l, List.getElem_ofFn]
  right_inv l := List.ofFn_getElem

/-- Natural isomorphism `(toFunctor listPFunctor.{u}) ≅ ofTypeFunctor List.{u}`. -/
def listPFunctorIso : toFunctor listPFunctor.{u} ≅ ofTypeFunctor List.{u} :=
  NatIso.ofComponents
    (fun X ↦ { hom := TypeCat.ofHom (listPFunctorObjEquiv X)
               inv := TypeCat.ofHom (listPFunctorObjEquiv X).symm
               hom_inv_id := by ext x; exact (listPFunctorObjEquiv X).left_inv x
               inv_hom_id := by ext l; exact (listPFunctorObjEquiv X).right_inv l })
    fun {X Y} f ↦ by
      apply ConcreteCategory.hom_ext; rintro ⟨⟨n⟩, g⟩
      change List.ofFn (fun i : Fin n ↦ f (g ⟨i⟩)) = List.map f (List.ofFn fun i : Fin n ↦ g ⟨i⟩)
      exact List.map_ofFn.symm

/-- `ofTypeFunctor List` is a polynomial functor and `listPFunctor` is a shapely type. -/
theorem isPolynomialFunctor_list_and_shapely :
    IsPolynomialFunctor (ofTypeFunctor List.{u}) ∧ IsShapelyType listPFunctor.{u} :=
  ⟨isPolynomialFunctor_of_iso listPFunctorIso (isPolynomialFunctor_toFunctor listPFunctor.{u}),
    fun _ ↦ inferInstance⟩

/-! ### Records and naive directories (`Dtry₀`) -/

/-- Polynomial container $\mathrm{Record} = \sum_{U \Subset \mathrm{Sym}} y^U$ over `Sym`. -/
@[expose, reducible] def recordPFunctor (Sym : Type u) : PFunctor.{u, u} :=
  ⟨Finset Sym, fun U ↦ { s : Sym // s ∈ U }⟩

/-- A record over `Sym` with values in `α`, defined as `(recordPFunctor Sym).Obj α`. -/
abbrev Record (Sym : Type u) (α : Type v) : Type (max u v) := (recordPFunctor Sym).Obj α

/-- `recordPFunctor Sym` is a shapely type. -/
theorem isShapelyType_recordPFunctor (Sym : Type u) : IsShapelyType (recordPFunctor Sym) :=
  fun _ ↦ inferInstance

/-- The finite key set of a record. -/
@[expose, reducible] def Record.keys {Sym : Type u} {α : Type v} (r : Record Sym α) :
    Finset Sym :=
  r.fst

/-- The empty record. -/
@[expose] def Record.empty {Sym : Type u} {α : Type v} : Record Sym α :=
  PFunctor.Obj.mk (∅ : Finset Sym) fun s ↦ False.elim (Finset.notMem_empty s.1 s.2)

/-- Singleton record associating key `s` to value `x`. -/
@[expose] def Record.singleton {Sym : Type u} {α : Type v} (s : Sym) (x : α) : Record Sym α :=
  PFunctor.Obj.mk ({s} : Finset Sym) fun _ ↦ x

/-- Look up the value associated to `s` in a record `r`. -/
@[expose] def Record.lookup {Sym : Type u} {α : Type v} [DecidableEq Sym]
    (r : Record Sym α) (s : Sym) : Option α :=
  if hs : s ∈ r.fst then some (r.snd ⟨s, hs⟩) else none

/-- Insert or update key `s` with value `x` in a record `r`. -/
@[expose] def Record.insert {Sym : Type u} {α : Type v} [DecidableEq Sym]
    (s : Sym) (x : α) (r : Record Sym α) : Record Sym α :=
  PFunctor.Obj.mk (Insert.insert s r.fst) fun t ↦
    if ht : t.1 = s then x else r.snd ⟨t.1, (Finset.mem_insert.mp t.2).resolve_left ht⟩

@[simp] theorem Record.lookup_empty {Sym : Type u} {α : Type v} [DecidableEq Sym] (s : Sym) :
    (Record.empty : Record Sym α).lookup s = none := by simp [Record.lookup, Record.empty]
@[simp] theorem Record.lookup_singleton_eq {Sym : Type u} {α : Type v} [DecidableEq Sym]
    (s : Sym) (x : α) : (Record.singleton s x).lookup s = some x := by
  simp [Record.lookup, Record.singleton]
@[simp] theorem Record.lookup_singleton_ne {Sym : Type u} {α : Type v} [DecidableEq Sym]
    {s t : Sym} (h : t ≠ s) (x : α) : (Record.singleton s x).lookup t = none := by
  simp [Record.lookup, Record.singleton, h]
@[simp] theorem Record.lookup_insert_eq {Sym : Type u} {α : Type v} [DecidableEq Sym]
    (s : Sym) (x : α) (r : Record Sym α) : (r.insert s x).lookup s = some x := by
  simp [Record.lookup, Record.insert]
@[simp] theorem Record.lookup_insert_ne {Sym : Type u} {α : Type v} [DecidableEq Sym]
    {s t : Sym} (h : t ≠ s) (x : α) (r : Record Sym α) : (r.insert s x).lookup t = r.lookup t := by
  by_cases ht : t ∈ r.fst <;> simp [Record.lookup, Record.insert, ht, h]
@[simp] theorem Record.lookup_isSome_iff {Sym : Type u} {α : Type v} [DecidableEq Sym]
    (r : Record Sym α) (s : Sym) : (r.lookup s).isSome ↔ s ∈ r.keys := by
  simp only [Record.lookup]; split_ifs with h <;> simp [h]

/-- Extensionality for records via pointwise `Record.lookup`. -/
theorem Record.ext_lookup {Sym : Type u} {α : Type v} [DecidableEq Sym]
    {r₁ r₂ : Record Sym α} (h : ∀ s, r₁.lookup s = r₂.lookup s) : r₁ = r₂ := by
  have hfst : r₁.keys = r₂.keys := Finset.ext fun s ↦ by
    rw [← Record.lookup_isSome_iff r₁ s, ← Record.lookup_isSome_iff r₂ s,
      congrArg Option.isSome (h s)]
  rcases r₁ with ⟨U₁, f₁⟩; rcases r₂ with ⟨U₂, f₂⟩
  change U₁ = U₂ at hfst; subst hfst; congr 1; funext ⟨s, hs⟩
  have hs' := h s; dsimp [Record.lookup, PFunctor.Obj.fst, PFunctor.Obj.snd] at hs'
  rw [dite_eq_left_of_eq_true (eq_true hs), dite_eq_left_of_eq_true (eq_true hs)] at hs'
  exact Option.some.inj hs'

/-- Partial maps `Sym → Option α` with finite support `{ s : Sym | (f s).isSome }`. -/
@[expose] def FinitePartialMap (Sym : Type u) (α : Type v) : Type (max u v) :=
  { f : Sym → Option α // Set.Finite { s : Sym | (f s).isSome } }

@[ext] theorem FinitePartialMap.ext {Sym : Type u} {α : Type v}
    {f g : FinitePartialMap Sym α} (h : ∀ s, f.1 s = g.1 s) : f = g := Subtype.ext (funext h)

/-- Look up key `s` in a `FinitePartialMap`. -/
@[expose] def FinitePartialMap.lookup {Sym : Type u} {α : Type v}
    (f : FinitePartialMap Sym α) (s : Sym) : Option α := f.1 s

/-- Empty `FinitePartialMap`. -/
@[expose] def FinitePartialMap.empty {Sym : Type u} {α : Type v} : FinitePartialMap Sym α :=
  ⟨fun _ ↦ none, by simp⟩

/-- Singleton `FinitePartialMap` sending `s` to `some x` and all other keys to `none`. -/
@[expose] def FinitePartialMap.singleton {Sym : Type u} {α : Type v} [DecidableEq Sym]
    (s : Sym) (x : α) : FinitePartialMap Sym α :=
  ⟨fun t ↦ if t = s then some x else none, (Set.finite_singleton s).subset fun t ht ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at ht ⊢; by_contra hne; simp [hne] at ht⟩

/-- Insert or overwrite key `s` with value `x` in a `FinitePartialMap`. -/
@[expose] def FinitePartialMap.insert {Sym : Type u} {α : Type v} [DecidableEq Sym]
    (s : Sym) (x : α) (f : FinitePartialMap Sym α) : FinitePartialMap Sym α :=
  ⟨fun t ↦ if t = s then some x else f.1 t, (f.2.insert s).subset fun t ht ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff] at ht ⊢
    by_cases hts : t = s; · exact Or.inl hts
    · exact Or.inr (by simpa [hts] using ht)⟩

@[simp] theorem FinitePartialMap.singleton_apply_eq {Sym : Type u} {α : Type v} [DecidableEq Sym]
    (s : Sym) (x : α) : (FinitePartialMap.singleton s x).1 s = some x := by
  simp [FinitePartialMap.singleton]
@[simp] theorem FinitePartialMap.singleton_apply_ne {Sym : Type u} {α : Type v} [DecidableEq Sym]
    {s t : Sym} (h : t ≠ s) (x : α) : (FinitePartialMap.singleton s x).1 t = none := by
  simp [FinitePartialMap.singleton, h]

/-- Functorial action of `FinitePartialMap Sym` on `Type u`. -/
@[expose] def finitePartialMapFunctor (Sym : Type u) : Type u ⥤ Type u where
  obj α := FinitePartialMap Sym α
  map {α β} (g : α ⟶ β) := TypeCat.ofHom fun f ↦ ⟨Option.map g ∘ f.1, by simpa using f.2⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext; intro f; apply FinitePartialMap.ext; intro s
    change Option.map id (f.1 s) = f.1 s; simp
  map_comp {α β γ} g h := by
    apply ConcreteCategory.hom_ext; intro f; apply FinitePartialMap.ext; intro s
    change Option.map (h ∘ g) (f.1 s) = Option.map h (Option.map g (f.1 s)); simp [Option.map_map]

/-- Equivalence `Record Sym α ≃ FinitePartialMap Sym α`. -/
noncomputable def recordEquivFinitePartialMap (Sym : Type u) [DecidableEq Sym] (α : Type v) :
    Record Sym α ≃ FinitePartialMap Sym α where
  toFun r := ⟨r.lookup, Set.Finite.ofFinset r.keys fun s ↦ (r.lookup_isSome_iff s).symm⟩
  invFun f := PFunctor.Obj.mk f.2.toFinset fun (s : { x : Sym // x ∈ f.2.toFinset }) ↦
    Option.get (f.1 s.1) (Set.mem_ofPred_eq.mp (f.2.mem_toFinset.mp s.2))
  left_inv := fun ⟨U, f⟩ ↦ Record.ext_lookup fun s ↦ by by_cases hs : s ∈ U <;> simp [Record.lookup]
  right_inv f := FinitePartialMap.ext fun s ↦ by
    by_cases hs : (f.1 s).isSome
    · simp [Record.lookup, Set.Finite.mem_toFinset, hs]
    · have hnone : f.1 s = none := Option.not_isSome_iff_eq_none.mp hs
      simp [Record.lookup, Set.Finite.mem_toFinset, hnone]

/-- Natural isomorphism `(toFunctor (recordPFunctor Sym)) ≅ finitePartialMapFunctor Sym`. -/
noncomputable def recordFunctorIsoFinitePartialMap (Sym : Type u) [DecidableEq Sym] :
    toFunctor (recordPFunctor Sym) ≅ finitePartialMapFunctor Sym :=
  NatIso.ofComponents
    (fun α ↦ { hom := TypeCat.ofHom (recordEquivFinitePartialMap Sym α)
               inv := TypeCat.ofHom (recordEquivFinitePartialMap Sym α).symm
               hom_inv_id := by ext r; exact (recordEquivFinitePartialMap Sym α).left_inv r
               inv_hom_id := by ext f; exact (recordEquivFinitePartialMap Sym α).right_inv f })
    fun {α β} g ↦ by
      apply ConcreteCategory.hom_ext; rintro ⟨U, f⟩; apply FinitePartialMap.ext; intro s
      change Record.lookup (PFunctor.Obj.mk U (g ∘ f)) s =
        Option.map g (Record.lookup (PFunctor.Obj.mk U f) s)
      by_cases hs : s ∈ U <;> simp [Record.lookup, hs]

/-- `finitePartialMapFunctor Sym` is a polynomial functor. -/
theorem isPolynomialFunctor_finitePartialMap (Sym : Type u) :
    IsPolynomialFunctor (finitePartialMapFunctor Sym) := by
  classical
  exact isPolynomialFunctor_of_iso (recordFunctorIsoFinitePartialMap Sym)
    (isPolynomialFunctor_toFunctor (recordPFunctor Sym))

/-- Computable equivalence `Record Sym α ≃ Finmap (fun _ : Sym ↦ α)`. -/
def recordEquivFinmap (Sym : Type u) [DecidableEq Sym] (α : Type v) :
    Record Sym α ≃ Finmap (fun _ : Sym ↦ α) :=
  let e : Record Sym α ≃
      { f : Finset Sym × (Sym → Option α) // ∀ s, (f.2 s).isSome ↔ s ∈ f.1 } :=
    { toFun := fun r ↦ ⟨(r.keys, r.lookup), fun s ↦ r.lookup_isSome_iff s⟩
      invFun := fun f ↦ PFunctor.Obj.mk f.1.1 fun (s : { x : Sym // x ∈ f.1.1 }) ↦
        Option.get (f.1.2 s.1) ((f.2 s.1).mpr s.2)
      left_inv := fun ⟨U, f⟩ ↦ Record.ext_lookup fun s ↦ by
        dsimp [Record.lookup, Record.keys, PFunctor.Obj.fst, PFunctor.Obj.snd]
        by_cases hs : s ∈ U <;> simp [hs]
      right_inv := fun ⟨(U, f), hf⟩ ↦ Subtype.ext <| Prod.ext rfl <| funext fun s ↦ by
        by_cases hs : s ∈ U
        · simp [Record.lookup, hs]
        · have hnone : f s = none := Option.not_isSome_iff_eq_none.mp (mt (hf s).mp hs)
          simp [Record.lookup, hnone] }
  e.trans Finmap.keysLookupEquiv.symm

/-- A directory path is a list of symbols. -/
abbrev Path (Sym : Type u) : Type u := List Sym

/-- Naive directory model `Dtry₀`: finite-support partial maps from `Path Sym` to `α`. -/
abbrev Dtry0 (Sym : Type u) (α : Type v) : Type (max u v) := FinitePartialMap (Path Sym) α

/-- `Dtry₀` as a polynomial endofunctor on `Type u`. -/
abbrev dtry0Functor (Sym : Type u) : Type u ⥤ Type u := finitePartialMapFunctor (Path Sym)

/-- `dtry0Functor Sym` is a polynomial functor. -/
theorem isPolynomialFunctor_dtry0 (Sym : Type u) : IsPolynomialFunctor (dtry0Functor Sym) :=
  isPolynomialFunctor_finitePartialMap (Path Sym)

/-- Naive flattening `flattenDtry₀ : Dtry₀ (Dtry₀ α) → Dtry₀ α` by path concatenation, picking
the shortest matching outer prefix when multiple splits yield the same concatenated path. -/
noncomputable def flattenDtry0 {Sym : Type u} {α : Type v}
    (d : Dtry0 Sym (Dtry0 Sym α)) : Dtry0 Sym α :=
  ⟨fun r ↦ (List.range (r.length + 1)).findSome? fun k ↦
      (d.1 (r.take k)).bind fun d' ↦ d'.1 (r.drop k), by
    classical
    let bound : Finset (Path Sym) := d.2.toFinset.biUnion fun p ↦
      match d.1 p with | some d' => d'.2.toFinset.image (fun q ↦ p ++ q) | none => ∅
    refine bound.finite_toSet.subset fun r hr ↦ ?_
    simp only [Set.mem_ofPred_eq, List.findSome?_isSome_iff, List.mem_range] at hr
    rcases hr with ⟨k, _, hk⟩
    obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp hk
    rcases Option.bind_eq_some_iff.mp hval with ⟨d', hd', hinner⟩
    simp only [Finset.mem_coe, Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      bound]
    refine ⟨r.take k, by simp [hd'], ?_⟩; rw [hd']
    exact Finset.mem_image.mpr ⟨r.drop k,
      by simp [Set.Finite.mem_toFinset, hinner], List.take_append_drop k r⟩⟩

private theorem range_findSome?_eq_ite {n m : ℕ} {α : Type*} (hm : m < n)
    (f : ℕ → Option α) (x : α)
    (hf : ∀ k, k < n → f k = if k = m then some x else none) :
    (List.range n).findSome? f = some x := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.findSome?_append]
    by_cases hmn : m < n
    · rw [ih hmn fun k hk ↦ hf k (by omega)]; rfl
    · have hm_eq : m = n := by omega
      subst hm_eq
      have hnone : (List.range m).findSome? f = none := by
        rw [List.findSome?_eq_none_iff]
        intro k hk; rw [List.mem_range] at hk; rw [hf k (by omega), ite_eq_right_iff]
        intro heq; omega
      rw [hnone]; simpa using hf m (by omega)

private theorem flattenDtry0_eq_singleton {Sym : Type u} {α : Type v} [DecidableEq Sym]
    (p q : Path Sym) (x : α) :
    flattenDtry0 (FinitePartialMap.singleton p (FinitePartialMap.singleton q x)) =
      FinitePartialMap.singleton (p ++ q) x := by
  apply FinitePartialMap.ext; intro r; simp only [flattenDtry0]
  by_cases hr : r = p ++ q
  · subst hr
    refine (range_findSome?_eq_ite (n := (p ++ q).length + 1) (m := p.length)
      (by rw [List.length_append]; omega) _ x fun k hk_lt ↦ ?_).trans
      (FinitePartialMap.singleton_apply_eq (p ++ q) x).symm
    by_cases hk : k = p.length
    · subst hk; simp
    · by_cases htake : (p ++ q).take k = p
      · exfalso; have hlen := congrArg List.length htake
        simp only [List.length_take] at hlen hk_lt; omega
      · simp [FinitePartialMap.singleton, htake, hk]
  · rw [List.findSome?_eq_none_iff.mpr ?_, FinitePartialMap.singleton_apply_ne hr]
    intro k _; by_cases htake : r.take k = p
    · have hdrop : r.drop k ≠ q := fun hd ↦ hr <| by
        calc r = r.take k ++ r.drop k := (List.take_append_drop k r).symm
          _ = p ++ q := by rw [htake, hd]
      simp only [htake, FinitePartialMap.singleton_apply_eq, Option.bind_some,
        FinitePartialMap.singleton_apply_ne hdrop]
    · simp [FinitePartialMap.singleton, htake]

/-- Naive flattening `flattenDtry0` fails to be injective whenever `Sym` has at least two distinct
symbols and `α` is nonempty: `([a], ([b, a], x))` and `([a, b], ([a], x))` are distinct yet
flatten to the same singleton entry at `[a, b, a]`. -/
theorem flattenDtry0_not_injective {Sym : Type u} {α : Type v} [Nontrivial Sym] [Nonempty α] :
    ¬ Function.Injective (flattenDtry0 (Sym := Sym) (α := α)) := by
  classical
  intro hinj; obtain ⟨a, b, _⟩ := exists_pair_ne Sym; obtain ⟨x⟩ := ‹Nonempty α›
  let d₁ : Dtry0 Sym (Dtry0 Sym α) :=
    FinitePartialMap.singleton [a] (FinitePartialMap.singleton [b, a] x)
  let d₂ : Dtry0 Sym (Dtry0 Sym α) :=
    FinitePartialMap.singleton [a, b] (FinitePartialMap.singleton [a] x)
  have hflat : flattenDtry0 d₁ = flattenDtry0 d₂ := by
    rw [flattenDtry0_eq_singleton [a] [b, a] x, flattenDtry0_eq_singleton [a, b] [a] x]; rfl
  have hd_eq := congrArg (fun d : Dtry0 Sym (Dtry0 Sym α) ↦ d.1 [a]) (hinj hflat)
  simp [d₁, d₂] at hd_eq

/-! ### Non-vacuity and cardinality checks -/

/-- For any nontrivial `Sym`, `recordPFunctor Sym` admits a position of cardinality 2. -/
theorem exists_card_two_recordPFunctor_pos (Sym : Type u) [Nontrivial Sym] :
    ∃ U : (recordPFunctor Sym).A, U.card = 2 := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne Sym
  exact ⟨({a, b} : Finset Sym), by simp [Finset.card_pair hab]⟩

/-- Concrete non-vacuity witness for `Record` on `Sym := ULift.{u} Bool`: a 2-key record with
distinct values at `ULift.up true` and `ULift.up false`, with `2 ≤ Fintype.card (ULift.{u} Bool)`.
-/
theorem record_nonvacuous_bool :
    2 ≤ Fintype.card (ULift.{u} Bool) ∧
      ∃ r : Record (ULift.{u} Bool) ℕ,
        r.lookup (ULift.up true) = some 1 ∧
        r.lookup (ULift.up false) = some 0 ∧ r.keys.card = 2 := by
  have hnt : Nontrivial (ULift.{u} Bool) := ⟨⟨ULift.up true, ULift.up false, by simp⟩⟩
  refine ⟨Fintype.one_lt_card,
    (Record.singleton (ULift.up false) 0).insert (ULift.up true) 1, by simp, ?_, ?_⟩
  · have hne : (ULift.up false : ULift.{u} Bool) ≠ ULift.up true := by simp
    simp [Record.lookup_insert_ne hne]
  · have hne : (ULift.up true : ULift.{u} Bool) ≠ ULift.up false := by simp
    simp [Record.keys, Record.insert, Record.singleton, Finset.card_pair hne]

end Papers.arxiv_2504_19389
