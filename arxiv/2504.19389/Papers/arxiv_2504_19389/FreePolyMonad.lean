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

public import Papers.arxiv_2504_19389.PolynomialFunctors
public import Papers.arxiv_2504_19389.HalfDistributive

import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Polynomial Monads and the Free Monad on a Polynomial Functor

Formalization of Section 2.2 of Owen Lynch and Markus Lohmayer, *"Directories: A Convenient and
Well-Behaved Formalism for Hierarchical Organization in Categorical Systems Theory"*
(`arXiv:2504.19389v2`, `directories.tex` lines 715–808): polynomial monads `PolyMon`, the `List`
polynomial monad, and the free polynomial monad constructed both as the recursive tree monad
`FreeTree` (adjunction `freeTreeAdjunction`, `WType` equivalence, leaf-position container
presentation, and left adjoint `freePolyMonadFunctor ⊣ polyMonForget`) and, for shapely types,
as the sequential colimit `colimit (freeIterDiagram P)` of finite-depth stages `p_{(n)}`.

## Main declarations

* Definition 715: `isPolynomialMonad`, `PolyMon`,
  `polyMonForget`.
* Example 719: `listMonad`, `listMonad_η_app_apply`, `listMonad_μ_app_apply`,
  `isPolynomialMonad_list`, `listPolyMon`.
* Proposition 729 (tree construction and universal property): `FreeTree`, `FreeTree.map`,
  `FreeTree.fold`, `FreeTree.equivWType`, `freeTreeFunctor`, `freeTreeAlgFunctor`,
  `freeTreeAdjunction`, `FreeLeafPos`, `freeTreeContainer`, `freeTreeFunctorIsoContainer`,
  `isPolynomialFunctor_freeTreeFunctor`, `isPolynomialMonad_freeTree`, `freePFunctorMonad`,
  `freeTreeMonadHomEquiv`, `freePolyMonadFunctor`, `freePolyMonadAdjunction`,
  `freePolyMonadForget_pFunctorToPoly_iso`, `freePolyMonadForget_pFunctorToPoly_obj_iso`.
* Proposition 729 (sequential colimit on shapely types): `freeIterPFunctor`, `freeIterStage`,
  `freeIterStageIsoPFunctor`, `isPolynomialFunctor_freeIterStage`, `freeIterStep`, `freeIterMap`,
  `freeIterDiagram`, `freeIterPolyDiagram`, `freeIterToFreeTree`, `freeIterCocone`,
  `FreeTree.depth`, `freeIterToFreeTree_depth_surjective`, `freeIterCoconeIsColimit`,
  `freeIterColimitIsoFreeTree`, `freeIterPolyCocone`, `freeIterPolyCoconeIsColimit`.
* Witnesses: `listMonad_nonvacuity_witness`, `freeTree_record_nonvacuity_witness`,
  `not_surjective_freeIter_nonshapely`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_19389

open CategoryTheory CategoryTheory.Limits

universe u v

/-! ### Definition 715: Polynomial Monads (`PolyMon`) -/

/-- A monad on `Type u` is polynomial if its underlying endofunctor is polynomial. -/
@[expose] def isPolynomialMonad : ObjectProperty (Monad (Type u)) :=
  fun M ↦ IsPolynomialFunctor (M : Type u ⥤ Type u)

/-- Definitional unfolding of `isPolynomialMonad`. -/
theorem isPolynomialMonad_def (M : Monad (Type u)) :
    isPolynomialMonad M = IsPolynomialFunctor (M : Type u ⥤ Type u) := rfl

@[simp] theorem isPolynomialMonad_iff (M : Monad (Type u)) :
    isPolynomialMonad M ↔ IsPolynomialFunctor (M : Type u ⥤ Type u) := Iff.rfl

/-- Category `PolyMon` of polynomial monads as a full subcategory of `Monad (Type u)`. -/
abbrev PolyMon : Type (u + 1) := ObjectProperty.FullSubcategory (isPolynomialMonad.{u})

/-- Forgetful functor `polyMonForget : PolyMon ⥤ PolyFunctor` sending a polynomial monad to its
underlying polynomial endofunctor. -/
@[expose] def polyMonForget : PolyMon.{u} ⥤ PolyFunctor.{u} where
  obj M := ⟨(M.obj : Type u ⥤ Type u), M.property⟩
  map f := ObjectProperty.homMk f.hom.toNatTrans
  map_id _ := ObjectProperty.hom_ext IsPolynomialFunctor rfl
  map_comp _ _ := ObjectProperty.hom_ext IsPolynomialFunctor rfl

@[simp] theorem polyMonForget_obj_obj (M : PolyMon.{u}) :
    (polyMonForget.obj M).obj = (M.obj : Type u ⥤ Type u) := rfl

@[simp] theorem polyMonForget_map_hom {M N : PolyMon.{u}} (f : M ⟶ N) :
    (polyMonForget.map f).hom = f.hom.toNatTrans := rfl

instance faithful_polyMonForget : polyMonForget.{u}.Faithful where
  map_injective h := ObjectProperty.hom_ext _ (MonadHom.ext (congrArg
    (fun k : polyMonForget.obj _ ⟶ polyMonForget.obj _ ↦ k.hom.app) h))

/-! ### Example 719: The `List` Polynomial Monad -/

/-- The `List` monad on `Type u`, realizing `ofTypeFunctor List.{u}` with singleton unit and
list-flattening multiplication. -/
@[expose] def listMonad : Monad (Type u) := ofTypeMonad List.{u}

/-- The underlying functor of `listMonad.{u}` is `ofTypeFunctor List.{u}`. -/
theorem listMonad_toFunctor : (listMonad.{u} : Type u ⥤ Type u) = ofTypeFunctor List.{u} := rfl

theorem listMonad_η_app_apply (X : Type u) (x : X) :
    (listMonad.{u}).η.app X x = [x] := rfl

theorem listMonad_μ_app_apply (X : Type u) (xss : List (List X)) :
    (listMonad.{u}).μ.app X xss = xss.flatten := by
  change joinM xss = xss.flatten
  simp [joinM]

/-- `listMonad.{u}` is a polynomial monad by `isPolynomialFunctor_list_and_shapely`. -/
theorem isPolynomialMonad_list : isPolynomialMonad listMonad.{u} :=
  isPolynomialFunctor_list_and_shapely.1

/-- `List` packaged as an object of `PolyMon.{u}`. -/
@[expose] def listPolyMon : PolyMon.{u} := ⟨listMonad.{u}, isPolynomialMonad_list⟩

/-- Isomorphism identifying `polyMonForget.obj listPolyMon` with `toFunctor listPFunctor`. -/
def listPolyMonForgetIso :
    (polyMonForget.obj listPolyMon.{u}).obj ≅ toFunctor listPFunctor.{u} :=
  listPFunctorIso.{u}.symm

/-! ### Proposition 729 (Part 1): `FreeTree`, `WType`, and Free `P`-Algebras -/

/-- Recursive tree presentation of the free monad on a polynomial container `P : PFunctor.{u, u}`,
corresponding to Haskell `data Free f a = Pure a | Join (f (Free f a))`. -/
inductive FreeTree (P : PFunctor.{u, u}) (X : Type u) : Type u
  | pure (x : X) : FreeTree P X
  | node (a : P.A) (children : P.B a → FreeTree P X) : FreeTree P X

/-- Bundled `Join` constructor `P.Obj (FreeTree P X) → FreeTree P X` matching Haskell `Join`. -/
@[expose] def FreeTree.join {P : PFunctor.{u, u}} {X : Type u}
    (p : P.Obj (FreeTree P X)) : FreeTree P X :=
  .node p.fst p.snd

@[simp] theorem FreeTree.join_mk {P : PFunctor.{u, u}} {X : Type u}
    (a : P.A) (children : P.B a → FreeTree P X) :
    FreeTree.join (PFunctor.Obj.mk a children) = .node a children := rfl

theorem FreeTree.join_injective {P : PFunctor.{u, u}} {X : Type u} :
    Function.Injective (@FreeTree.join P X) := by
  rintro ⟨a₁, f₁⟩ ⟨a₂, f₂⟩ h
  change FreeTree.node a₁ f₁ = FreeTree.node a₂ f₂ at h
  injection h with ha hf
  subst ha
  congr
  exact eq_of_heq hf

/-- Functorial action of `FreeTree P` on maps `X → Y`. -/
@[expose] def FreeTree.map {P : PFunctor.{u, u}} {X Y : Type u} (f : X → Y) :
    FreeTree P X → FreeTree P Y
  | .pure x => .pure (f x)
  | .node a g => .node a fun b ↦ FreeTree.map f (g b)

@[simp] theorem FreeTree.map_pure {P : PFunctor.{u, u}} {X Y : Type u} (f : X → Y) (x : X) :
    FreeTree.map (P := P) f (.pure x) = .pure (f x) := rfl

@[simp] theorem FreeTree.map_node {P : PFunctor.{u, u}} {X Y : Type u} (f : X → Y)
    (a : P.A) (g : P.B a → FreeTree P X) :
    FreeTree.map f (.node a g) = .node a fun b ↦ FreeTree.map f (g b) := rfl

@[simp] theorem FreeTree.map_join {P : PFunctor.{u, u}} {X Y : Type u} (f : X → Y)
    (p : P.Obj (FreeTree P X)) :
    FreeTree.map f (.join p) = .join (P.map (FreeTree.map f) p) := by
  cases p; rfl

lemma freeTree_map_id (P : PFunctor.{u, u}) (X : Type u) :
    ∀ t : FreeTree P X, FreeTree.map _root_.id t = t
  | .pure _ => rfl
  | .node a g => by
    have hg : (fun b ↦ FreeTree.map _root_.id (g b)) = g :=
      funext fun b ↦ freeTree_map_id P X (g b)
    simp [hg]

lemma freeTree_map_comp (P : PFunctor.{u, u}) {X Y Z : Type u} (f : X → Y) (g : Y → Z) :
    ∀ t : FreeTree P X, FreeTree.map (g ∘ f) t = FreeTree.map g (FreeTree.map f t)
  | .pure _ => rfl
  | .node a h => by
    have hh : (fun b ↦ FreeTree.map (g ∘ f) (h b)) =
        (fun b ↦ FreeTree.map g (FreeTree.map f (h b))) :=
      funext fun b ↦ freeTree_map_comp P f g (h b)
    simp [hh]

/-- Structural fold of `FreeTree P X` into any `toFunctor P`-algebra `B` from a generator map
`f : X → B.a`. -/
@[expose] def FreeTree.fold {P : PFunctor.{u, u}} {X : Type u}
    {B : Endofunctor.Algebra (toFunctor P)} (f : X → B.a) : FreeTree P X → B.a
  | .pure x => f x
  | .node a g => B.str (PFunctor.Obj.mk a fun b ↦ FreeTree.fold f (g b))

@[simp] theorem FreeTree.fold_pure {P : PFunctor.{u, u}} {X : Type u}
    {B : Endofunctor.Algebra (toFunctor P)} (f : X → B.a) (x : X) :
    FreeTree.fold f (.pure x) = f x := rfl

@[simp] theorem FreeTree.fold_node {P : PFunctor.{u, u}} {X : Type u}
    {B : Endofunctor.Algebra (toFunctor P)} (f : X → B.a) (a : P.A) (g : P.B a → FreeTree P X) :
    FreeTree.fold f (.node a g) = B.str (PFunctor.Obj.mk a fun b ↦ FreeTree.fold f (g b)) := rfl

@[simp] theorem FreeTree.fold_join {P : PFunctor.{u, u}} {X : Type u}
    {B : Endofunctor.Algebra (toFunctor P)} (f : X → B.a) (p : P.Obj (FreeTree P X)) :
    FreeTree.fold f (.join p) = B.str ((toFunctor P).map (TypeCat.ofHom (FreeTree.fold f)) p) := by
  cases p; rfl

lemma freeTree_fold_map {P : PFunctor.{u, u}} {X Y : Type u}
    {B : Endofunctor.Algebra (toFunctor P)} (g : X → Y) (f : Y → B.a) :
    ∀ t : FreeTree P X, FreeTree.fold f (FreeTree.map g t) = FreeTree.fold (f ∘ g) t
  | .pure _ => rfl
  | .node a h => by
    have hh : (fun b ↦ FreeTree.fold f (FreeTree.map g (h b))) =
        (fun b ↦ FreeTree.fold (f ∘ g) (h b)) :=
      funext fun b ↦ freeTree_fold_map g f (h b)
    simp [hh]

lemma freeTree_hom_unique {P : PFunctor.{u, u}} {X : Type u}
    {B : Endofunctor.Algebra (toFunctor P)} (φ : FreeTree P X → B.a)
    (hφ : ∀ p : P.Obj (FreeTree P X), φ (.join p) = B.str (P.map φ p)) :
    ∀ t : FreeTree P X, φ t = FreeTree.fold (fun x ↦ φ (.pure x)) t
  | .pure _ => rfl
  | .node a g => by
    have hg : (fun b ↦ φ (g b)) = (fun b ↦ FreeTree.fold (fun x ↦ φ (.pure x)) (g b)) :=
      funext fun b ↦ freeTree_hom_unique φ hφ (g b)
    calc
      φ (.node a g) = B.str (PFunctor.Obj.mk a fun b ↦ φ (g b)) := hφ ⟨a, g⟩
      _ = B.str (PFunctor.Obj.mk a fun b ↦ FreeTree.fold (fun x ↦ φ (.pure x)) (g b)) := by rw [hg]
      _ = FreeTree.fold (fun x ↦ φ (.pure x)) (.node a g) := rfl

/-- Branching signature for realizing `FreeTree P X` as a `WType`: `Sum.inl x` has empty
arity `PEmpty.{u + 1}` (a `pure` leaf), and `Sum.inr a` has arity `P.B a` (a `join` node). -/
@[expose] def freeTreeWBranch (P : PFunctor.{u, u}) (X : Type u) : X ⊕ P.A → Type u :=
  Sum.elim (fun _ ↦ PEmpty.{u + 1}) P.B

/-- Forward map `FreeTree P X → WType (freeTreeWBranch P X)`. -/
def FreeTree.toWType {P : PFunctor.{u, u}} {X : Type u} :
    FreeTree P X → WType (freeTreeWBranch P X)
  | .pure x => .mk (.inl x) PEmpty.elim
  | .node a g => .mk (.inr a) fun b ↦ FreeTree.toWType (g b)

/-- Inverse map `WType (freeTreeWBranch P X) → FreeTree P X`. -/
def FreeTree.ofWType {P : PFunctor.{u, u}} {X : Type u} :
    WType (freeTreeWBranch P X) → FreeTree P X
  | .mk (.inl x) _ => .pure x
  | .mk (.inr a) g => .node a fun b ↦ FreeTree.ofWType (g b)

lemma freeTree_ofWType_toWType {P : PFunctor.{u, u}} {X : Type u} :
    ∀ t : FreeTree P X, FreeTree.ofWType (FreeTree.toWType t) = t
  | .pure _ => rfl
  | .node a g => by
    have hg : (fun b ↦ FreeTree.ofWType (FreeTree.toWType (g b))) = g :=
      funext fun b ↦ freeTree_ofWType_toWType (g b)
    change FreeTree.node a (fun b ↦ FreeTree.ofWType (FreeTree.toWType (g b))) =
      FreeTree.node a g
    rw [hg]

lemma freeTree_toWType_ofWType {P : PFunctor.{u, u}} {X : Type u} :
    ∀ w : WType (freeTreeWBranch P X), FreeTree.toWType (FreeTree.ofWType w) = w
  | .mk (.inl x) g => by
    have hg : PEmpty.elim = g := funext fun e ↦ e.elim
    change WType.mk (Sum.inl x) PEmpty.elim = WType.mk (Sum.inl x) g
    rw [hg]
  | .mk (.inr a) g => by
    have hg : (fun b ↦ FreeTree.toWType (FreeTree.ofWType (g b))) = g :=
      funext fun b ↦ freeTree_toWType_ofWType (g b)
    change WType.mk (Sum.inr a) (fun b ↦ FreeTree.toWType (FreeTree.ofWType (g b))) =
      WType.mk (Sum.inr a) g
    rw [hg]

/-- Equivalence `FreeTree P X ≃ WType (freeTreeWBranch P X)` identifying `FreeTree` with
Mathlib's `WType` of the sum container `X + P`. -/
def FreeTree.equivWType (P : PFunctor.{u, u}) (X : Type u) :
    FreeTree P X ≃ WType (freeTreeWBranch P X) where
  toFun := FreeTree.toWType
  invFun := FreeTree.ofWType
  left_inv := freeTree_ofWType_toWType
  right_inv := freeTree_toWType_ofWType

/-- Endofunctor `freeTreeFunctor P : Type u ⥤ Type u` mapping `X` to `FreeTree P X`. -/
@[expose] def freeTreeFunctor (P : PFunctor.{u, u}) : Type u ⥤ Type u where
  obj X := FreeTree P X
  map f := TypeCat.ofHom (FreeTree.map f)
  map_id X := by ext t; exact freeTree_map_id P X t
  map_comp f g := by ext t; exact freeTree_map_comp P f g t

/-- Unfolding of `(freeTreeFunctor P).obj X` to `FreeTree P X`. -/
theorem freeTreeFunctor_obj (P : PFunctor.{u, u}) (X : Type u) :
    (freeTreeFunctor P).obj X = FreeTree P X := rfl

@[simp] theorem freeTreeFunctor_map_apply (P : PFunctor.{u, u}) {X Y : Type u} (f : X ⟶ Y)
    (t : FreeTree P X) : (freeTreeFunctor P).map f t = FreeTree.map f t := rfl

/-- Free `toFunctor P`-algebra functor `freeTreeAlgFunctor P : Type u ⥤ Algebra (toFunctor P)`. -/
@[expose] def freeTreeAlgFunctor (P : PFunctor.{u, u}) :
    Type u ⥤ Endofunctor.Algebra (toFunctor P) where
  obj X := { a := FreeTree P X, str := TypeCat.ofHom FreeTree.join }
  map f :=
    { f := TypeCat.ofHom (FreeTree.map f)
      h := by ext p; cases p; rfl }
  map_id X := by ext t; exact freeTree_map_id P X t
  map_comp f g := by ext t; exact freeTree_map_comp P f g t

@[simp] theorem freeTreeAlgFunctor_obj_a (P : PFunctor.{u, u}) (X : Type u) :
    ((freeTreeAlgFunctor P).obj X).a = FreeTree P X := rfl

theorem freeTreeAlgFunctor_obj_str_apply (P : PFunctor.{u, u}) (X : Type u)
    (p : P.Obj (FreeTree P X)) :
    ((freeTreeAlgFunctor P).obj X).str p = FreeTree.join p := rfl

theorem freeTreeAlgFunctor_map_f_apply (P : PFunctor.{u, u}) {X Y : Type u} (f : X ⟶ Y)
    (t : FreeTree P X) : ((freeTreeAlgFunctor P).map f).f t = FreeTree.map f t := rfl

/-- Free-forgetful adjunction `freeTreeAlgFunctor P ⊣ Endofunctor.Algebra.forget (toFunctor P)`. -/
@[expose] def freeTreeAdjunction (P : PFunctor.{u, u}) :
    freeTreeAlgFunctor P ⊣ Endofunctor.Algebra.forget (toFunctor P) :=
  Adjunction.mkOfHomEquiv
    { homEquiv X B :=
        { toFun φ := TypeCat.ofHom fun x ↦ φ.f (.pure x)
          invFun g :=
            { f := TypeCat.ofHom (FreeTree.fold g)
              h := by ext p; cases p; rfl }
          left_inv φ := by
            ext t
            have hφ : ∀ p : P.Obj (FreeTree P X), φ.f (.join p) = B.str (P.map φ.f p) := by
              intro p
              have hcomp := congrArg (fun k : (toFunctor P).obj (FreeTree P X) ⟶ B.a ↦ k p) φ.h
              exact hcomp.symm
            exact (freeTree_hom_unique φ.f hφ t).symm
          right_inv _ := rfl }
      homEquiv_naturality_left_symm g f := by ext t; exact (freeTree_fold_map g f t).symm
      homEquiv_naturality_right _ _ := rfl }

theorem freeTreeAdjunction_unit_app_apply (P : PFunctor.{u, u}) (X : Type u) (x : X) :
    (freeTreeAdjunction P).unit.app X x = FreeTree.pure x := rfl

theorem freeTreeAdjunction_counit_app_f_apply (P : PFunctor.{u, u})
    (B : Endofunctor.Algebra (toFunctor P)) (t : FreeTree P B.a) :
    ((freeTreeAdjunction P).counit.app B).f t = FreeTree.fold _root_.id t := rfl

/-- The underlying functor of `freeEndofunctorMonad (freeTreeAdjunction P)` is `freeTreeFunctor P`.
-/
theorem freeEndofunctorMonad_freeTree_toFunctor (P : PFunctor.{u, u}) :
    (freeEndofunctorMonad (freeTreeAdjunction P) : Type u ⥤ Type u) = freeTreeFunctor P := rfl

/-- The monad unit of `freeEndofunctorMonad (freeTreeAdjunction P)` is `FreeTree.pure`. -/
theorem freeEndofunctorMonad_freeTree_η_app_apply (P : PFunctor.{u, u}) (X : Type u)
    (x : X) :
    (freeEndofunctorMonad (freeTreeAdjunction P)).η.app X x = FreeTree.pure x := rfl

/-- Base equation of Haskell `join`: `μ (.pure t) = t` for `freeEndofunctorMonad`. -/
theorem freeEndofunctorMonad_freeTree_μ_pure (P : PFunctor.{u, u}) (X : Type u)
    (t : FreeTree P X) :
    (freeEndofunctorMonad (freeTreeAdjunction P)).μ.app X (.pure t) = t := rfl

/-- Recursive equation of Haskell `join` on `FreeTree.node`. -/
theorem freeEndofunctorMonad_freeTree_μ_node (P : PFunctor.{u, u}) (X : Type u)
    (a : P.A) (f : P.B a → FreeTree P (FreeTree P X)) :
    (freeEndofunctorMonad (freeTreeAdjunction P)).μ.app X (.node a f) =
      .node a fun b ↦ (freeEndofunctorMonad (freeTreeAdjunction P)).μ.app X (f b) := rfl

/-- Recursive equation of Haskell `join`: `μ (.join ⟨a, f⟩) = .join ⟨a, fun b ↦ μ (f b)⟩`. -/
theorem freeEndofunctorMonad_freeTree_μ_join (P : PFunctor.{u, u}) (X : Type u)
    (a : P.A) (f : P.B a → FreeTree P (FreeTree P X)) :
    (freeEndofunctorMonad (freeTreeAdjunction P)).μ.app X (.join (PFunctor.Obj.mk a f)) =
      .join (PFunctor.Obj.mk a fun b ↦
        (freeEndofunctorMonad (freeTreeAdjunction P)).μ.app X (f b)) := rfl

/-! ### Container Presentation of `FreeTree` and Polynomiality -/

/-- Leaf-position direction family of a shape `s : FreeTree P PUnit.{u + 1}`: a `pure` leaf has
one direction `PUnit.{u + 1}`, while `node a f` sums the child directions over `b : P.B a`. -/
@[expose] def FreeLeafPos (P : PFunctor.{u, u}) : FreeTree P PUnit.{u + 1} → Type u
  | .pure _ => PUnit.{u + 1}
  | .node a f => Σ b : P.B a, FreeLeafPos P (f b)

/-- Container `⟨FreeTree P PUnit.{u + 1}, FreeLeafPos P⟩` representing `freeTreeFunctor P`. -/
@[expose] def freeTreeContainer (P : PFunctor.{u, u}) : PFunctor.{u, u} :=
  ⟨FreeTree P PUnit.{u + 1}, FreeLeafPos P⟩

/-- Underlying `PUnit`-labeled tree shape of `t : FreeTree P X`. -/
@[expose] def freeTreeShape {P : PFunctor.{u, u}} {X : Type u} (t : FreeTree P X) :
    FreeTree P PUnit.{u + 1} :=
  FreeTree.map (fun _ ↦ PUnit.unit) t

/-- Leaf-indexed lookup function `FreeLeafPos P (freeTreeShape t) → X` of `t : FreeTree P X`. -/
@[expose] def freeTreeLeaves {P : PFunctor.{u, u}} {X : Type u} :
    (t : FreeTree P X) → FreeLeafPos P (freeTreeShape t) → X
  | .pure x, _ => x
  | .node _ f, ⟨b, p⟩ => freeTreeLeaves (f b) p

/-- Extracts the shape (`FreeTree P PUnit`) and leaf-indexed data of `t : FreeTree P X`. -/
@[expose] def freeTreeToContainerObj {P : PFunctor.{u, u}} {X : Type u}
    (t : FreeTree P X) : (freeTreeContainer P).Obj X :=
  PFunctor.Obj.mk (freeTreeShape t) (freeTreeLeaves t)

/-- Reconstructs `FreeTree P X` from a shape `s : FreeTree P PUnit` and leaf data
`g : FreeLeafPos P s → X`. -/
@[expose] def freeTreeOfContainerVal {P : PFunctor.{u, u}} {X : Type u} :
    (s : FreeTree P PUnit.{u + 1}) → (FreeLeafPos P s → X) → FreeTree P X
  | .pure _, g => .pure (g PUnit.unit)
  | .node a s, g => .node a fun b ↦ freeTreeOfContainerVal (s b) fun p ↦ g ⟨b, p⟩

lemma freeTreeOfContainerVal_toContainerObj {P : PFunctor.{u, u}} {X : Type u} :
    ∀ t : FreeTree P X,
      freeTreeOfContainerVal (freeTreeShape t) (freeTreeLeaves t) = t
  | .pure _ => rfl
  | .node a f =>
    congrArg (FreeTree.node a) (funext fun b ↦ freeTreeOfContainerVal_toContainerObj (f b))

private lemma freeTreeShape_ofContainerVal {P : PFunctor.{u, u}} {X : Type u} :
    ∀ (s : FreeTree P PUnit.{u + 1}) (g : FreeLeafPos P s → X),
      freeTreeShape (freeTreeOfContainerVal s g) = s
  | .pure u₀, _ => congrArg FreeTree.pure (Subsingleton.elim PUnit.unit u₀)
  | .node a h, g =>
    congrArg (FreeTree.node a) (funext fun b ↦ freeTreeShape_ofContainerVal (h b) fun p ↦ g ⟨b, p⟩)

lemma freeTreeToContainerObj_ofContainerVal {P : PFunctor.{u, u}} {X : Type u} :
    ∀ (s : FreeTree P PUnit.{u + 1}) (g : FreeLeafPos P s → X),
      freeTreeToContainerObj (freeTreeOfContainerVal s g) = PFunctor.Obj.mk s g
  | .pure u₀, g => by
    cases u₀
    have hg : (fun _ : PUnit.{u + 1} ↦ g PUnit.unit) = g := funext fun v ↦ by cases v; rfl
    exact congrArg (PFunctor.Obj.mk (P := freeTreeContainer P) (.pure PUnit.unit)) hg
  | .node a h, g => by
    have ih : ∀ b : P.B a,
        freeTreeToContainerObj (freeTreeOfContainerVal (h b) fun p ↦ g ⟨b, p⟩) =
          PFunctor.Obj.mk (P := freeTreeContainer P) (h b) fun p ↦ g ⟨b, p⟩ :=
      fun b ↦ freeTreeToContainerObj_ofContainerVal (h b) fun p ↦ g ⟨b, p⟩
    have hjoin : ∀ (r : P.B a → (freeTreeContainer P).Obj X),
        (∀ b, r b = PFunctor.Obj.mk (P := freeTreeContainer P) (h b) fun p ↦ g ⟨b, p⟩) →
        PFunctor.Obj.mk (P := freeTreeContainer P)
            (.node a fun b ↦ (r b).fst)
            (fun ⟨b, p⟩ ↦ (r b).snd p) =
          PFunctor.Obj.mk (P := freeTreeContainer P)
            (.node a h) g := by
      intro r hr
      have hr' : r = fun b ↦ PFunctor.Obj.mk (P := freeTreeContainer P) (h b) fun p ↦ g ⟨b, p⟩ :=
        funext hr
      subst hr'; rfl
    exact hjoin (fun b ↦ freeTreeToContainerObj (freeTreeOfContainerVal (h b) fun p ↦ g ⟨b, p⟩)) ih

lemma freeTreeToContainerObj_map {P : PFunctor.{u, u}} {X Y : Type u} (f : X → Y) :
    ∀ t : FreeTree P X,
      freeTreeToContainerObj (FreeTree.map f t) =
        (freeTreeContainer P).map f (freeTreeToContainerObj t)
  | .pure _ => rfl
  | .node a g => by
    have ih : ∀ b, freeTreeToContainerObj (FreeTree.map f (g b)) =
        (freeTreeContainer P).map f (freeTreeToContainerObj (g b)) :=
      fun b ↦ freeTreeToContainerObj_map f (g b)
    have hjoin : ∀ (r₁ r₂ : P.B a → (freeTreeContainer P).Obj Y),
        (∀ b, r₁ b = r₂ b) →
        PFunctor.Obj.mk (P := freeTreeContainer P)
            (.node a fun b ↦ (r₁ b).fst)
            (fun ⟨b, p⟩ ↦ (r₁ b).snd p) =
          PFunctor.Obj.mk (P := freeTreeContainer P)
            (.node a fun b ↦ (r₂ b).fst)
            (fun ⟨b, p⟩ ↦ (r₂ b).snd p) := by
      intro r₁ r₂ hr; have hr' : r₁ = r₂ := funext hr; subst hr'; rfl
    exact hjoin (fun b ↦ freeTreeToContainerObj (FreeTree.map f (g b)))
      (fun b ↦ (freeTreeContainer P).map f (freeTreeToContainerObj (g b))) ih

/-- Equivalence `FreeTree P X ≃ (freeTreeContainer P).Obj X`. -/
def freeTreeObjEquivContainer (P : PFunctor.{u, u}) (X : Type u) :
    FreeTree P X ≃ (freeTreeContainer P).Obj X where
  toFun := freeTreeToContainerObj
  invFun p := freeTreeOfContainerVal p.fst p.snd
  left_inv := freeTreeOfContainerVal_toContainerObj
  right_inv p := by cases p; exact freeTreeToContainerObj_ofContainerVal _ _

/-- Natural isomorphism `freeTreeFunctor P ≅ toFunctor (freeTreeContainer P)`. -/
def freeTreeFunctorIsoContainer (P : PFunctor.{u, u}) :
    freeTreeFunctor P ≅ toFunctor (freeTreeContainer P) :=
  NatIso.ofComponents
    (fun X ↦
      { hom := TypeCat.ofHom (freeTreeObjEquivContainer P X)
        inv := TypeCat.ofHom (freeTreeObjEquivContainer P X).symm
        hom_inv_id := by ext t; exact (freeTreeObjEquivContainer P X).left_inv t
        inv_hom_id := by ext p; exact (freeTreeObjEquivContainer P X).right_inv p })
    (fun {X Y} f ↦ by
      ext t
      exact freeTreeToContainerObj_map f t)

/-- `freeTreeFunctor P` is a polynomial functor. -/
theorem isPolynomialFunctor_freeTreeFunctor (P : PFunctor.{u, u}) :
    IsPolynomialFunctor (freeTreeFunctor P) :=
  isPolynomialFunctor_of_iso (freeTreeFunctorIsoContainer P).symm
    (isPolynomialFunctor_toFunctor (freeTreeContainer P))

/-- The free monad `freeEndofunctorMonad (freeTreeAdjunction P)` is a polynomial monad. -/
theorem isPolynomialMonad_freeTree (P : PFunctor.{u, u}) :
    isPolynomialMonad (freeEndofunctorMonad (freeTreeAdjunction P)) :=
  isPolynomialFunctor_freeTreeFunctor P

/-- Free polynomial monad `freePFunctorMonad P : PolyMon.{u}` on a polynomial container `P`. -/
abbrev freePFunctorMonad (P : PFunctor.{u, u}) : PolyMon.{u} :=
  ⟨freeEndofunctorMonad (freeTreeAdjunction P), isPolynomialMonad_freeTree P⟩

@[simp] theorem freePFunctorMonad_obj (P : PFunctor.{u, u}) :
    (freePFunctorMonad P).obj = freeEndofunctorMonad (freeTreeAdjunction P) := rfl

/-! ### Proposition 729 (Part 2): Universal Property and Left Adjoint `PolyFunctor ⥤ PolyMon` -/

/-- Canonical natural transformation `toFunctor P ⟶ (freeEndofunctorMonad (freeTreeAdjunction P))`
inserting a depth-1 node `x ↦ FreeTree.join (P.map FreeTree.pure x)`. -/
def freeTreeUnitNatTrans (P : PFunctor.{u, u}) :
    toFunctor P ⟶ (freeEndofunctorMonad (freeTreeAdjunction P) : Type u ⥤ Type u) where
  app X := (toFunctor P).map ((freeEndofunctorMonad (freeTreeAdjunction P)).η.app X) ≫
    freeEndofunctorAlgebraStr (freeTreeAdjunction P) X
  naturality _ _ _ := by ext ⟨a, g⟩; rfl

/-- Induced `toFunctor P`-algebra on `M.obj X` from `α : toFunctor P ⟶ M`. -/
def monadObjAlg {P : PFunctor.{u, u}} (M : Monad (Type u))
    (α : toFunctor P ⟶ (M : Type u ⥤ Type u)) (X : Type u) :
    Endofunctor.Algebra (toFunctor P) where
  a := M.obj X
  str := α.app (M.obj X) ≫ M.μ.app X

/-- Functorial action of `M.map g` on `monadObjAlg`. -/
def monadObjAlgMap {P : PFunctor.{u, u}} {M : Monad (Type u)}
    (α : toFunctor P ⟶ (M : Type u ⥤ Type u)) {X Y : Type u} (g : X ⟶ Y) :
    monadObjAlg M α X ⟶ monadObjAlg M α Y where
  f := M.map g
  h := by
    have hmu := M.μ.naturality g
    dsimp [monadObjAlg] at hmu ⊢
    rw [← Category.assoc, α.naturality, Category.assoc, hmu, Category.assoc]

/-- Algebra homomorphism `M.μ.app X` on `monadObjAlg`. -/
def monadObjAlgMu {P : PFunctor.{u, u}} {M : Monad (Type u)}
    (α : toFunctor P ⟶ (M : Type u ⥤ Type u)) (X : Type u) :
    monadObjAlg M α (M.obj X) ⟶ monadObjAlg M α X where
  f := M.μ.app X
  h := by
    have hnat := α.naturality (M.μ.app X)
    have hassoc := M.assoc X
    dsimp [monadObjAlg] at hnat hassoc ⊢
    rw [← Category.assoc, hnat, Category.assoc, hassoc, Category.assoc]

private lemma freeTree_fold_naturality {P : PFunctor.{u, u}} {M : Monad (Type u)}
    (α : toFunctor P ⟶ (M : Type u ⥤ Type u)) {X Y : Type u} (g : X ⟶ Y) :
    ∀ t : FreeTree P X,
      (FreeTree.fold (B := monadObjAlg M α Y) (M.η.app Y) (FreeTree.map g t) : M.obj Y) =
        M.map g (FreeTree.fold (B := monadObjAlg M α X) (M.η.app X) t)
  | .pure x => congrArg (fun k : X ⟶ M.obj Y ↦ k x) (M.η.naturality g)
  | .node a h => by
    let foldX := FreeTree.fold (B := monadObjAlg M α X) (M.η.app X)
    let foldY := FreeTree.fold (B := monadObjAlg M α Y) (M.η.app Y)
    have ih : (fun b ↦ (foldY (FreeTree.map g (h b)) : M.obj Y)) =
        (fun b ↦ M.map g (foldX (h b))) :=
      funext fun b ↦ freeTree_fold_naturality α g (h b)
    have hstep1 : ((monadObjAlg M α Y).str
          (PFunctor.Obj.mk a fun b ↦ foldY (FreeTree.map g (h b))) : M.obj Y) =
        (monadObjAlg M α Y).str (PFunctor.Obj.mk a fun b ↦ M.map g (foldX (h b))) :=
      congrArg (fun k ↦ (monadObjAlg M α Y).str (PFunctor.Obj.mk a k)) ih
    have hmap : ((monadObjAlg M α Y).str
          (PFunctor.Obj.mk a fun b ↦ M.map g (foldX (h b))) : M.obj Y) =
        M.map g ((monadObjAlg M α X).str (PFunctor.Obj.mk a fun b ↦ foldX (h b))) :=
      congrArg (fun k : (toFunctor P).obj (M.obj X) ⟶ M.obj Y ↦
        k (PFunctor.Obj.mk a fun b ↦ foldX (h b))) (monadObjAlgMap α g).h
    exact hstep1.trans hmap

private lemma freeTree_fold_bind_μ {P : PFunctor.{u, u}} {M : Monad (Type u)}
    (α : toFunctor P ⟶ (M : Type u ⥤ Type u)) (X : Type u) :
    ∀ t : FreeTree P (FreeTree P X),
      (FreeTree.fold (B := monadObjAlg M α X) (M.η.app X)
          ((freeEndofunctorMonad (freeTreeAdjunction P)).μ.app X t) : M.obj X) =
        M.μ.app X (FreeTree.fold (B := monadObjAlg M α (M.obj X)) (M.η.app (M.obj X))
          (FreeTree.map (FreeTree.fold (B := monadObjAlg M α X) (M.η.app X)) t))
  | .pure s => by
    have hlu := congrArg (fun k : M.obj X ⟶ M.obj X ↦ k
      (FreeTree.fold (B := monadObjAlg M α X) (M.η.app X) s)) (M.left_unit X)
    exact hlu.symm
  | .node a g => by
    let foldX := FreeTree.fold (B := monadObjAlg M α X) (M.η.app X)
    let foldMX := FreeTree.fold (B := monadObjAlg M α (M.obj X)) (M.η.app (M.obj X))
    have ih : (fun b ↦ (foldX ((freeEndofunctorMonad (freeTreeAdjunction P)).μ.app X (g b)) :
          M.obj X)) =
        (fun b ↦ M.μ.app X (foldMX (FreeTree.map foldX (g b)))) :=
      funext fun b ↦ freeTree_fold_bind_μ α X (g b)
    have hstep1 : ((monadObjAlg M α X).str (PFunctor.Obj.mk a fun b ↦
          foldX ((freeEndofunctorMonad (freeTreeAdjunction P)).μ.app X (g b))) : M.obj X) =
        (monadObjAlg M α X).str (PFunctor.Obj.mk a fun b ↦
          M.μ.app X (foldMX (FreeTree.map foldX (g b)))) :=
      congrArg (fun k ↦ (monadObjAlg M α X).str (PFunctor.Obj.mk a k)) ih
    have hmu : ((monadObjAlg M α X).str (PFunctor.Obj.mk a fun b ↦
          M.μ.app X (foldMX (FreeTree.map foldX (g b)))) : M.obj X) =
        M.μ.app X ((monadObjAlg M α (M.obj X)).str (PFunctor.Obj.mk a fun b ↦
          foldMX (FreeTree.map foldX (g b)))) :=
      congrArg (fun k : (toFunctor P).obj (M.obj (M.obj X)) ⟶ M.obj X ↦
        k (PFunctor.Obj.mk a fun b ↦ foldMX (FreeTree.map foldX (g b))))
        (monadObjAlgMu α X).h
    exact hstep1.trans hmu

/-- Induced monad morphism `freeEndofunctorMonad (freeTreeAdjunction P) ⟶ M` from a natural
transformation `α : toFunctor P ⟶ M`. -/
def freeTreeMonadHomOfNatTrans (P : PFunctor.{u, u}) (M : Monad (Type u))
    (α : toFunctor P ⟶ (M : Type u ⥤ Type u)) :
    freeEndofunctorMonad (freeTreeAdjunction P) ⟶ M where
  app X := TypeCat.ofHom (FreeTree.fold (B := monadObjAlg M α X) (M.η.app X))
  naturality _ _ g := by ext t; exact freeTree_fold_naturality α g t
  app_η _ := by ext x; rfl
  app_μ X := by ext t; exact freeTree_fold_bind_μ α X t

private lemma freeTree_fold_unitNatTrans {P : PFunctor.{u, u}} {M : Monad (Type u)}
    (φ : freeEndofunctorMonad (freeTreeAdjunction P) ⟶ M) (X : Type u) :
    ∀ t : FreeTree P X,
      (FreeTree.fold (B := monadObjAlg M (freeTreeUnitNatTrans P ≫ φ.toNatTrans) X)
          (M.η.app X) t : M.obj X) =
        φ.app X t
  | .pure x => (congrArg (fun k : X ⟶ M.obj X ↦ k x) (φ.app_η X)).symm
  | .node a g => by
    let α := freeTreeUnitNatTrans P ≫ φ.toNatTrans
    let foldX := FreeTree.fold (B := monadObjAlg M α X) (M.η.app X)
    have ih : (fun b ↦ (foldX (g b) : M.obj X)) = (fun b ↦ φ.app X (g b)) :=
      funext fun b ↦ freeTree_fold_unitNatTrans φ X (g b)
    have hstep1 : ((monadObjAlg M α X).str (PFunctor.Obj.mk a fun b ↦ foldX (g b)) : M.obj X) =
        (monadObjAlg M α X).str (PFunctor.Obj.mk a fun b ↦ φ.app X (g b)) :=
      congrArg (fun k ↦ (monadObjAlg M α X).str (PFunctor.Obj.mk a k)) ih
    have hμ : (((freeEndofunctorMonad (freeTreeAdjunction P)).map (φ.app X) ≫ φ.app (M.obj X)) ≫
          M.μ.app X) (.node a fun b ↦ .pure (g b)) =
        ((freeEndofunctorMonad (freeTreeAdjunction P)).μ.app X ≫ φ.app X)
          (.node a fun b ↦ .pure (g b)) :=
      congrArg (fun k : (freeEndofunctorMonad (freeTreeAdjunction P)).obj
          ((freeEndofunctorMonad (freeTreeAdjunction P)).obj X) ⟶ M.obj X ↦
        k (.node a fun b ↦ .pure (g b))) (φ.app_μ X).symm
    exact hstep1.trans hμ

/-- Universal property of the free polynomial monad on `P`: monad morphisms out of
`freeEndofunctorMonad (freeTreeAdjunction P)` into any monad `M : Monad (Type u)` are in
canonical bijection with natural transformations `toFunctor P ⟶ (M : Type u ⥤ Type u)`. -/
def freeTreeMonadHomEquiv (P : PFunctor.{u, u}) (M : Monad (Type u)) :
    (freeEndofunctorMonad (freeTreeAdjunction P) ⟶ M) ≃
      (toFunctor P ⟶ (M : Type u ⥤ Type u)) where
  toFun φ := freeTreeUnitNatTrans P ≫ φ.toNatTrans
  invFun := freeTreeMonadHomOfNatTrans P M
  left_inv φ := by
    ext X t
    exact freeTree_fold_unitNatTrans φ X t
  right_inv α := by
    ext X ⟨a, f⟩
    have hstep : ((toFunctor P).map (M.η.app X) ≫ α.app (M.obj X) ≫ M.μ.app X)
        (PFunctor.Obj.mk a f) = α.app X (PFunctor.Obj.mk a f) :=
      congrArg (fun k : (toFunctor P).obj X ⟶ M.obj X ↦ k (PFunctor.Obj.mk a f))
        (by
          have hr := M.right_unit X
          rw [← Category.assoc, α.naturality, Category.assoc]
          dsimp
          rw [hr, Category.comp_id])
    exact hstep

theorem freeTreeMonadHomEquiv_apply (P : PFunctor.{u, u}) {M : Monad (Type u)}
    (φ : freeEndofunctorMonad (freeTreeAdjunction P) ⟶ M) :
    freeTreeMonadHomEquiv P M φ = freeTreeUnitNatTrans P ≫ φ.toNatTrans :=
  congrFun (Equiv.coe_fn_mk _ _ _ _) φ

theorem freeTreeMonadHomEquiv_comp (P : PFunctor.{u, u}) {M N : Monad (Type u)}
    (φ : freeEndofunctorMonad (freeTreeAdjunction P) ⟶ M) (g : M ⟶ N) :
    freeTreeMonadHomEquiv P N (φ ≫ g) =
      freeTreeMonadHomEquiv P M φ ≫ g.toNatTrans := by
  rw [freeTreeMonadHomEquiv_apply, freeTreeMonadHomEquiv_apply, Category.assoc]
  rfl

/-- Natural isomorphism `toFunctor P ≅ toFunctor Q` induces an isomorphism of free polynomial
monads `freePFunctorMonad P ≅ freePFunctorMonad Q` in `PolyMon`. -/
def freePFunctorMonadIsoOfNatIso {P Q : PFunctor.{u, u}} (e : toFunctor P ≅ toFunctor Q) :
    freePFunctorMonad P ≅ freePFunctorMonad Q where
  hom := ObjectProperty.homMk
    ((freeTreeMonadHomEquiv P (freeEndofunctorMonad (freeTreeAdjunction Q))).symm
      (e.hom ≫ freeTreeUnitNatTrans Q))
  inv := ObjectProperty.homMk
    ((freeTreeMonadHomEquiv Q (freeEndofunctorMonad (freeTreeAdjunction P))).symm
      (e.inv ≫ freeTreeUnitNatTrans P))
  hom_inv_id := ObjectProperty.hom_ext _
    ((freeTreeMonadHomEquiv P (freeEndofunctorMonad (freeTreeAdjunction P))).injective <| by
      change freeTreeMonadHomEquiv P _
          (((freeTreeMonadHomEquiv P _).symm (e.hom ≫ freeTreeUnitNatTrans Q)) ≫
            ((freeTreeMonadHomEquiv Q _).symm (e.inv ≫ freeTreeUnitNatTrans P))) =
        freeTreeMonadHomEquiv P _ (𝟙 _)
      rw [freeTreeMonadHomEquiv_comp, Equiv.apply_symm_apply, Category.assoc]
      have hq : freeTreeUnitNatTrans Q ≫
          ((freeTreeMonadHomEquiv Q (freeEndofunctorMonad (freeTreeAdjunction P))).symm
            (e.inv ≫ freeTreeUnitNatTrans P)).toNatTrans = e.inv ≫ freeTreeUnitNatTrans P := by
        rw [← freeTreeMonadHomEquiv_apply]
        exact (freeTreeMonadHomEquiv Q _).apply_symm_apply _
      rw [hq, Iso.hom_inv_id_assoc, freeTreeMonadHomEquiv_apply]
      simp)
  inv_hom_id := ObjectProperty.hom_ext _
    ((freeTreeMonadHomEquiv Q (freeEndofunctorMonad (freeTreeAdjunction Q))).injective <| by
      change freeTreeMonadHomEquiv Q _
          (((freeTreeMonadHomEquiv Q _).symm (e.inv ≫ freeTreeUnitNatTrans P)) ≫
            ((freeTreeMonadHomEquiv P _).symm (e.hom ≫ freeTreeUnitNatTrans Q))) =
        freeTreeMonadHomEquiv Q _ (𝟙 _)
      rw [freeTreeMonadHomEquiv_comp, Equiv.apply_symm_apply, Category.assoc]
      have hp : freeTreeUnitNatTrans P ≫
          ((freeTreeMonadHomEquiv P (freeEndofunctorMonad (freeTreeAdjunction Q))).symm
            (e.hom ≫ freeTreeUnitNatTrans Q)).toNatTrans = e.hom ≫ freeTreeUnitNatTrans Q := by
        rw [← freeTreeMonadHomEquiv_apply]
        exact (freeTreeMonadHomEquiv P _).apply_symm_apply _
      rw [hp, Iso.inv_hom_id_assoc, freeTreeMonadHomEquiv_apply]
      simp)

/-- Canonical `PFunctor` representative for any polynomial functor `F : PolyFunctor.{u}`. -/
noncomputable def polyFunctorRep (F : PolyFunctor.{u}) : PFunctor.{u, u} :=
  polyOfFamily F.property.choose

/-- Chosen natural isomorphism `F.obj ≅ toFunctor (polyFunctorRep F)`. -/
noncomputable def polyFunctorRepIso (F : PolyFunctor.{u}) :
    F.obj ≅ toFunctor (polyFunctorRep F) :=
  F.property.choose_spec.some

/-- Hom-set equivalence `(freePFunctorMonad (polyFunctorRep F) ⟶ M) ≃ (F ⟶ polyMonForget.obj M)`
for `F : PolyFunctor.{u}` and `M : PolyMon.{u}`. -/
noncomputable def freePolyMonadHomEquiv (F : PolyFunctor.{u}) (M : PolyMon.{u}) :
    (freePFunctorMonad (polyFunctorRep F) ⟶ M) ≃ (F ⟶ polyMonForget.obj M) where
  toFun φ := ObjectProperty.homMk
    ((polyFunctorRepIso F).hom ≫ freeTreeMonadHomEquiv (polyFunctorRep F) M.obj φ.hom)
  invFun α := ObjectProperty.homMk
    ((freeTreeMonadHomEquiv (polyFunctorRep F) M.obj).symm
      ((polyFunctorRepIso F).inv ≫ α.hom))
  left_inv φ := ObjectProperty.hom_ext _ (by
    dsimp [polyMonForget]
    rw [Iso.inv_hom_id_assoc, Equiv.symm_apply_apply])
  right_inv α := ObjectProperty.hom_ext _ (by
    dsimp [polyMonForget]
    rw [Equiv.apply_symm_apply, Iso.hom_inv_id_assoc])

theorem freePolyMonadHomEquiv_naturality (F : PolyFunctor.{u}) (M N : PolyMon.{u})
    (g : M ⟶ N) (h : freePFunctorMonad (polyFunctorRep F) ⟶ M) :
    freePolyMonadHomEquiv F N (h ≫ g) = freePolyMonadHomEquiv F M h ≫ polyMonForget.map g := by
  apply ObjectProperty.hom_ext
  change (polyFunctorRepIso F).hom ≫
      freeTreeMonadHomEquiv (polyFunctorRep F) N.obj (h.hom ≫ g.hom) =
    ((polyFunctorRepIso F).hom ≫ freeTreeMonadHomEquiv (polyFunctorRep F) M.obj h.hom) ≫
      g.hom.toNatTrans
  rw [freeTreeMonadHomEquiv_comp, Category.assoc]

/-- Left adjoint functor `freePolyMonadFunctor : PolyFunctor.{u} ⥤ PolyMon.{u}` sending each
polynomial functor to its free polynomial monad. -/
noncomputable def freePolyMonadFunctor : PolyFunctor.{u} ⥤ PolyMon.{u} :=
  Adjunction.leftAdjointOfEquiv freePolyMonadHomEquiv freePolyMonadHomEquiv_naturality

/-- Proposition 729: adjunction `freePolyMonadFunctor ⊣ polyMonForget` between `PolyFunctor` and
`PolyMon`. -/
noncomputable def freePolyMonadAdjunction : freePolyMonadFunctor.{u} ⊣ polyMonForget.{u} :=
  Adjunction.adjunctionOfEquivLeft freePolyMonadHomEquiv freePolyMonadHomEquiv_naturality

/-- On `pFunctorToPoly.obj P`, `freePolyMonadFunctor` is isomorphic in `PolyMon` to the explicit
tree monad `freePFunctorMonad P`. -/
noncomputable def freePFunctorMonadIsoFreePolyMonad (P : PFunctor.{u, u}) :
    freePFunctorMonad P ≅ freePolyMonadFunctor.obj (pFunctorToPoly.obj P) :=
  freePFunctorMonadIsoOfNatIso (polyFunctorRepIso (pFunctorToPoly.obj P))

/-- Natural isomorphism in `PolyFunctor.{u}` identifying the underlying polynomial functor of
`freePolyMonadFunctor.obj (pFunctorToPoly.obj P)` with `pFunctorToPoly.obj (freeTreeContainer P)`.
-/
noncomputable def freePolyMonadForget_pFunctorToPoly_iso (P : PFunctor.{u, u}) :
    polyMonForget.obj (freePolyMonadFunctor.obj (pFunctorToPoly.obj P)) ≅
      pFunctorToPoly.obj (freeTreeContainer P) :=
  (polyMonForget.mapIso (freePFunctorMonadIsoFreePolyMonad P).symm) ≪≫
    ObjectProperty.isoMk IsPolynomialFunctor (freeTreeFunctorIsoContainer P)

/-- Natural isomorphism `(polyMonForget.obj (freePolyMonadFunctor.obj (pFunctorToPoly.obj P))).obj
≅ toFunctor (freeTreeContainer P)` matching `freeTreeContainer P`. -/
noncomputable def freePolyMonadForget_pFunctorToPoly_obj_iso (P : PFunctor.{u, u}) :
    (polyMonForget.obj (freePolyMonadFunctor.obj (pFunctorToPoly.obj P))).obj ≅
      toFunctor (freeTreeContainer P) :=
  ObjectProperty.ι IsPolynomialFunctor |>.mapIso (freePolyMonadForget_pFunctorToPoly_iso P)

/-! ### Proposition 729 (Part 3): Sequential Colimit on Shapely Types -/

/-- Pointwise sum endofunctor `F + G` on `Type u`, sending `X` to `F.obj X ⊕ G.obj X`. -/
@[expose] def sumEndofunctor (F G : Type u ⥤ Type u) : Type u ⥤ Type u where
  obj X := F.obj X ⊕ G.obj X
  map f := TypeCat.ofHom (Sum.map (F.map f) (G.map f))
  map_id X := by ext x; cases x <;> simp [types_id]
  map_comp f g := by ext x; cases x <;> simp [types_comp]

/-- Unfolding of `(sumEndofunctor F G).obj X` to `F.obj X ⊕ G.obj X`. -/
theorem sumEndofunctor_obj (F G : Type u ⥤ Type u) (X : Type u) :
    (sumEndofunctor F G).obj X = (F.obj X ⊕ G.obj X) := rfl

@[simp] theorem sumEndofunctor_map_inl (F G : Type u ⥤ Type u) {X Y : Type u} (f : X ⟶ Y)
    (x : F.obj X) : (sumEndofunctor F G).map f (.inl x) = .inl (F.map f x) := rfl

@[simp] theorem sumEndofunctor_map_inr (F G : Type u ⥤ Type u) {X Y : Type u} (f : X ⟶ Y)
    (y : G.obj X) : (sumEndofunctor F G).map f (.inr y) = .inr (G.map f y) := rfl

/-- Natural isomorphism
`sumEndofunctor (toFunctor P) (toFunctor Q) ≅ toFunctor (sumPFunctor P Q)`. -/
def sumEndofunctorIsoSumPFunctor (P Q : PFunctor.{u, u}) :
    sumEndofunctor (toFunctor P) (toFunctor Q) ≅ toFunctor (sumPFunctor P Q) :=
  NatIso.ofComponents
    (fun X ↦
      { hom := TypeCat.ofHom (sumPFunctorObjEquiv P Q X).symm
        inv := TypeCat.ofHom (sumPFunctorObjEquiv P Q X)
        hom_inv_id := by ext x; exact (sumPFunctorObjEquiv P Q X).right_inv x
        inv_hom_id := by ext x; exact (sumPFunctorObjEquiv P Q X).left_inv x })
    (fun f ↦ by
      ext x
      cases x with
      | inl x => rfl
      | inr x => rfl)

/-- Congruence of `sumEndofunctor` with respect to natural isomorphisms. -/
def sumEndofunctorMapIso {F₁ F₂ G₁ G₂ : Type u ⥤ Type u}
    (eF : F₁ ≅ F₂) (eG : G₁ ≅ G₂) : sumEndofunctor F₁ G₁ ≅ sumEndofunctor F₂ G₂ :=
  NatIso.ofComponents
    (fun X ↦
      { hom := TypeCat.ofHom (Sum.map (eF.hom.app X) (eG.hom.app X))
        inv := TypeCat.ofHom (Sum.map (eF.inv.app X) (eG.inv.app X))
        hom_inv_id := by
          ext x; cases x with
          | inl x => exact congrArg Sum.inl (ConcreteCategory.congr_hom (eF.hom_inv_id_app X) x)
          | inr y => exact congrArg Sum.inr (ConcreteCategory.congr_hom (eG.hom_inv_id_app X) y)
        inv_hom_id := by
          ext x; cases x with
          | inl x => exact congrArg Sum.inl (ConcreteCategory.congr_hom (eF.inv_hom_id_app X) x)
          | inr y => exact congrArg Sum.inr (ConcreteCategory.congr_hom (eG.inv_hom_id_app X) y) })
    (fun {X Y} f ↦ by
      ext x; cases x with
      | inl x =>
        exact congrArg Sum.inl (ConcreteCategory.congr_hom (eF.hom.naturality f) x)
      | inr y =>
        exact congrArg Sum.inr (ConcreteCategory.congr_hom (eG.hom.naturality f) y))

/-- Natural isomorphism `toFunctor Q ⋙ toFunctor P ≅ toFunctor (P.comp Q)`. -/
def toFunctorCompIso (P Q : PFunctor.{u, u}) :
    toFunctor Q ⋙ toFunctor P ≅ toFunctor (P.comp Q) :=
  NatIso.ofComponents
    (fun _ ↦
      { hom := TypeCat.ofHom (PFunctor.comp.mk P Q)
        inv := TypeCat.ofHom (PFunctor.comp.get P Q)
        hom_inv_id := by ext ⟨a, f⟩; rfl
        inv_hom_id := by ext ⟨⟨a, g⟩, h⟩; rfl })
    (fun _ ↦ by ext ⟨a, f⟩; rfl)

/-- Inductive polynomial container stages `p_{(0)} = y`, `p_{(n+1)} = y + p ∘ p_{(n)}`. -/
def freeIterPFunctor (P : PFunctor.{u, u}) : ℕ → PFunctor.{u, u}
  | 0 => representablePFunctor PUnit.{u + 1}
  | n + 1 => sumPFunctor (representablePFunctor PUnit.{u + 1}) (P.comp (freeIterPFunctor P n))

/-- Endofunctor stages `p_{(0)} = y = 𝟭 (Type u)` and `p_{(n+1)} = y + p ∘ p_{(n)}`
(in Mathlib diagram order `p ∘ q = q ⋙ p`, evaluating on `X` as `X ⊕ P.Obj (p_{(n)} X)`). -/
@[expose] def freeIterStage (P : PFunctor.{u, u}) : ℕ → (Type u ⥤ Type u)
  | 0 => 𝟭 (Type u)
  | n + 1 => sumEndofunctor (𝟭 (Type u)) (freeIterStage P n ⋙ toFunctor P)

@[simp] theorem freeIterStage_zero_obj (P : PFunctor.{u, u}) (X : Type u) :
    (freeIterStage P 0).obj X = X := rfl

@[simp] theorem freeIterStage_succ_obj (P : PFunctor.{u, u}) (n : ℕ) (X : Type u) :
    (freeIterStage P (n + 1)).obj X = (X ⊕ P.Obj ((freeIterStage P n).obj X)) := rfl

/-- Natural isomorphism `freeIterStage P n ≅ toFunctor (freeIterPFunctor P n)`. -/
def freeIterStageIsoPFunctor (P : PFunctor.{u, u}) :
    ∀ n : ℕ, freeIterStage P n ≅ toFunctor (freeIterPFunctor P n)
  | 0 =>
    (NatIso.ofComponents
      (fun _ ↦
        { hom := TypeCat.ofHom fun x _ ↦ x
          inv := TypeCat.ofHom fun f ↦ f PUnit.unit
          hom_inv_id := by ext _; rfl
          inv_hom_id := by ext f; funext ⟨⟩; rfl })
      (fun _ ↦ by ext _; rfl) : 𝟭 (Type u) ≅ representableFunctor PUnit.{u + 1}) ≪≫
      representableFunctorIsoToFunctor PUnit.{u + 1}
  | n + 1 =>
    sumEndofunctorMapIso (freeIterStageIsoPFunctor P 0)
        (Functor.isoWhiskerRight (freeIterStageIsoPFunctor P n) (toFunctor P) ≪≫
          toFunctorCompIso P (freeIterPFunctor P n)) ≪≫
      sumEndofunctorIsoSumPFunctor (representablePFunctor PUnit.{u + 1})
        (P.comp (freeIterPFunctor P n))

/-- Every stage `freeIterStage P n` is a polynomial functor. -/
theorem isPolynomialFunctor_freeIterStage (P : PFunctor.{u, u}) (n : ℕ) :
    IsPolynomialFunctor (freeIterStage P n) :=
  isPolynomialFunctor_of_iso (freeIterStageIsoPFunctor P n).symm
    (isPolynomialFunctor_toFunctor (freeIterPFunctor P n))

/-- One-step inclusion `p_{(n → n+1)} : p_{(n)} ⟶ p_{(n+1)}` defined by `inl : y → y + p ∘ y`
for `n = 0` and `1_y + 1_p ∘ p_{(n → n+1)}` for `n + 1`. -/
@[expose] def freeIterStep (P : PFunctor.{u, u}) :
    ∀ n : ℕ, freeIterStage P n ⟶ freeIterStage P (n + 1)
  | 0 =>
    { app := fun _ ↦ TypeCat.ofHom Sum.inl
      naturality := fun _ _ _ ↦ by ext _; rfl }
  | n + 1 =>
    { app := fun X ↦ TypeCat.ofHom (Sum.map _root_.id (P.map ((freeIterStep P n).app X)))
      naturality := fun {X Y} f ↦ by
        ext x
        cases x with
        | inl x => rfl
        | inr p =>
          change Sum.inr (P.map ((freeIterStep P n).app Y)
              ((toFunctor P).map ((freeIterStage P n).map f) p)) =
            Sum.inr ((toFunctor P).map ((freeIterStage P (n + 1)).map f)
              (P.map ((freeIterStep P n).app X) p))
          have hnat := ConcreteCategory.congr_hom ((freeIterStep P n).naturality f)
          have hmap : P.map ((freeIterStep P n).app Y ∘ (freeIterStage P n).map f) p =
              P.map ((freeIterStage P (n + 1)).map f ∘ (freeIterStep P n).app X) p := by
            congr 1; funext z; exact hnat z
          exact congrArg Sum.inr hmap }

theorem freeIterStep_zero_app_apply (P : PFunctor.{u, u}) (X : Type u) (x : X) :
    (freeIterStep P 0).app X x = Sum.inl x := rfl

theorem freeIterStep_succ_app_inl (P : PFunctor.{u, u}) (n : ℕ) (X : Type u) (x : X) :
    (freeIterStep P (n + 1)).app X (Sum.inl x) = Sum.inl x := rfl

theorem freeIterStep_succ_app_inr (P : PFunctor.{u, u}) (n : ℕ) (X : Type u)
    (p : P.Obj ((freeIterStage P n).obj X)) :
    (freeIterStep P (n + 1)).app X (Sum.inr p) =
      Sum.inr (P.map ((freeIterStep P n).app X) p) := rfl

/-- Transition morphisms `p_{(m → n)}` for `m ≤ n` in `(ℕ, ≤)`. -/
def freeIterMap (P : PFunctor.{u, u}) :
    ∀ {m n : ℕ}, m ≤ n → (freeIterStage P m ⟶ freeIterStage P n)
  | m, 0, h => eqToHom (by congr 1; omega)
  | m, n + 1, h =>
    if hlt : m ≤ n then
      freeIterMap P hlt ≫ freeIterStep P n
    else
      eqToHom (by congr 1; omega)

lemma freeIterMap_refl (P : PFunctor.{u, u}) (m : ℕ) (h : m ≤ m) :
    freeIterMap P h = 𝟙 (freeIterStage P m) := by
  cases m with
  | zero => simp [freeIterMap]
  | succ n =>
    have hnot : ¬ (n + 1 ≤ n) := by omega
    simp [freeIterMap, hnot]

lemma freeIterMap_trans (P : PFunctor.{u, u}) {m n k : ℕ} (h₁ : m ≤ n) (h₂ : n ≤ k) :
    freeIterMap P h₁ ≫ freeIterMap P h₂ = freeIterMap P (h₁.trans h₂) := by
  induction k with
  | zero =>
    have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    subst hm; subst hn
    simp [freeIterMap_refl]
  | succ k ih =>
    by_cases hnk : n ≤ k
    · have hmk : m ≤ k := h₁.trans hnk
      simp only [freeIterMap, hnk, ↓reduceDIte, hmk]
      rw [← Category.assoc, ih hnk]
    · have hneq : n = k + 1 := by omega
      subst hneq
      rw [freeIterMap_refl P (k + 1) h₂, Category.comp_id]

@[simp] theorem freeIterMap_succ (P : PFunctor.{u, u}) (n : ℕ) :
    freeIterMap P (Nat.le_succ n) = freeIterStep P n := by
  simp [freeIterMap, freeIterMap_refl]

/-- Sequential diagram `p_{(-)} : (ℕ, ≤) ⥤ (Type u ⥤ Type u)`. -/
@[expose] def freeIterDiagram (P : PFunctor.{u, u}) : ℕ ⥤ (Type u ⥤ Type u) where
  obj n := freeIterStage P n
  map f := freeIterMap P (leOfHom f)
  map_id n := freeIterMap_refl P n (leOfHom (𝟙 n))
  map_comp f g := (freeIterMap_trans P (leOfHom f) (leOfHom g)).symm

@[simp] theorem freeIterDiagram_obj (P : PFunctor.{u, u}) (n : ℕ) :
    (freeIterDiagram P).obj n = freeIterStage P n := rfl

theorem freeIterDiagram_map (P : PFunctor.{u, u}) {m n : ℕ} (f : m ⟶ n) :
    (freeIterDiagram P).map f = freeIterMap P (leOfHom f) := rfl

/-- Sequential diagram lifted to `PolyFunctor.{u}`, matching `p_{(-)} : (ℕ, ≤) → Poly`. -/
def freeIterPolyDiagram (P : PFunctor.{u, u}) : ℕ ⥤ PolyFunctor.{u} :=
  ObjectProperty.lift IsPolynomialFunctor (freeIterDiagram P) (isPolynomialFunctor_freeIterStage P)

/-- Stage inclusion `freeIterToFreeTree P n : freeIterStage P n ⟶ freeTreeFunctor P`. -/
@[expose] def freeIterToFreeTree (P : PFunctor.{u, u}) :
    ∀ n : ℕ, freeIterStage P n ⟶ freeTreeFunctor P
  | 0 =>
    { app := fun _ ↦ TypeCat.ofHom FreeTree.pure
      naturality := fun _ _ _ ↦ by ext _; rfl }
  | n + 1 =>
    { app := fun X ↦ TypeCat.ofHom fun
        | .inl x => .pure x
        | .inr p => .join (P.map ((freeIterToFreeTree P n).app X) p)
      naturality := fun {X Y} f ↦ by
        ext x
        cases x with
        | inl x => rfl
        | inr p =>
          rcases p with ⟨a, g⟩
          have hnat := ConcreteCategory.congr_hom ((freeIterToFreeTree P n).naturality f)
          change FreeTree.node a (fun b ↦ (freeIterToFreeTree P n).app Y
              ((freeIterStage P n).map f (g b))) =
            FreeTree.node a (fun b ↦ FreeTree.map f ((freeIterToFreeTree P n).app X (g b)))
          exact congrArg (FreeTree.node a) (funext fun b ↦ hnat (g b)) }

theorem freeIterToFreeTree_zero_apply (P : PFunctor.{u, u}) (X : Type u) (x : X) :
    (freeIterToFreeTree P 0).app X x = FreeTree.pure x := rfl

theorem freeIterToFreeTree_succ_inl (P : PFunctor.{u, u}) (n : ℕ) (X : Type u) (x : X) :
    (freeIterToFreeTree P (n + 1)).app X (.inl x) = FreeTree.pure x := rfl

theorem freeIterToFreeTree_succ_inr (P : PFunctor.{u, u}) (n : ℕ) (X : Type u)
    (p : P.Obj ((freeIterStage P n).obj X)) :
    (freeIterToFreeTree P (n + 1)).app X (.inr p) =
      .join (P.map ((freeIterToFreeTree P n).app X) p) := rfl

lemma freeIterStep_comp_toFreeTree (P : PFunctor.{u, u}) :
    ∀ n : ℕ, freeIterStep P n ≫ freeIterToFreeTree P (n + 1) = freeIterToFreeTree P n
  | 0 => by ext X x; rfl
  | n + 1 => by
    ext X x
    cases x with
    | inl x => rfl
    | inr p =>
      rcases p with ⟨a, g⟩
      have ih := ConcreteCategory.congr_hom
        (NatTrans.congr_app (freeIterStep_comp_toFreeTree P n) X)
      change FreeTree.node a (fun b ↦ (freeIterToFreeTree P (n + 1)).app X
          ((freeIterStep P n).app X (g b))) =
        FreeTree.node a (fun b ↦ (freeIterToFreeTree P n).app X (g b))
      exact congrArg (FreeTree.node a) (funext fun b ↦ ih (g b))

lemma freeIterMap_comp_toFreeTree (P : PFunctor.{u, u}) {m n : ℕ} (h : m ≤ n) :
    freeIterMap P h ≫ freeIterToFreeTree P n = freeIterToFreeTree P m := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    rw [freeIterMap_refl P 0 h, Category.id_comp]
  | succ n ih =>
    by_cases hmn : m ≤ n
    · simp only [freeIterMap, hmn, ↓reduceDIte]
      rw [Category.assoc, freeIterStep_comp_toFreeTree, ih hmn]
    · have hm : m = n + 1 := by omega
      subst hm
      rw [freeIterMap_refl P (n + 1) h, Category.id_comp]

/-- Every stage inclusion `(freeIterToFreeTree P n).app X` is injective. -/
theorem freeIterToFreeTree_injective (P : PFunctor.{u, u}) (n : ℕ) (X : Type u) :
    Function.Injective ((freeIterToFreeTree P n).app X) := by
  induction n with
  | zero =>
    intro x₁ x₂ h
    exact FreeTree.pure.inj h
  | succ n ih =>
    intro s₁ s₂ h
    rcases s₁ with x₁ | ⟨a₁, f₁⟩ <;> rcases s₂ with x₂ | ⟨a₂, f₂⟩
    · exact congrArg Sum.inl (FreeTree.pure.inj h)
    · cases h
    · cases h
    · change FreeTree.node a₁ (fun b ↦ (freeIterToFreeTree P n).app X (f₁ b)) =
          FreeTree.node a₂ (fun b ↦ (freeIterToFreeTree P n).app X (f₂ b)) at h
      injection h with ha hf
      subst ha
      have hf' := eq_of_heq hf
      have hf'' : f₁ = f₂ := funext fun b ↦ ih (congrFun hf' b)
      subst hf''
      rfl

/-- Cocone over `freeIterDiagram P` with vertex `freeTreeFunctor P`. -/
def freeIterCocone (P : PFunctor.{u, u}) : Cocone (freeIterDiagram P) where
  pt := freeTreeFunctor P
  ι :=
    { app := fun n ↦ freeIterToFreeTree P n
      naturality := fun {m n} f ↦ by
        simpa [freeIterDiagram] using freeIterMap_comp_toFreeTree P (leOfHom f) }

/-- Cocone over `freeIterPolyDiagram P` in `PolyFunctor.{u}` with vertex
`⟨freeTreeFunctor P, isPolynomialFunctor_freeTreeFunctor P⟩`. -/
def freeIterPolyCocone (P : PFunctor.{u, u}) : Cocone (freeIterPolyDiagram P) where
  pt := ⟨freeTreeFunctor P, isPolynomialFunctor_freeTreeFunctor P⟩
  ι :=
    { app := fun n ↦ ObjectProperty.homMk (freeIterToFreeTree P n)
      naturality := fun {m n} f ↦ ObjectProperty.hom_ext _ (by
        simpa [freeIterPolyDiagram, freeIterDiagram] using
          freeIterMap_comp_toFreeTree P (leOfHom f)) }

/-- Tree depth of `t : FreeTree P X` for a shapely type `hP : IsShapelyType P`:
`pure _ ↦ 0` and `node a f ↦ sup_{b : P.B a} depth (f b) + 1`. -/
@[expose] noncomputable def FreeTree.depth {P : PFunctor.{u, u}} (hP : IsShapelyType P)
    {X : Type u} : FreeTree P X → ℕ
  | .pure _ => 0
  | .node a f =>
    have := hP a
    let _ := Fintype.ofFinite (P.B a)
    (Finset.univ.sup fun b ↦ FreeTree.depth hP (f b)) + 1

@[simp] theorem FreeTree.depth_pure {P : PFunctor.{u, u}} (hP : IsShapelyType P) {X : Type u}
    (x : X) : FreeTree.depth hP (.pure x) = 0 := rfl

theorem FreeTree.depth_lt_join {P : PFunctor.{u, u}} (hP : IsShapelyType P) {X : Type u}
    (a : P.A) (f : P.B a → FreeTree P X) (b : P.B a) :
    FreeTree.depth hP (f b) < FreeTree.depth hP (.join (PFunctor.Obj.mk a f)) := by
  have := hP a
  let inst := Fintype.ofFinite (P.B a)
  change FreeTree.depth hP (f b) <
    (@Finset.univ (P.B a) inst).sup (fun i ↦ FreeTree.depth hP (f i)) + 1
  exact Nat.lt_succ_of_le
    (Finset.le_sup (f := fun i ↦ FreeTree.depth hP (f i)) (Finset.mem_univ b))

/-- Every tree `t : FreeTree P X` over a shapely type `P` lies in the image of stage
`FreeTree.depth hP t`. -/
theorem freeIterToFreeTree_depth_surjective {P : PFunctor.{u, u}} (hP : IsShapelyType P)
    {X : Type u} (t : FreeTree P X) :
    ∃ s : (freeIterStage P (FreeTree.depth hP t)).obj X,
      (freeIterToFreeTree P (FreeTree.depth hP t)).app X s = t := by
  induction t with
  | pure x => exact ⟨x, rfl⟩
  | node a f ih =>
    have := hP a
    let inst := Fintype.ofFinite (P.B a)
    let d : ℕ := (@Finset.univ (P.B a) inst).sup fun b ↦ FreeTree.depth hP (f b)
    have hd_eq : FreeTree.depth hP (.node a f) = d + 1 := rfl
    have hchild : ∀ b : P.B a,
        ∃ s : (freeIterStage P d).obj X, (freeIterToFreeTree P d).app X s = f b := by
      intro b
      obtain ⟨sb, hsb⟩ := ih b
      have hle : FreeTree.depth hP (f b) ≤ d :=
        Finset.le_sup (f := fun i ↦ FreeTree.depth hP (f i)) (Finset.mem_univ b)
      refine ⟨(freeIterMap P hle).app X sb, ?_⟩
      have hcomm := ConcreteCategory.congr_hom
        (NatTrans.congr_app (freeIterMap_comp_toFreeTree P hle) X) sb
      exact hcomm.trans hsb
    choose s hs using hchild
    rw [hd_eq]
    refine ⟨Sum.inr (PFunctor.Obj.mk a s), ?_⟩
    change FreeTree.node a (fun b ↦ (freeIterToFreeTree P d).app X (s b)) =
      FreeTree.node a f
    exact congrArg (FreeTree.node a) (funext hs)

/-- Pointwise at each `X : Type u`, `freeIterCocone P` evaluates to a colimit cocone in `Type u`
whenever `IsShapelyType P`. -/
noncomputable def freeIterEvalIsColimit (P : PFunctor.{u, u}) (hP : IsShapelyType P) (X : Type u) :
    IsColimit (((evaluation (Type u) (Type u)).obj X).mapCocone (freeIterCocone P)) :=
  Types.FilteredColimit.isColimitOf' _ _
    (fun t ↦
      let ⟨s, hs⟩ := freeIterToFreeTree_depth_surjective hP t
      ⟨FreeTree.depth hP t, s, hs.symm⟩)
    (fun n x y hxy ↦ ⟨n, 𝟙 n, by simp [freeIterToFreeTree_injective P n X hxy]⟩)

/-- Proposition 729 (sequential colimit): for any shapely type `P`, `freeIterCocone P` is a
colimit cocone in `Type u ⥤ Type u`. -/
noncomputable def freeIterCoconeIsColimit (P : PFunctor.{u, u}) (hP : IsShapelyType P) :
    IsColimit (freeIterCocone P) :=
  evaluationJointlyReflectsColimits _ (freeIterEvalIsColimit P hP)

/-- Natural isomorphism `colimit (freeIterDiagram P) ≅ freeTreeFunctor P` identifying the
sequential colimit `colim_ℕ p_{(n)}` with `freeTreeFunctor P` when `IsShapelyType P`. -/
noncomputable def freeIterColimitIsoFreeTree (P : PFunctor.{u, u}) (hP : IsShapelyType P) :
    colimit (freeIterDiagram P) ≅ freeTreeFunctor P :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit (freeIterDiagram P))
    (freeIterCoconeIsColimit P hP)

/-- Proposition 729 in `PolyFunctor.{u}`: `freeIterPolyCocone P` is a colimit cocone in
`PolyFunctor.{u}` whenever `IsShapelyType P`. -/
noncomputable def freeIterPolyCoconeIsColimit (P : PFunctor.{u, u}) (hP : IsShapelyType P) :
    IsColimit (freeIterPolyCocone P) where
  desc s :=
    ObjectProperty.homMk
      ((freeIterCoconeIsColimit P hP).desc
        ((ObjectProperty.ι IsPolynomialFunctor).mapCocone s))
  fac s n :=
    ObjectProperty.hom_ext _
      ((freeIterCoconeIsColimit P hP).fac
        ((ObjectProperty.ι IsPolynomialFunctor).mapCocone s) n)
  uniq s m hm :=
    ObjectProperty.hom_ext _
      ((freeIterCoconeIsColimit P hP).uniq
        ((ObjectProperty.ι IsPolynomialFunctor).mapCocone s) m.hom
        fun n ↦ congrArg InducedCategory.Hom.hom (hm n))

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Concrete evaluation of `listMonad` on `[[1, 2], [], [3]]` and unit `[7]`. -/
theorem listMonad_nonvacuity_witness :
    (listMonad.{0}).η.app ℕ (7 : ℕ) = [7] ∧
      (listMonad.{0}).μ.app ℕ [[1, 2], [], [3]] = [1, 2, 3] :=
  ⟨rfl, (listMonad_μ_app_apply ℕ [[1, 2], [], [3]]).trans rfl⟩

/-- Concrete non-vacuity witness on `FreeTree (recordPFunctor (ULift.{0} Bool)) ℕ`: constructs a
depth-2 tree with `Record.singleton` and `Record.insert`, evaluates `FreeTree.depth`, stage
membership, `FreeLeafPos`, and monadic flattening `μ`. -/
theorem freeTree_record_nonvacuity_witness :
    let P := recordPFunctor (ULift.{0} Bool)
    let tLeaf : FreeTree P ℕ := .pure 10
    let tNode : FreeTree P ℕ := .join (Record.singleton (ULift.up false) (.pure 20))
    let tRoot : FreeTree P ℕ :=
      .join ((Record.singleton (ULift.up true) tLeaf).insert (ULift.up false) tNode)
    let tNested : FreeTree P (FreeTree P ℕ) :=
      .join (Record.singleton (ULift.up true) (.pure tNode))
    FreeTree.depth (isShapelyType_recordPFunctor (ULift.{0} Bool)) tRoot = 2 ∧
      (∃ s : (freeIterStage P 2).obj ℕ, (freeIterToFreeTree P 2).app ℕ s = tRoot) ∧
      (freeEndofunctorMonad (freeTreeAdjunction P)).μ.app ℕ tNested =
        .join (Record.singleton (ULift.up true) tNode) := by
  intro P tLeaf tNode tRoot tNested
  have hP := isShapelyType_recordPFunctor (ULift.{0} Bool)
  refine ⟨?_, ?_, ?_⟩
  · have hdepth_node : FreeTree.depth hP tNode = 1 := by
      have := hP {ULift.up false}
      let inst := Fintype.ofFinite (P.B ({ULift.up false} : Finset (ULift.{0} Bool)))
      have hsup : (@Finset.univ (P.B ({ULift.up false} : Finset (ULift.{0} Bool))) inst).sup
          (fun c ↦ FreeTree.depth hP
            ((Record.singleton (ULift.up false) (FreeTree.pure 20)).snd c)) = 0 :=
        le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl) (Nat.zero_le _)
      exact congrArg (· + 1) hsup
    let rRoot := (Record.singleton (ULift.up true) tLeaf).insert (ULift.up false) tNode
    have := hP rRoot.fst
    let inst := Fintype.ofFinite (P.B rRoot.fst)
    have hsub : ∀ s : P.B rRoot.fst, FreeTree.depth hP (rRoot.snd s) ≤ 1 := by
      intro ⟨⟨b⟩, hb⟩
      cases b with
      | true =>
        change FreeTree.depth hP (if (ULift.up true : ULift.{0} Bool) = ULift.up true then tLeaf
          else tNode) ≤ 1
        simp [tLeaf]
      | false =>
        change FreeTree.depth hP (if (ULift.up false : ULift.{0} Bool) = ULift.up true then tLeaf
          else tNode) ≤ 1
        simp [hdepth_node]
    let hfalse_pt : P.B rRoot.fst :=
      ⟨ULift.up false, Finset.mem_insert_self _ _⟩
    have hle_sup : 1 ≤ (@Finset.univ (P.B rRoot.fst) inst).sup
        (fun s ↦ FreeTree.depth hP (rRoot.snd s)) := by
      have hle := Finset.le_sup (s := @Finset.univ (P.B rRoot.fst) inst)
        (f := fun s ↦ FreeTree.depth hP (rRoot.snd s)) (Finset.mem_univ hfalse_pt)
      have hfalse : FreeTree.depth hP (rRoot.snd hfalse_pt) = 1 := by
        change FreeTree.depth hP
          (if (ULift.up false : ULift.{0} Bool) = ULift.up false then tNode else tLeaf) = 1
        simp [hdepth_node]
      exact hfalse.symm ▸ hle
    have hsup_eq : (@Finset.univ (P.B rRoot.fst) inst).sup
        (fun s ↦ FreeTree.depth hP (rRoot.snd s)) = 1 :=
      le_antisymm (Finset.sup_le fun s _ ↦ hsub s) hle_sup
    exact congrArg (· + 1) hsup_eq
  · let sNode : (freeIterStage P 1).obj ℕ :=
      Sum.inr (Record.singleton (ULift.up false) ((20 : ℕ) : (freeIterStage P 0).obj ℕ))
    let sRoot : (freeIterStage P 2).obj ℕ :=
      Sum.inr ((Record.singleton (ULift.up true)
        (Sum.inl (10 : ℕ) : (freeIterStage P 1).obj ℕ)).insert (ULift.up false) sNode)
    refine ⟨sRoot, ?_⟩
    change FreeTree.node _ (fun t ↦ (freeIterToFreeTree P 1).app ℕ
        (((Record.singleton (ULift.up true) (Sum.inl (10 : ℕ))).insert
          (ULift.up false) sNode).snd t)) =
      tRoot
    congr 1; funext ⟨⟨b⟩, hb⟩
    cases b <;> rfl
  · change FreeTree.node ({ULift.up true} : Finset (ULift.{0} Bool)) (fun _ ↦
        (freeEndofunctorMonad (freeTreeAdjunction P)).μ.app ℕ (.pure tNode)) =
      FreeTree.node ({ULift.up true} : Finset (ULift.{0} Bool)) (fun _ ↦ tNode)
    rfl

private def chainTree (P : PFunctor.{0, 0}) (a : P.A) : ℕ → FreeTree P PUnit
  | 0 => .pure PUnit.unit
  | k + 1 => .node a fun _ ↦ chainTree P a k

private lemma chainTree_not_in_stage (n : ℕ) :
    ∀ k : ℕ, n < k →
      ¬ ∃ s : (freeIterStage (representablePFunctor ℕ) n).obj PUnit,
        (freeIterToFreeTree (representablePFunctor ℕ) n).app PUnit s =
          chainTree (representablePFunctor ℕ) PUnit.unit k := by
  induction n with
  | zero =>
    intro k hk ⟨s, hs⟩
    cases k with
    | zero => omega
    | succ k => cases hs
  | succ n ih =>
    intro k hk ⟨s, hs⟩
    rcases s with u₀ | ⟨⟨⟩, f⟩
    · cases k with
      | zero => omega
      | succ k => cases hs
    · cases k with
      | zero => omega
      | succ k =>
        have hk' : n < k := by omega
        change FreeTree.node PUnit.unit
            (fun i ↦ (freeIterToFreeTree (representablePFunctor ℕ) n).app PUnit (f i)) =
          FreeTree.node PUnit.unit
            (fun _ ↦ chainTree (representablePFunctor ℕ) PUnit.unit k) at hs
        injection hs with _ hf
        exact ih k hk' ⟨f (0 : ℕ), congrFun hf (0 : ℕ)⟩

/-- Sharpness of `IsShapelyType P` in Proposition 729: for the non-shapely container
`representablePFunctor ℕ` ($y^{\mathbb{N}}$), there exists a tree outside the image of every finite
stage `n : ℕ`. -/
theorem not_surjective_freeIter_nonshapely :
    ∃ t : FreeTree (representablePFunctor ℕ) PUnit,
      ∀ n : ℕ, ¬ ∃ s : (freeIterStage (representablePFunctor ℕ) n).obj PUnit,
        (freeIterToFreeTree (representablePFunctor ℕ) n).app PUnit s = t := by
  refine ⟨.node PUnit.unit fun k : ℕ ↦
      chainTree (representablePFunctor ℕ) PUnit.unit (k + 1), fun n ⟨s, hs⟩ ↦ ?_⟩
  cases n with
  | zero => cases hs
  | succ m =>
    rcases s with u₀ | ⟨⟨⟩, f⟩
    · cases hs
    · change FreeTree.node PUnit.unit
          (fun i ↦ (freeIterToFreeTree (representablePFunctor ℕ) m).app PUnit (f i)) =
        FreeTree.node PUnit.unit
          (fun k : ℕ ↦ chainTree (representablePFunctor ℕ) PUnit.unit (k + 1)) at hs
      injection hs with _ hf
      exact chainTree_not_in_stage m (m + 1) (Nat.lt_succ_self m)
        ⟨f (m : (representablePFunctor ℕ).B PUnit.unit),
          congrFun hf (m : (representablePFunctor ℕ).B PUnit.unit)⟩

end Papers.arxiv_2504_19389
