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

public import PaperLib.CategoryTheory.MorphismProperty.Functorial
public import PaperLib.CategoryTheory.Bicategory.Monad
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Monad.Basic

import Mathlib.CategoryTheory.Products.Basic

/-!
# Bijective-on-Objects / Fully-Faithful Factorization and Monad Factorization

Formalization of Proposition 1490 (Section 3.3) and Appendix C (Lemma `lemma:unicity`, the
Definition 2324 / Proposition 2360 erratum and orthogonal repair, Propositions 2366, 2399, 2405,
and Lemma `lemma:monad_factorization`) from Owen Lynch and Markus Lohmayer, *Directories: A
Convenient and Well-Behaved Formalism for Hierarchical Organization in Categorical Systems Theory*
(`arXiv:2504.19389v2`, `directories.tex`).

- **Lemma `lemma:unicity`** (`StrictTwoNatTrans`, `CatTwoMonad`,
  `natTrans_twoNatural_of_strictPseudofunctor`, `catTwoMonadOfMonad`): automatic 2-naturality of
  1-natural transformations between strict 2-functors on `Cat.{v, u}`.
- **Definition 2324 / Proposition 2360 erratum & repair** (`NaiveFactorizationSystem`,
  `naiveFactorizationSystem_top_not_orthogonal`,
  `isOrthogonalFactorization_iff_naiveFactorizationSystem`): Definition 2324 omits orthogonality, so
  `(⊤, ⊤)` on `Type 0` refutes Proposition 2360; adding `HasUniqueLiftingProperty` recovers
  `IsOrthogonalFactorization`.
- **Propositions 2366–2405 & Lemma `lemma:monad_factorization`** (`factorizeNatTrans`,
  `natTrans_hcomp_self_mem_left`, `factoredMonad`, `factoredMonadUnit`, `factoredMonadProj`).
- **Proposition 1490** (`bijectiveOnObjects`, `fullyFaithful`, `boffFactorizationData`,
  `instIsOrthogonalFactorizationBoff`, `boffUniqueIso`): `(bo, ff)` orthogonal factorization on
  `Cat.{v, u}`.
-/

public section

namespace Papers.arxiv_2504_19389

open CategoryTheory Category Bicategory

universe v u v' u'

private lemma catObjEq {C D : Cat.{v, u}} {F G : C ⟶ D} (h : F = G) (X : C) :
    F.toFunctor.obj X = G.toFunctor.obj X := Functor.congr_obj (congrArg Cat.Hom.toFunctor h) X

private lemma catHomEq {C D : Cat.{v, u}} {F G : C ⟶ D} (h : F = G) {X Y : C} (f : X ⟶ Y) :
    F.toFunctor.map f = eqToHom (catObjEq h X) ≫ G.toFunctor.map f ≫ eqToHom (catObjEq h Y).symm :=
  Functor.congr_hom (congrArg Cat.Hom.toFunctor h) f

/-! ### Part 1: 2-Naturality and Unicity of 2-Monads on `Cat` (`lemma:unicity`) -/

section CatTwoMonadUnicity

/-- Strict 2-natural transformation between strict 2-functors on `Cat.{v, u}`. -/
@[ext] structure StrictTwoNatTrans (F G : StrictPseudofunctor Cat.{v, u} Cat.{v, u})
    extends F.toFunctor ⟶ G.toFunctor where
  /-- Compatibility of `app` with 2-morphisms in `Cat.{v, u}`. -/
  twoNatural {C D : Cat.{v, u}} {K₁ K₂ : C ⟶ D} (α : K₁ ⟶ K₂) :
    F.map₂ α ▷ app D ≫ eqToHom (naturality K₂) = eqToHom (naturality K₁) ≫ app C ◁ G.map₂ α

/-- Componentwise naturality of `StrictTwoNatTrans.twoNatural` on objects `X : F.obj C`. -/
theorem StrictTwoNatTrans.twoNatural_app
    {F G : StrictPseudofunctor Cat.{v, u} Cat.{v, u}} (τ : StrictTwoNatTrans F G)
    {C D : Cat.{v, u}} {K₁ K₂ : C ⟶ D} (α : K₁ ⟶ K₂) (X : F.obj C) :
    (τ.app D).toFunctor.map ((F.map₂ α).toNatTrans.app X) ≫ eqToHom
        (Functor.congr_obj (congrArg Cat.Hom.toFunctor (τ.naturality K₂)) X) =
      eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor (τ.naturality K₁)) X) ≫
        (G.map₂ α).toNatTrans.app ((τ.app C).toFunctor.obj X) :=
  (congrArg (_ ≫ ·) (Cat.eqToHom_app _ _ (τ.naturality K₂) X)).symm.trans
    ((congrArg (fun η ↦ η.toNatTrans.app X) (τ.twoNatural α)).trans
      (congrArg (· ≫ _) (Cat.eqToHom_app _ _ (τ.naturality K₁) X)))

/-- Underlying natural-transformation whiskering equation for `StrictTwoNatTrans.twoNatural`. -/
theorem StrictTwoNatTrans.twoNatural_toNatTrans
    {F G : StrictPseudofunctor Cat.{v, u} Cat.{v, u}} (τ : StrictTwoNatTrans F G)
    {C D : Cat.{v, u}} {K₁ K₂ : C ⟶ D} (α : K₁ ⟶ K₂) :
    Functor.whiskerRight (F.map₂ α).toNatTrans (τ.app D).toFunctor ≫
        eqToHom (congrArg Cat.Hom.toFunctor (τ.naturality K₂)) =
      eqToHom (congrArg Cat.Hom.toFunctor (τ.naturality K₁)) ≫
        Functor.whiskerLeft (τ.app C).toFunctor (G.map₂ α).toNatTrans :=
  NatTrans.ext (funext fun X ↦ (congrArg (_ ≫ ·) (CategoryTheory.eqToHom_app _ X)).trans
    ((τ.twoNatural_app α X).trans (congrArg (· ≫ _) (CategoryTheory.eqToHom_app _ X)).symm))

/-- Strict 2-monad on `Cat.{v, u}`: strict 2-functor with strict 2-natural `η` and `μ`. -/
structure CatTwoMonad where
  /-- Underlying strict 2-functor on `Cat.{v, u}`. -/
  toStrictPseudofunctor : StrictPseudofunctor Cat.{v, u} Cat.{v, u}
  /-- Strict 2-natural unit `Id ⟶ F`. -/
  η : StrictTwoNatTrans (StrictPseudofunctor.id Cat.{v, u}) toStrictPseudofunctor
  /-- Strict 2-natural multiplication `F ∘ F ⟶ F`. -/
  μ : StrictTwoNatTrans (toStrictPseudofunctor.comp toStrictPseudofunctor) toStrictPseudofunctor
  /-- Associativity of the 2-monad multiplication. -/
  assoc (C : Cat.{v, u}) : toStrictPseudofunctor.map (μ.app C) ≫ μ.app C =
    μ.app (toStrictPseudofunctor.obj C) ≫ μ.app C := by cat_disch
  /-- Left unitality of the 2-monad. -/
  left_unit (C : Cat.{v, u}) :
    η.app (toStrictPseudofunctor.obj C) ≫ μ.app C = 𝟙 (toStrictPseudofunctor.obj C) := by cat_disch
  /-- Right unitality of the 2-monad. -/
  right_unit (C : Cat.{v, u}) :
    toStrictPseudofunctor.map (η.app C) ≫ μ.app C = 𝟙 (toStrictPseudofunctor.obj C) := by cat_disch

/-- Underlying 1-category monad on `Cat.{v, u}` obtained from a `CatTwoMonad`. -/
@[expose] def CatTwoMonad.toMonad (M : CatTwoMonad.{v, u}) : Monad Cat.{v, u} where
  toFunctor := M.toStrictPseudofunctor.toFunctor; η := M.η.toNatTrans; μ := M.μ.toNatTrans
  assoc := M.assoc; left_unit := M.left_unit; right_unit := M.right_unit

/-- Transport of an internal monad in `Cat.{v, u}` along a `CatTwoMonad`. -/
@[expose, instance_reducible]
def CatTwoMonad.mapInternalMonad (M : CatTwoMonad.{v, u}) {C : Cat.{v, u}} (t : C ⟶ C)
    [Bicategory.Monad t] : Bicategory.Monad (M.toStrictPseudofunctor.map t) :=
  M.toStrictPseudofunctor.toPseudofunctor.mapMonad t

private structure WalkingArrow : Type u where toBool : Bool
private instance instCategoryWalkingArrow : Category.{v} WalkingArrow.{u} where
  Hom a b := ULift.{v} (PLift (a.toBool ≤ b.toBool))
  id _ := ⟨⟨le_rfl⟩⟩; comp f g := ⟨⟨le_trans f.down.down g.down.down⟩⟩
private abbrev walkingZero : WalkingArrow.{u} := ⟨false⟩
private abbrev walkingOne : WalkingArrow.{u} := ⟨true⟩
private lemma waHom_eq {a b : WalkingArrow.{u}} (u v : a ⟶ b) : u = v := by
  rcases u with ⟨⟨_⟩⟩; rcases v with ⟨⟨_⟩⟩; rfl

private def αHatMapAux {C D : Type u} [Category.{v} C] [Category.{v} D]
    {K₁ K₂ : C ⥤ D} (α : K₁ ⟶ K₂) {c₁ c₂ : C} : ∀ (b₁ b₂ : Bool), (c₁ ⟶ c₂) → b₁ ≤ b₂ →
      (cond b₁ (K₂.obj c₁) (K₁.obj c₁) ⟶ cond b₂ (K₂.obj c₂) (K₁.obj c₂))
  | false, false, f, _ => K₁.map f | false, true, f, _ => K₁.map f ≫ α.app c₂
  | true, false, _, h => absurd h (by decide) | true, true, f, _ => K₂.map f

private lemma αHatMapAux_comp {C D : Type u} [Category.{v} C] [Category.{v} D]
    {K₁ K₂ : C ⥤ D} (α : K₁ ⟶ K₂) {c₁ c₂ c₃ : C} {f : c₁ ⟶ c₂} {g : c₂ ⟶ c₃} :
    ∀ {b₁ b₂ b₃ : Bool} (h₁₂ : b₁ ≤ b₂) (h₂₃ : b₂ ≤ b₃),
      αHatMapAux α b₁ b₃ (f ≫ g) (le_trans h₁₂ h₂₃) =
        αHatMapAux α b₁ b₂ f h₁₂ ≫ αHatMapAux α b₂ b₃ g h₂₃
  | false, false, false, _, _ => K₁.map_comp f g | false, false, true, _, _ => by simp [αHatMapAux]
  | false, true, true, _, _ => by simp [αHatMapAux] | true, true, true, _, _ => K₂.map_comp f g
  | true, false, _, h, _ => absurd h (by decide) | _, true, false, _, h => absurd h (by decide)

private lemma functor_map_heq {A B : Type*} [Category* A] [Category* B] (H : A ⥤ B)
    {a a' b b' : A} (ha : a = a') (hb : b = b') {f : a ⟶ b} {g : a' ⟶ b'} (h : f ≍ g) :
    H.map f ≍ H.map g := by subst ha; subst hb; subst h; rfl

private lemma heq_of_strictPseudofunctor_whiskerLeft
    (F : StrictPseudofunctor Cat.{v, u} Cat.{v, u}) {a b c : Cat.{v, u}} (f : a ⟶ b)
    {g g' : b ⟶ c} (η : g ⟶ g') {fg fg' : a ⟶ c} (h : f ≫ g = fg) (h' : f ≫ g' = fg')
    (x : F.obj a) :
    (F.map₂ (eqToHom h.symm ≫ f ◁ η ≫ eqToHom h')).toNatTrans.app x ≍
      (F.map₂ η).toNatTrans.app ((F.map f).toFunctor.obj x) := by
  have h1 : F.map₂ (eqToHom h.symm ≫ f ◁ η ≫ eqToHom h') = eqToHom (by rw [← h, F.map_comp]) ≫
      F.map f ◁ F.map₂ η ≫ eqToHom (by rw [← h', F.map_comp]) := by
    simp only [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_eqToHom, F.map₂_whisker_left,
      StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc,
      eqToHom_trans, eqToHom_trans_assoc]
  rw [congrArg (fun μ ↦ μ.toNatTrans.app x) h1]; simp [Cat.Hom₂.eqToHom_toNatTrans]

private lemma heq_of_strictPseudofunctor_whiskerRight
    (F : StrictPseudofunctor Cat.{v, u} Cat.{v, u}) {a b c : Cat.{v, u}} {f f' : a ⟶ b}
    (η : f ⟶ f') (g : b ⟶ c) {fg fg' : a ⟶ c} (h : f ≫ g = fg) (h' : f' ≫ g = fg')
    (x : F.obj a) :
    (F.map₂ (eqToHom h.symm ≫ η ▷ g ≫ eqToHom h')).toNatTrans.app x ≍
      (F.map g).toFunctor.map ((F.map₂ η).toNatTrans.app x) := by
  have h1 : F.map₂ (eqToHom h.symm ≫ η ▷ g ≫ eqToHom h') = eqToHom (by rw [← h, F.map_comp]) ≫
      F.map₂ η ▷ F.map g ≫ eqToHom (by rw [← h', F.map_comp]) := by
    simp only [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_eqToHom, F.map₂_whisker_right,
      StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv, Category.assoc,
      eqToHom_trans, eqToHom_trans_assoc]
  rw [congrArg (fun μ ↦ μ.toNatTrans.app x) h1]; simp [Cat.Hom₂.eqToHom_toNatTrans]

private lemma natTrans_map_heq {F G : StrictPseudofunctor Cat.{v, u} Cat.{v, u}}
    (τ : F.toFunctor ⟶ G.toFunctor) {C D : Cat.{v, u}} (K : C ⟶ D) {x y : F.obj C} (f : x ⟶ y) :
    (G.map K).toFunctor.map ((τ.app C).toFunctor.map f) ≍
      (τ.app D).toFunctor.map ((F.map K).toFunctor.map f) :=
  Functor.hcongr_hom (congrArg Cat.Hom.toFunctor (τ.naturality K).symm) f

private lemma strictPseudofunctor_obj_comp (H : StrictPseudofunctor Cat.{v, u} Cat.{v, u})
    {A B E : Cat.{v, u}} (f : A ⟶ B) (g : B ⟶ E) (x : H.obj A) :
    (H.map g).toFunctor.obj ((H.map f).toFunctor.obj x) = (H.map (f ≫ g)).toFunctor.obj x :=
  catObjEq (H.map_comp f g).symm x

private lemma natTrans_obj_comm {F G : StrictPseudofunctor Cat.{v, u} Cat.{v, u}}
    (τ : F.toFunctor ⟶ G.toFunctor) {A B : Cat.{v, u}} (K : A ⟶ B) (x : F.obj A) :
    (τ.app B).toFunctor.obj ((F.map K).toFunctor.obj x) =
      (G.map K).toFunctor.obj ((τ.app A).toFunctor.obj x) := catObjEq (τ.naturality K) x

/-- Power's unicity theorem for 2-natural transformations on `Cat` (Power 2009, §3.4; Lemma
`lemma:unicity`): every 1-natural transformation `τ : F.toFunctor ⟶ G.toFunctor` between strict
2-functors on `Cat.{v, u}` is automatically 2-natural. -/
theorem natTrans_twoNatural_of_strictPseudofunctor
    (F G : StrictPseudofunctor Cat.{v, u} Cat.{v, u}) (τ : F.toFunctor ⟶ G.toFunctor)
    {C D : Cat.{v, u}} {K₁ K₂ : C ⟶ D} (α : K₁ ⟶ K₂) :
    F.map₂ α ▷ τ.app D ≫ eqToHom (τ.naturality K₂) =
      eqToHom (τ.naturality K₁) ≫ τ.app C ◁ G.map₂ α := by
  let CW : Cat.{v, u} := Cat.of (C × WalkingArrow.{u})
  let ι₀ : C ⟶ CW := { toFunctor := { obj := (·, walkingZero), map := (·, 𝟙 walkingZero) } }
  let ι₁ : C ⟶ CW := { toFunctor := { obj := (·, walkingOne), map := (·, 𝟙 walkingOne) } }
  let κ : ι₀ ⟶ ι₁ := NatTrans.toCatHom₂
    { app := fun c ↦ (𝟙 c, ⟨⟨Bool.false_le true⟩⟩),
      naturality := fun _ _ f ↦ Prod.ext (by change f ≫ 𝟙 _ = 𝟙 _ ≫ f; simp) (waHom_eq _ _) }
  let const₀ : CW ⟶ CW :=
    { toFunctor := { obj := fun p ↦ (p.1, walkingZero), map := fun f ↦ (f.1, 𝟙 walkingZero) } }
  let lam : const₀ ⟶ 𝟙 CW := NatTrans.toCatHom₂
    { app := fun p ↦ (𝟙 p.1, ⟨⟨Bool.false_le p.2.toBool⟩⟩),
      naturality := fun _ _ f ↦ Prod.ext (by change f.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.1; simp) (waHom_eq _ _) }
  let αHat : CW ⟶ D :=
    { toFunctor :=
        { obj := fun p ↦ cond p.2.toBool (K₂.toFunctor.obj p.1) (K₁.toFunctor.obj p.1)
          map := fun {p q} f ↦ αHatMapAux α.toNatTrans p.2.toBool q.2.toBool f.1 f.2.down.down
          map_id := fun ⟨c, ⟨b⟩⟩ ↦ match b with
            | false => K₁.toFunctor.map_id c | true => K₂.toFunctor.map_id c
          map_comp := fun f g ↦
            αHatMapAux_comp α.toNatTrans (f := f.1) (g := g.1) f.2.down.down g.2.down.down } }
  have hι₀_const : ι₀ ≫ const₀ = ι₀ :=
    Cat.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by simp; rfl)
  have hι₁_const : ι₁ ≫ const₀ = ι₀ :=
    Cat.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by simp; rfl)
  have hι₀_α : ι₀ ≫ αHat = K₁ := Cat.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
    erw [eqToHom_refl, eqToHom_refl]; simp [ι₀, αHat, αHatMapAux])
  have hι₁_α : ι₁ ≫ αHat = K₂ := Cat.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
    erw [eqToHom_refl, eqToHom_refl]; simp [ι₁, αHat, αHatMapAux])
  have waExt {A : Cat.{v, u}} {P Q : A ⟶ CW} {η₁ η₂ : P ⟶ Q}
      (h : ∀ a, (η₁.toNatTrans.app a).1 = (η₂.toNatTrans.app a).1) : η₁ = η₂ :=
    Cat.Hom₂.ext (NatTrans.ext (funext fun a ↦ Prod.ext (h a) (waHom_eq _ _)))
  have hκ_const : eqToHom hι₀_const.symm ≫ κ ▷ const₀ ≫ eqToHom hι₁_const = 𝟙 ι₀ :=
    waExt fun c ↦ by
      dsimp [ι₀, ι₁, κ, const₀]; simp only [NatTrans.toCatHom₂_toNatTrans, id_comp]
      change 𝟙 c ≫ 𝟙 c = 𝟙 c; simp
  have hι₀_lam : eqToHom hι₀_const.symm ≫ ι₀ ◁ lam ≫ eqToHom (Category.comp_id ι₀) = 𝟙 ι₀ :=
    waExt fun c ↦ by
      dsimp [ι₀, lam]; simp only [NatTrans.toCatHom₂_toNatTrans, id_comp]
      change 𝟙 c ≫ 𝟙 c = 𝟙 c; simp
  have hι₁_lam : eqToHom hι₁_const.symm ≫ ι₁ ◁ lam ≫ eqToHom (Category.comp_id ι₁) = κ :=
    waExt fun c ↦ by
      dsimp [ι₀, ι₁, lam, κ]; simp only [NatTrans.toCatHom₂_toNatTrans, id_comp]
      change 𝟙 c ≫ 𝟙 c = 𝟙 c; simp
  have hκ_α : eqToHom hι₀_α.symm ≫ κ ▷ αHat ≫ eqToHom hι₁_α = α :=
    Cat.Hom₂.ext (NatTrans.ext (funext fun c ↦ by
      erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.eqToHom_app,
        Cat.eqToHom_app, eqToHom_refl, eqToHom_refl]; dsimp [ι₀, ι₁, κ, αHat, αHatMapAux]
      simp only [NatTrans.toCatHom₂_toNatTrans, Category.comp_id]
      erw [K₁.toFunctor.map_id, Category.id_comp, Category.id_comp]))
  refine Cat.Hom₂.ext (NatTrans.ext (funext fun X ↦ ?_))
  change (τ.app D).toFunctor.map ((F.map₂ α).toNatTrans.app X) ≫
      (eqToHom (τ.naturality K₂)).toNatTrans.app X =
    (eqToHom (τ.naturality K₁)).toNatTrans.app X ≫
      (G.map₂ α).toNatTrans.app ((τ.app C).toFunctor.obj X)
  rw [Cat.eqToHom_app _ _ (τ.naturality K₂) X, Cat.eqToHom_app _ _ (τ.naturality K₁) X]
  erw [comp_eqToHom_iff, Category.assoc]
  refine (conj_eqToHom_iff_heq _ _ (natTrans_obj_comm τ K₁ X) (natTrans_obj_comm τ K₂ X)).mpr ?_
  let u := (F.map₂ κ).toNatTrans.app X; let τX : G.obj C := (τ.app C).toFunctor.obj X
  have hobj₀ := natTrans_obj_comm τ ι₀ X; have hobj₁ := natTrans_obj_comm τ ι₁ X
  have hc (ι : C ⟶ CW) (hι : ι ≫ const₀ = ι₀) :
      (G.map const₀).toFunctor.obj ((τ.app CW).toFunctor.obj ((F.map ι).toFunctor.obj X)) =
        (τ.app CW).toFunctor.obj ((F.map ι₀).toFunctor.obj X) := by
    rw [← natTrans_obj_comm τ const₀, strictPseudofunctor_obj_comp, hι]
  have hi₀ := catObjEq (G.map_id CW) ((τ.app CW).toFunctor.obj ((F.map ι₀).toFunctor.obj X))
  have hi₁ := catObjEq (G.map_id CW) ((τ.app CW).toFunctor.obj ((F.map ι₁).toFunctor.obj X))
  have ht₁ : (G.map const₀).toFunctor.map ((τ.app CW).toFunctor.map u) ≍
      𝟙 ((G.map ι₀).toFunctor.obj τX) := by
    have hb := (heq_of_strictPseudofunctor_whiskerRight F κ const₀ hι₀_const hι₁_const X).symm
    rw [hκ_const, F.map₂_id] at hb
    refine (natTrans_map_heq τ const₀ u).trans ((functor_map_heq (τ.app CW).toFunctor
        ((strictPseudofunctor_obj_comp F ι₀ const₀ X).trans (by rw [hι₀_const]))
        ((strictPseudofunctor_obj_comp F ι₁ const₀ X).trans (by rw [hι₁_const]))
        (hb.trans (by dsimp [Cat.Hom₂.id_app]; rfl))).trans ?_)
    erw [(τ.app CW).toFunctor.map_id]; rw [hobj₀]; rfl
  have ht₂ : (G.map₂ lam).toNatTrans.app ((τ.app CW).toFunctor.obj ((F.map ι₁).toFunctor.obj X)) ≍
      (G.map₂ κ).toNatTrans.app τX := by
    have hb := heq_of_strictPseudofunctor_whiskerLeft G ι₁ lam hι₁_const (Category.comp_id ι₁) τX
    rw [hι₁_lam] at hb; rw [hobj₁]; exact hb.symm
  have ht₃ : (G.map₂ lam).toNatTrans.app ((τ.app CW).toFunctor.obj ((F.map ι₀).toFunctor.obj X)) ≍
      𝟙 ((τ.app CW).toFunctor.obj ((F.map ι₀).toFunctor.obj X)) := by
    have hb := heq_of_strictPseudofunctor_whiskerLeft G ι₀ lam hι₀_const (Category.comp_id ι₀) τX
    rw [hι₀_lam, G.map₂_id] at hb; erw [hobj₀]; exact hb.symm
  have hκ_eq : (τ.app CW).toFunctor.map u ≍ (G.map₂ κ).toNatTrans.app τX := by
    have hlhs := heq_comp ((hc ι₀ hι₀_const).trans hobj₀) ((hc ι₁ hι₁_const).trans hobj₀)
      (hi₁.trans hobj₁) ht₁ ht₂
    erw [Category.id_comp] at hlhs
    have hrhs := heq_comp (hc ι₀ hι₀_const) hi₀ hi₁ ht₃
      (Functor.hcongr_hom (congrArg Cat.Hom.toFunctor (G.map_id CW)) ((τ.app CW).toFunctor.map u))
    erw [Functor.id_map, Category.id_comp] at hrhs
    rw [(G.map₂ lam).toNatTrans.naturality ((τ.app CW).toFunctor.map u)] at hlhs
    exact hrhs.symm.trans hlhs
  have hF := heq_of_strictPseudofunctor_whiskerRight F κ αHat hι₀_α hι₁_α X
  have hG := heq_of_strictPseudofunctor_whiskerRight G κ αHat hι₀_α hι₁_α τX
  rw [hκ_α] at hF hG
  exact (functor_map_heq (τ.app D).toFunctor
      ((strictPseudofunctor_obj_comp F ι₀ αHat X).trans (by rw [hι₀_α])).symm
      ((strictPseudofunctor_obj_comp F ι₁ αHat X).trans (by rw [hι₁_α])).symm hF).trans
    ((natTrans_map_heq τ αHat u).symm.trans
      ((functor_map_heq (G.map αHat).toFunctor hobj₀ hobj₁ hκ_eq).trans hG.symm))

/-- Every 1-natural transformation between strict 2-functors on `Cat.{v, u}` upgrades
canonically to a `StrictTwoNatTrans`. -/
@[expose] def StrictTwoNatTrans.ofNatTrans {F G : StrictPseudofunctor Cat.{v, u} Cat.{v, u}}
    (τ : F.toFunctor ⟶ G.toFunctor) : StrictTwoNatTrans F G :=
  ⟨τ, natTrans_twoNatural_of_strictPseudofunctor F G τ⟩

/-- Unicity of 2-monads on `Cat` (Lemma `lemma:unicity`, Power 2009 §3.4): any strict 2-functor
`F` on `Cat.{v, u}` whose underlying 1-functor carries a `Monad Cat.{v, u}` forms a
`CatTwoMonad`. -/
@[expose]
def catTwoMonadOfMonad (F : StrictPseudofunctor Cat.{v, u} Cat.{v, u}) (M : Monad Cat.{v, u})
    (hM : (M : Cat.{v, u} ⥤ Cat.{v, u}) = F.toFunctor) : CatTwoMonad.{v, u} :=
  match M, hM with
  | ⟨_, η, μ, hassoc, hleft, hright⟩, rfl =>
    ⟨F, StrictTwoNatTrans.ofNatTrans η, StrictTwoNatTrans.ofNatTrans μ, hassoc, hleft, hright⟩

/-- Forgetting the 2-naturality witnesses from `catTwoMonadOfMonad F M hM` recovers `M`. -/
theorem catTwoMonadOfMonad_toMonad (F : StrictPseudofunctor Cat.{v, u} Cat.{v, u})
    (M : Monad Cat.{v, u}) (hM : (M : Cat.{v, u} ⥤ Cat.{v, u}) = F.toFunctor) :
    (catTwoMonadOfMonad F M hM).toMonad = M := by
  rcases M with ⟨T, η, μ, hassoc, hleft, hright⟩; change T = F.toFunctor at hM; subst hM; rfl

end CatTwoMonadUnicity

/-! ### Part 2: Appendix C Definition 2324 Erratum & Orthogonal Repair -/

section NaiveFactorizationErratum

/-- Literal translation of Appendix C Definition 2324 (`arXiv:2504.19389v2`): factorization
existence, isomorphism containment, and multiplicativity, without orthogonality. -/
def NaiveFactorizationSystem {C : Type*} [Category* C] (L R : MorphismProperty C) : Prop :=
  L.HasFactorization R ∧ MorphismProperty.isomorphisms C ≤ L ∧
    MorphismProperty.isomorphisms C ≤ R ∧ L.IsMultiplicative ∧ R.IsMultiplicative

/-- Characterization of `NaiveFactorizationSystem`. -/
@[simp] theorem naiveFactorizationSystem_iff {C : Type*} [Category* C] (L R : MorphismProperty C) :
    NaiveFactorizationSystem L R ↔ L.HasFactorization R ∧ MorphismProperty.isomorphisms C ≤ L ∧
      MorphismProperty.isomorphisms C ≤ R ∧ L.IsMultiplicative ∧ R.IsMultiplicative := Iff.rfl

/-- Counterexample to Proposition 2360 under Definition 2324: on `Type 0`, `(⊤, ⊤)` satisfies
`NaiveFactorizationSystem`, yet `HasUniqueLiftingProperty` fails for `Empty.elim : Empty ⟶ PUnit`
against itself (and `(⊤, ⊤)` is not an orthogonal factorization system). -/
theorem naiveFactorizationSystem_top_not_orthogonal :
    NaiveFactorizationSystem (⊤ : MorphismProperty (Type 0)) ⊤ ∧
      (∃ (A B X Y : Type 0) (i : A ⟶ B) (p : X ⟶ Y),
        (⊤ : MorphismProperty (Type 0)) i ∧ (⊤ : MorphismProperty (Type 0)) p ∧
          ¬ HasUniqueLiftingProperty i p) ∧
      ¬ MorphismProperty.IsOrthogonalFactorization (⊤ : MorphismProperty (Type 0)) ⊤ := by
  have hfac : (⊤ : MorphismProperty (Type 0)).HasFactorization ⊤ :=
    ⟨fun {X Y} f ↦ ⟨{ Z := Y, i := f, p := 𝟙 Y, hi := trivial, hp := trivial }⟩⟩
  refine ⟨⟨hfac, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, inferInstance, inferInstance⟩,
    ?_, MorphismProperty.not_isOrthogonalFactorization_top_self_type⟩
  let i : Empty ⟶ PUnit := TypeCat.ofHom Empty.elim
  refine ⟨Empty, PUnit, Empty, PUnit, i, i, trivial, trivial, fun _ ↦ ?_⟩
  have sq : CommSq (𝟙 Empty) i i (𝟙 PUnit) := ⟨by ext ⟨⟩⟩; exact Empty.elim (sq.lift PUnit.unit)

/-- Sharp repair of Definition 2324 and Proposition 2360: `IsOrthogonalFactorization L R` holds
iff `NaiveFactorizationSystem L R` holds and every `i ∈ L` has `HasUniqueLiftingProperty` against
every `p ∈ R`. -/
theorem isOrthogonalFactorization_iff_naiveFactorizationSystem
    {C : Type*} [Category* C] (L R : MorphismProperty C) :
    MorphismProperty.IsOrthogonalFactorization L R ↔ NaiveFactorizationSystem L R ∧
      ∀ ⦃A B X Y : C⦄ (i : A ⟶ B) (p : X ⟶ Y), L i → R p → HasUniqueLiftingProperty i p :=
  ⟨fun h ↦ ⟨⟨h.toIsWeakFactorizationSystem.hasFactorization,
      MorphismProperty.IsOrthogonalFactorization.isomorphisms_le_left L R,
      MorphismProperty.IsOrthogonalFactorization.isomorphisms_le_right L R,
      MorphismProperty.IsOrthogonalFactorization.isMultiplicative_left L R,
      MorphismProperty.IsOrthogonalFactorization.isMultiplicative_right L R⟩,
      fun {_ _ _ _} i p hi hp ↦ h.hasUniqueLiftingProperty i p hi hp⟩,
    fun ⟨⟨hfac, hiso₁, hiso₂, hm₁, hm₂⟩, hlift⟩ ↦ by
      have := hfac; have := hm₁; have := hm₂
      exact MorphismProperty.IsOrthogonalFactorization.of_isomorphisms_le L R hiso₁ hiso₂
        fun {_ _ _ _} i p hi hp ↦ hlift i p hi hp⟩

end NaiveFactorizationErratum

/-! ### Part 3: Functor-Category and Monad Factorization (Props 2366–2405, Lemma 2426) -/

section MonadFactorization

/-- Preservation of morphism properties by a functor `F : C ⥤ D`. -/
@[expose]
def PreservesMorphismProperty {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (W₁ : MorphismProperty C) (W₂ : MorphismProperty D) (F : C ⥤ D) : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W₁ f → W₂ (F.map f)

/-- Unfolding characterization of `PreservesMorphismProperty`. -/
@[simp] theorem preservesMorphismProperty_iff {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] (W₁ : MorphismProperty C) (W₂ : MorphismProperty D)
    (F : C ⥤ D) :
    PreservesMorphismProperty W₁ W₂ F ↔ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W₁ f → W₂ (F.map f) :=
  Iff.rfl

/-- Preservation of a factorization pair `(L, R)` by an endofunctor `F : C ⥤ C`. -/
@[expose] def PreservesFactorizationSystem {C : Type u} [Category.{v} C]
    (L R : MorphismProperty C) (F : C ⥤ C) : Prop :=
  PreservesMorphismProperty L L F ∧ PreservesMorphismProperty R R F

/-- Unfolding characterization of `PreservesFactorizationSystem`. -/
@[simp] theorem preservesFactorizationSystem_iff {C : Type u} [Category.{v} C]
    (L R : MorphismProperty C) (F : C ⥤ C) : PreservesFactorizationSystem L R F ↔
      PreservesMorphismProperty L L F ∧ PreservesMorphismProperty R R F := Iff.rfl

/-- Proposition 2366: componentwise `(L, R)`-factorization of `α : F ⟶ G` in `D ⥤ C`. -/
noncomputable def factorizeNatTrans {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (L R : MorphismProperty C) [MorphismProperty.IsOrthogonalFactorization L R]
    {F G : D ⥤ C} (α : F ⟶ G) :
    MorphismProperty.MapFactorizationData (L.functorCategory D) (R.functorCategory D) α :=
  MorphismProperty.factorizationData (L.functorCategory D) (R.functorCategory D) α

/-- Proposition 2399: `(L.functorCategory D, R.functorCategory D)` is orthogonal on `D ⥤ C`. -/
theorem functorCategory_isOrthogonalFactorization {C : Type u} [Category.{v} C]
    (L R : MorphismProperty C) [MorphismProperty.IsOrthogonalFactorization L R]
    (D : Type u') [Category.{v'} D] :
    MorphismProperty.IsOrthogonalFactorization (L.functorCategory D) (R.functorCategory D) :=
  inferInstance

/-- Horizontal composition preservation for `L`. -/
theorem natTrans_hcomp_mem_left {C : Type u} [Category.{v} C]
    {L R : MorphismProperty C} [MorphismProperty.IsOrthogonalFactorization L R]
    {F G H I : C ⥤ C} {α : F ⟶ G} {β : H ⟶ I} (hα : ∀ c, L (α.app c)) (hβ : ∀ c, L (β.app c))
    (hHI : PreservesMorphismProperty L L H ∨ PreservesMorphismProperty L L I) (c : C) :
    L ((α ◫ β).app c) := by
  have := MorphismProperty.IsOrthogonalFactorization.isMultiplicative_left L R
  rw [NatTrans.hcomp_app]
  rcases hHI with hH | hI
  · rw [← β.naturality (α.app c)]; exact L.comp_mem _ _ (hH (α.app c) (hα c)) (hβ (G.obj c))
  · exact L.comp_mem _ _ (hβ (F.obj c)) (hI (α.app c) (hα c))

/-- Proposition 2405: `α ◫ α` has components in `L` when `α` does and `F` or `G` preserves `L`. -/
theorem natTrans_hcomp_self_mem_left {C : Type u} [Category.{v} C]
    {L R : MorphismProperty C} [MorphismProperty.IsOrthogonalFactorization L R]
    {F G : C ⥤ C} {α : F ⟶ G} (hα : ∀ c, L (α.app c))
    (hFG : PreservesMorphismProperty L L F ∨ PreservesMorphismProperty L L G) (c : C) :
    L ((α ◫ α).app c) := natTrans_hcomp_mem_left (R := R) hα hα hFG c

/-- Variant of Proposition 2405 assuming one of `F` or `G` preserves `(L, R)`. -/
theorem natTrans_hcomp_self_mem_left_of_preservesFactorization {C : Type u} [Category.{v} C]
    {L R : MorphismProperty C} [MorphismProperty.IsOrthogonalFactorization L R]
    {F G : C ⥤ C} {α : F ⟶ G} (hα : ∀ c, L (α.app c))
    (hFG : PreservesFactorizationSystem L R F ∨ PreservesFactorizationSystem L R G) (c : C) :
    L ((α ◫ α).app c) := natTrans_hcomp_self_mem_left (R := R) hα (hFG.imp And.left And.left) c

section MonadFactorizationData

variable {C : Type u} [Category.{v} C] (L R : MorphismProperty C)
  [MorphismProperty.IsOrthogonalFactorization L R] (T S : Monad C) (α : T ⟶ S)

/-- Intermediate endofunctor `R_F : C ⥤ C` factoring `α.toNatTrans`. -/
@[expose]
noncomputable def factoredMonadFunctor : C ⥤ C := (factorizeNatTrans L R α.toNatTrans).Z

/-- Left natural transformation `υ : T ⟶ R_F` in the factorization of `α`. -/
@[expose]
noncomputable def factoredMonadUnitTrans : (T : C ⥤ C) ⟶ factoredMonadFunctor L R T S α :=
  (factorizeNatTrans L R α.toNatTrans).i

/-- Right natural transformation `π : R_F ⟶ S` in the factorization of `α`. -/
@[expose]
noncomputable def factoredMonadProjTrans : factoredMonadFunctor L R T S α ⟶ (S : C ⥤ C) :=
  (factorizeNatTrans L R α.toNatTrans).p

/-- Factorization identity `factoredMonadUnitTrans ≫ factoredMonadProjTrans = α.toNatTrans`. -/
@[reassoc (attr := simp)] theorem factoredMonadUnitTrans_comp_projTrans :
    factoredMonadUnitTrans L R T S α ≫ factoredMonadProjTrans L R T S α = α.toNatTrans :=
  (factorizeNatTrans L R α.toNatTrans).fac

/-- Every component of `factoredMonadUnitTrans` lies in `L`. -/
theorem factoredMonadUnitTrans_mem_left (c : C) : L ((factoredMonadUnitTrans L R T S α).app c) :=
  (factorizeNatTrans L R α.toNatTrans).hi c

/-- Every component of `factoredMonadProjTrans` lies in `R`. -/
theorem factoredMonadProjTrans_mem_right (c : C) : R ((factoredMonadProjTrans L R T S α).app c) :=
  (factorizeNatTrans L R α.toNatTrans).hp c

/-- Unit natural transformation `η_R : 𝟭 C ⟶ R_F` of the factored monad. -/
@[expose]
noncomputable def factoredMonadEta : 𝟭 C ⟶ factoredMonadFunctor L R T S α :=
  T.η ≫ factoredMonadUnitTrans L R T S α

/-- Unique lifting of `υ ◫ υ` against `π` in `C ⥤ C` when `T` preserves `L`. -/
theorem factoredMonad_hcomp_mem_left (hT : PreservesMorphismProperty L L (T : C ⥤ C)) :
    HasUniqueLiftingProperty (factoredMonadUnitTrans L R T S α ◫ factoredMonadUnitTrans L R T S α)
      (factoredMonadProjTrans L R T S α) :=
  MorphismProperty.IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem
    (W₁ := L.functorCategory C) (W₂ := R.functorCategory C) _ _
    (fun c ↦ natTrans_hcomp_self_mem_left (R := R)
      (factoredMonadUnitTrans_mem_left L R T S α) (Or.inl hT) c)
    (fun c ↦ factoredMonadProjTrans_mem_right L R T S α c)

/-- Commutative lifting square defining the multiplication of `factoredMonad`. -/
theorem factoredMonad_muSq :
    CommSq (T.μ ≫ factoredMonadUnitTrans L R T S α)
      (factoredMonadUnitTrans L R T S α ◫ factoredMonadUnitTrans L R T S α)
      (factoredMonadProjTrans L R T S α)
      ((factoredMonadProjTrans L R T S α ◫ factoredMonadProjTrans L R T S α) ≫ S.μ) := by
  have hfac := factoredMonadUnitTrans_comp_projTrans L R T S α
  refine ⟨NatTrans.ext (funext fun X ↦ ?_)⟩
  simp only [NatTrans.comp_app, Category.assoc]
  rw [← NatTrans.comp_app, hfac, α.app_μ X, NatTrans.hcomp_app, α.toNatTrans.naturality,
    ← NatTrans.hcomp_app, ← hfac, NatTrans.exchange, NatTrans.comp_app, NatTrans.hcomp_app,
    Category.assoc]

/-- Multiplication `μ_R : R_F ⋙ R_F ⟶ R_F` by unique lifting of `υ ◫ υ` against `π`. -/
noncomputable def factoredMonadMu (hT : PreservesMorphismProperty L L (T : C ⥤ C)) :
    factoredMonadFunctor L R T S α ⋙ factoredMonadFunctor L R T S α ⟶
      factoredMonadFunctor L R T S α :=
  have := factoredMonad_hcomp_mem_left L R T S α hT; (factoredMonad_muSq L R T S α).lift

/-- Left lifting triangle `(υ ◫ υ) ≫ μ_R = T.μ ≫ υ` for `factoredMonadMu`. -/
theorem factoredMonadMu_left (hT : PreservesMorphismProperty L L (T : C ⥤ C)) :
    (factoredMonadUnitTrans L R T S α ◫ factoredMonadUnitTrans L R T S α) ≫
        factoredMonadMu L R T S α hT = T.μ ≫ factoredMonadUnitTrans L R T S α :=
  have := factoredMonad_hcomp_mem_left L R T S α hT; (factoredMonad_muSq L R T S α).fac_left

/-- Right lifting triangle `μ_R ≫ π = (π ◫ π) ≫ S.μ` for `factoredMonadMu`. -/
theorem factoredMonadMu_right (hT : PreservesMorphismProperty L L (T : C ⥤ C)) :
    factoredMonadMu L R T S α hT ≫ factoredMonadProjTrans L R T S α =
      (factoredMonadProjTrans L R T S α ◫ factoredMonadProjTrans L R T S α) ≫ S.μ :=
  have := factoredMonad_hcomp_mem_left L R T S α hT; (factoredMonad_muSq L R T S α).fac_right

/-- Componentwise left lifting identity `T(υ_X) ≫ υ_{R_F X} ≫ μ^R_X = μ^T_X ≫ υ_X`. -/
theorem factoredMonadMu_left_app (hT : PreservesMorphismProperty L L (T : C ⥤ C)) (X : C) :
    T.map ((factoredMonadUnitTrans L R T S α).app X) ≫
        (factoredMonadUnitTrans L R T S α).app ((factoredMonadFunctor L R T S α).obj X) ≫
          (factoredMonadMu L R T S α hT).app X =
      T.μ.app X ≫ (factoredMonadUnitTrans L R T S α).app X := by
  have hμL := congr_app (factoredMonadMu_left L R T S α hT) X
  simp only [NatTrans.comp_app, NatTrans.hcomp_app] at hμL
  rw [(factoredMonadUnitTrans L R T S α).naturality_assoc, ← Category.assoc]; exact hμL

/-- Componentwise right lifting identity `μ^R_X ≫ π_X = π_{R_F X} ≫ S(π_X) ≫ μ^S_X`. -/
theorem factoredMonadMu_right_app (hT : PreservesMorphismProperty L L (T : C ⥤ C)) (X : C) :
    (factoredMonadMu L R T S α hT).app X ≫ (factoredMonadProjTrans L R T S α).app X =
      (factoredMonadProjTrans L R T S α).app ((factoredMonadFunctor L R T S α).obj X) ≫
        S.map ((factoredMonadProjTrans L R T S α).app X) ≫ S.μ.app X := by
  simpa [NatTrans.comp_app, NatTrans.hcomp_app, Category.assoc] using
    congr_app (factoredMonadMu_right L R T S α hT) X

private lemma factoredMonadUnitTrans_uniqueLifting (X : C) :
    HasUniqueLiftingProperty ((factoredMonadUnitTrans L R T S α).app X)
      ((factoredMonadProjTrans L R T S α).app X) :=
  MorphismProperty.IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem _ _
    (factoredMonadUnitTrans_mem_left L R T S α X) (factoredMonadProjTrans_mem_right L R T S α X)

/-- Left unit law for the factored monad multiplication and unit. -/
theorem factoredMonad_left_unit (hT : PreservesMorphismProperty L L (T : C ⥤ C)) (X : C) :
    (factoredMonadEta L R T S α).app ((factoredMonadFunctor L R T S α).obj X) ≫
        (factoredMonadMu L R T S α hT).app X = 𝟙 ((factoredMonadFunctor L R T S α).obj X) := by
  let R_F := factoredMonadFunctor L R T S α; let υ := factoredMonadUnitTrans L R T S α
  let π := factoredMonadProjTrans L R T S α; let μR := factoredMonadMu L R T S α hT
  have := factoredMonadUnitTrans_uniqueLifting L R T S α X
  have hη : υ.app X ≫ T.η.app (R_F.obj X) = T.η.app (T.obj X) ≫ T.map (υ.app X) := by
    simpa using T.η.naturality (υ.app X)
  have hμR : μR.app X ≫ π.app X = π.app (R_F.obj X) ≫ S.map (π.app X) ≫ S.μ.app X :=
    factoredMonadMu_right_app L R T S α hT X
  refine HasUniqueLiftingProperty.lift_eq_of_fac
    (⟨rfl⟩ : CommSq (υ.app X) (υ.app X) (π.app X) (π.app X)) _ (𝟙 _) ?_ ?_
    (Category.comp_id _) (Category.id_comp _)
  · dsimp only [factoredMonadEta]; rw [NatTrans.comp_app, ← Category.assoc, ← Category.assoc, hη,
      Category.assoc, Category.assoc, factoredMonadMu_left_app L R T S α hT X, T.left_unit_assoc]
  · dsimp only [factoredMonadEta]
    rw [NatTrans.comp_app, Category.assoc, Category.assoc, hμR, ← Category.assoc (υ.app _),
      ← NatTrans.comp_app, factoredMonadUnitTrans_comp_projTrans, ← Category.assoc (T.η.app _),
      α.app_η, ← S.η.naturality_assoc (π.app X)]
    dsimp only [Functor.id_map]; simp [S.left_unit]

/-- Right unit law for the factored monad multiplication and unit. -/
theorem factoredMonad_right_unit (hT : PreservesMorphismProperty L L (T : C ⥤ C)) (X : C) :
    (factoredMonadFunctor L R T S α).map ((factoredMonadEta L R T S α).app X) ≫
        (factoredMonadMu L R T S α hT).app X = 𝟙 ((factoredMonadFunctor L R T S α).obj X) := by
  let R_F := factoredMonadFunctor L R T S α; let υ := factoredMonadUnitTrans L R T S α
  let π := factoredMonadProjTrans L R T S α; let μR := factoredMonadMu L R T S α hT
  have := factoredMonadUnitTrans_uniqueLifting L R T S α X
  have hμR : μR.app X ≫ π.app X = π.app (R_F.obj X) ≫ S.map (π.app X) ≫ S.μ.app X :=
    factoredMonadMu_right_app L R T S α hT X
  refine HasUniqueLiftingProperty.lift_eq_of_fac
    (⟨rfl⟩ : CommSq (υ.app X) (υ.app X) (π.app X) (π.app X)) _ (𝟙 _) ?_ ?_
    (Category.comp_id _) (Category.id_comp _)
  · dsimp only [factoredMonadEta]; rw [NatTrans.comp_app, ← Category.assoc, ← υ.naturality,
      T.map_comp, Category.assoc, Category.assoc, factoredMonadMu_left_app L R T S α hT X,
      T.right_unit_assoc]
  · dsimp only [factoredMonadEta]
    rw [NatTrans.comp_app, Category.assoc, hμR, π.naturality_assoc (T.η.app X ≫ υ.app X),
      ← S.map_comp_assoc, Category.assoc, ← NatTrans.comp_app,
      factoredMonadUnitTrans_comp_projTrans, α.app_η]
    simp [S.right_unit]

/-- Associativity law for `factoredMonadMu` via unique diagonal filling of the 3-fold cube. -/
theorem factoredMonad_assoc (hT : PreservesMorphismProperty L L (T : C ⥤ C)) (X : C) :
    (factoredMonadFunctor L R T S α).map ((factoredMonadMu L R T S α hT).app X) ≫
        (factoredMonadMu L R T S α hT).app X =
      (factoredMonadMu L R T S α hT).app ((factoredMonadFunctor L R T S α).obj X) ≫
        (factoredMonadMu L R T S α hT).app X := by
  let R_F := factoredMonadFunctor L R T S α; let υ := factoredMonadUnitTrans L R T S α
  let π := factoredMonadProjTrans L R T S α; let μR := factoredMonadMu L R T S α hT
  have hυ3 : L ((υ ◫ (υ ◫ υ)).app X) := by
    have := MorphismProperty.IsOrthogonalFactorization.isMultiplicative_left L R
    rw [NatTrans.hcomp_app, ← (υ ◫ υ).naturality _, NatTrans.hcomp_app, ← υ.naturality _]
    exact L.comp_mem _ _ (hT _ (hT _ (factoredMonadUnitTrans_mem_left L R T S α X)))
      (L.comp_mem _ _ (hT _ (factoredMonadUnitTrans_mem_left L R T S α _))
        (factoredMonadUnitTrans_mem_left L R T S α _))
  have : HasUniqueLiftingProperty ((υ ◫ (υ ◫ υ)).app X) (π.app X) :=
    MorphismProperty.IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem _ _
      hυ3 (factoredMonadProjTrans_mem_right L R T S α X)
  have hμL (Z : C) : (υ.app (T.obj Z) ≫ R_F.map (υ.app Z)) ≫ μR.app Z = T.μ.app Z ≫ υ.app Z := by
    simpa [NatTrans.comp_app, NatTrans.hcomp_app] using
      congr_app (factoredMonadMu_left L R T S α hT) Z
  have hμR (Z : C) : μR.app Z ≫ π.app Z = π.app (R_F.obj Z) ≫ S.map (π.app Z) ≫ S.μ.app Z :=
    factoredMonadMu_right_app L R T S α hT Z
  let top := T.map (T.μ.app X) ≫ T.μ.app X ≫ υ.app X
  let bot := (π ◫ (π ◫ π)).app X ≫ S.map (S.μ.app X) ≫ S.μ.app X
  have hl₁ : (υ ◫ (υ ◫ υ)).app X ≫ R_F.map (μR.app X) ≫ μR.app X = top := by
    have h0 : (υ ◫ (υ ◫ υ)).app X =
        T.map (υ.app (T.obj X) ≫ R_F.map (υ.app X)) ≫ υ.app ((R_F ⋙ R_F).obj X) := by
      simp only [NatTrans.hcomp_app, Functor.comp_obj, Functor.comp_map, T.map_comp,
        Category.assoc, ← υ.naturality]; rfl
    rw [← Category.assoc, h0]; simp only [Category.assoc]
    rw [← υ.naturality_assoc (μR.app X), ← T.map_comp_assoc, hμL X, T.map_comp, Category.assoc,
      ← Category.assoc (T.map (υ.app X)), υ.naturality, Category.assoc, ← Category.assoc (υ.app _)]
    exact congrArg (T.map (T.μ.app X) ≫ ·) (hμL X)
  have hr₁ : (R_F.map (μR.app X) ≫ μR.app X) ≫ π.app X = bot := by
    rw [Category.assoc, hμR X, π.naturality_assoc (μR.app X), ← S.map_comp_assoc, hμR X]
    simp only [bot, NatTrans.hcomp_app, Functor.comp_obj, Functor.comp_map, S.map_comp,
      Category.assoc]; rfl
  refine HasUniqueLiftingProperty.lift_eq_of_fac
    ⟨by rw [← hl₁, Category.assoc, hr₁]⟩ _ _ hl₁ hr₁ ?_ ?_
  · rw [NatTrans.hcomp_app, NatTrans.hcomp_app, Category.assoc,
      ← Category.assoc ((R_F ⋙ R_F).map _), μR.naturality (υ.app X), ← Category.assoc,
      ← Category.assoc, hμL (T.obj X), Category.assoc, Category.assoc,
      ← Category.assoc (υ.app (T.obj X)), hμL X, ← Category.assoc, ← T.assoc X, Category.assoc]
  · rw [Category.assoc, hμR X, ← Category.assoc, ← Category.assoc, hμR (R_F.obj X), Category.assoc,
      Category.assoc, Category.assoc, ← S.μ.naturality_assoc (π.app X), ← S.assoc X]
    simp only [bot, NatTrans.hcomp_app, Functor.comp_obj, Functor.comp_map, Category.assoc]; rfl

/-- Lemma 2426 (`lemma:monad_factorization`): the intermediate monad `R_F : Monad C` obtained by
factoring a monad morphism `α : T ⟶ S` across `(L, R)` when `T` preserves `L`. -/
@[expose]
noncomputable def factoredMonad (hT : PreservesMorphismProperty L L (T : C ⥤ C)) : Monad C where
  toFunctor := factoredMonadFunctor L R T S α; η := factoredMonadEta L R T S α
  μ := factoredMonadMu L R T S α hT; assoc := factoredMonad_assoc L R T S α hT
  left_unit := factoredMonad_left_unit L R T S α hT
  right_unit := factoredMonad_right_unit L R T S α hT

/-- The left monad morphism `υ : T ⟶ factoredMonad` in Lemma `lemma:monad_factorization`. -/
@[expose] noncomputable def factoredMonadUnit (hT : PreservesMorphismProperty L L (T : C ⥤ C)) :
    T ⟶ factoredMonad L R T S α hT where
  toNatTrans := factoredMonadUnitTrans L R T S α; app_η _ := rfl
  app_μ X := by simpa [factoredMonad, Category.assoc] using
    (factoredMonadMu_left_app L R T S α hT X).symm

/-- The right monad morphism `π : factoredMonad ⟶ S` in Lemma `lemma:monad_factorization`. -/
@[expose] noncomputable def factoredMonadProj (hT : PreservesMorphismProperty L L (T : C ⥤ C)) :
    factoredMonad L R T S α hT ⟶ S where
  toNatTrans := factoredMonadProjTrans L R T S α
  app_η X := by
    dsimp [factoredMonad, factoredMonadEta]
    rw [Category.assoc, ← NatTrans.comp_app, factoredMonadUnitTrans_comp_projTrans, α.app_η]
  app_μ X := by simpa [factoredMonad, Category.assoc] using factoredMonadMu_right_app L R T S α hT X

/-- Composition of `factoredMonadUnit` and `factoredMonadProj` recovers `α : T ⟶ S`. -/
@[simp] theorem factoredMonad_comp (hT : PreservesMorphismProperty L L (T : C ⥤ C)) :
    factoredMonadUnit L R T S α hT ≫ factoredMonadProj L R T S α hT = α :=
  MonadHom.ext (congrArg NatTrans.app (factoredMonadUnitTrans_comp_projTrans L R T S α))

/-- Every component of `factoredMonadUnit` lies in `L`. -/
theorem factoredMonadUnit_mem_left (hT : PreservesMorphismProperty L L (T : C ⥤ C)) (X : C) :
    L ((factoredMonadUnit L R T S α hT).app X) := factoredMonadUnitTrans_mem_left L R T S α X

/-- Every component of `factoredMonadProj` lies in `R`. -/
theorem factoredMonadProj_mem_right (hT : PreservesMorphismProperty L L (T : C ⥤ C)) (X : C) :
    R ((factoredMonadProj L R T S α hT).app X) := factoredMonadProjTrans_mem_right L R T S α X

end MonadFactorizationData

end MonadFactorization

/-! ### Part 4: The `(bo, ff)` Orthogonal Factorization System on `Cat` (Prop 1490) -/

section BoffFactorization

/-- Morphism property on `Cat.{v, u}` of functors that are bijective on objects. -/
@[expose] def bijectiveOnObjects : MorphismProperty Cat.{v, u} :=
  fun _ _ F ↦ Function.Bijective F.toFunctor.obj

/-- Morphism property on `Cat.{v, u}` of fully faithful functors. -/
@[expose] def fullyFaithful : MorphismProperty Cat.{v, u} :=
  fun _ _ F ↦ F.toFunctor.Full ∧ F.toFunctor.Faithful

/-- Characterization of `bijectiveOnObjects`. -/
@[simp] theorem bijectiveOnObjects_iff {C D : Cat.{v, u}} (F : C ⟶ D) :
    bijectiveOnObjects F ↔ Function.Bijective F.toFunctor.obj := Iff.rfl

/-- Characterization of `fullyFaithful`. -/
@[simp] theorem fullyFaithful_iff {C D : Cat.{v, u}} (F : C ⟶ D) :
    fullyFaithful F ↔ F.toFunctor.Full ∧ F.toFunctor.Faithful := Iff.rfl

instance instIsMultiplicativeBijectiveOnObjects :
    (bijectiveOnObjects.{v, u}).IsMultiplicative where
  id_mem _ := Function.bijective_id
  comp_mem F G hF hG := Function.Bijective.comp (g := G.toFunctor.obj) (f := F.toFunctor.obj) hG hF

instance instIsMultiplicativeFullyFaithful : (fullyFaithful.{v, u}).IsMultiplicative where
  id_mem C := ⟨inferInstanceAs (𝟭 C).Full, inferInstanceAs (𝟭 C).Faithful⟩
  comp_mem F G hF hG :=
    ⟨have := hF.1; have := hG.1; inferInstanceAs (F.toFunctor ⋙ G.toFunctor).Full,
     have := hF.2; have := hG.2; inferInstanceAs (F.toFunctor ⋙ G.toFunctor).Faithful⟩

/-- Every isomorphism in `Cat.{v, u}` is bijective on objects. -/
theorem isomorphisms_le_bijectiveOnObjects :
    MorphismProperty.isomorphisms Cat.{v, u} ≤ bijectiveOnObjects.{v, u} := by
  intro C D F (hF : IsIso F)
  refine ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ⟨(inv F).toFunctor.obj y, catObjEq (IsIso.inv_hom_id F) y⟩⟩
  have hid := catObjEq (IsIso.hom_inv_id F)
  exact (hid x₁).symm.trans ((congrArg (inv F).toFunctor.obj hx).trans (hid x₂))

/-- Every isomorphism in `Cat.{v, u}` is fully faithful. -/
theorem isomorphisms_le_fullyFaithful :
    MorphismProperty.isomorphisms Cat.{v, u} ≤ fullyFaithful.{v, u} := by
  intro C D F (hF : IsIso F)
  let e := Cat.equivOfIso (asIso F)
  exact ⟨e.isEquivalence_functor.full, e.isEquivalence_functor.faithful⟩

/-- Intermediate category `E` in the `(bo, ff)` factorization of `F : C ⟶ D`. -/
@[ext] structure BoffIntermediate {C D : Cat.{v, u}} (F : C ⟶ D) : Type u where
  /-- Underlying object in `C`. -/
  obj : C

instance instCategoryBoffIntermediate {C D : Cat.{v, u}} (F : C ⟶ D) :
    Category.{v} (BoffIntermediate F) where
  Hom X Y := F.toFunctor.obj X.obj ⟶ F.toFunctor.obj Y.obj
  id X := 𝟙 (F.toFunctor.obj X.obj); comp f g := f ≫ g

/-- Left factor `F_bo : C ⟶ Cat.of (BoffIntermediate F)`. -/
@[expose]
def boffLeftFunctor {C D : Cat.{v, u}} (F : C ⟶ D) : C ⟶ Cat.of (BoffIntermediate F) where
  toFunctor :=
    { obj := BoffIntermediate.mk, map := fun f ↦ F.toFunctor.map f,
      map_id := fun X ↦ F.toFunctor.map_id X, map_comp := fun f g ↦ F.toFunctor.map_comp f g }

/-- Right factor `F_ff : Cat.of (BoffIntermediate F) ⟶ D`. -/
@[expose]
def boffRightFunctor {C D : Cat.{v, u}} (F : C ⟶ D) : Cat.of (BoffIntermediate F) ⟶ D where
  toFunctor :=
    { obj := fun X ↦ F.toFunctor.obj X.obj, map := fun f ↦ f,
      map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl }

/-- Composition `boffLeftFunctor F ≫ boffRightFunctor F` recovers `F`. -/
@[simp] theorem boffLeftFunctor_comp_boffRightFunctor {C D : Cat.{v, u}} (F : C ⟶ D) :
    boffLeftFunctor F ≫ boffRightFunctor F = F :=
  Cat.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ by
    change F.toFunctor.map f = eqToHom rfl ≫ F.toFunctor.map f ≫ eqToHom rfl; simp)

/-- `boffLeftFunctor F` is bijective on objects. -/
theorem bijectiveOnObjects_boffLeftFunctor {C D : Cat.{v, u}} (F : C ⟶ D) :
    bijectiveOnObjects (boffLeftFunctor F) :=
  ⟨fun _ _ h ↦ congrArg BoffIntermediate.obj h, fun ⟨X⟩ ↦ ⟨X, rfl⟩⟩

/-- `boffRightFunctor F` is fully faithful. -/
theorem fullyFaithful_boffRightFunctor {C D : Cat.{v, u}} (F : C ⟶ D) :
    fullyFaithful (boffRightFunctor F) := ⟨⟨fun f ↦ ⟨f, rfl⟩⟩, ⟨fun h ↦ h⟩⟩

/-- Proposition 1490 (existence): explicit `(bo, ff)` factorization data on `Cat.{v, u}`. -/
@[expose] def boffFactorizationData :
    MorphismProperty.FactorizationData bijectiveOnObjects.{v, u} fullyFaithful.{v, u} := fun F ↦
  { Z := Cat.of (BoffIntermediate F), i := boffLeftFunctor F, p := boffRightFunctor F
    fac := boffLeftFunctor_comp_boffRightFunctor F
    hi := bijectiveOnObjects_boffLeftFunctor F, hp := fullyFaithful_boffRightFunctor F }

instance instHasFactorizationBoff :
    MorphismProperty.HasFactorization bijectiveOnObjects.{v, u} fullyFaithful.{v, u} :=
  ⟨fun F ↦ ⟨boffFactorizationData F⟩⟩

/-- Every bijective-on-objects functor has unique left lifting against every fully faithful
functor in `Cat.{v, u}`. -/
theorem hasUniqueLiftingProperty_boff {A B X Y : Cat.{v, u}} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : bijectiveOnObjects i) (hp : fullyFaithful p) : HasUniqueLiftingProperty i p := by
  have : p.toFunctor.Full := hp.1; have : p.toFunctor.Faithful := hp.2
  let eObj : A ≃ B := Equiv.ofBijective i.toFunctor.obj hi
  refine
    { toHasLiftingProperty := ⟨fun {f g} sq ↦ ?_⟩
      subsingleton_liftStruct := fun {f g} sq ↦ ⟨fun l₁ l₂ ↦ CommSq.LiftStruct.ext ?_⟩ }
  · let lObj (b : B) : X := f.toFunctor.obj (eObj.symm b)
    have hpObj (b : B) : p.toFunctor.obj (lObj b) = g.toFunctor.obj b :=
      (catObjEq sq.w (eObj.symm b)).trans (congrArg g.toFunctor.obj (eObj.apply_symm_apply b))
    let lMap {b₁ b₂ : B} (u : b₁ ⟶ b₂) : lObj b₁ ⟶ lObj b₂ :=
      p.toFunctor.preimage (eqToHom (hpObj b₁) ≫ g.toFunctor.map u ≫ eqToHom (hpObj b₂).symm)
    let l : B ⟶ X :=
      { toFunctor :=
          { obj := lObj, map := lMap,
            map_id := fun b ↦ p.toFunctor.map_injective (by simp [lMap]),
            map_comp := fun u v ↦ p.toFunctor.map_injective (by simp [lMap]) } }
    have hlp : l ≫ p = g := Cat.ext (CategoryTheory.Functor.ext hpObj fun _ _ u ↦ by simp [l, lMap])
    have hil : i ≫ l = f := by
      refine Cat.ext (CategoryTheory.Functor.ext
        (fun a ↦ congrArg f.toFunctor.obj (eObj.symm_apply_apply a)) fun a₁ a₂ u ↦ ?_)
      apply p.toFunctor.map_injective
      have h1 := catHomEq hlp (i.toFunctor.map u); have h2 := catHomEq sq.w u
      dsimp only [Cat.Hom.comp_toFunctor, Functor.comp_map] at h1 h2
      change p.toFunctor.map (l.toFunctor.map (i.toFunctor.map u)) =
        p.toFunctor.map (eqToHom _ ≫ f.toFunctor.map u ≫ eqToHom _)
      rw [h1, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, h2]
      simp [Category.assoc, eqToHom_trans]
    exact ⟨⟨{ l := l, fac_left := hil, fac_right := hlp }⟩⟩
  · have hobj (b : B) : l₁.l.toFunctor.obj b = l₂.l.toFunctor.obj b :=
      (congrArg l₁.l.toFunctor.obj (eObj.apply_symm_apply b).symm).trans
        ((catObjEq l₁.fac_left (eObj.symm b)).trans ((catObjEq l₂.fac_left (eObj.symm b)).symm.trans
          (congrArg l₂.l.toFunctor.obj (eObj.apply_symm_apply b))))
    refine Cat.ext (CategoryTheory.Functor.ext hobj fun _ _ u ↦ p.toFunctor.map_injective ?_)
    simpa [eqToHom_map] using catHomEq (l₁.fac_right.trans l₂.fac_right.symm) u

/-- Proposition 1490: `(bijectiveOnObjects, fullyFaithful)` is an orthogonal factorization system
on `Cat.{v, u}`. -/
instance instIsOrthogonalFactorizationBoff :
    MorphismProperty.IsOrthogonalFactorization bijectiveOnObjects.{v, u} fullyFaithful.{v, u} :=
  MorphismProperty.IsOrthogonalFactorization.of_isomorphisms_le _ _
    isomorphisms_le_bijectiveOnObjects isomorphisms_le_fullyFaithful hasUniqueLiftingProperty_boff

/-- Proposition 1490 (uniqueness): canonical isomorphism between two `(bo, ff)`-factorizations. -/
noncomputable def boffUniqueIso {C D : Cat.{v, u}} (F : C ⟶ D)
    (d₁ d₂ : MorphismProperty.MapFactorizationData
      bijectiveOnObjects.{v, u} fullyFaithful.{v, u} F) : d₁.Z ≅ d₂.Z :=
  MorphismProperty.factorizationUniqueIso d₁ d₂

/-- Unique existence of the commuting isomorphism between two `(bo, ff)`-factorizations. -/
theorem existsUnique_hom_boff_factorization {C D : Cat.{v, u}} (F : C ⟶ D)
    (d₁ d₂ : MorphismProperty.MapFactorizationData
      bijectiveOnObjects.{v, u} fullyFaithful.{v, u} F) :
    ∃! θ : d₁.Z ⟶ d₂.Z, d₁.i ≫ θ = d₂.i ∧ θ ≫ d₂.p = d₁.p :=
  MorphismProperty.existsUnique_hom_of_mapFactorizationData d₁ d₂

end BoffFactorization

end Papers.arxiv_2504_19389
