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

public import PaperLib.CategoryTheory.HigherToposAlgebra.IdempotentMonad
public import PaperLib.CategoryTheory.Monad.DistributiveLaw
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Limits.Shapes.SplitCoequalizer
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Monad.Algebra
public import Mathlib.CategoryTheory.Monad.Monadicity
import Mathlib.CategoryTheory.Monad.Coequalizer

/-!
# Free Monads on Endofunctors and Half-Distributive Laws

Formalization of Appendix A ("Free Monads and Distributive Laws") of Owen Lynch and Markus
Lohmayer, *Directories: A Convenient and Well-Behaved Formalism for Hierarchical Organization in
Categorical Systems Theory* (`arXiv:2504.19389v2`, `directories.tex`, lines 1917–2122).
Once `FreeP ⊣ Endofunctor.Algebra.forget P` is given, completeness and local smallness of `C`
are unnecessary for Lemma 1969 and Theorem 1998, since `Endofunctor.Algebra.forget P` strictly
creates `forget`-split coequalizers for any category `C`.

## Main declarations

* Def 1965: `freeEndofunctorMonad`, `freeEndofunctorAlgebraStr`.
* Split coequalizers: `splitCoequalizerObj`, `splitCoequalizerπ`, `splitCoequalizerCofork`,
  `splitCoequalizerIsColimit`, `splitCoequalizerObj_unique`, `forgetCreatesSplitPairColimit`,
  `forgetCreatesGSplitCoequalizers`, `forgetMonadicRightAdjoint`.
* Lemma 1969 (`lemma:algebraically-free`): `algebraicallyFreeFunctor`, `algebraicallyFreeInverse`,
  `algebraicallyFreeFunctor_comp_inverse`, `algebraicallyFreeInverse_comp_functor`,
  `algebraicallyFreeEquiv`, `algebraicallyFreeCatIso`.
* Def 2024, Lemma 2028 (`lemma:distributive-laws-and-lifts`): `HalfDistributiveLaw`,
  `distributiveLawToHalf`, `distributiveLawsEquivStrictLiftings`, `distributiveLawOfMonadLift`.
* Lemma 2036 (`lemma:lift-to-falg`): `liftToFAlgMonad`, `liftToFAlgMonad_comp_forget`.
* Thm 1998 (`thm:half-distributive`): `transportMonadOfCatIso`, `liftToMAlgMonad`,
  `halfDistributiveStrictLifting`, `halfDistributiveLaw`, `halfDistributiveLaw_app_eq`,
  `halfDistributiveLaw_app_eq_homEquiv`, `halfDistributiveLaw_app_unit`,
  `halfDistributiveLaw_app_str`, `eq_halfDistributiveLaw_app_of_hom`.
* Non-vacuity (`Type 0`): `OptionFree`, `optionFreeFunctor`, `optionFreeAdjunction`,
  `optionFilterFn`, `optionFilterHalfDistributive`, `nonvacuity_halfDistributiveLaw_type0`,
  `optionFilterDistrib_wrap_some_pure_none`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_19389

open CategoryTheory CategoryTheory.Limits

universe v u v' u'

section FreeEndofunctorMonad

variable {C : Type u} [Category.{v} C] {P : C ⥤ C} {FreeP : C ⥤ Endofunctor.Algebra P}

/-- The free monad `m_P = Carrier_P ∘ Free_P` induced by `adj : FreeP ⊣ forget P`. -/
@[expose] def freeEndofunctorMonad (adj : FreeP ⊣ Endofunctor.Algebra.forget P) : Monad C :=
  adj.toMonad

/-- Definitional equality `freeEndofunctorMonad adj = adj.toMonad`. -/
lemma freeEndofunctorMonad_def (adj : FreeP ⊣ Endofunctor.Algebra.forget P) :
    freeEndofunctorMonad adj = adj.toMonad := rfl

@[simp] lemma freeEndofunctorMonad_obj (adj : FreeP ⊣ Endofunctor.Algebra.forget P) (X : C) :
    (freeEndofunctorMonad adj).obj X = (FreeP.obj X).a := rfl

@[simp] lemma freeEndofunctorMonad_map (adj : FreeP ⊣ Endofunctor.Algebra.forget P)
    {X Y : C} (f : X ⟶ Y) : (freeEndofunctorMonad adj).map f = (FreeP.map f).f := rfl

@[simp] lemma freeEndofunctorMonad_η_app (adj : FreeP ⊣ Endofunctor.Algebra.forget P) (X : C) :
    (freeEndofunctorMonad adj).η.app X = adj.unit.app X := rfl

@[simp] lemma freeEndofunctorMonad_μ_app (adj : FreeP ⊣ Endofunctor.Algebra.forget P) (X : C) :
    (freeEndofunctorMonad adj).μ.app X = (adj.counit.app (FreeP.obj X)).f := rfl

/-- The canonical `P`-algebra structure map `(FreeP.obj X).str` on `m_P X`. -/
@[expose] def freeEndofunctorAlgebraStr (adj : FreeP ⊣ Endofunctor.Algebra.forget P) (X : C) :
    P.obj ((freeEndofunctorMonad adj).obj X) ⟶ (freeEndofunctorMonad adj).obj X :=
  (FreeP.obj X).str

/-- Definitional identity `freeEndofunctorAlgebraStr adj X = (FreeP.obj X).str`. -/
lemma freeEndofunctorAlgebraStr_def (adj : FreeP ⊣ Endofunctor.Algebra.forget P) (X : C) :
    freeEndofunctorAlgebraStr adj X = (FreeP.obj X).str := rfl

/-- Naturality of `freeEndofunctorAlgebraStr` with respect to `m_P.map f`. -/
@[reassoc] lemma freeEndofunctorAlgebraStr_naturality
    (adj : FreeP ⊣ Endofunctor.Algebra.forget P) {X Y : C} (f : X ⟶ Y) :
    P.map ((freeEndofunctorMonad adj).map f) ≫ freeEndofunctorAlgebraStr adj Y =
      freeEndofunctorAlgebraStr adj X ≫ (freeEndofunctorMonad adj).map f := (FreeP.map f).h

/-- Compatibility of `freeEndofunctorAlgebraStr` with `m_P.μ.app X`. -/
@[reassoc] lemma freeEndofunctorAlgebraStr_μ
    (adj : FreeP ⊣ Endofunctor.Algebra.forget P) (X : C) :
    P.map ((freeEndofunctorMonad adj).μ.app X) ≫ freeEndofunctorAlgebraStr adj X =
      freeEndofunctorAlgebraStr adj ((freeEndofunctorMonad adj).obj X) ≫
        (freeEndofunctorMonad adj).μ.app X := (adj.counit.app (FreeP.obj X)).h

end FreeEndofunctorMonad

section SplitCoequalizerCreation

variable {C : Type u} [Category.{v} C] {P : C ⥤ C}

/-- Lifted `P`-algebra on `Z` from a carrier split coequalizer `q`. -/
@[expose, simps]
def splitCoequalizerObj {A B : Endofunctor.Algebra P} {f g : A ⟶ B} {Z : C} {π : B.a ⟶ Z}
    (q : IsSplitCoequalizer f.f g.f π) : Endofunctor.Algebra P where
  a := Z
  str := P.map q.rightSection ≫ B.str ≫ π

/-- The morphism `B ⟶ splitCoequalizerObj q` lifting `π : B.a ⟶ Z`. -/
@[expose, simps]
def splitCoequalizerπ {A B : Endofunctor.Algebra P} {f g : A ⟶ B} {Z : C} {π : B.a ⟶ Z}
    (q : IsSplitCoequalizer f.f g.f π) : B ⟶ splitCoequalizerObj q where
  f := π
  h := by
    dsimp [splitCoequalizerObj]
    rw [← P.map_comp_assoc, ← q.leftSection_top, P.map_comp_assoc, f.h_assoc, q.condition,
      ← g.h_assoc, ← P.map_comp_assoc, q.leftSection_bottom, P.map_id, Category.id_comp]

/-- The cofork in `Endofunctor.Algebra P` lifted from a carrier split coequalizer `q`. -/
@[expose, simps!]
noncomputable def splitCoequalizerCofork {A B : Endofunctor.Algebra P} {f g : A ⟶ B} {Z : C}
    {π : B.a ⟶ Z} (q : IsSplitCoequalizer f.f g.f π) : Cofork f g :=
  Cofork.ofπ (splitCoequalizerπ q) (Endofunctor.Algebra.ext q.condition)

/-- The lifted cofork `splitCoequalizerCofork q` is a colimit coequalizer in
`Endofunctor.Algebra P`. -/
noncomputable def splitCoequalizerIsColimit {A B : Endofunctor.Algebra P} {f g : A ⟶ B} {Z : C}
    {π : B.a ⟶ Z} (q : IsSplitCoequalizer f.f g.f π) : IsColimit (splitCoequalizerCofork q) :=
  Cofork.IsColimit.mk' _ fun s ↦ by
    have hs : f.f ≫ s.π.f = g.f ≫ s.π.f := congrArg Endofunctor.Algebra.Hom.f s.condition
    have hπ : π ≫ q.rightSection ≫ s.π.f = s.π.f := by
      rw [← q.leftSection_top_assoc, hs, q.leftSection_bottom_assoc]
    refine ⟨{ f := q.rightSection ≫ s.π.f, h := ?_ }, ?_, ?_⟩
    · change P.map (q.rightSection ≫ s.π.f) ≫ s.pt.str =
        (P.map q.rightSection ≫ B.str ≫ π) ≫ q.rightSection ≫ s.π.f
      rw [P.map_comp, Category.assoc, s.π.h, Category.assoc, Category.assoc, hπ]
    · ext; exact hπ
    · intro m hm; ext
      let m' : Z ⟶ s.pt.a := m.f
      have hm' : π ≫ m' = s.π.f := congrArg Endofunctor.Algebra.Hom.f hm
      calc m' = (q.rightSection ≫ π) ≫ m' := by rw [q.rightSection_π, Category.id_comp]
        _ = q.rightSection ≫ s.π.f := by rw [Category.assoc, hm']

/-- Strictness of creation: `splitCoequalizerObj q` is the unique `P`-algebra structure on `Z`
making `π` a morphism of `P`-algebras from `B`. -/
theorem splitCoequalizerObj_unique {A B : Endofunctor.Algebra P} {f g : A ⟶ B} {Z : C}
    {π : B.a ⟶ Z} (q : IsSplitCoequalizer f.f g.f π) (str' : P.obj Z ⟶ Z)
    (hπ : P.map π ≫ str' = B.str ≫ π) : str' = (splitCoequalizerObj q).str := by
  dsimp [splitCoequalizerObj]
  calc str' = P.map (q.rightSection ≫ π) ≫ str' := by
        rw [q.rightSection_π, P.map_id, Category.id_comp]
    _ = P.map q.rightSection ≫ B.str ≫ π := by rw [P.map_comp, Category.assoc, hπ]

/-- The `(forget P)`-image of `splitCoequalizerCofork q` is a colimit cocone in `C`. -/
noncomputable def splitCoequalizerForgetIsColimit {A B : Endofunctor.Algebra P} {f g : A ⟶ B}
    {Z : C} {π : B.a ⟶ Z} (q : IsSplitCoequalizer f.f g.f π) :
    IsColimit ((Endofunctor.Algebra.forget P).mapCocone (splitCoequalizerCofork q)) :=
  IsColimit.mk (fun s ↦ q.rightSection ≫ (s.ι.app .one : B.a ⟶ s.pt))
    (fun s j ↦ by
      let s0 : A.a ⟶ s.pt := s.ι.app .zero
      let s1 : B.a ⟶ s.pt := s.ι.app .one
      have hs : f.f ≫ s1 = g.f ≫ s1 :=
        (s.w WalkingParallelPairHom.left).trans (s.w WalkingParallelPairHom.right).symm
      cases j with
      | zero =>
        change (f.f ≫ π) ≫ q.rightSection ≫ s1 = s0
        rw [Category.assoc, ← q.leftSection_top_assoc, hs, q.leftSection_bottom_assoc]
        exact s.w WalkingParallelPairHom.left
      | one =>
        change π ≫ q.rightSection ≫ s1 = s1
        rw [← q.leftSection_top_assoc, hs, q.leftSection_bottom_assoc])
    (fun s m hm ↦ by
      let s1 : B.a ⟶ s.pt := s.ι.app .one
      let m' : Z ⟶ s.pt := m
      have h1 : π ≫ m' = s1 := hm .one
      calc m' = (q.rightSection ≫ π) ≫ m' := by rw [q.rightSection_π, Category.id_comp]
        _ = q.rightSection ≫ s1 := by rw [Category.assoc, h1])

/-- `Endofunctor.Algebra.forget P` creates the coequalizer of any `(forget P)`-split pair. -/
@[instance_reducible]
noncomputable def forgetCreatesSplitPairColimit {A B : Endofunctor.Algebra P} (f g : A ⟶ B)
    [(Endofunctor.Algebra.forget P).IsSplitPair f g] :
    CreatesColimit (parallelPair f g) (Endofunctor.Algebra.forget P) :=
  let π : B.a ⟶ HasSplitCoequalizer.coequalizerOfSplit
      ((Endofunctor.Algebra.forget P).map f) ((Endofunctor.Algebra.forget P).map g) :=
    HasSplitCoequalizer.coequalizerπ
      ((Endofunctor.Algebra.forget P).map f) ((Endofunctor.Algebra.forget P).map g)
  let q : IsSplitCoequalizer f.f g.f π := HasSplitCoequalizer.isSplitCoequalizer
    ((Endofunctor.Algebra.forget P).map f) ((Endofunctor.Algebra.forget P).map g)
  createsColimitOfReflectsIso' (splitCoequalizerForgetIsColimit q)
    { liftedCocone := splitCoequalizerCofork q, validLift := Iso.refl _
      makesColimit := splitCoequalizerIsColimit q }

/-- `Endofunctor.Algebra.forget P` creates coequalizers of all `(forget P)`-split pairs on any
category `C`, without completeness or local smallness hypotheses. -/
@[instance_reducible]
noncomputable def forgetCreatesGSplitCoequalizers (P : C ⥤ C) :
    Monad.CreatesColimitOfIsSplitPair (Endofunctor.Algebra.forget P) where
  out f g _ := forgetCreatesSplitPairColimit f g

/-- Whenever `Endofunctor.Algebra.forget P` admits a left adjoint `FreeP`, it is a monadic right
adjoint by Beck's monadicity theorem. -/
@[instance_reducible]
noncomputable def forgetMonadicRightAdjoint {FreeP : C ⥤ Endofunctor.Algebra P}
    (adj : FreeP ⊣ Endofunctor.Algebra.forget P) :
    MonadicRightAdjoint (Endofunctor.Algebra.forget P) :=
  @Monad.monadicOfCreatesGSplitCoequalizers _ _ _ _ _ _ adj (forgetCreatesGSplitCoequalizers P)

end SplitCoequalizerCreation

/-! ### Lemma 1969 (`lemma:algebraically-free`): Isomorphism `FAlg(P) ≅ MAlg(m_P)` -/

section AlgebraicallyFree

variable {C : Type u} [Category.{v} C] {P : C ⥤ C}
variable {FreeP : C ⥤ Endofunctor.Algebra P} (adj : FreeP ⊣ Endofunctor.Algebra.forget P)

/-- Comparison functor `Endofunctor.Algebra P ⥤ (adj.toMonad).Algebra`. -/
@[expose] def algebraicallyFreeFunctor : Endofunctor.Algebra P ⥤ (adj.toMonad).Algebra :=
  Monad.comparison adj

@[simp] lemma algebraicallyFreeFunctor_obj_A (B : Endofunctor.Algebra P) :
    ((algebraicallyFreeFunctor adj).obj B).A = B.a := rfl

@[simp] lemma algebraicallyFreeFunctor_obj_a (B : Endofunctor.Algebra P) :
    ((algebraicallyFreeFunctor adj).obj B).a = (adj.counit.app B).f := rfl

@[simp] lemma algebraicallyFreeFunctor_map_f {B₀ B₁ : Endofunctor.Algebra P} (f : B₀ ⟶ B₁) :
    ((algebraicallyFreeFunctor adj).map f).f = f.f := rfl

/-- `algebraicallyFreeFunctor` commutes strictly with the forgetful functors to `C`. -/
theorem algebraicallyFreeFunctor_comp_forget :
    algebraicallyFreeFunctor adj ⋙ Monad.forget adj.toMonad = Endofunctor.Algebra.forget P := rfl

/-- Inverse functor `(adj.toMonad).Algebra ⥤ Endofunctor.Algebra P` via the Beck split
coequalizer on carriers, sending `(X, a)` to `(X, P η_X ≫ str_{FreeP X} ≫ a)`. -/
@[expose] def algebraicallyFreeInverse : (adj.toMonad).Algebra ⥤ Endofunctor.Algebra P where
  obj A := splitCoequalizerObj (Monad.beckSplitCoequalizer A)
  map {A B} f :=
    { f := f.f
      h := by
        let ηA : A.A ⟶ (FreeP.obj A.A).a := adj.unit.app A.A
        let ηB : B.A ⟶ (FreeP.obj B.A).a := adj.unit.app B.A
        let aA : (FreeP.obj A.A).a ⟶ A.A := A.a
        let aB : (FreeP.obj B.A).a ⟶ B.A := B.a
        have hnat : f.f ≫ ηB = ηA ≫ (FreeP.map f.f).f := adj.unit.naturality f.f
        have hf : (FreeP.map f.f).f ≫ aB = aA ≫ f.f := f.h
        change P.map f.f ≫ P.map ηB ≫ (FreeP.obj B.A).str ≫ aB =
          (P.map ηA ≫ (FreeP.obj A.A).str ≫ aA) ≫ f.f
        rw [← P.map_comp_assoc, hnat, P.map_comp_assoc, (FreeP.map f.f).h_assoc, hf,
          Category.assoc, Category.assoc] }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

@[simp] lemma algebraicallyFreeInverse_obj_a (A : (adj.toMonad).Algebra) :
    ((algebraicallyFreeInverse adj).obj A).a = A.A := rfl

@[simp] lemma algebraicallyFreeInverse_obj_str (A : (adj.toMonad).Algebra) :
    ((algebraicallyFreeInverse adj).obj A).str =
      P.map (adj.unit.app A.A) ≫ freeEndofunctorAlgebraStr adj A.A ≫ A.a := rfl

@[simp] lemma algebraicallyFreeInverse_map_f {A₀ A₁ : (adj.toMonad).Algebra} (f : A₀ ⟶ A₁) :
    ((algebraicallyFreeInverse adj).map f).f = f.f := rfl

/-- `algebraicallyFreeInverse` commutes strictly with the forgetful functors to `C`. -/
theorem algebraicallyFreeInverse_comp_forget :
    algebraicallyFreeInverse adj ⋙ Endofunctor.Algebra.forget P = Monad.forget adj.toMonad := rfl

private lemma algebraicallyFree_roundtrip_FAlg (B : Endofunctor.Algebra P) :
    (algebraicallyFreeInverse adj).obj ((algebraicallyFreeFunctor adj).obj B) = B := by
  let ηB : B.a ⟶ (FreeP.obj B.a).a := adj.unit.app B.a
  let εB : (FreeP.obj B.a).a ⟶ B.a := (adj.counit.app B).f
  have hηε : ηB ≫ εB = 𝟙 B.a := adj.right_triangle_components B
  have hεh : P.map εB ≫ B.str = (FreeP.obj B.a).str ≫ εB := (adj.counit.app B).h
  have hstr : P.map ηB ≫ (FreeP.obj B.a).str ≫ εB = B.str := by
    rw [← hεh, ← P.map_comp_assoc, hηε, P.map_id, Category.id_comp]
  cases B; change Endofunctor.Algebra.mk _ _ = Endofunctor.Algebra.mk _ _
  exact congrArg (Endofunctor.Algebra.mk _) hstr

private lemma algebraicallyFree_roundtrip_MAlg (A : (adj.toMonad).Algebra) :
    (algebraicallyFreeFunctor adj).obj ((algebraicallyFreeInverse adj).obj A) = A := by
  let B : Endofunctor.Algebra P := (algebraicallyFreeInverse adj).obj A
  let ηA : A.A ⟶ (FreeP.obj A.A).a := adj.unit.app A.A
  let ηF : (FreeP.obj A.A).a ⟶ (FreeP.obj (FreeP.obj A.A).a).a := adj.unit.app (FreeP.obj A.A).a
  let a' : (FreeP.obj A.A).a ⟶ A.A := A.a
  have hnat : a' ≫ ηA = ηF ≫ (FreeP.map a').f := adj.unit.naturality a'
  let εF : (FreeP.obj (FreeP.obj A.A).a).a ⟶ (FreeP.obj A.A).a :=
    (adj.counit.app (FreeP.obj A.A)).f
  have htri : ηF ≫ εF = 𝟙 (FreeP.obj A.A).a := adj.right_triangle_components (FreeP.obj A.A)
  have hassoc : εF ≫ a' = (FreeP.map a').f ≫ a' := A.assoc
  have hεh : P.map εF ≫ (FreeP.obj A.A).str = (FreeP.obj (FreeP.obj A.A).a).str ≫ εF :=
    (adj.counit.app (FreeP.obj A.A)).h
  let ψ : FreeP.obj A.A ⟶ B :=
    { f := a'
      h := by
        change P.map a' ≫ P.map ηA ≫ (FreeP.obj A.A).str ≫ a' = (FreeP.obj A.A).str ≫ a'
        rw [← P.map_comp_assoc, hnat, P.map_comp_assoc, (FreeP.map a').h_assoc, ← hassoc,
          ← Category.assoc (FreeP.obj _).str, ← hεh, Category.assoc (P.map εF),
          ← P.map_comp_assoc, htri, P.map_id, Category.id_comp] }
  have hL : adj.homEquiv A.A B ψ = 𝟙 A.A := by rw [adj.homEquiv_unit]; exact A.unit
  have hR : adj.homEquiv A.A B (adj.counit.app B) = 𝟙 A.A := by
    change adj.unit.app ((Endofunctor.Algebra.forget P).obj B) ≫
      (Endofunctor.Algebra.forget P).map (adj.counit.app B) = _
    exact adj.right_triangle_components B
  have hψ : ψ = (adj.counit.app B : FreeP.obj A.A ⟶ B) :=
    (adj.homEquiv A.A B).injective (hL.trans hR.symm)
  have ha : ((algebraicallyFreeFunctor adj).obj B).a = A.a :=
    congrArg Endofunctor.Algebra.Hom.f hψ.symm
  cases A; change Monad.Algebra.mk _ _ _ _ = Monad.Algebra.mk _ _ _ _
  congr 1

private lemma eqToHom_fAlg {X Y : Endofunctor.Algebra P} (h : X = Y) :
    (eqToHom h).f = eqToHom (congrArg Endofunctor.Algebra.a h) := by subst h; rfl

private lemma eqToHom_mAlg {T : Monad C} {X Y : T.Algebra} (h : X = Y) :
    (eqToHom h).f = eqToHom (congrArg Monad.Algebra.A h) := by subst h; rfl

/-- Strict functor identity `algebraicallyFreeFunctor adj ⋙ algebraicallyFreeInverse adj = 𝟭`. -/
theorem algebraicallyFreeFunctor_comp_inverse :
    algebraicallyFreeFunctor adj ⋙ algebraicallyFreeInverse adj = 𝟭 (Endofunctor.Algebra P) := by
  refine CategoryTheory.Functor.ext (algebraicallyFree_roundtrip_FAlg adj) fun _ _ _ ↦ ?_
  ext; dsimp; rw [eqToHom_fAlg, eqToHom_fAlg]
  change _ = eqToHom rfl ≫ _ ≫ eqToHom rfl; simp

/-- Strict functor identity `algebraicallyFreeInverse adj ⋙ algebraicallyFreeFunctor adj = 𝟭`. -/
theorem algebraicallyFreeInverse_comp_functor :
    algebraicallyFreeInverse adj ⋙ algebraicallyFreeFunctor adj = 𝟭 (adj.toMonad).Algebra := by
  refine CategoryTheory.Functor.ext (algebraicallyFree_roundtrip_MAlg adj) fun _ _ _ ↦ ?_
  ext; dsimp; rw [eqToHom_mAlg, eqToHom_mAlg]
  change _ = eqToHom rfl ≫ _ ≫ eqToHom rfl; simp

/-- Lemma 1969 (`lemma:algebraically-free`): equivalence
`Endofunctor.Algebra P ≌ (adj.toMonad).Algebra` whose functor and inverse are strictly mutual
inverses over `C`. -/
@[expose, simps! functor inverse]
def algebraicallyFreeEquiv : Endofunctor.Algebra P ≌ (adj.toMonad).Algebra where
  functor := algebraicallyFreeFunctor adj
  inverse := algebraicallyFreeInverse adj
  unitIso := eqToIso (algebraicallyFreeFunctor_comp_inverse adj).symm
  counitIso := eqToIso (algebraicallyFreeInverse_comp_functor adj)
  functor_unitIso_comp B := by
    ext; dsimp; rw [eqToHom_app, eqToHom_app, eqToHom_fAlg, eqToHom_mAlg]
    change eqToHom rfl ≫ eqToHom rfl = _; simp

/-- Lemma 1969 (`lemma:algebraically-free`) in `Cat`: strict isomorphism of categories
`Cat.of (Endofunctor.Algebra P) ≅ Cat.of (adj.toMonad).Algebra`. -/
@[expose] def algebraicallyFreeCatIso :
    Cat.of (Endofunctor.Algebra P) ≅ Cat.of (adj.toMonad).Algebra where
  hom := (algebraicallyFreeFunctor adj).toCatHom
  inv := (algebraicallyFreeInverse adj).toCatHom
  hom_inv_id := by ext; exact algebraicallyFreeFunctor_comp_inverse adj
  inv_hom_id := by ext; exact algebraicallyFreeInverse_comp_functor adj

@[simp] lemma algebraicallyFreeCatIso_hom_toFunctor :
    (algebraicallyFreeCatIso adj).hom.toFunctor = algebraicallyFreeFunctor adj := rfl

@[simp] lemma algebraicallyFreeCatIso_inv_toFunctor :
    (algebraicallyFreeCatIso adj).inv.toFunctor = algebraicallyFreeInverse adj := rfl

end AlgebraicallyFree

/-! ### Half-Distributive Laws, Strict Liftings, and Lifting to `FAlg(P)` -/

section HalfDistributiveAndLift

variable {C : Type u} [Category.{v} C]

/-- A half-distributive law of an endofunctor `P : C ⥤ C` over a monad `T : Monad C` is a
natural transformation `σ : (T : C ⥤ C) ⋙ P ⟶ P ⋙ (T : C ⥤ C)` compatible with `T.η` and
`T.μ`. -/
@[ext]
structure HalfDistributiveLaw (P : C ⥤ C) (T : Monad C) extends
    ((T : C ⥤ C) ⋙ P ⟶ P ⋙ (T : C ⥤ C)) where
  /-- Unit triangle: `P.map (T.η.app X) ≫ app X = T.η.app (P.obj X)`. -/
  unit (X : C) : P.map (T.η.app X) ≫ app X = T.η.app (P.obj X) := by cat_disch
  /-- Multiplication pentagon:
  `P.map (T.μ.app X) ≫ app X = app (T.obj X) ≫ T.map (app X) ≫ T.μ.app (P.obj X)`. -/
  mul (X : C) :
      P.map (T.μ.app X) ≫ app X = app (T.obj X) ≫ T.map (app X) ≫ T.μ.app (P.obj X) := by
    cat_disch

attribute [reassoc (attr := simp)] HalfDistributiveLaw.unit
attribute [reassoc] HalfDistributiveLaw.mul

namespace HalfDistributiveLaw

variable {P : C ⥤ C} {T : Monad C}

/-- Componentwise extensionality for `HalfDistributiveLaw P T`. -/
@[ext] lemma ext_app {σ₁ σ₂ : HalfDistributiveLaw P T} (h : ∀ X : C, σ₁.app X = σ₂.app X) :
    σ₁ = σ₂ := HalfDistributiveLaw.ext (funext h)

/-- Naturality of the components of `σ : HalfDistributiveLaw P T`. -/
@[reassoc] lemma app_naturality (σ : HalfDistributiveLaw P T) ⦃X Y : C⦄ (f : X ⟶ Y) :
    P.map (T.map f) ≫ σ.app Y = σ.app X ≫ T.map (P.map f) := σ.toNatTrans.naturality f

/-- Multiplication pentagon in reverse order. -/
@[reassoc] lemma mul_pentagon (σ : HalfDistributiveLaw P T) (X : C) :
    σ.app (T.obj X) ≫ T.map (σ.app X) ≫ T.μ.app (P.obj X) = P.map (T.μ.app X) ≫ σ.app X :=
  (σ.mul X).symm

end HalfDistributiveLaw

/-- Restriction of `l : Monad.DistributiveLaw S T` to `HalfDistributiveLaw (S : C ⥤ C) T`. -/
@[expose] def distributiveLawToHalf {S T : Monad C} (l : Monad.DistributiveLaw S T) :
    HalfDistributiveLaw (S : C ⥤ C) T where
  toNatTrans := { app := l.app, naturality := l.toNatTrans.naturality }
  unit := l.unit_right
  mul := l.mul_right

@[simp] lemma distributiveLawToHalf_app {S T : Monad C} (l : Monad.DistributiveLaw S T) (X : C) :
    (distributiveLawToHalf l).app X = l.app X := rfl

/-- Lemma 2028 (`lemma:distributive-laws-and-lifts`): Beck distributive laws `S ⋙ T → T ⋙ S`
are in bijection with strict liftings of `T` to `S.Algebra`. -/
@[expose] def distributiveLawsEquivStrictLiftings (S T : Monad C) :
    Monad.DistributiveLaw S T ≃ Monad.StrictLifting S T :=
  Monad.DistributiveLaw.equivStrictLifting

/-- Construct `Monad.DistributiveLaw S T` from a monad `M : Monad S.Algebra` agreeing with `T`
over `S.forget`. -/
def distributiveLawOfMonadLift {S T : Monad C} (M : Monad S.Algebra)
    (hobj : ∀ A : S.Algebra, (M.obj A).A = T.obj A.A)
    (hmap : ∀ {A B : S.Algebra} (f : A ⟶ B),
      eqToHom (hobj A).symm ≫ (M.map f).f ≫ eqToHom (hobj B) = T.map f.f)
    (hη : ∀ A : S.Algebra, (M.η.app A).f ≫ eqToHom (hobj A) = T.η.app A.A)
    (hμ : ∀ A : S.Algebra,
      eqToHom ((hobj (M.obj A)).trans (congrArg T.obj (hobj A))).symm ≫
        (M.μ.app A).f ≫ eqToHom (hobj A) = T.μ.app A.A) :
    Monad.DistributiveLaw S T :=
  Monad.DistributiveLaw.equivStrictLifting.symm (Monad.StrictLifting.ofMonad M hobj hmap hη hμ)

/-- Lemma 2036 (`lemma:lift-to-falg`): given `σ : HalfDistributiveLaw P T`, `T` lifts to a
monad on `Endofunctor.Algebra P` sending `(X, a)` to `(T.obj X, σ.app X ≫ T.map a)`. -/
@[expose, simps!]
def liftToFAlgMonad {P : C ⥤ C} {T : Monad C} (σ : HalfDistributiveLaw P T) :
    Monad (Endofunctor.Algebra P) where
  toFunctor :=
    { obj A := { a := T.obj A.a, str := σ.app A.a ≫ T.map A.str }
      map f :=
        { f := T.map f.f
          h := by
            dsimp; rw [σ.app_naturality_assoc, ← (T : C ⥤ C).map_comp, f.h,
              (T : C ⥤ C).map_comp, Category.assoc] }
      map_id A := by ext; exact (T : C ⥤ C).map_id A.a
      map_comp f g := by ext; exact (T : C ⥤ C).map_comp f.f g.f }
  η :=
    { app A :=
        { f := T.η.app A.a
          h := by dsimp; rw [← Category.assoc, σ.unit, ← T.unit_naturality] }
      naturality _ _ f := by ext; exact T.η.naturality f.f }
  μ :=
    { app A :=
        { f := T.μ.app A.a
          h := by
            dsimp; rw [← Category.assoc, σ.mul, Category.assoc, Category.assoc, Category.assoc,
              ← T.mu_naturality, (T : C ⥤ C).map_comp_assoc] }
      naturality _ _ f := by ext; exact T.μ.naturality f.f }
  assoc A := by ext; exact T.assoc A.a
  left_unit A := by ext; exact T.left_unit A.a
  right_unit A := by ext; exact T.right_unit A.a

/-- `liftToFAlgMonad σ` commutes strictly with `Endofunctor.Algebra.forget P`. -/
theorem liftToFAlgMonad_comp_forget {P : C ⥤ C} {T : Monad C} (σ : HalfDistributiveLaw P T) :
    (liftToFAlgMonad σ : Endofunctor.Algebra P ⥤ Endofunctor.Algebra P) ⋙
      Endofunctor.Algebra.forget P = Endofunctor.Algebra.forget P ⋙ (T : C ⥤ C) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ ?_
  change T.map _ = eqToHom rfl ≫ T.map _ ≫ eqToHom rfl; simp

end HalfDistributiveAndLift

/-! ### Theorem 1998 (`thm:half-distributive`): Distributive Law from a Half-Distributive Law -/

section TransportAndHalfDistributive

/-- Transport a monad `M : Monad C₁` along an isomorphism `e : C₁ ≅ C₂` in `Cat`. -/
@[expose] def transportMonadOfCatIso {C₁ C₂ : Cat.{v', u'}} (e : C₁ ≅ C₂) (M : Monad C₁) :
    Monad C₂ :=
  let F := e.hom.toFunctor; let G := e.inv.toFunctor
  let eFG : F ⋙ G ≅ 𝟭 C₁ := eqToIso (congrArg Cat.Hom.toFunctor e.hom_inv_id)
  let eGF : G ⋙ F ≅ 𝟭 C₂ := eqToIso (congrArg Cat.Hom.toFunctor e.inv_hom_id)
  have heGF_nat : ∀ {X Y : C₂} (f : X ⟶ Y),
      f ≫ eGF.inv.app Y = eGF.inv.app X ≫ F.map (G.map f) := fun f ↦ by
    simpa [F, G] using eGF.inv.naturality f
  have heFG_nat : ∀ {X Y : C₁} (f : X ⟶ Y),
      G.map (F.map f) ≫ eFG.hom.app Y = eFG.hom.app X ≫ f := fun f ↦ by
    simpa [F, G] using eFG.hom.naturality f
  have htri1 : ∀ Z : C₁, eGF.inv.app (F.obj Z) = F.map (eFG.inv.app Z) := fun Z ↦ by
    simp [eGF, eFG, eqToHom_map]
  have htri2 : ∀ X : C₂, G.map (eGF.inv.app X) = eFG.inv.app (G.obj X) := fun X ↦ by
    simp [eGF, eFG, eqToHom_map]
  { toFunctor := G ⋙ (M : C₁ ⥤ C₁) ⋙ F
    η :=
      { app X := eGF.inv.app X ≫ F.map (M.η.app (G.obj X))
        naturality _ _ f := by
          dsimp
          rw [reassoc_of% (heGF_nat f), ← F.map_comp, Category.assoc, ← F.map_comp,
            M.unit_naturality] }
    μ :=
      { app X := F.map (M.map (eFG.hom.app (M.obj (G.obj X))) ≫ M.μ.app (G.obj X))
        naturality _ _ f := by
          dsimp
          rw [← F.map_comp, ← F.map_comp, ← M.map_comp_assoc, heFG_nat (M.map (G.map f)),
            M.map_comp_assoc, Category.assoc, M.mu_naturality] }
    left_unit X := by
      dsimp
      rw [htri1, ← F.map_comp, ← F.map_comp, Category.assoc]
      dsimp only [Functor.comp_obj, Functor.id_obj]
      rw [← M.unit_naturality_assoc, ← Category.assoc, eFG.inv_hom_id_app]
      dsimp only [Functor.id_obj]
      rw [Category.id_comp, M.left_unit, F.map_id]
    right_unit X := by
      dsimp
      rw [← F.map_comp, ← M.map_comp_assoc, G.map_comp, Category.assoc,
        heFG_nat (M.η.app (G.obj X)), htri2]
      dsimp only [Functor.comp_obj, Functor.id_obj]
      rw [eFG.inv_hom_id_app_assoc, M.right_unit, F.map_id]
    assoc X := by
      dsimp; rw [← F.map_comp, ← F.map_comp]; congr 1
      rw [← M.map_comp_assoc, F.map_comp, G.map_comp, Category.assoc,
        heFG_nat (M.μ.app (G.obj X)), ← Category.assoc (G.map _)]
      dsimp only [Functor.comp_obj]
      rw [heFG_nat (M.map _), M.map_comp, M.map_comp, Category.assoc, Category.assoc, M.assoc]
      dsimp only [Functor.comp_obj, Functor.id_obj]
      rw [M.mu_naturality_assoc, Category.assoc] }

@[simp] lemma transportMonadOfCatIso_obj {C₁ C₂ : Cat.{v', u'}} (e : C₁ ≅ C₂) (M : Monad C₁)
    (X : C₂) :
    (transportMonadOfCatIso e M).obj X = e.hom.toFunctor.obj (M.obj (e.inv.toFunctor.obj X)) := rfl

@[simp] lemma transportMonadOfCatIso_map {C₁ C₂ : Cat.{v', u'}} (e : C₁ ≅ C₂) (M : Monad C₁)
    {X Y : C₂} (f : X ⟶ Y) :
    (transportMonadOfCatIso e M).map f = e.hom.toFunctor.map (M.map (e.inv.toFunctor.map f)) := rfl

@[simp] lemma transportMonadOfCatIso_η_app {C₁ C₂ : Cat.{v', u'}} (e : C₁ ≅ C₂) (M : Monad C₁)
    (X : C₂) :
    (transportMonadOfCatIso e M).η.app X =
      (eqToIso (congrArg Cat.Hom.toFunctor e.inv_hom_id) :
          e.inv.toFunctor ⋙ e.hom.toFunctor ≅ 𝟭 C₂).inv.app X ≫
        e.hom.toFunctor.map (M.η.app (e.inv.toFunctor.obj X)) := rfl

@[simp] lemma transportMonadOfCatIso_μ_app {C₁ C₂ : Cat.{v', u'}} (e : C₁ ≅ C₂) (M : Monad C₁)
    (X : C₂) :
    (transportMonadOfCatIso e M).μ.app X =
      e.hom.toFunctor.map (M.map ((eqToIso (congrArg Cat.Hom.toFunctor e.hom_inv_id) :
          e.hom.toFunctor ⋙ e.inv.toFunctor ≅ 𝟭 C₁).hom.app
        (M.obj (e.inv.toFunctor.obj X))) ≫ M.μ.app (e.inv.toFunctor.obj X)) := rfl

variable {C : Type u} [Category.{v} C] {P : C ⥤ C} {FreeP : C ⥤ Endofunctor.Algebra P}

/-- Transfer of `liftToFAlgMonad σ` along `algebraicallyFreeCatIso adj` to a monad on
`(adj.toMonad).Algebra`. -/
@[expose] def liftToMAlgMonad (adj : FreeP ⊣ Endofunctor.Algebra.forget P)
    {T : Monad C} (σ : HalfDistributiveLaw P T) : Monad (adj.toMonad).Algebra :=
  transportMonadOfCatIso (algebraicallyFreeCatIso adj) (liftToFAlgMonad σ)

@[simp] lemma liftToMAlgMonad_obj_A (adj : FreeP ⊣ Endofunctor.Algebra.forget P)
    {T : Monad C} (σ : HalfDistributiveLaw P T) (A : (adj.toMonad).Algebra) :
    ((liftToMAlgMonad adj σ).obj A).A = T.obj A.A := rfl

@[simp] lemma liftToMAlgMonad_obj_a (adj : FreeP ⊣ Endofunctor.Algebra.forget P)
    {T : Monad C} (σ : HalfDistributiveLaw P T) (A : (adj.toMonad).Algebra) :
    ((liftToMAlgMonad adj σ).obj A).a =
      (adj.counit.app ((liftToFAlgMonad σ).obj ((algebraicallyFreeInverse adj).obj A))).f := rfl

@[simp] lemma liftToMAlgMonad_map_f (adj : FreeP ⊣ Endofunctor.Algebra.forget P)
    {T : Monad C} (σ : HalfDistributiveLaw P T) {A B : (adj.toMonad).Algebra} (f : A ⟶ B) :
    ((liftToMAlgMonad adj σ).map f).f = T.map f.f := rfl

private lemma eqToIso_inv_app_mAlg_f {T : Monad C} {F G : T.Algebra ⥤ T.Algebra} (p : F = G)
    (A : T.Algebra) :
    ((eqToIso p).inv.app A).f =
      eqToHom (congrArg Monad.Algebra.A (Functor.congr_obj p.symm A)) := by
  subst p; rfl

private lemma eqToIso_hom_app_fAlg_f {F G : Endofunctor.Algebra P ⥤ Endofunctor.Algebra P}
    (p : F = G) (B : Endofunctor.Algebra P) :
    ((eqToIso p).hom.app B).f =
      eqToHom (congrArg Endofunctor.Algebra.a (Functor.congr_obj p B)) := by
  subst p; rfl

@[simp] lemma liftToMAlgMonad_η_app_f (adj : FreeP ⊣ Endofunctor.Algebra.forget P)
    {T : Monad C} (σ : HalfDistributiveLaw P T) (A : (adj.toMonad).Algebra) :
    ((liftToMAlgMonad adj σ).η.app A).f = T.η.app A.A := by
  dsimp only [liftToMAlgMonad]
  rw [transportMonadOfCatIso_η_app, Monad.Algebra.comp_f, eqToIso_inv_app_mAlg_f]
  change eqToHom rfl ≫ T.η.app A.A = _; simp

@[simp] lemma liftToMAlgMonad_μ_app_f (adj : FreeP ⊣ Endofunctor.Algebra.forget P)
    {T : Monad C} (σ : HalfDistributiveLaw P T) (A : (adj.toMonad).Algebra) :
    ((liftToMAlgMonad adj σ).μ.app A).f = T.μ.app A.A := by
  let M := liftToFAlgMonad σ
  let e := algebraicallyFreeCatIso adj
  change (e.hom.toFunctor.map
    (M.map ((eqToIso (congrArg Cat.Hom.toFunctor e.hom_inv_id)).hom.app
      (M.obj (e.inv.toFunctor.obj A))) ≫ M.μ.app (e.inv.toFunctor.obj A))).f = T.μ.app A.A
  change (M.map ((eqToIso (congrArg Cat.Hom.toFunctor e.hom_inv_id)).hom.app
    (M.obj (e.inv.toFunctor.obj A)))).f ≫ (M.μ.app (e.inv.toFunctor.obj A)).f = T.μ.app A.A
  rw [liftToFAlgMonad_map_f, eqToIso_hom_app_fAlg_f, liftToFAlgMonad_μ_app_f]
  change T.map (eqToHom rfl) ≫ T.μ.app A.A = T.μ.app A.A
  rw [eqToHom_refl, (T : C ⥤ C).map_id, Category.id_comp]

/-- `liftToMAlgMonad adj σ` commutes strictly with `Monad.forget adj.toMonad`. -/
theorem liftToMAlgMonad_comp_forget (adj : FreeP ⊣ Endofunctor.Algebra.forget P)
    {T : Monad C} (σ : HalfDistributiveLaw P T) :
    (liftToMAlgMonad adj σ : (adj.toMonad).Algebra ⥤ (adj.toMonad).Algebra) ⋙
      Monad.forget adj.toMonad = Monad.forget adj.toMonad ⋙ (T : C ⥤ C) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ ?_
  change T.map _ = 𝟙 _ ≫ T.map _ ≫ 𝟙 _; simp

/-- The strict lifting of `T` to `(freeEndofunctorMonad adj).Algebra` obtained from
`liftToMAlgMonad adj σ` via `Monad.StrictLifting.ofMonad`. -/
def halfDistributiveStrictLifting (adj : FreeP ⊣ Endofunctor.Algebra.forget P)
    {T : Monad C} (σ : HalfDistributiveLaw P T) :
    Monad.StrictLifting (freeEndofunctorMonad adj) T :=
  (Monad.StrictLifting.ofMonad (liftToMAlgMonad adj σ) (liftToMAlgMonad_obj_A adj σ)
    (fun _ ↦ by rw [liftToMAlgMonad_map_f]; change eqToHom rfl ≫ _ ≫ eqToHom rfl = _; simp)
    (fun _ ↦ by rw [liftToMAlgMonad_η_app_f]; change _ ≫ eqToHom rfl = _; simp)
    (fun _ ↦ by rw [liftToMAlgMonad_μ_app_f]; change eqToHom rfl ≫ _ ≫ eqToHom rfl = _; simp) :
    Monad.StrictLifting adj.toMonad T)

@[simp] lemma halfDistributiveStrictLifting_str (adj : FreeP ⊣ Endofunctor.Algebra.forget P)
    {T : Monad C} (σ : HalfDistributiveLaw P T) (A : (freeEndofunctorMonad adj).Algebra) :
    (halfDistributiveStrictLifting adj σ).str A =
      (adj.counit.app ((liftToFAlgMonad σ).obj ((algebraicallyFreeInverse adj).obj A))).f := by
  change adj.toMonad.map (eqToHom rfl) ≫
    (adj.counit.app ((liftToFAlgMonad σ).obj ((algebraicallyFreeInverse adj).obj A))).f ≫
    eqToHom rfl = _
  rw [eqToHom_refl, eqToHom_refl, (adj.toMonad : C ⥤ C).map_id]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- Theorem 1998 (`thm:half-distributive`): a half-distributive law `σ` of `P` over `T` induces
a Beck distributive law between `freeEndofunctorMonad adj` and `T`. -/
@[expose] def halfDistributiveLaw (adj : FreeP ⊣ Endofunctor.Algebra.forget P)
    {T : Monad C} (σ : HalfDistributiveLaw P T) :
    Monad.DistributiveLaw (freeEndofunctorMonad adj) T :=
  Monad.DistributiveLaw.equivStrictLifting.symm (halfDistributiveStrictLifting adj σ)

/-- Explicit formula for `(halfDistributiveLaw adj σ).app X` in terms of `adj.unit` and
`adj.counit`. -/
theorem halfDistributiveLaw_app_eq (adj : FreeP ⊣ Endofunctor.Algebra.forget P)
    {T : Monad C} (σ : HalfDistributiveLaw P T) (X : C) :
    (halfDistributiveLaw adj σ).app X =
      (freeEndofunctorMonad adj).map (T.map ((freeEndofunctorMonad adj).η.app X)) ≫
        (adj.counit.app ((liftToFAlgMonad σ).obj (FreeP.obj X))).f := by
  change (Monad.DistributiveLaw.equivStrictLifting.symm
    (halfDistributiveStrictLifting adj σ)).app X = _
  rw [Monad.DistributiveLaw.equivStrictLifting_symm_apply_app, halfDistributiveStrictLifting_str]
  change adj.toMonad.map (T.map (adj.unit.app X)) ≫
      (adj.counit.app
        ((liftToFAlgMonad σ).obj ((algebraicallyFreeInverse adj).obj (adj.toMonad.free.obj X)))).f =
    adj.toMonad.map (T.map (adj.unit.app X)) ≫
      (adj.counit.app ((liftToFAlgMonad σ).obj (FreeP.obj X))).f
  have hfree : (algebraicallyFreeInverse adj).obj (adj.toMonad.free.obj X) = FreeP.obj X :=
    CategoryTheory.Functor.congr_obj (algebraicallyFreeFunctor_comp_inverse adj) (FreeP.obj X)
  have hheq :
      (adj.counit.app
        ((liftToFAlgMonad σ).obj ((algebraicallyFreeInverse adj).obj (adj.toMonad.free.obj X)))).f ≍
      (adj.counit.app ((liftToFAlgMonad σ).obj (FreeP.obj X))).f := by
    rw [hfree]
  exact congrArg (adj.toMonad.map (T.map (adj.unit.app X)) ≫ ·) (eq_of_heq hheq)

/-- Adjunct characterization of `(halfDistributiveLaw adj σ).app X` via `adj.homEquiv`. -/
theorem halfDistributiveLaw_app_eq_homEquiv (adj : FreeP ⊣ Endofunctor.Algebra.forget P)
    {T : Monad C} (σ : HalfDistributiveLaw P T) (X : C) :
    (halfDistributiveLaw adj σ).app X =
      ((adj.homEquiv (T.obj X) ((liftToFAlgMonad σ).obj (FreeP.obj X))).symm
        (T.map (adj.unit.app X))).f := by
  let g : T.obj X ⟶ (Endofunctor.Algebra.forget P).obj ((liftToFAlgMonad σ).obj (FreeP.obj X)) :=
    T.map (adj.unit.app X)
  rw [halfDistributiveLaw_app_eq]
  exact (congrArg Endofunctor.Algebra.Hom.f (adj.homEquiv_symm_apply _ _ g)).symm

/-- Base compatibility of `(halfDistributiveLaw adj σ).app X` with `adj.unit`. -/
theorem halfDistributiveLaw_app_unit (adj : FreeP ⊣ Endofunctor.Algebra.forget P)
    {T : Monad C} (σ : HalfDistributiveLaw P T) (X : C) :
    adj.unit.app (T.obj X) ≫ (halfDistributiveLaw adj σ).app X = T.map (adj.unit.app X) :=
  (halfDistributiveLaw adj σ).unit_left X

/-- Recursion equation characterizing `(halfDistributiveLaw adj σ).app X` on
`freeEndofunctorAlgebraStr adj`. -/
theorem halfDistributiveLaw_app_str (adj : FreeP ⊣ Endofunctor.Algebra.forget P)
    {T : Monad C} (σ : HalfDistributiveLaw P T) (X : C) :
    freeEndofunctorAlgebraStr adj (T.obj X) ≫ (halfDistributiveLaw adj σ).app X =
      P.map ((halfDistributiveLaw adj σ).app X) ≫
        σ.app ((freeEndofunctorMonad adj).obj X) ≫ T.map (freeEndofunctorAlgebraStr adj X) := by
  rw [halfDistributiveLaw_app_eq_homEquiv]
  exact (((adj.homEquiv (T.obj X) ((liftToFAlgMonad σ).obj (FreeP.obj X))).symm
    (T.map (adj.unit.app X))).h).symm

/-- Uniqueness characterization: any morphism satisfying the unit base case and the `FreeP`
algebra-structure recursion equation coincides with `(halfDistributiveLaw adj σ).app X`. -/
theorem eq_halfDistributiveLaw_app_of_hom (adj : FreeP ⊣ Endofunctor.Algebra.forget P)
    {T : Monad C} (σ : HalfDistributiveLaw P T) (X : C)
    (d : (freeEndofunctorMonad adj).obj (T.obj X) ⟶ T.obj ((freeEndofunctorMonad adj).obj X))
    (hunit : adj.unit.app (T.obj X) ≫ d = T.map (adj.unit.app X))
    (hstr : freeEndofunctorAlgebraStr adj (T.obj X) ≫ d =
      P.map d ≫ σ.app ((freeEndofunctorMonad adj).obj X) ≫
        T.map (freeEndofunctorAlgebraStr adj X)) :
    d = (halfDistributiveLaw adj σ).app X := by
  let B := (liftToFAlgMonad σ).obj (FreeP.obj X)
  let φ : FreeP.obj (T.obj X) ⟶ B := { f := d, h := hstr.symm }
  have hφ : φ = (adj.homEquiv (T.obj X) B).symm (T.map (adj.unit.app X)) :=
    (adj.homEquiv (T.obj X) B).eq_symm_apply.mpr (by rw [adj.homEquiv_unit]; exact hunit)
  rw [halfDistributiveLaw_app_eq_homEquiv]
  exact congrArg Endofunctor.Algebra.Hom.f hφ

end TransportAndHalfDistributive

/-! ### Constructive Non-Vacuity Witness on `Type 0` -/

section NonVacuityWitness

/-- The free `Option`-algebra carrier on `X : Type u`, with `pure` leaves and `wrap` nodes. -/
inductive OptionFree (X : Type u) : Type u
  | pure : X → OptionFree X
  | wrap : Option (OptionFree X) → OptionFree X

/-- Functorial action of `OptionFree`. -/
def OptionFree.map {X Y : Type u} (f : X → Y) : OptionFree X → OptionFree Y
  | .pure x => .pure (f x)
  | .wrap none => .wrap none
  | .wrap (some t) => .wrap (some (OptionFree.map f t))

/-- Structural recursion folding `OptionFree X` into any `ofTypeFunctor Option`-algebra `B`. -/
@[expose] def OptionFree.fold {X : Type u} {B : Endofunctor.Algebra (ofTypeFunctor Option)}
    (f : X → B.a) : OptionFree X → B.a
  | .pure x => f x
  | .wrap none => B.str none
  | .wrap (some t) => B.str (some (OptionFree.fold f t))

private lemma optionFree_map_id (X : Type u) : ∀ t : OptionFree X, OptionFree.map id t = t
  | .pure _ => rfl
  | .wrap none => rfl
  | .wrap (some s) => congrArg (OptionFree.wrap ∘ some) (optionFree_map_id X s)

private lemma optionFree_map_comp {X Y Z : Type u} (f : X → Y) (g : Y → Z) :
    ∀ t : OptionFree X, OptionFree.map (g ∘ f) t = OptionFree.map g (OptionFree.map f t)
  | .pure _ => rfl
  | .wrap none => rfl
  | .wrap (some s) => congrArg (OptionFree.wrap ∘ some) (optionFree_map_comp f g s)

private lemma optionFree_fold_map {X Y : Type u} {B : Endofunctor.Algebra (ofTypeFunctor Option)}
    (g : X → Y) (f : Y → B.a) :
    ∀ t : OptionFree X, OptionFree.fold f (OptionFree.map g t) = OptionFree.fold (f ∘ g) t
  | .pure _ => rfl
  | .wrap none => rfl
  | .wrap (some s) => congrArg (fun x ↦ B.str (some x)) (optionFree_fold_map g f s)

private lemma optionFree_hom_unique {X : Type u}
    {B : Endofunctor.Algebra (ofTypeFunctor Option)} (φ : OptionFree X → B.a)
    (hφ : ∀ o, φ (.wrap o) = B.str (Option.map φ o)) :
    ∀ t : OptionFree X, φ t = OptionFree.fold (fun x ↦ φ (.pure x)) t
  | .pure _ => rfl
  | .wrap none => by simpa [OptionFree.fold] using hφ none
  | .wrap (some s) => by
    have hs := optionFree_hom_unique φ hφ s
    simpa [OptionFree.fold, hs] using hφ (some s)

/-- Free functor `Type u ⥤ Endofunctor.Algebra (ofTypeFunctor Option)`. -/
@[expose] def optionFreeFunctor : Type u ⥤ Endofunctor.Algebra (ofTypeFunctor Option) where
  obj X := { a := OptionFree X, str := TypeCat.ofHom OptionFree.wrap }
  map f := { f := TypeCat.ofHom (OptionFree.map f), h := by ext o; cases o <;> rfl }
  map_id X := by ext t; exact optionFree_map_id X t
  map_comp f g := by ext t; exact optionFree_map_comp f g t

/-- Adjunction `optionFreeFunctor ⊣ Endofunctor.Algebra.forget (ofTypeFunctor Option)`. -/
@[expose] def optionFreeAdjunction :
    optionFreeFunctor.{u} ⊣ Endofunctor.Algebra.forget (ofTypeFunctor Option) :=
  Adjunction.mkOfHomEquiv
    { homEquiv X B :=
        { toFun φ := TypeCat.ofHom (fun x ↦ φ.f (.pure x))
          invFun g := { f := TypeCat.ofHom (OptionFree.fold g), h := by ext o; cases o <;> rfl }
          left_inv φ := by
            ext t
            have hφ : ∀ o, φ.f (.wrap o) = B.str (Option.map φ.f o) := fun o ↦
              (congrArg (fun k ↦ k o) φ.h).symm
            exact (optionFree_hom_unique φ.f hφ t).symm
          right_inv g := rfl }
      homEquiv_naturality_left_symm g f := by ext t; exact (optionFree_fold_map g f t).symm
      homEquiv_naturality_right _ _ := rfl }

/-- Helper filtering `some none` to `none` while preserving `none` as `some none`. -/
def optionFilterFn {X : Type u} : Option (Option X) → Option (Option X)
  | none => some none
  | some none => none
  | some (some x) => some (some x)

/-- Nontrivial half-distributive law of `ofTypeFunctor Option` over `Monad.pointedOptionMonad`. -/
def optionFilterHalfDistributive :
    HalfDistributiveLaw (ofTypeFunctor Option) Monad.pointedOptionMonad.{u} where
  app _ := TypeCat.ofHom optionFilterFn
  naturality _ _ _ := by
    ext o; dsimp [Monad.pointedOptionMonad_obj]
    rcases o with _ | (_ | _) <;> rfl
  unit _ := by
    ext o; dsimp [Monad.pointedOptionMonad_obj]
    rcases o with _ | _ <;> rfl
  mul _ := by
    ext o; dsimp [Monad.pointedOptionMonad_obj]
    rcases o with _ | (_ | (_ | _)) <;> rfl

/-- Constructive non-vacuity witness on `Type 0`: `optionFilterHalfDistributive` induces a
distributive law between `freeEndofunctorMonad optionFreeAdjunction.{0}` and
`Monad.pointedOptionMonad.{0}`. -/
theorem nonvacuity_halfDistributiveLaw_type0 :
    Nonempty (Monad.DistributiveLaw (freeEndofunctorMonad optionFreeAdjunction.{0})
      Monad.pointedOptionMonad.{0}) :=
  ⟨halfDistributiveLaw optionFreeAdjunction.{0} optionFilterHalfDistributive.{0}⟩

/-- Concrete evaluation check on `Type 0`: filtering a wrapped `OptionFree.pure none` yields
`none`, while `OptionFree.wrap none` is preserved as `some (OptionFree.wrap none)`. -/
theorem optionFilterDistrib_wrap_some_pure_none :
    (halfDistributiveLaw optionFreeAdjunction.{0} optionFilterHalfDistributive.{0}).app Bool
        (.wrap (some (.pure none))) = none ∧
      (halfDistributiveLaw optionFreeAdjunction.{0} optionFilterHalfDistributive.{0}).app Bool
        (.wrap none) = some (.wrap none) := by
  let d : OptionFree (Option Bool) → Option (OptionFree Bool) :=
    (halfDistributiveLaw optionFreeAdjunction.{0} optionFilterHalfDistributive.{0}).app Bool
  have hpure : ∀ mx : Option Bool, d (.pure mx) = Option.map OptionFree.pure mx := fun mx ↦
    congrArg (fun k ↦ k mx)
      (halfDistributiveLaw_app_unit optionFreeAdjunction.{0} optionFilterHalfDistributive.{0} Bool)
  have hwrap : ∀ ox : Option (OptionFree (Option Bool)),
      d (.wrap ox) = Option.map OptionFree.wrap (optionFilterFn (Option.map d ox)) := fun ox ↦
    congrArg (fun k ↦ k ox)
      (halfDistributiveLaw_app_str optionFreeAdjunction.{0} optionFilterHalfDistributive.{0} Bool)
  exact ⟨by change d (.wrap (some (.pure none))) = none
            rw [hwrap (some (.pure none)), Option.map_some, hpure none]; rfl,
    by change d (.wrap none) = some (.wrap none)
       rw [hwrap none]; rfl⟩

end NonVacuityWitness

end Papers.arxiv_2504_19389
