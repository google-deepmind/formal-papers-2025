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

public import Papers.arxiv_2504_19389.CartesianLift

/-!
# Lifting Cartesian Monads to Internal Categories

Formalization of Appendix B Theorem 2172 (`directories.tex` lines 2172–2174) from Owen Lynch and
Markus Lohmayer, *"Directories: A Convenient and Well-Behaved Formalism for Hierarchical
Organization in Categorical Systems Theory"* (`arXiv:2504.19389v2`), building on `CartesianLift`.

## Main declarations

* `mapInternalCatTwoFunctor`, `mapInternalFunctorOfNatTrans`, `internalCatStrictTwoCatObj`,
  `InternalCatTwoMonad`, `liftMonadUnitInternalFunctor`, `liftMonadMulInternalFunctor`,
  `liftInternalCatTwoMonad`, `liftInternalCatTwoMonad_obj`, `liftInternalCatTwoMonad_span`:
  Theorem 2172 lifting any cartesian monad on a locally cartesian category `C` to
  `InternalCategory C`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_19389

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Bicategory

universe v u v₁ v₂ u₁ u₂

section Theorem2172AndCorollary2176

/-! #### Theorem 2172: Lifting Pullback-Preserving Functors & Cartesian Monads to `Cat(C)` -/

/-- Strict 2-functor `Cat(F) : InternalCategory C → InternalCategory D` induced by any
pullback-preserving functor `F : C ⥤ D` when `C` has pullbacks (Theorem 2172). -/
noncomputable def mapInternalCatTwoFunctor {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F] :
    StrictPseudofunctor (InternalCategory C) (InternalCategory D) :=
  StrictPseudofunctor.mk''
    { obj E := mapInternalCategory F E
      map p := ⟨mapInternalFunctor F p.1⟩
      map₂ α := mapInternalNatTrans F α
      map_id E := InternalFunctorHom.ext (InternalFunctor.ext (F.map_id E.obj) (F.map_id E.mor))
      map_comp p q := InternalFunctorHom.ext
        (InternalFunctor.ext (F.map_comp p.1.obj q.1.obj) (F.map_comp p.1.map q.1.map))
      map₂_id p := InternalNatTrans.ext (F.map_comp p.1.obj _)
      map₂_comp α β := InternalNatTrans.ext
        (mapInternalCategory_compGeneralized F _ α.app β.app _)
      map₂_whisker_left {A B D'} p {q₁ q₂} α := by
        refine InternalNatTrans.ext ?_
        let fp : mapInternalCategory F A ⟶ mapInternalCategory F B := ⟨mapInternalFunctor F p.1⟩
        let fq₁ : mapInternalCategory F B ⟶ mapInternalCategory F D' := ⟨mapInternalFunctor F q₁.1⟩
        let fq₂ : mapInternalCategory F B ⟶ mapInternalCategory F D' := ⟨mapInternalFunctor F q₂.1⟩
        let fcomp₁ : mapInternalCategory F A ⟶ mapInternalCategory F D' :=
          ⟨mapInternalFunctor F (p.1.comp q₁.1)⟩
        let fcomp₂ : mapInternalCategory F A ⟶ mapInternalCategory F D' :=
          ⟨mapInternalFunctor F (p.1.comp q₂.1)⟩
        have hL : fcomp₁ = fp ≫ fq₁ := InternalFunctorHom.ext (InternalFunctor.ext
          (F.map_comp p.1.obj q₁.1.obj) (F.map_comp p.1.map q₁.1.map))
        have hR : fp ≫ fq₂ = fcomp₂ := InternalFunctorHom.ext (InternalFunctor.ext
          (F.map_comp p.1.obj q₂.1.obj).symm (F.map_comp p.1.map q₂.1.map).symm)
        have hcomp := compGeneralized_id_conjR (mapInternalCategory F D')
          (u := (F.map p.1.obj ≫ F.map α.app :
            (mapInternalCategory F A).obj ⟶ (mapInternalCategory F D').mor))
          (s := (eqToHom hL).app) (t := (eqToHom hR).app)
          (ut := by
            rw [InternalNatTrans.hom_eqToHom_app]
            have h1 : F.map α.app ≫ F.map D'.tgt = F.map q₂.1.obj := by
              rw [← F.map_comp α.app D'.tgt, α.app_tgt]
            have h2 : F.map D'.idMor ≫ F.map D'.src = 𝟙 (F.obj D'.obj) := by
              rw [← F.map_comp D'.idMor D'.src, D'.id_src, F.map_id]
            change (F.map p.1.obj ≫ F.map α.app) ≫ F.map D'.tgt =
              ((F.map p.1.obj ≫ F.map q₂.1.obj) ≫ F.map D'.idMor) ≫ F.map D'.src
            rw [Category.assoc (F.map p.1.obj), h1,
              Category.assoc (F.map p.1.obj ≫ F.map q₂.1.obj), h2, Category.comp_id])
          (sut := by
            rw [InternalNatTrans.hom_eqToHom_app hL, InternalCategory.compGeneralized_src]
            have h1 : F.map D'.idMor ≫ F.map D'.tgt = 𝟙 (F.obj D'.obj) := by
              rw [← F.map_comp D'.idMor D'.tgt, D'.id_tgt, F.map_id]
            have h2 : F.map α.app ≫ F.map D'.src = F.map q₁.1.obj := by
              rw [← F.map_comp α.app D'.src, α.app_src]
            change ((F.map (p.1.obj ≫ q₁.1.obj)) ≫ F.map D'.idMor) ≫ F.map D'.tgt =
              (F.map p.1.obj ≫ F.map α.app) ≫ F.map D'.src
            rw [F.map_comp p.1.obj q₁.1.obj, Category.assoc _ (F.map D'.idMor), h1,
              Category.comp_id, Category.assoc (F.map p.1.obj), h2])
          (by
            rw [InternalNatTrans.hom_eqToHom_app hL]
            have h1 : F.map α.app ≫ F.map D'.src = F.map q₁.1.obj := by
              rw [← F.map_comp α.app D'.src, α.app_src]
            change F.map (p.1.obj ≫ q₁.1.obj) ≫ F.map D'.idMor =
              (F.map p.1.obj ≫ F.map α.app) ≫ F.map D'.src ≫ F.map D'.idMor
            rw [F.map_comp p.1.obj q₁.1.obj, ← h1]
            simp only [Category.assoc])
          (by
            rw [InternalNatTrans.hom_eqToHom_app hR]
            have h1 : F.map α.app ≫ F.map D'.tgt = F.map q₂.1.obj := by
              rw [← F.map_comp α.app D'.tgt, α.app_tgt]
            change (F.map p.1.obj ≫ F.map q₂.1.obj) ≫ F.map D'.idMor =
              (F.map p.1.obj ≫ F.map α.app) ≫ F.map D'.tgt ≫ F.map D'.idMor
            rw [← h1]
            simp only [Category.assoc])
        change F.map (p.1.obj ≫ α.app) =
          (eqToHom hL ≫ fp ◁ mapInternalNatTrans F α ≫ eqToHom hR).app
        rw [F.map_comp]
        exact hcomp.symm
      map₂_whisker_right {A B D' p₁ p₂} α q := by
        refine InternalNatTrans.ext ?_
        let fp₁ : mapInternalCategory F A ⟶ mapInternalCategory F B := ⟨mapInternalFunctor F p₁.1⟩
        let fp₂ : mapInternalCategory F A ⟶ mapInternalCategory F B := ⟨mapInternalFunctor F p₂.1⟩
        let fq : mapInternalCategory F B ⟶ mapInternalCategory F D' := ⟨mapInternalFunctor F q.1⟩
        let fcomp₁ : mapInternalCategory F A ⟶ mapInternalCategory F D' :=
          ⟨mapInternalFunctor F (p₁.1.comp q.1)⟩
        let fcomp₂ : mapInternalCategory F A ⟶ mapInternalCategory F D' :=
          ⟨mapInternalFunctor F (p₂.1.comp q.1)⟩
        have hL : fcomp₁ = fp₁ ≫ fq := InternalFunctorHom.ext (InternalFunctor.ext
          (F.map_comp p₁.1.obj q.1.obj) (F.map_comp p₁.1.map q.1.map))
        have hR : fp₂ ≫ fq = fcomp₂ := InternalFunctorHom.ext (InternalFunctor.ext
          (F.map_comp p₂.1.obj q.1.obj).symm (F.map_comp p₂.1.map q.1.map).symm)
        have hcomp := compGeneralized_id_conjR (mapInternalCategory F D')
          (u := (F.map α.app ≫ F.map q.1.map :
            (mapInternalCategory F A).obj ⟶ (mapInternalCategory F D').mor))
          (s := (eqToHom hL).app) (t := (eqToHom hR).app)
          (ut := by
            rw [InternalNatTrans.hom_eqToHom_app]
            change (F.map α.app ≫ F.map q.1.map) ≫ F.map D'.tgt =
              ((F.map p₂.1.obj ≫ F.map q.1.obj) ≫ F.map D'.idMor) ≫ F.map D'.src
            have h1 : (F.map α.app ≫ F.map q.1.map) ≫ F.map D'.tgt =
                F.map p₂.1.obj ≫ F.map q.1.obj := by
              rw [Category.assoc (F.map α.app), ← F.map_comp q.1.map D'.tgt, q.1.map_tgt,
                F.map_comp, ← Category.assoc, ← F.map_comp α.app B.tgt, α.app_tgt]
            have h2 : F.map D'.idMor ≫ F.map D'.src = 𝟙 (F.obj D'.obj) := by
              rw [← F.map_comp D'.idMor D'.src, D'.id_src, F.map_id]
            rw [h1, Category.assoc (F.map p₂.1.obj ≫ F.map q.1.obj), h2, Category.comp_id])
          (sut := by
            have hs1 : (eqToHom hL).app = F.map (p₁.1.obj ≫ q.1.obj) ≫ F.map D'.idMor :=
              InternalNatTrans.hom_eqToHom_app hL
            have hs2 : (eqToHom hR).app =
                (F.map p₂.1.obj ≫ F.map q.1.obj) ≫ F.map D'.idMor :=
              InternalNatTrans.hom_eqToHom_app hR
            have h1 : F.map D'.idMor ≫ F.map D'.tgt = 𝟙 (F.obj D'.obj) := by
              rw [← F.map_comp D'.idMor D'.tgt, D'.id_tgt, F.map_id]
            have h2 : (F.map α.app ≫ F.map q.1.map) ≫ F.map D'.src =
                F.map (p₁.1.obj ≫ q.1.obj) := by
              rw [Category.assoc (F.map α.app), ← F.map_comp q.1.map D'.src, q.1.map_src,
                F.map_comp, ← Category.assoc, ← F.map_comp α.app B.src, α.app_src,
                ← F.map_comp p₁.1.obj q.1.obj]
            rw [hs1, InternalCategory.compGeneralized_src]
            change (F.map (p₁.1.obj ≫ q.1.obj) ≫ F.map D'.idMor) ≫ F.map D'.tgt =
              (F.map α.app ≫ F.map q.1.map) ≫ F.map D'.src
            rw [Category.assoc _ (F.map D'.idMor), h1, Category.comp_id, h2])
          (by
            rw [InternalNatTrans.hom_eqToHom_app]
            change F.map (p₁.1.obj ≫ q.1.obj) ≫ F.map D'.idMor =
              (F.map α.app ≫ F.map q.1.map) ≫ F.map D'.src ≫ F.map D'.idMor
            have he : p₁.1.obj ≫ q.1.obj = (α.app ≫ q.1.map) ≫ D'.src := by
              rw [Category.assoc, q.1.map_src, ← Category.assoc, α.app_src]
            rw [he, F.map_comp, F.map_comp α.app q.1.map, Category.assoc, Category.assoc])
          (by
            rw [InternalNatTrans.hom_eqToHom_app]
            change (F.map p₂.1.obj ≫ F.map q.1.obj) ≫ F.map D'.idMor =
              (F.map α.app ≫ F.map q.1.map) ≫ F.map D'.tgt ≫ F.map D'.idMor
            have he : p₂.1.obj ≫ q.1.obj = (α.app ≫ q.1.map) ≫ D'.tgt := by
              rw [Category.assoc, q.1.map_tgt, ← Category.assoc, α.app_tgt]
            rw [← F.map_comp p₂.1.obj q.1.obj, he, F.map_comp, F.map_comp α.app q.1.map,
              Category.assoc, Category.assoc])
        change F.map (α.app ≫ q.1.map) =
          (eqToHom hL ≫ mapInternalNatTrans F α ▷ fq ≫ eqToHom hR).app
        rw [F.map_comp]
        exact hcomp.symm }

/-- Any natural transformation `α : F ⟶ G` between pullback-preserving functors induces internal
functors `mapInternalCategory F E → mapInternalCategory G E`. -/
@[expose, simps]
noncomputable def mapInternalFunctorOfNatTrans {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]
    {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D}
    [PreservesLimitsOfShape WalkingCospan F] [PreservesLimitsOfShape WalkingCospan G]
    (α : F ⟶ G) (E : InternalCategory C) :
    InternalFunctor (mapInternalCategory F E) (mapInternalCategory G E) where
  obj := α.app E.obj
  map := α.app E.mor
  map_src := (α.naturality E.src).symm
  map_tgt := (α.naturality E.tgt).symm
  idMor_map := α.naturality E.idMor
  compMor_map := by
    have hsq : (F.map E.fst ≫ α.app E.mor) ≫ G.map E.tgt =
        (F.map E.snd ≫ α.app E.mor) ≫ G.map E.src := by
      rw [Category.assoc, ← α.naturality E.tgt, ← Category.assoc, ← F.map_comp,
        E.isPullback.w, F.map_comp, Category.assoc, α.naturality E.src, ← Category.assoc]
    change F.map E.compMor ≫ α.app E.mor =
      (E.isPullback.map G).lift (F.map E.fst ≫ α.app E.mor)
        (F.map E.snd ≫ α.app E.mor) hsq ≫ G.map E.compMor
    have hl : (E.isPullback.map G).lift (F.map E.fst ≫ α.app E.mor)
        (F.map E.snd ≫ α.app E.mor) hsq = α.app E.compDom :=
      (E.isPullback.map G).hom_ext
        (by
          have h1 : (E.isPullback.map G).lift (F.map E.fst ≫ α.app E.mor)
              (F.map E.snd ≫ α.app E.mor) hsq ≫ G.map E.fst = F.map E.fst ≫ α.app E.mor :=
            IsPullback.lift_fst _ _ _ _
          rw [h1]; exact α.naturality E.fst)
        (by
          have h2 : (E.isPullback.map G).lift (F.map E.fst ≫ α.app E.mor)
              (F.map E.snd ≫ α.app E.mor) hsq ≫ G.map E.snd = F.map E.snd ≫ α.app E.mor :=
            IsPullback.lift_snd _ _ _ _
          rw [h2]; exact α.naturality E.snd)
    rw [hl, α.naturality E.compMor]

/-- 1-naturality of `mapInternalFunctorOfNatTrans α` with respect to `InternalFunctor`s. -/
theorem mapInternalFunctorOfNatTrans_naturality {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]
    {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D}
    [PreservesLimitsOfShape WalkingCospan F] [PreservesLimitsOfShape WalkingCospan G]
    (α : F ⟶ G) {E B : InternalCategory C} (p : InternalFunctor E B) :
    (mapInternalFunctor F p).comp (mapInternalFunctorOfNatTrans α B) =
      (mapInternalFunctorOfNatTrans α E).comp (mapInternalFunctor G p) :=
  InternalFunctor.ext (α.naturality p.obj) (α.naturality p.map)

/-- Strict 2-naturality of `mapInternalFunctorOfNatTrans α` with respect to `InternalNatTrans`. -/
theorem mapInternalFunctorOfNatTrans_twoNatural {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]
    {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D}
    [PreservesLimitsOfShape WalkingCospan F] [PreservesLimitsOfShape WalkingCospan G]
    (α : F ⟶ G) {E B : InternalCategory C} {p q : E ⟶ B} (θ : p ⟶ q) :
    let fp : mapInternalCategory F E ⟶ mapInternalCategory F B := ⟨mapInternalFunctor F p.1⟩
    let fq : mapInternalCategory F E ⟶ mapInternalCategory F B := ⟨mapInternalFunctor F q.1⟩
    let gp : mapInternalCategory G E ⟶ mapInternalCategory G B := ⟨mapInternalFunctor G p.1⟩
    let gq : mapInternalCategory G E ⟶ mapInternalCategory G B := ⟨mapInternalFunctor G q.1⟩
    let αE : mapInternalCategory F E ⟶ mapInternalCategory G E :=
      ⟨mapInternalFunctorOfNatTrans α E⟩
    let αB : mapInternalCategory F B ⟶ mapInternalCategory G B :=
      ⟨mapInternalFunctorOfNatTrans α B⟩
    have hq_nat : fq ≫ αB = αE ≫ gq :=
      InternalFunctorHom.ext (mapInternalFunctorOfNatTrans_naturality α q.1)
    have hp_nat : fp ≫ αB = αE ≫ gp :=
      InternalFunctorHom.ext (mapInternalFunctorOfNatTrans_naturality α p.1)
    ((mapInternalNatTrans F θ : fp ⟶ fq) ▷ αB) ≫ eqToHom hq_nat =
      eqToHom hp_nat ≫ (αE ◁ (mapInternalNatTrans G θ : gp ⟶ gq)) := by
  intro fp fq gp gq αE αB hq_nat hp_nat
  refine InternalNatTrans.ext ?_
  let GB := mapInternalCategory G B
  have hcomm : F.map θ.app ≫ α.app B.mor = α.app E.obj ≫ G.map θ.app := α.naturality θ.app
  have hlhs : (((mapInternalNatTrans F θ : fp ⟶ fq) ▷ αB) ≫ eqToHom hq_nat).app =
      α.app E.obj ≫ G.map θ.app := by
    change GB.compGeneralized (F.map θ.app ≫ α.app B.mor) (eqToHom hq_nat).app _ = _
    refine (compGeneralized_ext GB hcomm ?_).trans
      (GB.compGeneralized_id (α.app E.obj ≫ G.map θ.app))
    rw [InternalNatTrans.hom_eqToHom_app]
    change (F.map q.1.obj ≫ α.app B.obj) ≫ G.map B.idMor =
      (α.app E.obj ≫ G.map θ.app) ≫ G.map B.tgt ≫ G.map B.idMor
    rw [α.naturality q.1.obj, ← θ.app_tgt, G.map_comp θ.app B.tgt,
      Category.assoc (α.app E.obj), Category.assoc (α.app E.obj), Category.assoc (G.map θ.app)]
  have hrhs : (eqToHom hp_nat ≫ (αE ◁ (mapInternalNatTrans G θ : gp ⟶ gq))).app =
      α.app E.obj ≫ G.map θ.app := by
    change GB.compGeneralized (eqToHom hp_nat).app (α.app E.obj ≫ G.map θ.app) _ = _
    refine (compGeneralized_ext GB ?_ rfl).trans
      (GB.id_compGeneralized (α.app E.obj ≫ G.map θ.app))
    rw [InternalNatTrans.hom_eqToHom_app]
    change (F.map p.1.obj ≫ α.app B.obj) ≫ G.map B.idMor =
      (α.app E.obj ≫ G.map θ.app) ≫ G.map B.src ≫ G.map B.idMor
    rw [α.naturality p.1.obj, ← θ.app_src, G.map_comp θ.app B.src,
      Category.assoc (α.app E.obj), Category.assoc (α.app E.obj), Category.assoc (G.map θ.app)]
  exact hlhs.trans hrhs.symm

/-- `InternalCategory C` packaged as an object of `StrictTwoCatObj`. -/
@[expose] noncomputable def internalCatStrictTwoCatObj (C : Type u) [Category.{v} C] :
    StrictTwoCatObj.{v, v, max u v} where
  carrier := InternalCategory C
  bicat := instBicategoryInternalCategory C
  strict := instStrictBicategoryInternalCategory C

/-- Strict 2-monad on `InternalCategory C`, matching `CatTwoMonad` (a monad on
`internalCatStrictTwoCatObj C` in `StrictTwoCatObj`). -/
structure InternalCatTwoMonad (C : Type u) [Category.{v} C] where
  /-- Underlying strict 2-functor on `InternalCategory C`. -/
  toStrictPseudofunctor : StrictPseudofunctor (InternalCategory C) (InternalCategory C)
  /-- Strict 2-natural unit. -/
  η : StrictTwoCatNatTrans (B := internalCatStrictTwoCatObj C)
    (D := internalCatStrictTwoCatObj C)
    ⟨StrictPseudofunctor.id (internalCatStrictTwoCatObj C).carrier⟩ ⟨toStrictPseudofunctor⟩
  /-- Strict 2-natural multiplication. -/
  μ : StrictTwoCatNatTrans (B := internalCatStrictTwoCatObj C)
    (D := internalCatStrictTwoCatObj C)
    ⟨toStrictPseudofunctor.comp toStrictPseudofunctor⟩ ⟨toStrictPseudofunctor⟩
  /-- Associativity of multiplication on each internal category `E`. -/
  assoc (E : InternalCategory C) :
    toStrictPseudofunctor.map (μ.app E) ≫ μ.app E =
      μ.app (toStrictPseudofunctor.obj E) ≫ μ.app E
  /-- Left unit law on each internal category `E`. -/
  left_unit (E : InternalCategory C) :
    η.app (toStrictPseudofunctor.obj E) ≫ μ.app E = 𝟙 (toStrictPseudofunctor.obj E)
  /-- Right unit law on each internal category `E`. -/
  right_unit (E : InternalCategory C) :
    toStrictPseudofunctor.map (η.app E) ≫ μ.app E = 𝟙 (toStrictPseudofunctor.obj E)

/-- Every `InternalCatTwoMonad C` is a `Bicategory.Monad` in `StrictTwoCatObj`. -/
@[instance_reducible]
noncomputable def InternalCatTwoMonad.toBicategoryMonad {C : Type u} [Category.{v} C]
    (M : InternalCatTwoMonad C) :
    Bicategory.Monad (B := StrictTwoCatObj)
      (⟨M.toStrictPseudofunctor⟩ : internalCatStrictTwoCatObj C ⟶ internalCatStrictTwoCatObj C)
      where
  one := M.η
  mul := M.μ
  one_mul := StrictTwoCatNatTrans.ext (funext fun E ↦ M.right_unit E)
  mul_one := StrictTwoCatNatTrans.ext (funext fun E ↦ M.left_unit E)
  mul_assoc := StrictTwoCatNatTrans.ext (funext fun E ↦ by
    change M.toStrictPseudofunctor.map (M.μ.app E) ≫ M.μ.app E =
      𝟙 _ ≫ M.μ.app (M.toStrictPseudofunctor.obj E) ≫ M.μ.app E
    rw [Category.id_comp]; exact M.assoc E)

/-- Unit `InternalFunctor` induced by `T.η` on `E : InternalCategory C`. -/
@[expose, simps]
noncomputable def liftMonadUnitInternalFunctor {C : Type u} [Category.{v} C] [HasPullbacks C]
    (T : CategoryTheory.Monad C) [PreservesLimitsOfShape WalkingCospan (T : C ⥤ C)]
    (E : InternalCategory C) : InternalFunctor E (mapInternalCategory (T : C ⥤ C) E) where
  obj := (T.η.app E.obj : E.obj ⟶ T.obj E.obj)
  map := (T.η.app E.mor : E.mor ⟶ T.obj E.mor)
  map_src := (T.η.naturality E.src).symm
  map_tgt := (T.η.naturality E.tgt).symm
  idMor_map := T.η.naturality E.idMor
  compMor_map := by
    let ηMor : E.mor ⟶ T.obj E.mor := T.η.app E.mor
    let ηDom : E.compDom ⟶ T.obj E.compDom := T.η.app E.compDom
    have hsq : (E.fst ≫ ηMor) ≫ T.toFunctor.map E.tgt =
        (E.snd ≫ ηMor) ≫ T.toFunctor.map E.src := by
      have htgt : ηMor ≫ T.toFunctor.map E.tgt = E.tgt ≫ T.η.app E.obj :=
        (T.η.naturality E.tgt).symm
      have hsrc : E.src ≫ T.η.app E.obj = ηMor ≫ T.toFunctor.map E.src := T.η.naturality E.src
      rw [Category.assoc, htgt, ← Category.assoc, E.isPullback.w, Category.assoc, hsrc,
        ← Category.assoc]
    have hl : (E.isPullback.map (T : C ⥤ C)).lift (E.fst ≫ ηMor) (E.snd ≫ ηMor) hsq = ηDom :=
      (E.isPullback.map (T : C ⥤ C)).hom_ext
        (by
          have h1 : (E.isPullback.map (T : C ⥤ C)).lift (E.fst ≫ ηMor) (E.snd ≫ ηMor) hsq ≫
              T.toFunctor.map E.fst = E.fst ≫ ηMor := IsPullback.lift_fst _ _ _ _
          rw [h1]; exact T.η.naturality E.fst)
        (by
          have h2 : (E.isPullback.map (T : C ⥤ C)).lift (E.fst ≫ ηMor) (E.snd ≫ ηMor) hsq ≫
              T.toFunctor.map E.snd = E.snd ≫ ηMor := IsPullback.lift_snd _ _ _ _
          rw [h2]; exact T.η.naturality E.snd)
    change E.compMor ≫ ηMor =
      (E.isPullback.map (T : C ⥤ C)).lift (E.fst ≫ ηMor) (E.snd ≫ ηMor) hsq ≫
        T.toFunctor.map E.compMor
    rw [hl]; exact T.η.naturality E.compMor

/-- Multiplication `InternalFunctor` induced by `T.μ` on `E : InternalCategory C`. -/
@[expose, simps]
noncomputable def liftMonadMulInternalFunctor {C : Type u} [Category.{v} C] [HasPullbacks C]
    (T : CategoryTheory.Monad C) [PreservesLimitsOfShape WalkingCospan (T : C ⥤ C)]
    (E : InternalCategory C) :
    InternalFunctor (mapInternalCategory (T : C ⥤ C) (mapInternalCategory (T : C ⥤ C) E))
      (mapInternalCategory (T : C ⥤ C) E) where
  obj := (T.μ.app E.obj : T.obj (T.obj E.obj) ⟶ T.obj E.obj)
  map := (T.μ.app E.mor : T.obj (T.obj E.mor) ⟶ T.obj E.mor)
  map_src := (T.μ.naturality E.src).symm
  map_tgt := (T.μ.naturality E.tgt).symm
  idMor_map := T.μ.naturality E.idMor
  compMor_map := by
    let μMor : T.obj (T.obj E.mor) ⟶ T.obj E.mor := T.μ.app E.mor
    let μDom : T.obj (T.obj E.compDom) ⟶ T.obj E.compDom := T.μ.app E.compDom
    let pb := E.isPullback.map (T : C ⥤ C)
    have hsq : (T.toFunctor.map (T.toFunctor.map E.fst) ≫ μMor) ≫ T.toFunctor.map E.tgt =
        (T.toFunctor.map (T.toFunctor.map E.snd) ≫ μMor) ≫ T.toFunctor.map E.src := by
      have htgt : μMor ≫ T.toFunctor.map E.tgt =
          T.toFunctor.map (T.toFunctor.map E.tgt) ≫ T.μ.app E.obj :=
        (T.μ.naturality E.tgt).symm
      have hsrc : T.toFunctor.map (T.toFunctor.map E.src) ≫ T.μ.app E.obj =
          μMor ≫ T.toFunctor.map E.src :=
        T.μ.naturality E.src
      rw [Category.assoc, htgt, ← Category.assoc, ← T.toFunctor.map_comp, ← T.toFunctor.map_comp,
        E.isPullback.w, T.toFunctor.map_comp, T.toFunctor.map_comp, Category.assoc, hsrc,
        ← Category.assoc]
    have hl : pb.lift (T.toFunctor.map (T.toFunctor.map E.fst) ≫ μMor)
        (T.toFunctor.map (T.toFunctor.map E.snd) ≫ μMor) hsq = μDom :=
      pb.hom_ext
        (by
          have h1 : pb.lift (T.toFunctor.map (T.toFunctor.map E.fst) ≫ μMor)
              (T.toFunctor.map (T.toFunctor.map E.snd) ≫ μMor) hsq ≫
              T.toFunctor.map E.fst = T.toFunctor.map (T.toFunctor.map E.fst) ≫ μMor :=
            IsPullback.lift_fst _ _ _ _
          rw [h1]; exact T.μ.naturality E.fst)
        (by
          have h2 : pb.lift (T.toFunctor.map (T.toFunctor.map E.fst) ≫ μMor)
              (T.toFunctor.map (T.toFunctor.map E.snd) ≫ μMor) hsq ≫
              T.toFunctor.map E.snd = T.toFunctor.map (T.toFunctor.map E.snd) ≫ μMor :=
            IsPullback.lift_snd _ _ _ _
          rw [h2]; exact T.μ.naturality E.snd)
    change T.toFunctor.map (T.toFunctor.map E.compMor) ≫ μMor =
      pb.lift (T.toFunctor.map (T.toFunctor.map E.fst) ≫ μMor)
        (T.toFunctor.map (T.toFunctor.map E.snd) ≫ μMor) hsq ≫ T.toFunctor.map E.compMor
    rw [hl]; exact T.μ.naturality E.compMor

/-- Theorem 2172 (`directories.tex` lines 2172–2174): lifting a cartesian monad `(T, hT)` on a
locally cartesian category `C` (`[HasPullbacks C]`) to a strict 2-monad `Cat(T)` on
`InternalCategory C` whose action on underlying spans sends `E.obj ← E.mor → E.obj` to
`T.obj E.obj ← T.obj E.mor → T.obj E.obj`. -/
noncomputable def liftInternalCatTwoMonad {C : Type u} [Category.{v} C] [HasPullbacks C]
    (T : CategoryTheory.Monad C) (hT : IsCartesianMonad T) :
    InternalCatTwoMonad C :=
  let _ : PreservesLimitsOfShape WalkingCospan (T : C ⥤ C) := hT.preservesPullbacks
  let F := mapInternalCatTwoFunctor (T : C ⥤ C)
  have hη_nat : ∀ {E B : InternalCategory C} (p : E ⟶ B),
      (⟨p.1.comp (liftMonadUnitInternalFunctor T B)⟩ :
        (⟨StrictPseudofunctor.id (InternalCategory C)⟩ :
          internalCatStrictTwoCatObj C ⟶ internalCatStrictTwoCatObj C).1.obj E ⟶
        (⟨F⟩ : internalCatStrictTwoCatObj C ⟶ internalCatStrictTwoCatObj C).1.obj B) =
        ⟨(liftMonadUnitInternalFunctor T E).comp (mapInternalFunctor (T : C ⥤ C) p.1)⟩ :=
    fun p ↦ InternalFunctorHom.ext
      (InternalFunctor.ext (T.η.naturality p.1.obj) (T.η.naturality p.1.map))
  have hμ_nat : ∀ {E B : InternalCategory C} (p : E ⟶ B),
      (⟨(mapInternalFunctor (T : C ⥤ C) (mapInternalFunctor (T : C ⥤ C) p.1)).comp
          (liftMonadMulInternalFunctor T B)⟩ :
        (⟨F.comp F⟩ :
          internalCatStrictTwoCatObj C ⟶ internalCatStrictTwoCatObj C).1.obj E ⟶
        (⟨F⟩ : internalCatStrictTwoCatObj C ⟶ internalCatStrictTwoCatObj C).1.obj B) =
        ⟨(liftMonadMulInternalFunctor T E).comp (mapInternalFunctor (T : C ⥤ C) p.1)⟩ :=
    fun p ↦ InternalFunctorHom.ext (InternalFunctor.ext
      (T.μ.naturality p.1.obj) (T.μ.naturality p.1.map))
  { toStrictPseudofunctor := F
    η :=
      { app E := (⟨liftMonadUnitInternalFunctor T E⟩ :
          (⟨StrictPseudofunctor.id (InternalCategory C)⟩ :
            internalCatStrictTwoCatObj C ⟶ internalCatStrictTwoCatObj C).1.obj E ⟶
          (⟨F⟩ : internalCatStrictTwoCatObj C ⟶ internalCatStrictTwoCatObj C).1.obj E)
        naturality {E B} p := hη_nat p
        twoNatural {E B p q} θ := by
          refine InternalNatTrans.ext ?_
          let E' : InternalCategory C := E
          let B' : InternalCategory C := B
          let p' : E' ⟶ B' := p
          let q' : E' ⟶ B' := q
          let θ' : p' ⟶ q' := θ
          let TB := mapInternalCategory (T : C ⥤ C) B'
          let ηE : E' ⟶ mapInternalCategory (T : C ⥤ C) E' := ⟨liftMonadUnitInternalFunctor T E'⟩
          let ηB : B' ⟶ TB := ⟨liftMonadUnitInternalFunctor T B'⟩
          let Tp : mapInternalCategory (T : C ⥤ C) E' ⟶ TB :=
            ⟨mapInternalFunctor (T : C ⥤ C) p'.1⟩
          let Tq : mapInternalCategory (T : C ⥤ C) E' ⟶ TB :=
            ⟨mapInternalFunctor (T : C ⥤ C) q'.1⟩
          have hq_nat : q' ≫ ηB = ηE ≫ Tq := hη_nat q'
          have hp_nat : p' ≫ ηB = ηE ≫ Tp := hη_nat p'
          let u : E'.obj ⟶ TB.mor :=
            (T.η.app E'.obj : E'.obj ⟶ T.obj E'.obj) ≫ T.toFunctor.map θ'.app
          have hlhs : ((θ' ▷ ηB) ≫ eqToHom hq_nat).app = u := by
            change TB.compGeneralized (θ'.app ≫ (T.η.app B'.mor : B'.mor ⟶ TB.mor))
              (eqToHom hq_nat).app _ = u
            refine (compGeneralized_ext TB (T.η.naturality θ'.app) ?_).trans
              (TB.compGeneralized_id u)
            rw [InternalNatTrans.hom_eqToHom_app]
            change (q'.1.obj ≫ (T.η.app B'.obj : B'.obj ⟶ TB.obj)) ≫ T.toFunctor.map B'.idMor =
              ((T.η.app E'.obj : E'.obj ⟶ T.obj E'.obj) ≫ T.toFunctor.map θ'.app) ≫
                T.toFunctor.map B'.tgt ≫ T.toFunctor.map B'.idMor
            have h1 : q'.1.obj ≫ (T.η.app B'.obj : B'.obj ⟶ TB.obj) =
                (T.η.app E'.obj : E'.obj ⟶ T.obj E'.obj) ≫ T.toFunctor.map θ'.app ≫
                  T.toFunctor.map B'.tgt := by
              rw [← T.toFunctor.map_comp θ'.app B'.tgt, θ'.app_tgt]
              exact T.η.naturality q'.1.obj
            rw [h1, Category.assoc (T.η.app E'.obj : E'.obj ⟶ T.obj E'.obj),
              Category.assoc (T.toFunctor.map θ'.app)]
            exact (Category.assoc _ _ _).symm
          have hrhs : (eqToHom hp_nat ≫
              (ηE ◁ (mapInternalNatTrans (T : C ⥤ C) θ' : Tp ⟶ Tq))).app = u := by
            change TB.compGeneralized (eqToHom hp_nat).app u _ = u
            refine (compGeneralized_ext TB ?_ rfl).trans (TB.id_compGeneralized u)
            rw [InternalNatTrans.hom_eqToHom_app]
            change (p'.1.obj ≫ (T.η.app B'.obj : B'.obj ⟶ TB.obj)) ≫ T.toFunctor.map B'.idMor =
              ((T.η.app E'.obj : E'.obj ⟶ T.obj E'.obj) ≫ T.toFunctor.map θ'.app) ≫
                T.toFunctor.map B'.src ≫ T.toFunctor.map B'.idMor
            have h1 : p'.1.obj ≫ (T.η.app B'.obj : B'.obj ⟶ TB.obj) =
                (T.η.app E'.obj : E'.obj ⟶ T.obj E'.obj) ≫ T.toFunctor.map θ'.app ≫
                  T.toFunctor.map B'.src := by
              rw [← T.toFunctor.map_comp θ'.app B'.src, θ'.app_src]
              exact T.η.naturality p'.1.obj
            rw [h1, Category.assoc (T.η.app E'.obj : E'.obj ⟶ T.obj E'.obj),
              Category.assoc (T.toFunctor.map θ'.app)]
            exact (Category.assoc _ _ _).symm
          exact hlhs.trans hrhs.symm }
    μ :=
      { app E := (⟨liftMonadMulInternalFunctor T E⟩ :
          (⟨F.comp F⟩ :
            internalCatStrictTwoCatObj C ⟶ internalCatStrictTwoCatObj C).1.obj E ⟶
          (⟨F⟩ : internalCatStrictTwoCatObj C ⟶ internalCatStrictTwoCatObj C).1.obj E)
        naturality {E B} p := hμ_nat p
        twoNatural {E B p q} θ := by
          refine InternalNatTrans.ext ?_
          let E' : InternalCategory C := E
          let B' : InternalCategory C := B
          let p' : E' ⟶ B' := p
          let q' : E' ⟶ B' := q
          let θ' : p' ⟶ q' := θ
          let TB := mapInternalCategory (T : C ⥤ C) B'
          let TTE := mapInternalCategory (T : C ⥤ C) (mapInternalCategory (T : C ⥤ C) E')
          let TTB := mapInternalCategory (T : C ⥤ C) TB
          let μE : TTE ⟶ mapInternalCategory (T : C ⥤ C) E' := ⟨liftMonadMulInternalFunctor T E'⟩
          let μB : TTB ⟶ TB := ⟨liftMonadMulInternalFunctor T B'⟩
          let Tp : mapInternalCategory (T : C ⥤ C) E' ⟶ TB :=
            ⟨mapInternalFunctor (T : C ⥤ C) p'.1⟩
          let Tq : mapInternalCategory (T : C ⥤ C) E' ⟶ TB :=
            ⟨mapInternalFunctor (T : C ⥤ C) q'.1⟩
          let TTp : TTE ⟶ TTB :=
            ⟨mapInternalFunctor (T : C ⥤ C) (mapInternalFunctor (T : C ⥤ C) p'.1)⟩
          let TTq : TTE ⟶ TTB :=
            ⟨mapInternalFunctor (T : C ⥤ C) (mapInternalFunctor (T : C ⥤ C) q'.1)⟩
          have hq_nat : TTq ≫ μB = μE ≫ Tq := hμ_nat q'
          have hp_nat : TTp ≫ μB = μE ≫ Tp := hμ_nat p'
          let u : TTE.obj ⟶ TB.mor :=
            (T.μ.app E'.obj : T.obj (T.obj E'.obj) ⟶ T.obj E'.obj) ≫ T.toFunctor.map θ'.app
          have hlhs :
              ((mapInternalNatTrans (T : C ⥤ C) (mapInternalNatTrans (T : C ⥤ C) θ') :
                  TTp ⟶ TTq) ▷ μB ≫ eqToHom hq_nat).app = u := by
            change TB.compGeneralized
                (T.toFunctor.map (T.toFunctor.map θ'.app) ≫
                  (T.μ.app B'.mor : T.obj (T.obj B'.mor) ⟶ TB.mor))
                (eqToHom hq_nat).app _ = u
            refine (compGeneralized_ext TB (T.μ.naturality θ'.app) ?_).trans
              (TB.compGeneralized_id u)
            rw [InternalNatTrans.hom_eqToHom_app]
            change (T.toFunctor.map (T.toFunctor.map q'.1.obj) ≫
                  (T.μ.app B'.obj : T.obj (T.obj B'.obj) ⟶ TB.obj)) ≫
                T.toFunctor.map B'.idMor =
              ((T.μ.app E'.obj : T.obj (T.obj E'.obj) ⟶ T.obj E'.obj) ≫ T.toFunctor.map θ'.app) ≫
                T.toFunctor.map B'.tgt ≫ T.toFunctor.map B'.idMor
            have h1 : T.toFunctor.map (T.toFunctor.map q'.1.obj) ≫
                  (T.μ.app B'.obj : T.obj (T.obj B'.obj) ⟶ TB.obj) =
                (T.μ.app E'.obj : T.obj (T.obj E'.obj) ⟶ T.obj E'.obj) ≫ T.toFunctor.map θ'.app ≫
                  T.toFunctor.map B'.tgt := by
              rw [← T.toFunctor.map_comp θ'.app B'.tgt, θ'.app_tgt]
              exact T.μ.naturality q'.1.obj
            rw [h1, Category.assoc (T.μ.app E'.obj : T.obj (T.obj E'.obj) ⟶ T.obj E'.obj),
              Category.assoc (T.toFunctor.map θ'.app)]
            exact (Category.assoc _ _ _).symm
          have hrhs : (eqToHom hp_nat ≫
              (μE ◁ (mapInternalNatTrans (T : C ⥤ C) θ' : Tp ⟶ Tq))).app = u := by
            change TB.compGeneralized (eqToHom hp_nat).app u _ = u
            refine (compGeneralized_ext TB ?_ rfl).trans (TB.id_compGeneralized u)
            rw [InternalNatTrans.hom_eqToHom_app]
            change (T.toFunctor.map (T.toFunctor.map p'.1.obj) ≫
                  (T.μ.app B'.obj : T.obj (T.obj B'.obj) ⟶ TB.obj)) ≫
                T.toFunctor.map B'.idMor =
              ((T.μ.app E'.obj : T.obj (T.obj E'.obj) ⟶ T.obj E'.obj) ≫ T.toFunctor.map θ'.app) ≫
                T.toFunctor.map B'.src ≫ T.toFunctor.map B'.idMor
            have h1 : T.toFunctor.map (T.toFunctor.map p'.1.obj) ≫
                  (T.μ.app B'.obj : T.obj (T.obj B'.obj) ⟶ TB.obj) =
                (T.μ.app E'.obj : T.obj (T.obj E'.obj) ⟶ T.obj E'.obj) ≫ T.toFunctor.map θ'.app ≫
                  T.toFunctor.map B'.src := by
              rw [← T.toFunctor.map_comp θ'.app B'.src, θ'.app_src]
              exact T.μ.naturality p'.1.obj
            rw [h1, Category.assoc (T.μ.app E'.obj : T.obj (T.obj E'.obj) ⟶ T.obj E'.obj),
              Category.assoc (T.toFunctor.map θ'.app)]
            exact (Category.assoc _ _ _).symm
          exact hlhs.trans hrhs.symm }
    assoc E := InternalFunctorHom.ext (InternalFunctor.ext (T.assoc E.obj) (T.assoc E.mor))
    left_unit E := InternalFunctorHom.ext
      (InternalFunctor.ext (T.left_unit E.obj) (T.left_unit E.mor))
    right_unit E := InternalFunctorHom.ext
      (InternalFunctor.ext (T.right_unit E.obj) (T.right_unit E.mor)) }

/-- Theorem 2172 span action: `liftInternalCatTwoMonad T hT` sends `E : InternalCategory C` to
`mapInternalCategory (T : C ⥤ C) E` (whose underlying span is
`T.obj E.obj ← T.obj E.mor → T.obj E.obj`). -/
theorem liftInternalCatTwoMonad_obj {C : Type u} [Category.{v} C] [HasPullbacks C]
    (T : CategoryTheory.Monad C) (hT : IsCartesianMonad T) (E : InternalCategory C) :
    (liftInternalCatTwoMonad T hT).toStrictPseudofunctor.obj E =
      let _ : PreservesLimitsOfShape WalkingCospan (T : C ⥤ C) := hT.preservesPullbacks
      mapInternalCategory (T : C ⥤ C) E := by exact rfl

/-- Theorem 2172 span action: `liftInternalCatTwoMonad T hT` sends the underlying span
`E.obj ← E.mor → E.obj` of `E : InternalCategory C` to `T.obj E.obj ← T.obj E.mor → T.obj E.obj`. -/
theorem liftInternalCatTwoMonad_span {C : Type u} [Category.{v} C] [HasPullbacks C]
    (T : CategoryTheory.Monad C) (hT : IsCartesianMonad T) (E : InternalCategory C) :
    ((liftInternalCatTwoMonad T hT).toStrictPseudofunctor.obj E).obj = T.obj E.obj ∧
      ((liftInternalCatTwoMonad T hT).toStrictPseudofunctor.obj E).mor = T.obj E.mor ∧
      ((liftInternalCatTwoMonad T hT).toStrictPseudofunctor.obj E).src ≍ T.toFunctor.map E.src ∧
      ((liftInternalCatTwoMonad T hT).toStrictPseudofunctor.obj E).tgt ≍ T.toFunctor.map E.tgt := by
  let _ : PreservesLimitsOfShape WalkingCospan (T : C ⥤ C) := hT.preservesPullbacks
  exact ⟨rfl, rfl, HEq.rfl, HEq.rfl⟩

end Theorem2172AndCorollary2176

end Papers.arxiv_2504_19389
