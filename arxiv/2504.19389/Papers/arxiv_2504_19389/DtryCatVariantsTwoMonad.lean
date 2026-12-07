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

public import Papers.arxiv_2504_19389.DtryCatTwoMonad
public import Papers.arxiv_2504_19389.TwoAlgebras

/-!
# Companion Strict 2-Monads `DtryCat_≅` and `DtryCat((-)^{op})^{op}`

Formalization of the companion strict 2-monads `DtryCat_≅` and `DtryCat((-)^{op})^{op}` on
`Cat.{u, u}` from Section 3.3–3.4 (`directories.tex` lines 1550–1576) of Owen Lynch and Markus
Lohmayer (`arXiv:2504.19389v2`), together with their strict monad morphisms to `finFamEqMonad`
and `finFamFunEqOpMonad` and non-vacuity witnesses.

## Main declarations

* `dtryCatBijective_iff_finFamFunEqBijective`, `pathFamilyEqFfIso`: bijection-restricted
  `PathFamily` functor into `FinFamEq C`.
* `dtryCatIsoMonad`, `dtryCatIsoToDtryCatMonadHom`, `dtryCatIsoToFinFamEqMonadHom`,
  `dtryCatIsoTwoMonad`: strict 2-monad `DtryCat_≅` and its monad morphism to `finFamEqMonad`.
* `dtryCatOpTwoMonad`, `dtryCatOpToFinFamFunEqOpMonadHom`: strict 2-monad `DtryCat((-)^{op})^{op}`
  and its monad morphism to `finFamFunEqOpMonad`.
* `dtryCatTwoMonad_nonvacuity`: nontriviality and inhabited free 2-algebra witness.
-/

public section

namespace Papers.arxiv_2504_19389

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory ConcreteCategory Opposite

universe u

/-! ### Section 5: Companion Strict 2-Monads `DtryCat_≅` and `DtryCat((-)^{op})^{op}` -/

/-- A morphism in `DtryCat Sym C` has a bijective path map iff its image under `pathFamilyEqFf` has
a bijective index map in `FinFamFunEq C`. -/
theorem dtryCatBijective_iff_finFamFunEqBijective (Sym : Type u) [LinearOrder Sym]
    (C : Cat.{u, u}) {X Y : DtryCat Sym C} (u : X ⟶ Y) :
    dtryCatBijective Sym C u ↔ finFamFunEqBijective C ((pathFamilyEqFf Sym C).map u) := by
  let eX := canonicalOrderIsoFin (dtryPaths Sym X.toDtry).1
  let eY := canonicalOrderIsoFin (dtryPaths Sym Y.toDtry).1
  have hfun : ((pathFamilyEqFf Sym C).map u).f =
      fun i ↦ Fin.cast (pathFamilyEqFf_obj_len Sym C Y).symm
        (eY.symm (u.hom.f (eX (Fin.cast (pathFamilyEqFf_obj_len Sym C X) i)))) :=
    funext fun i ↦ Fin.ext (pathFamilyEqFf_map_f_val Sym C u i)
  rw [dtryCatBijective_iff]
  change Function.Bijective u.hom.f ↔ Function.Bijective ((pathFamilyEqFf Sym C).map u).f
  rw [hfun]
  let cX : Fin ((pathFamilyEqFf Sym C).obj X).len ≃ (dtryPaths Sym X.toDtry).1 :=
    (finCongr (pathFamilyEqFf_obj_len Sym C X)).trans eX.toEquiv
  let cY : (dtryPaths Sym Y.toDtry).1 ≃ Fin ((pathFamilyEqFf Sym C).obj Y).len :=
    eY.symm.toEquiv.trans (finCongr (pathFamilyEqFf_obj_len Sym C Y).symm)
  have hcomp : (fun i ↦ Fin.cast (pathFamilyEqFf_obj_len Sym C Y).symm
      (eY.symm (u.hom.f (eX (Fin.cast (pathFamilyEqFf_obj_len Sym C X) i))))) =
      cY ∘ u.hom.f ∘ cX := rfl
  rw [hcomp]
  exact ((cY.bijective.of_comp_iff' (u.hom.f ∘ cX)).trans
    (Function.Bijective.of_comp_iff u.hom.f cX.bijective)).symm

/-- Canonical-index functor `DtryCatIso Sym C ⥤ FinFamEq C` restricting `pathFamilyEqFf`. -/
noncomputable def pathFamilyEqFfIso (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u}) :
    DtryCatIso Sym C ⥤ FinFamEq C where
  obj X := ⟨(pathFamilyEqFf Sym C).obj X.obj⟩
  map u := ⟨(pathFamilyEqFf Sym C).map u.hom,
    (dtryCatBijective_iff_finFamFunEqBijective Sym C u.hom).mp u.property⟩
  map_id _ := InducedWideCategory.Hom.ext ((pathFamilyEqFf Sym C).map_id _)
  map_comp _ _ := InducedWideCategory.Hom.ext ((pathFamilyEqFf Sym C).map_comp _ _)

private lemma pathFamilyEqFfIso_comp_incl (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u}) :
    pathFamilyEqFfIso Sym C ⋙ finFamEqToFinFamFunEq C =
      wideSubcategoryInclusion (dtryCatBijective Sym C) ⋙ pathFamilyEqFf Sym C := rfl

private lemma eq_of_comp_dtryCatIso_incl {A : Type u} [Category.{u} A] {Sym C : Type u}
    [Category.{u} C] {F G : A ⥤ DtryCatIso Sym C}
    (h : F ⋙ wideSubcategoryInclusion (dtryCatBijective Sym C) =
      G ⋙ wideSubcategoryInclusion (dtryCatBijective Sym C)) : F = G :=
  functor_eq_of_comp_faithful (wideSubcategoryInclusion (dtryCatBijective Sym C))
    (fun X ↦ WideSubcategory.ext (Functor.congr_obj h X)) h

private lemma eq_of_comp_dtryCatIso_incl_eqToHom {Sym : Type u} [LinearOrder Sym]
    {A C : Cat.{u, u}} {F G : A ⟶ Cat.of (DtryCatIso Sym C)}
    (h : F ≫ ((wideSubcategoryInclusion (dtryCatBijective Sym C)).toCatHom ≫
        eqToHom (dtryCatMonad_obj Sym C).symm) =
      G ≫ ((wideSubcategoryInclusion (dtryCatBijective Sym C)).toCatHom ≫
        eqToHom (dtryCatMonad_obj Sym C).symm)) : F = G := by
  refine Cat.Hom.ext (eq_of_comp_dtryCatIso_incl ?_)
  have h' := congrArg (· ≫ eqToHom (dtryCatMonad_obj Sym C)) h
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h'
  exact congrArg Cat.Hom.toFunctor h'

private lemma finFamFunEqBijective_eqToHom {C : Type u} [Category.{u} C]
    {X Y : FinFamFunEq C} (h : X = Y) : finFamFunEqBijective C (eqToHom h) := by
  subst h; exact Function.bijective_id

private lemma dtryCatBijective_of_comp_finFamEq {A : Type u} [Category.{u} A]
    {Sym : Type u} [LinearOrder Sym] {C : Cat.{u, u}}
    (F : A ⥤ DtryCat Sym C) (G : A ⥤ FinFamEq C)
    (h : F ⋙ pathFamilyEqFf Sym C = G ⋙ finFamEqToFinFamFunEq C)
    {X Y : A} (u : X ⟶ Y) : dtryCatBijective Sym C (F.map u) := by
  rw [dtryCatBijective_iff_finFamFunEqBijective Sym C]
  have hu := Functor.congr_hom h u
  dsimp only [Functor.comp_map] at hu
  rw [hu]
  exact (finFamFunEqBijective C).comp_mem _ _ (finFamFunEqBijective_eqToHom _)
    ((finFamFunEqBijective C).comp_mem _ _ (G.map u).property (finFamFunEqBijective_eqToHom _))

private noncomputable def liftToDtryCatIso {A : Type u} [Category.{u} A]
    {Sym C : Type u} [Category.{u} C] (F : A ⥤ DtryCat Sym C)
    (h : ∀ {X Y : A} (u : X ⟶ Y), dtryCatBijective Sym C (F.map u)) : A ⥤ DtryCatIso Sym C where
  obj X := ⟨F.obj X⟩
  map u := ⟨F.map u, h u⟩
  map_id X := InducedWideCategory.Hom.ext (F.map_id X)
  map_comp u v := InducedWideCategory.Hom.ext (F.map_comp u v)

private noncomputable def dtryCatIsoMapFun (Sym : Type u) [LinearOrder Sym]
    {C D : Cat.{u, u}} (K : C ⟶ D) : DtryCatIso Sym C ⥤ DtryCatIso Sym D :=
  liftToDtryCatIso (wideSubcategoryInclusion (dtryCatBijective Sym C) ⋙ dtryCatMap Sym K.toFunctor)
    (fun u ↦ dtryCatBijective_of_comp_finFamEq _
      (pathFamilyEqFfIso Sym C ⋙ finFamEqMap K.toFunctor)
      (by
        rw [Functor.assoc, pathFamilyEqFf_natural_functor, ← Functor.assoc,
          ← pathFamilyEqFfIso_comp_incl]; rfl) u)

private lemma dtryCatIsoMapFun_comp_incl (Sym : Type u) [LinearOrder Sym]
    {C D : Cat.{u, u}} (K : C ⟶ D) :
    dtryCatIsoMapFun Sym K ⋙ wideSubcategoryInclusion (dtryCatBijective Sym D) =
      wideSubcategoryInclusion (dtryCatBijective Sym C) ⋙ dtryCatMap Sym K.toFunctor := rfl

private lemma dtryCatIsoMapFun_id (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u}) :
    (dtryCatIsoMapFun Sym (𝟙 C)).toCatHom = 𝟙 (Cat.of (DtryCatIso Sym C)) := by
  refine Cat.Hom.ext (eq_of_comp_dtryCatIso_incl ?_)
  have h := dtryCatMonad_map_eq Sym (𝟙 C)
  rw [(dtryCatMonad Sym).map_id] at h
  have h' := congrArg (fun f ↦ eqToHom (dtryCatMonad_obj Sym C).symm ≫ f ≫
    eqToHom (dtryCatMonad_obj Sym C)) h.symm
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
    Category.comp_id] at h'
  have h'' : dtryCatMap Sym (Cat.Hom.toFunctor (𝟙 C)) = 𝟭 (DtryCat Sym C) :=
    congrArg Cat.Hom.toFunctor h'
  change dtryCatIsoMapFun Sym (𝟙 C) ⋙ wideSubcategoryInclusion (dtryCatBijective Sym C) =
    𝟭 (DtryCatIso Sym C) ⋙ wideSubcategoryInclusion (dtryCatBijective Sym C)
  rw [dtryCatIsoMapFun_comp_incl, h'']; rfl

private lemma dtryCatIsoMapFun_comp (Sym : Type u) [LinearOrder Sym]
    {A B D : Cat.{u, u}} (F : A ⟶ B) (G : B ⟶ D) :
    (dtryCatIsoMapFun Sym (F ≫ G)).toCatHom =
      (dtryCatIsoMapFun Sym F).toCatHom ≫ (dtryCatIsoMapFun Sym G).toCatHom := by
  refine Cat.Hom.ext (eq_of_comp_dtryCatIso_incl ?_)
  have h := dtryCatMonad_map_eq Sym (F ≫ G)
  rw [(dtryCatMonad Sym).map_comp, dtryCatMonad_map_eq Sym F, dtryCatMonad_map_eq Sym G] at h
  have h' := congrArg (fun f ↦ eqToHom (dtryCatMonad_obj Sym A).symm ≫ f ≫
    eqToHom (dtryCatMonad_obj Sym D)) h
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
    Category.comp_id] at h'
  have h'' : dtryCatMap Sym F.toFunctor ⋙ dtryCatMap Sym G.toFunctor =
      dtryCatMap Sym (F ≫ G).toFunctor := congrArg Cat.Hom.toFunctor h'
  change dtryCatIsoMapFun Sym (F ≫ G) ⋙ wideSubcategoryInclusion (dtryCatBijective Sym D) =
    (dtryCatIsoMapFun Sym F ⋙ dtryCatIsoMapFun Sym G) ⋙
      wideSubcategoryInclusion (dtryCatBijective Sym D)
  rw [dtryCatIsoMapFun_comp_incl, ← h'']; rfl

private lemma dtryPathCast_bijective {Sym : Type u} {U₁ U₂ : (prefixFreePFunctor Sym).A}
    (h : U₁ = U₂) : Function.Bijective (dtryPathCast h) := by
  subst h; exact Function.bijective_id

private noncomputable def dtryCatIsoMapFun₂ (Sym : Type u) [LinearOrder Sym]
    {C D : Cat.{u, u}} {F G : C ⟶ D} (α : F ⟶ G) :
    dtryCatIsoMapFun Sym F ⟶ dtryCatIsoMapFun Sym G where
  app X := ⟨(dtryCatMap₂ Sym α).app X.obj, (dtryCatBijective_iff _).mpr <| by
    have hfun : ((dtryCatMap₂ Sym α).app X.obj).hom.f =
        dtryPathCast ((dtryCatMap_paths Sym F.toFunctor X.obj).trans
          (dtryCatMap_paths Sym G.toFunctor X.obj).symm) :=
      funext fun p ↦ Subtype.ext (dtryCatMap₂_app_f_val Sym α X.obj p)
    rw [hfun]; exact dtryPathCast_bijective _⟩
  naturality _ _ f := InducedWideCategory.Hom.ext ((dtryCatMap₂ Sym α).naturality f.hom)

private lemma dtryCatTwoFunctor_map₂_whisker_app {A B : Cat.{u, u}}
    {F G H K : A ⟶ B} {hL : F = G} {hR : H = K} (η : G ⟶ H) (X : A) :
    (eqToHom hL ≫ η ≫ eqToHom hR).toNatTrans.app X =
      eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor hL) X) ≫ η.toNatTrans.app X ≫
        eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor hR) X) := by
  rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.eqToHom_app _ _ hL X, Cat.eqToHom_app _ _ hR X]

private lemma dtryCatMap₂_id_app (Sym : Type u) {A B : Cat.{u, u}} (F : A ⟶ B)
    (X : DtryCat Sym A) :
    (dtryCatMap₂ Sym (𝟙 F)).app X = 𝟙 ((dtryCatMap Sym F.toFunctor).obj X) := by
  have aux : ∀ {XA XB : Cat.{u, u}} (_ : XA = Cat.of (DtryCat Sym A))
      (_ : XB = Cat.of (DtryCat Sym B)) {M : XA ⟶ XB} {η : M ⟶ M},
      M ≍ (dtryCatMap Sym F.toFunctor).toCatHom → η ≍ (dtryCatMap₂ Sym (𝟙 F)).toCatHom₂ →
      η = 𝟙 M → (dtryCatMap₂ Sym (𝟙 F)).app X = 𝟙 ((dtryCatMap Sym F.toFunctor).obj X) := by
    rintro _ _ rfl rfl M η hM hη heq
    cases eq_of_heq hM; cases eq_of_heq hη
    exact congrArg (fun τ : Cat.Hom₂ _ _ ↦ τ.toNatTrans.app X) heq
  exact aux (dtryCatTwoFunctor_obj Sym A) (dtryCatTwoFunctor_obj Sym B)
    (dtryCatTwoFunctor_map_heq Sym F) (dtryCatTwoFunctor_map₂_heq Sym (𝟙 F))
    ((dtryCatTwoFunctor Sym).map₂_id F)

private lemma dtryCatMap₂_comp_app (Sym : Type u) {A B : Cat.{u, u}} {f g h : A ⟶ B}
    (α : f ⟶ g) (β : g ⟶ h) (X : DtryCat Sym A) :
    (dtryCatMap₂ Sym (α ≫ β)).app X = (dtryCatMap₂ Sym α).app X ≫ (dtryCatMap₂ Sym β).app X := by
  have aux : ∀ {XA XB : Cat.{u, u}} (_ : XA = Cat.of (DtryCat Sym A))
      (_ : XB = Cat.of (DtryCat Sym B)) {Mf Mg Mh : XA ⟶ XB},
      Mf ≍ (dtryCatMap Sym f.toFunctor).toCatHom → Mg ≍ (dtryCatMap Sym g.toFunctor).toCatHom →
      Mh ≍ (dtryCatMap Sym h.toFunctor).toCatHom → {η₁ : Mf ⟶ Mg} → {η₂ : Mg ⟶ Mh} →
      {η₁₂ : Mf ⟶ Mh} → η₁ ≍ (dtryCatMap₂ Sym α).toCatHom₂ →
      η₂ ≍ (dtryCatMap₂ Sym β).toCatHom₂ → η₁₂ ≍ (dtryCatMap₂ Sym (α ≫ β)).toCatHom₂ →
      η₁₂ = η₁ ≫ η₂ →
      (dtryCatMap₂ Sym (α ≫ β)).app X = (dtryCatMap₂ Sym α).app X ≫ (dtryCatMap₂ Sym β).app X := by
    rintro _ _ rfl rfl _ _ _ hf hg hh _ _ _ h1 h2 h12 heq
    cases eq_of_heq hf; cases eq_of_heq hg; cases eq_of_heq hh
    cases eq_of_heq h1; cases eq_of_heq h2; cases eq_of_heq h12
    exact congrArg (fun τ : Cat.Hom₂ _ _ ↦ τ.toNatTrans.app X) heq
  exact aux (dtryCatTwoFunctor_obj Sym A) (dtryCatTwoFunctor_obj Sym B)
    (dtryCatTwoFunctor_map_heq Sym f) (dtryCatTwoFunctor_map_heq Sym g)
    (dtryCatTwoFunctor_map_heq Sym h) (dtryCatTwoFunctor_map₂_heq Sym α)
    (dtryCatTwoFunctor_map₂_heq Sym β) (dtryCatTwoFunctor_map₂_heq Sym (α ≫ β))
    ((dtryCatTwoFunctor Sym).map₂_comp α β)

private lemma dtryCatMap₂_whisker_left_app (Sym : Type u) {A B D : Cat.{u, u}}
    (F : A ⟶ B) {G₁ G₂ : B ⟶ D} (α : G₁ ⟶ G₂) (X : DtryCat Sym A)
    {h1 : (dtryCatMap Sym (F ≫ G₁).toFunctor).obj X =
      (dtryCatMap Sym G₁.toFunctor).obj ((dtryCatMap Sym F.toFunctor).obj X)}
    {h2 : (dtryCatMap Sym G₂.toFunctor).obj ((dtryCatMap Sym F.toFunctor).obj X) =
      (dtryCatMap Sym (F ≫ G₂).toFunctor).obj X} :
    (dtryCatMap₂ Sym (F ◁ α)).app X =
      eqToHom h1 ≫ (dtryCatMap₂ Sym α).app ((dtryCatMap Sym F.toFunctor).obj X) ≫ eqToHom h2 := by
  have aux : ∀ {XA XB XD : Cat.{u, u}} (_ : XA = Cat.of (DtryCat Sym A))
      (_ : XB = Cat.of (DtryCat Sym B)) (_ : XD = Cat.of (DtryCat Sym D))
      {MF : XA ⟶ XB} {MG₁ MG₂ : XB ⟶ XD} {MFG₁ MFG₂ : XA ⟶ XD},
      MF ≍ (dtryCatMap Sym F.toFunctor).toCatHom → MG₁ ≍ (dtryCatMap Sym G₁.toFunctor).toCatHom →
      MG₂ ≍ (dtryCatMap Sym G₂.toFunctor).toCatHom →
      MFG₁ ≍ (dtryCatMap Sym (F ≫ G₁).toFunctor).toCatHom →
      MFG₂ ≍ (dtryCatMap Sym (F ≫ G₂).toFunctor).toCatHom →
      (hc₁ : MFG₁ = MF ≫ MG₁) → (hc₂ : MFG₂ = MF ≫ MG₂) → {η : MG₁ ⟶ MG₂} → {ηF : MFG₁ ⟶ MFG₂} →
      η ≍ (dtryCatMap₂ Sym α).toCatHom₂ → ηF ≍ (dtryCatMap₂ Sym (F ◁ α)).toCatHom₂ →
      ηF = eqToHom hc₁ ≫ (MF ◁ η) ≫ eqToHom hc₂.symm →
      (dtryCatMap₂ Sym (F ◁ α)).app X =
        eqToHom h1 ≫ (dtryCatMap₂ Sym α).app ((dtryCatMap Sym F.toFunctor).obj X) ≫ eqToHom h2 := by
    rintro _ _ _ rfl rfl rfl _ _ _ _ _ hF hG₁ hG₂ hFG₁ hFG₂ hc₁ hc₂ _ _ hη hηF heq
    cases eq_of_heq hF; cases eq_of_heq hG₁; cases eq_of_heq hG₂
    cases eq_of_heq hFG₁; cases eq_of_heq hFG₂; cases eq_of_heq hη; cases eq_of_heq hηF
    have hx := congrArg (fun τ : Cat.Hom₂ _ _ ↦ τ.toNatTrans.app X) heq
    rw [dtryCatTwoFunctor_map₂_whisker_app (A := Cat.of (DtryCat Sym A))
      (B := Cat.of (DtryCat Sym D)) _ X, Cat.whiskerLeft_app] at hx
    exact hx
  have hT := (dtryCatTwoFunctor Sym).map₂_whisker_left F α
  rw [StrictPseudofunctor.mapComp_eq_eqToIso, StrictPseudofunctor.mapComp_eq_eqToIso] at hT
  exact aux (dtryCatTwoFunctor_obj Sym A) (dtryCatTwoFunctor_obj Sym B)
    (dtryCatTwoFunctor_obj Sym D) (dtryCatTwoFunctor_map_heq Sym F)
    (dtryCatTwoFunctor_map_heq Sym G₁) (dtryCatTwoFunctor_map_heq Sym G₂)
    (dtryCatTwoFunctor_map_heq Sym (F ≫ G₁)) (dtryCatTwoFunctor_map_heq Sym (F ≫ G₂))
    ((dtryCatTwoFunctor Sym).map_comp F G₁) ((dtryCatTwoFunctor Sym).map_comp F G₂)
    (dtryCatTwoFunctor_map₂_heq Sym α) (dtryCatTwoFunctor_map₂_heq Sym (F ◁ α)) hT

private lemma dtryCatMap₂_whisker_right_app (Sym : Type u) {A B D : Cat.{u, u}}
    {p₁ p₂ : A ⟶ B} (α : p₁ ⟶ p₂) (q : B ⟶ D) (X : DtryCat Sym A)
    {h1 : (dtryCatMap Sym (p₁ ≫ q).toFunctor).obj X =
      (dtryCatMap Sym q.toFunctor).obj ((dtryCatMap Sym p₁.toFunctor).obj X)}
    {h2 : (dtryCatMap Sym q.toFunctor).obj ((dtryCatMap Sym p₂.toFunctor).obj X) =
      (dtryCatMap Sym (p₂ ≫ q).toFunctor).obj X} :
    (dtryCatMap₂ Sym (α ▷ q)).app X =
      eqToHom h1 ≫ (dtryCatMap Sym q.toFunctor).map ((dtryCatMap₂ Sym α).app X) ≫ eqToHom h2 := by
  have aux : ∀ {XA XB XD : Cat.{u, u}} (_ : XA = Cat.of (DtryCat Sym A))
      (_ : XB = Cat.of (DtryCat Sym B)) (_ : XD = Cat.of (DtryCat Sym D))
      {Mp₁ Mp₂ : XA ⟶ XB} {Mq : XB ⟶ XD} {Mp₁q Mp₂q : XA ⟶ XD},
      Mp₁ ≍ (dtryCatMap Sym p₁.toFunctor).toCatHom → Mp₂ ≍ (dtryCatMap Sym p₂.toFunctor).toCatHom →
      Mq ≍ (dtryCatMap Sym q.toFunctor).toCatHom →
      Mp₁q ≍ (dtryCatMap Sym (p₁ ≫ q).toFunctor).toCatHom →
      Mp₂q ≍ (dtryCatMap Sym (p₂ ≫ q).toFunctor).toCatHom →
      (hc₁ : Mp₁q = Mp₁ ≫ Mq) → (hc₂ : Mp₂q = Mp₂ ≫ Mq) → {η : Mp₁ ⟶ Mp₂} → {ηq : Mp₁q ⟶ Mp₂q} →
      η ≍ (dtryCatMap₂ Sym α).toCatHom₂ → ηq ≍ (dtryCatMap₂ Sym (α ▷ q)).toCatHom₂ →
      ηq = eqToHom hc₁ ≫ (η ▷ Mq) ≫ eqToHom hc₂.symm →
      (dtryCatMap₂ Sym (α ▷ q)).app X =
        eqToHom h1 ≫ (dtryCatMap Sym q.toFunctor).map ((dtryCatMap₂ Sym α).app X) ≫ eqToHom h2 := by
    rintro _ _ _ rfl rfl rfl _ _ _ _ _ hp₁ hp₂ hq hp₁q hp₂q hc₁ hc₂ _ _ hη hηq heq
    cases eq_of_heq hp₁; cases eq_of_heq hp₂; cases eq_of_heq hq
    cases eq_of_heq hp₁q; cases eq_of_heq hp₂q; cases eq_of_heq hη; cases eq_of_heq hηq
    have hx := congrArg (fun τ : Cat.Hom₂ _ _ ↦ τ.toNatTrans.app X) heq
    rw [dtryCatTwoFunctor_map₂_whisker_app (A := Cat.of (DtryCat Sym A))
      (B := Cat.of (DtryCat Sym D)) _ X, Cat.whiskerRight_app] at hx
    exact hx
  have hT := (dtryCatTwoFunctor Sym).map₂_whisker_right α q
  rw [StrictPseudofunctor.mapComp_eq_eqToIso, StrictPseudofunctor.mapComp_eq_eqToIso] at hT
  exact aux (dtryCatTwoFunctor_obj Sym A) (dtryCatTwoFunctor_obj Sym B)
    (dtryCatTwoFunctor_obj Sym D) (dtryCatTwoFunctor_map_heq Sym p₁)
    (dtryCatTwoFunctor_map_heq Sym p₂) (dtryCatTwoFunctor_map_heq Sym q)
    (dtryCatTwoFunctor_map_heq Sym (p₁ ≫ q)) (dtryCatTwoFunctor_map_heq Sym (p₂ ≫ q))
    ((dtryCatTwoFunctor Sym).map_comp p₁ q) ((dtryCatTwoFunctor Sym).map_comp p₂ q)
    (dtryCatTwoFunctor_map₂_heq Sym α) (dtryCatTwoFunctor_map₂_heq Sym (α ▷ q)) hT

private noncomputable def dtryCatIsoStrictPseudofunctor (Sym : Type u) [LinearOrder Sym] :
    StrictPseudofunctor Cat.{u, u} Cat.{u, u} :=
  StrictPseudofunctor.mk''
    { obj C := Cat.of (DtryCatIso Sym C)
      map F := (dtryCatIsoMapFun Sym F).toCatHom
      map₂ α := (dtryCatIsoMapFun₂ Sym α).toCatHom₂
      map_id C := dtryCatIsoMapFun_id Sym C
      map_comp F G := dtryCatIsoMapFun_comp Sym F G
      map₂_id F := Cat.Hom₂.ext (NatTrans.ext (funext fun X ↦
        InducedWideCategory.Hom.ext (dtryCatMap₂_id_app Sym F X.obj)))
      map₂_comp α β := Cat.Hom₂.ext (NatTrans.ext (funext fun X ↦
        InducedWideCategory.Hom.ext (dtryCatMap₂_comp_app Sym α β X.obj)))
      map₂_whisker_left := fun {_ _ _} F {_ _} α ↦ Cat.Hom₂.ext (NatTrans.ext (funext fun X ↦ by
        rw [dtryCatTwoFunctor_map₂_whisker_app _ X, Cat.whiskerLeft_app]
        refine InducedWideCategory.Hom.ext ?_
        rw [WideSubcategory.comp_def, WideSubcategory.comp_def, wide_eqToHom_hom, wide_eqToHom_hom]
        exact dtryCatMap₂_whisker_left_app Sym F α X.obj))
      map₂_whisker_right := fun {_ _ _ _ _} α q ↦ Cat.Hom₂.ext (NatTrans.ext (funext fun X ↦ by
        rw [dtryCatTwoFunctor_map₂_whisker_app _ X, Cat.whiskerRight_app]
        refine InducedWideCategory.Hom.ext ?_
        rw [WideSubcategory.comp_def, WideSubcategory.comp_def, wide_eqToHom_hom, wide_eqToHom_hom]
        exact dtryCatMap₂_whisker_right_app Sym α q X.obj)) }

private noncomputable def dtryCatIsoEta (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u}) :
    C ⥤ DtryCatIso Sym C :=
  let ηC : C ⥤ DtryCat Sym C :=
    ((dtryCatMonad Sym).η.app C ≫ eqToHom (dtryCatMonad_obj Sym C)).toFunctor
  have hη : ηC ⋙ pathFamilyEqFf Sym C = finFamEqSingle C ⋙ finFamEqToFinFamFunEq C := by
    have h := (dtryCatToFinFamFunEqMonadHom Sym).app_η C
    rw [dtryCatToFinFamFunEqMonadHom_app] at h; exact congrArg Cat.Hom.toFunctor h
  liftToDtryCatIso ηC (fun u ↦ dtryCatBijective_of_comp_finFamEq ηC (finFamEqSingle C) hη u)

private lemma dtryCatIsoEta_comp_incl (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u}) :
    (dtryCatIsoEta Sym C).toCatHom ≫ (wideSubcategoryInclusion (dtryCatBijective Sym C)).toCatHom =
      (dtryCatMonad Sym).η.app C ≫ eqToHom (dtryCatMonad_obj Sym C) := rfl

private noncomputable def dtryCatIsoMuLift (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u}) :
    DtryCatIso Sym (Cat.of (DtryCatIso Sym C)) ⥤ DtryCat Sym C :=
  (((wideSubcategoryInclusion (dtryCatBijective Sym (Cat.of (DtryCatIso Sym C)))).toCatHom ≫
      eqToHom (dtryCatMonad_obj Sym (Cat.of (DtryCatIso Sym C))).symm) ≫
    (dtryCatMonad Sym).map ((wideSubcategoryInclusion (dtryCatBijective Sym C)).toCatHom ≫
      eqToHom (dtryCatMonad_obj Sym C).symm) ≫
    (dtryCatMonad Sym).μ.app C ≫ eqToHom (dtryCatMonad_obj Sym C)).toFunctor

private lemma dtryCatIsoMuLift_comp_pathFamilyEqFf (Sym : Type u) [LinearOrder Sym]
    (C : Cat.{u, u}) :
    dtryCatIsoMuLift Sym C ⋙ pathFamilyEqFf Sym C =
      (dtryCatIsoMapFun Sym (pathFamilyEqFfIso Sym C).toCatHom ⋙
        pathFamilyEqFfIso Sym (Cat.of (FinFamEq C)) ⋙ finFamEqJoin C) ⋙
        finFamEqToFinFamFunEq C := by
  let ιC : Cat.of (DtryCatIso Sym C) ⟶ (dtryCatMonad Sym).obj C :=
    (wideSubcategoryInclusion (dtryCatBijective Sym C)).toCatHom ≫
      eqToHom (dtryCatMonad_obj Sym C).symm
  let jC : Cat.of (FinFamEq C) ⟶ finFamFunEqMonad.obj C := (finFamEqToFinFamFunEq C).toCatHom
  have h4 : ιC ≫ (dtryCatToFinFamFunEqMonadHom Sym).app C =
      (pathFamilyEqFfIso Sym C).toCatHom ≫ jC := by
    dsimp only [ιC, jC]
    rw [dtryCatToFinFamFunEqMonadHom_app]
    change ((wideSubcategoryInclusion (dtryCatBijective Sym C)).toCatHom ≫
        eqToHom (dtryCatMonad_obj Sym C).symm) ≫
        (eqToHom (dtryCatMonad_obj Sym C) ≫ (pathFamilyEqFf Sym C).toCatHom) = _
    rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]; rfl
  suffices h : (dtryCatIsoMuLift Sym C).toCatHom ≫ (pathFamilyEqFf Sym C).toCatHom =
      ((dtryCatIsoMapFun Sym (pathFamilyEqFfIso Sym C).toCatHom ⋙
        pathFamilyEqFfIso Sym (Cat.of (FinFamEq C)) ⋙ finFamEqJoin C) ⋙
        finFamEqToFinFamFunEq C).toCatHom from congrArg Cat.Hom.toFunctor h
  have hlift : (dtryCatIsoMuLift Sym C).toCatHom =
      (wideSubcategoryInclusion (dtryCatBijective Sym (Cat.of (DtryCatIso Sym C)))).toCatHom ≫
        eqToHom (dtryCatMonad_obj Sym (Cat.of (DtryCatIso Sym C))).symm ≫
        (dtryCatMonad Sym).map ιC ≫ (dtryCatMonad Sym).μ.app C ≫
        eqToHom (dtryCatMonad_obj Sym C) := by
    dsimp only [dtryCatIsoMuLift, ιC]; exact Cat.Hom.ext rfl
  have happ : eqToHom (dtryCatMonad_obj Sym C) ≫ (pathFamilyEqFf Sym C).toCatHom =
      (dtryCatToFinFamFunEqMonadHom Sym).app C := (dtryCatToFinFamFunEqMonadHom_app Sym C).symm
  rw [hlift, Category.assoc, Category.assoc, Category.assoc, Category.assoc, happ]
  change (wideSubcategoryInclusion (dtryCatBijective Sym (Cat.of (DtryCatIso Sym C)))).toCatHom ≫
      eqToHom (dtryCatMonad_obj Sym (Cat.of (DtryCatIso Sym C))).symm ≫
      (dtryCatMonad Sym).map ιC ≫
      ((dtryCatMonad Sym).μ.app C ≫ (dtryCatToFinFamFunEqMonadHom Sym).app C) = _
  rw [(dtryCatToFinFamFunEqMonadHom Sym).app_μ C, Category.assoc,
    ← (dtryCatMonad Sym).map_comp_assoc, h4, (dtryCatMonad Sym).map_comp_assoc,
    (dtryCatToFinFamFunEqMonadHom Sym).toNatTrans.naturality_assoc,
    dtryCatMonad_map_eq Sym (pathFamilyEqFfIso Sym C).toCatHom,
    dtryCatToFinFamFunEqMonadHom_app]
  change (wideSubcategoryInclusion (dtryCatBijective Sym (Cat.of (DtryCatIso Sym C)))).toCatHom ≫
      eqToHom (dtryCatMonad_obj Sym (Cat.of (DtryCatIso Sym C))).symm ≫
      ((eqToHom (dtryCatMonad_obj Sym (Cat.of (DtryCatIso Sym C))) ≫
        (dtryCatMap Sym (pathFamilyEqFfIso Sym C)).toCatHom ≫
        eqToHom (dtryCatMonad_obj Sym (Cat.of (FinFamEq C))).symm) ≫
      (eqToHom (dtryCatMonad_obj Sym (Cat.of (FinFamEq C))) ≫
        (pathFamilyEqFf Sym (Cat.of (FinFamEq C))).toCatHom)) ≫
      finFamFunEqMonad.map jC ≫ finFamFunEqMonad.μ.app C = _
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rfl

private noncomputable def dtryCatIsoMu (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u}) :
    DtryCatIso Sym (Cat.of (DtryCatIso Sym C)) ⥤ DtryCatIso Sym C :=
  liftToDtryCatIso (dtryCatIsoMuLift Sym C)
    (fun u ↦ dtryCatBijective_of_comp_finFamEq (dtryCatIsoMuLift Sym C) _
      (dtryCatIsoMuLift_comp_pathFamilyEqFf Sym C) u)

private lemma dtryCatIsoMu_comp_incl (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u}) :
    (dtryCatIsoMu Sym C).toCatHom ≫ ((wideSubcategoryInclusion (dtryCatBijective Sym C)).toCatHom ≫
        eqToHom (dtryCatMonad_obj Sym C).symm) =
      ((wideSubcategoryInclusion (dtryCatBijective Sym (Cat.of (DtryCatIso Sym C)))).toCatHom ≫
        eqToHom (dtryCatMonad_obj Sym (Cat.of (DtryCatIso Sym C))).symm) ≫
      (dtryCatMonad Sym).map ((wideSubcategoryInclusion (dtryCatBijective Sym C)).toCatHom ≫
        eqToHom (dtryCatMonad_obj Sym C).symm) ≫ (dtryCatMonad Sym).μ.app C := by
  have hlift : (dtryCatIsoMu Sym C).toCatHom ≫
      (wideSubcategoryInclusion (dtryCatBijective Sym C)).toCatHom =
      (wideSubcategoryInclusion (dtryCatBijective Sym (Cat.of (DtryCatIso Sym C)))).toCatHom ≫
        eqToHom (dtryCatMonad_obj Sym (Cat.of (DtryCatIso Sym C))).symm ≫
        (dtryCatMonad Sym).map ((wideSubcategoryInclusion (dtryCatBijective Sym C)).toCatHom ≫
          eqToHom (dtryCatMonad_obj Sym C).symm) ≫
        (dtryCatMonad Sym).μ.app C ≫ eqToHom (dtryCatMonad_obj Sym C) := Cat.Hom.ext rfl
  rw [← Category.assoc, hlift]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private lemma dtryCatIsoMapFun_comp_incl_eq (Sym : Type u) [LinearOrder Sym]
    {C D : Cat.{u, u}} (K : C ⟶ D) :
    (dtryCatIsoMapFun Sym K).toCatHom ≫
        ((wideSubcategoryInclusion (dtryCatBijective Sym D)).toCatHom ≫
          eqToHom (dtryCatMonad_obj Sym D).symm) =
      ((wideSubcategoryInclusion (dtryCatBijective Sym C)).toCatHom ≫
        eqToHom (dtryCatMonad_obj Sym C).symm) ≫ (dtryCatMonad Sym).map K := by
  rw [dtryCatMonad_map_eq Sym K]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]; rfl

private lemma dtryCatIsoEta_comp_incl_eq (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u}) :
    (dtryCatIsoEta Sym C).toCatHom ≫
        ((wideSubcategoryInclusion (dtryCatBijective Sym C)).toCatHom ≫
          eqToHom (dtryCatMonad_obj Sym C).symm) =
      (dtryCatMonad Sym).η.app C := by
  rw [← Category.assoc, dtryCatIsoEta_comp_incl, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

/-- Strict 1-monad structure on `DtryCat_≅` restricting `dtryCatMonad`. -/
noncomputable def dtryCatIsoMonad (Sym : Type u) [LinearOrder Sym] : Monad Cat.{u, u} where
  toFunctor := (dtryCatIsoStrictPseudofunctor Sym).toFunctor
  η :=
    { app C := (dtryCatIsoEta Sym C).toCatHom
      naturality {C D} K := by
        change K ≫ (dtryCatIsoEta Sym D).toCatHom =
          (dtryCatIsoEta Sym C).toCatHom ≫ (dtryCatIsoMapFun Sym K).toCatHom
        refine eq_of_comp_dtryCatIso_incl_eqToHom ?_
        rw [Category.assoc, Category.assoc, dtryCatIsoEta_comp_incl_eq,
          dtryCatIsoMapFun_comp_incl_eq, ← Category.assoc, dtryCatIsoEta_comp_incl_eq]
        exact (dtryCatMonad Sym).η.naturality K }
  μ :=
    { app C := (dtryCatIsoMu Sym C).toCatHom
      naturality {C D} K := by
        change (dtryCatIsoMapFun Sym (dtryCatIsoMapFun Sym K).toCatHom).toCatHom ≫
            (dtryCatIsoMu Sym D).toCatHom =
          (dtryCatIsoMu Sym C).toCatHom ≫ (dtryCatIsoMapFun Sym K).toCatHom
        refine eq_of_comp_dtryCatIso_incl_eqToHom ?_
        have hnat : (dtryCatMonad Sym).map ((dtryCatMonad Sym).map K) ≫ (dtryCatMonad Sym).μ.app D =
            (dtryCatMonad Sym).μ.app C ≫ (dtryCatMonad Sym).map K :=
          (dtryCatMonad Sym).μ.naturality K
        rw [Category.assoc ((dtryCatIsoMapFun Sym _).toCatHom), dtryCatIsoMu_comp_incl,
          Category.assoc ((dtryCatIsoMu Sym C).toCatHom), dtryCatIsoMapFun_comp_incl_eq,
          ← Category.assoc ((dtryCatIsoMu Sym C).toCatHom), dtryCatIsoMu_comp_incl]
        rw [← Category.assoc ((dtryCatIsoMapFun Sym _).toCatHom),
          dtryCatIsoMapFun_comp_incl_eq, Category.assoc, Category.assoc,
          ← (dtryCatMonad Sym).map_comp_assoc, dtryCatIsoMapFun_comp_incl_eq,
          (dtryCatMonad Sym).map_comp_assoc, hnat]
        simp only [Category.assoc] }
  assoc C := by
    change (dtryCatIsoMapFun Sym (dtryCatIsoMu Sym C).toCatHom).toCatHom ≫
        (dtryCatIsoMu Sym C).toCatHom =
      (dtryCatIsoMu Sym (Cat.of (DtryCatIso Sym C))).toCatHom ≫ (dtryCatIsoMu Sym C).toCatHom
    refine eq_of_comp_dtryCatIso_incl_eqToHom ?_
    let ιC : Cat.of (DtryCatIso Sym C) ⟶ (dtryCatMonad Sym).obj C :=
      (wideSubcategoryInclusion (dtryCatBijective Sym C)).toCatHom ≫
        eqToHom (dtryCatMonad_obj Sym C).symm
    have hnat : (dtryCatMonad Sym).map ((dtryCatMonad Sym).map ιC) ≫
        (dtryCatMonad Sym).μ.app ((dtryCatMonad Sym).obj C) =
        (dtryCatMonad Sym).μ.app (Cat.of (DtryCatIso Sym C)) ≫ (dtryCatMonad Sym).map ιC :=
      (dtryCatMonad Sym).μ.naturality ιC
    rw [Category.assoc ((dtryCatIsoMapFun Sym _).toCatHom), dtryCatIsoMu_comp_incl,
      Category.assoc ((dtryCatIsoMu Sym _).toCatHom), dtryCatIsoMu_comp_incl]
    rw [← Category.assoc ((dtryCatIsoMapFun Sym _).toCatHom),
      dtryCatIsoMapFun_comp_incl_eq, Category.assoc, ← (dtryCatMonad Sym).map_comp_assoc,
      dtryCatIsoMu_comp_incl]
    rw [← Category.assoc ((dtryCatIsoMu Sym (Cat.of (DtryCatIso Sym C))).toCatHom),
      dtryCatIsoMu_comp_incl]
    change _ ≫ _ ≫ (dtryCatMonad Sym).map (_ ≫ (dtryCatMonad Sym).map ιC ≫
        (dtryCatMonad Sym).μ.app C) ≫ (dtryCatMonad Sym).μ.app C =
      _ ≫ _ ≫ (dtryCatMonad Sym).map _ ≫ (dtryCatMonad Sym).μ.app (Cat.of (DtryCatIso Sym C)) ≫
        (dtryCatMonad Sym).map ιC ≫ (dtryCatMonad Sym).μ.app C
    simp only [(dtryCatMonad Sym).map_comp, Category.assoc]
    rw [(dtryCatMonad Sym).assoc C,
      ← Category.assoc ((dtryCatMonad Sym).map ((dtryCatMonad Sym).map ιC)), hnat, Category.assoc]
  left_unit C := by
    change (dtryCatIsoEta Sym (Cat.of (DtryCatIso Sym C))).toCatHom ≫
        (dtryCatIsoMu Sym C).toCatHom = 𝟙 (Cat.of (DtryCatIso Sym C))
    refine eq_of_comp_dtryCatIso_incl_eqToHom ?_
    let ιC : Cat.of (DtryCatIso Sym C) ⟶ (dtryCatMonad Sym).obj C :=
      (wideSubcategoryInclusion (dtryCatBijective Sym C)).toCatHom ≫
        eqToHom (dtryCatMonad_obj Sym C).symm
    rw [Category.assoc ((dtryCatIsoEta Sym _).toCatHom), dtryCatIsoMu_comp_incl,
      ← Category.assoc ((dtryCatIsoEta Sym _).toCatHom), dtryCatIsoEta_comp_incl_eq]
    rw [← (dtryCatMonad Sym).η.naturality_assoc, (dtryCatMonad Sym).left_unit C]
    change ιC ≫ 𝟙 ((dtryCatMonad Sym).obj C) = 𝟙 (Cat.of (DtryCatIso Sym C)) ≫ ιC
    rw [Category.comp_id, Category.id_comp]
  right_unit C := by
    change (dtryCatIsoMapFun Sym (dtryCatIsoEta Sym C).toCatHom).toCatHom ≫
        (dtryCatIsoMu Sym C).toCatHom = 𝟙 (Cat.of (DtryCatIso Sym C))
    refine eq_of_comp_dtryCatIso_incl_eqToHom ?_
    let ιC : Cat.of (DtryCatIso Sym C) ⟶ (dtryCatMonad Sym).obj C :=
      (wideSubcategoryInclusion (dtryCatBijective Sym C)).toCatHom ≫
        eqToHom (dtryCatMonad_obj Sym C).symm
    rw [Category.assoc ((dtryCatIsoMapFun Sym _).toCatHom), dtryCatIsoMu_comp_incl,
      ← Category.assoc ((dtryCatIsoMapFun Sym _).toCatHom),
      dtryCatIsoMapFun_comp_incl_eq, Category.assoc, ← (dtryCatMonad Sym).map_comp_assoc,
      dtryCatIsoEta_comp_incl_eq, (dtryCatMonad Sym).right_unit C]
    change ιC ≫ 𝟙 ((dtryCatMonad Sym).obj C) = 𝟙 (Cat.of (DtryCatIso Sym C)) ≫ ιC
    rw [Category.comp_id, Category.id_comp]

/-- Strict monad morphism `dtryCatIsoMonad Sym ⟶ dtryCatMonad Sym` via the wide-subcategory
inclusion. -/
noncomputable def dtryCatIsoToDtryCatMonadHom (Sym : Type u) [LinearOrder Sym] :
    dtryCatIsoMonad Sym ⟶ dtryCatMonad Sym where
  app C := (wideSubcategoryInclusion (dtryCatBijective Sym C)).toCatHom ≫
    eqToHom (dtryCatMonad_obj Sym C).symm
  naturality _ _ K := dtryCatIsoMapFun_comp_incl_eq Sym K
  app_η C := dtryCatIsoEta_comp_incl_eq Sym C
  app_μ C := by
    change (dtryCatIsoMu Sym C).toCatHom ≫
        ((wideSubcategoryInclusion (dtryCatBijective Sym C)).toCatHom ≫
          eqToHom (dtryCatMonad_obj Sym C).symm) =
      ((dtryCatIsoMapFun Sym ((wideSubcategoryInclusion (dtryCatBijective Sym C)).toCatHom ≫
          eqToHom (dtryCatMonad_obj Sym C).symm)).toCatHom ≫
        ((wideSubcategoryInclusion (dtryCatBijective Sym ((dtryCatMonad Sym).obj C))).toCatHom ≫
          eqToHom (dtryCatMonad_obj Sym ((dtryCatMonad Sym).obj C)).symm)) ≫
        (dtryCatMonad Sym).μ.app C
    rw [dtryCatIsoMu_comp_incl, dtryCatIsoMapFun_comp_incl_eq, Category.assoc]; rfl

private lemma dtryCatIsoToDtryCat_comp_toFinFamFunEq_app (Sym : Type u) [LinearOrder Sym]
    (E : Cat.{u, u}) :
    (dtryCatIsoToDtryCatMonadHom Sym ≫ dtryCatToFinFamFunEqMonadHom Sym).app E =
      (pathFamilyEqFfIso Sym E).toCatHom ≫ (finFamEqToFinFamFunEq E).toCatHom := by
  change ((wideSubcategoryInclusion (dtryCatBijective Sym E)).toCatHom ≫
      eqToHom (dtryCatMonad_obj Sym E).symm) ≫
      (dtryCatToFinFamFunEqMonadHom Sym).app E = _
  rw [dtryCatToFinFamFunEqMonadHom_app]
  change ((wideSubcategoryInclusion (dtryCatBijective Sym E)).toCatHom ≫
      eqToHom (dtryCatMonad_obj Sym E).symm) ≫
      (eqToHom (dtryCatMonad_obj Sym E) ≫ (pathFamilyEqFf Sym E).toCatHom) = _
  rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]; rfl

/-- Strict monad morphism `dtryCatIsoMonad Sym ⟶ finFamEqMonad` with component
`pathFamilyEqFfIso Sym C`. -/
noncomputable def dtryCatIsoToFinFamEqMonadHom (Sym : Type u) [LinearOrder Sym] :
    dtryCatIsoMonad Sym ⟶ finFamEqMonad.{u, u} where
  app C := (pathFamilyEqFfIso Sym C).toCatHom
  naturality {C D} K := Cat.Hom.ext (eq_of_comp_finFamEq <| by
    have h1 := (dtryCatIsoToDtryCatMonadHom Sym ≫
      dtryCatToFinFamFunEqMonadHom Sym).toNatTrans.naturality K
    rw [dtryCatIsoToDtryCat_comp_toFinFamFunEq_app Sym C,
      dtryCatIsoToDtryCat_comp_toFinFamFunEq_app Sym D] at h1
    exact congrArg Cat.Hom.toFunctor h1)
  app_η C := Cat.Hom.ext (eq_of_comp_finFamEq <| by
    have h1 := (dtryCatIsoToDtryCatMonadHom Sym ≫ dtryCatToFinFamFunEqMonadHom Sym).app_η C
    rw [dtryCatIsoToDtryCat_comp_toFinFamFunEq_app Sym C] at h1
    exact congrArg Cat.Hom.toFunctor h1)
  app_μ C := Cat.Hom.ext (eq_of_comp_finFamEq (dtryCatIsoMuLift_comp_pathFamilyEqFf Sym C))

/-- Strict 2-monad `DtryCat_≅` on `Cat.{u, u}` (`directories.tex` Section 3.4). -/
noncomputable def dtryCatIsoTwoMonad (Sym : Type u) [LinearOrder Sym] : CatTwoMonad.{u, u} :=
  catTwoMonadOfMonad (dtryCatIsoStrictPseudofunctor Sym) (dtryCatIsoMonad Sym) (by exact rfl)

@[simp] theorem dtryCatIsoTwoMonad_obj (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u}) :
    (dtryCatIsoTwoMonad Sym).toStrictPseudofunctor.obj C = Cat.of (DtryCatIso Sym C) := by
  exact rfl

@[simp] theorem dtryCatIsoTwoMonad_toMonad (Sym : Type u) [LinearOrder Sym] :
    (dtryCatIsoTwoMonad Sym).toMonad = dtryCatIsoMonad Sym :=
  catTwoMonadOfMonad_toMonad _ _ _

/-- Strict 2-monad `DtryCat((-)^{op})^{op}` on `Cat.{u, u}` (`directories.tex` Section 3.4). -/
noncomputable def dtryCatOpTwoMonad (Sym : Type u) [LinearOrder Sym] : CatTwoMonad.{u, u} :=
  (dtryCatTwoMonad Sym).op2

@[simp] theorem dtryCatOpTwoMonad_obj (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u}) :
    (dtryCatOpTwoMonad Sym).toStrictPseudofunctor.obj C = Cat.of (DtryCatOp Sym C) :=
  congrArg Cat.opFunctor.obj (dtryCatTwoMonad_obj Sym (Cat.of Cᵒᵖ))

private noncomputable def op2FinFamMonadHom {M : CatTwoMonad.{u, u}}
    (τ : M.toMonad ⟶ finFamFunEqMonad.{u, u}) :
    M.op2.toMonad ⟶ finFamFunEqOpMonad.{u, u} where
  app C := Cat.opFunctor.map (τ.app (Cat.opFunctor.obj C))
  naturality {C D} K := by
    change Cat.opFunctor.map (M.toMonad.map (Cat.opFunctor.map K)) ≫
        Cat.opFunctor.map (τ.app (Cat.opFunctor.obj D)) =
      Cat.opFunctor.map (τ.app (Cat.opFunctor.obj C)) ≫
        Cat.opFunctor.map (finFamFunEqMonad.map (Cat.opFunctor.map K))
    rw [← Cat.opFunctor.map_comp, ← Cat.opFunctor.map_comp, τ.toNatTrans.naturality]
  app_η C := by
    change (Cat.opFunctorInvolutive.inv.app C ≫
        Cat.opFunctor.map (M.toMonad.η.app (Cat.opFunctor.obj C))) ≫
        Cat.opFunctor.map (τ.app (Cat.opFunctor.obj C)) = (finFamFunEqOpSingle C).toCatHom
    rw [Category.assoc, ← Cat.opFunctor.map_comp, τ.app_η]
    exact Cat.Hom.ext (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)
  app_μ C := by
    let opF := Cat.opFunctor.{u, u}; let ι := Cat.opFunctorInvolutive.{u, u}
    have h_op : ι.hom.app (finFamFunEqMonad.obj (opF.obj C)) = (opUnopOpFunctor C).toCatHom :=
      Cat.Hom.ext (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)
    have h_inner :
        (M.toMonad.map (ι.hom.app (M.toMonad.obj (opF.obj C))) ≫ M.toMonad.μ.app (opF.obj C)) ≫
          τ.app (opF.obj C) =
        (M.toMonad.map (opF.map (opF.map (τ.app (opF.obj C)))) ≫
          τ.app (opF.obj (opF.obj (finFamFunEqMonad.obj (opF.obj C))))) ≫
          (finFamFunEqMonad.map (ι.hom.app (finFamFunEqMonad.obj (opF.obj C))) ≫
            finFamFunEqMonad.μ.app (opF.obj C)) := by
      rw [Category.assoc, τ.app_μ (opF.obj C), Category.assoc, ← M.toMonad.map_comp_assoc]
      have hnat := ι.hom.naturality (τ.app (opF.obj C))
      dsimp only [Functor.comp_map, Functor.id_map] at hnat
      rw [← hnat, M.toMonad.map_comp_assoc, τ.toNatTrans.naturality_assoc]
      simp only [Category.assoc]; rfl
    have h_mapped := congrArg opF.map h_inner
    simp only [opF.map_comp] at h_mapped
    rw [h_op] at h_mapped
    exact h_mapped

/-- Strict monad morphism `(dtryCatOpTwoMonad Sym).toMonad ⟶ finFamFunEqOpMonad` with component
`(pathFamilyEqFf Sym (Cat.of Cᵒᵖ)).op` (up to `dtryCatOpTwoMonad_obj`). -/
noncomputable def dtryCatOpToFinFamFunEqOpMonadHom (Sym : Type u) [LinearOrder Sym] :
    (dtryCatOpTwoMonad Sym).toMonad ⟶ finFamFunEqOpMonad.{u, u} :=
  op2FinFamMonadHom (M := dtryCatTwoMonad Sym)
    (eqToHom (dtryCatTwoMonad_toMonad Sym) ≫ dtryCatToFinFamFunEqMonadHom Sym)

theorem dtryCatOpToFinFamFunEqOpMonadHom_app (Sym : Type u) [LinearOrder Sym] (C : Cat.{u, u}) :
    (dtryCatOpToFinFamFunEqOpMonadHom Sym).app C =
      eqToHom (dtryCatOpTwoMonad_obj Sym C) ≫ (pathFamilyEqFf Sym (Cat.of Cᵒᵖ)).op.toCatHom := by
  let pC : Cat.of (DtryCat Sym (Cat.opFunctor.obj C)) ⟶
      finFamFunEqMonad.obj (Cat.opFunctor.obj C) :=
    (pathFamilyEqFf Sym (Cat.opFunctor.obj C)).toCatHom
  have hobj : (dtryCatTwoMonad Sym).toMonad.obj (Cat.opFunctor.obj C) =
      Cat.of (DtryCat Sym (Cat.opFunctor.obj C)) :=
    (congrArg (fun M : Monad Cat.{u, u} ↦ M.obj (Cat.opFunctor.obj C))
      (dtryCatTwoMonad_toMonad Sym)).trans (dtryCatMonad_obj Sym (Cat.opFunctor.obj C))
  have heq : (eqToHom (dtryCatTwoMonad_toMonad Sym) ≫ dtryCatToFinFamFunEqMonadHom Sym).app
      (Cat.opFunctor.obj C) = eqToHom hobj ≫ pC := by
    have aux : ∀ {M₁ M₂ : Monad Cat.{u, u}} (h : M₁ = M₂) (τ : M₂ ⟶ finFamFunEqMonad.{u, u})
        (D : Cat.{u, u}),
        (eqToHom h ≫ τ).app D = eqToHom (congrArg (fun M ↦ M.obj D) h) ≫ τ.app D := by
      rintro M _ rfl τ D; simp
    rw [aux (dtryCatTwoMonad_toMonad Sym), dtryCatToFinFamFunEqMonadHom_app]
    exact eqToHom_trans_assoc _ _ pC
  change Cat.opFunctor.map ((eqToHom (dtryCatTwoMonad_toMonad Sym) ≫
    dtryCatToFinFamFunEqMonadHom Sym).app (Cat.opFunctor.obj C)) = _
  rw [heq, Cat.opFunctor.map_comp, eqToHom_map]; rfl

/-! ### Section 6: Non-Vacuity Witness -/

/-- Non-vacuity witness: `dtryCatTwoMonad`, `dtryCatIsoTwoMonad`, and `dtryCatOpTwoMonad` for
`Sym := ULift.{0} Bool` act nontrivially on `Cat.of (Discrete (ULift.{0} Bool))`, and the free
2-algebra `freeTwoAlgebra (dtryCatIsoTwoMonad Sym) C` is inhabited. -/
theorem dtryCatTwoMonad_nonvacuity :
    let Sym := ULift.{0} Bool
    let _ : LinearOrder Sym := LinearOrder.lift' ULift.down ULift.down_injective
    let C : Cat.{0, 0} := Cat.of (Discrete (ULift.{0} Bool))
    Nontrivial ((dtryCatTwoMonad Sym).toStrictPseudofunctor.obj C) ∧
      Nontrivial ((dtryCatIsoTwoMonad Sym).toStrictPseudofunctor.obj C) ∧
      Nontrivial ((dtryCatOpTwoMonad Sym).toStrictPseudofunctor.obj C) ∧
      Nonempty (TwoAlgebra (dtryCatIsoTwoMonad Sym)) := by
  intro Sym _ C
  let x₀ : Dtry Sym C := none
  let x₁ : Dtry Sym C := some (FreeTree.pure (Discrete.mk (ULift.up true)))
  have hne : x₀ ≠ x₁ := by simp [x₀, x₁]
  have h1 : Nontrivial (DtryCat Sym C) := ⟨⟨⟨x₀⟩, ⟨x₁⟩, fun h ↦ hne (congrArg DtryCat.toDtry h)⟩⟩
  have h2 : Nontrivial (DtryCatIso Sym C) :=
    ⟨⟨⟨⟨x₀⟩⟩, ⟨⟨x₁⟩⟩, fun h ↦ hne (congrArg (fun z : DtryCatIso Sym C ↦ z.obj.toDtry) h)⟩⟩
  have h3 : Nontrivial (DtryCatOp Sym C) := by
    let y₀ : Dtry Sym Cᵒᵖ := none
    let y₁ : Dtry Sym Cᵒᵖ := some (FreeTree.pure (op (Discrete.mk (ULift.up true))))
    have hy : y₀ ≠ y₁ := by simp [y₀, y₁]
    exact ⟨⟨op ⟨y₀⟩, op ⟨y₁⟩, fun h ↦
      hy (congrArg (fun z : DtryCatOp Sym C ↦ z.unop.toDtry) h)⟩⟩
  refine ⟨?_, ?_, ?_, ⟨freeTwoAlgebra (dtryCatIsoTwoMonad Sym) C⟩⟩
  · rw [dtryCatTwoMonad_obj]; exact h1
  · rw [dtryCatIsoTwoMonad_obj]; exact h2
  · rw [dtryCatOpTwoMonad_obj]; exact h3

end Papers.arxiv_2504_19389
