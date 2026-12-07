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

public import Papers.arxiv_2504_19389.CartesianCatLift
public import Papers.arxiv_2504_19389.PrefixFreePaths
public import Papers.arxiv_2504_19389.FamConstructions
import Papers.arxiv_2504_19389.FinFamMonads

/-!
# The Directory Category `DtryCat(C)`, `PathFamily`, Variants, and 2-Functoriality

Section 3.3 (`directories.tex` lines 1508–1569) and strict 2-functoriality on `Cat.{u, u}`
(lines 2538–2593) from Lynch and Lohmayer (`arXiv:2504.19389v2`): `PathFamily_C`, `(bo, ff)`
factorization `DtryCat(C)`, Proposition 1542 (`DtryCat(C) ≌ FinFam(C)`), `DtryCat((-)^{op})^{op}`,
`DtryCat_≅`, and cross-shape sharpness witness.

## Formalization Notes

In `directories.tex` lines 1551–1559, the TikZ diagram for `DtryCat((-)^op)^op` writes
`f₀ : Dtry[d] → Dtry[d']` and `f₁ : X'(f₀(p)) → X(p)` (describing `DtryCat((-)^op)` instead);
matching lines 1428 and 1569, `DtryCatOp Sym C := (DtryCat Sym Cᵒᵖ)ᵒᵖ` has
`f₀ : Dtry[d'] → Dtry[d]` and `f₁(p') : X(f₀(p')) ⟶ Y(p')` (`dtryCatOpHomEquiv`). -/

public section

namespace Papers.arxiv_2504_19389

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory ConcreteCategory Opposite

universe u

/-! ### Definition 1508: `PathFamily_C` on `DtryCat₀(C)` -/

/-- Prefix-free finite path set underlying `d : Dtry Sym α` (`directories.tex` line 1510). -/
@[expose] noncomputable def dtryPaths (Sym : Type u) {α : Type u} (d : Dtry Sym α) :
    (prefixFreePFunctor Sym).A := (dtryEquivPrefixFree Sym α d).fst
lemma dtryPaths_def (Sym : Type u) {α : Type u} (d : Dtry Sym α) :
    dtryPaths Sym d = (dtryEquivPrefixFree Sym α d).fst := rfl
/-- Leaf-value map `Dtry[d] → α` underlying `d : Dtry Sym α` (`directories.tex` line 1510). -/
@[expose] noncomputable def dtryPathVal {Sym α : Type u} (d : Dtry Sym α) :
    (prefixFreePFunctor Sym).B (dtryPaths Sym d) → α := (dtryEquivPrefixFree Sym α d).snd
lemma dtryPathVal_def {Sym α : Type u} (d : Dtry Sym α) :
    dtryPathVal d = (dtryEquivPrefixFree Sym α d).snd := rfl
@[simp] theorem dtryPathVal_apply {Sym α : Type u} (d : Dtry Sym α)
    (p : (prefixFreePFunctor Sym).B (dtryPaths Sym d)) :
    dtryPathVal d p = (dtryEquivPrefixFree Sym α d).snd p := rfl
/-- Transport a path membership witness across equal prefix-free path sets. -/
@[expose] def dtryPathCast {Sym : Type u} {U₁ U₂ : (prefixFreePFunctor Sym).A} (h : U₁ = U₂)
    (p : (prefixFreePFunctor Sym).B U₁) : (prefixFreePFunctor Sym).B U₂ :=
  ⟨p.1, (congrArg (fun U : (prefixFreePFunctor Sym).A ↦ p.1 ∈ U.1) h).mp p.2⟩
@[simp] theorem dtryPathCast_val {Sym : Type u} {U₁ U₂ : (prefixFreePFunctor Sym).A}
    (h : U₁ = U₂) (p : (prefixFreePFunctor Sym).B U₁) : (dtryPathCast h p).1 = p.1 := rfl
private lemma dtryPathCast_bijective {Sym : Type u} {U₁ U₂ : (prefixFreePFunctor Sym).A}
    (h : U₁ = U₂) : Function.Bijective (dtryPathCast h) :=
  ⟨fun _ _ hq ↦ Subtype.ext (congrArg (Subtype.val : (prefixFreePFunctor Sym).B U₂ → Path Sym) hq),
    fun q ↦ ⟨dtryPathCast h.symm q, rfl⟩⟩
private lemma prefixFreeObj_snd_congr {Sym Y : Type u} {o₁ o₂ : (prefixFreePFunctor Sym).Obj Y}
    (e : o₁ = o₂) (p : (prefixFreePFunctor Sym).B o₁.fst) :
    o₁.snd p = o₂.snd (dtryPathCast (congrArg PFunctor.Obj.fst e) p) := by cases e; rfl
/-- Mapping a function over `Dtry` preserves the underlying prefix-free path set. -/
theorem dtryPaths_map {Sym X Y : Type u} (f : X → Y) (d : Dtry Sym X) :
    dtryPaths Sym ((dtryMonad Sym).toFunctor.map (TypeCat.ofHom f) d) = dtryPaths Sym d :=
  congrArg PFunctor.Obj.fst (dtryEquivPrefixFree_map f d)
/-- Leaf values of a mapped directory equal `f` composed with the original leaf values. -/
theorem dtryPathVal_map {Sym X Y : Type u} (f : X → Y) (d : Dtry Sym X)
    (p : (prefixFreePFunctor Sym).B (dtryPaths Sym ((dtryMonad Sym).toFunctor.map
      (TypeCat.ofHom f) d))) : dtryPathVal ((dtryMonad Sym).toFunctor.map (TypeCat.ofHom f) d) p =
      f (dtryPathVal d (dtryPathCast (dtryPaths_map f d) p)) :=
  prefixFreeObj_snd_congr (dtryEquivPrefixFree_map f d) p
private lemma dtryPathVal_map_eq_val {Sym X Y : Type u} {f : X → Y} {d : Dtry Sym X}
    {d' : Dtry Sym Y} (hd : (dtryMonad Sym).toFunctor.map (TypeCat.ofHom f) d = d')
    {p : (prefixFreePFunctor Sym).B (dtryPaths Sym d)}
    {q : (prefixFreePFunctor Sym).B (dtryPaths Sym d')} (hpq : p.1 = q.1) :
    f (dtryPathVal d p) = dtryPathVal d' q := by
  cases hd; exact ((dtryPathVal_map f d (dtryPathCast (dtryPaths_map f d).symm
    p)).symm).trans (congrArg (dtryPathVal _) (Subtype.ext hpq))
private lemma finFam_hom_hext {C : Type u} [Category.{u} C] {X Y : FinFam.{u} C}
    {α β : X ⟶ Y} (hf : α.hom.f = β.hom.f)
    (hφ : ∀ i : X.obj.I, α.hom.φ i ≍ β.hom.φ i) : α = β :=
  ObjectProperty.hom_ext _ (FormalCoproduct.hom_ext hf fun i ↦ by simpa using
    ((conj_eqToHom_iff_heq' (β.hom.φ i) (α.hom.φ i) rfl (by rw [hf])).mpr (hφ i).symm).symm)
private lemma functor_map_heq {A B : Type u} [Category.{u} A] [Category.{u} B] (H : A ⥤ B)
    {a a' b b' : A} (ha : a = a') (hb : b = b') {f : a ⟶ b} {g : a' ⟶ b'} (h : f ≍ g) :
    H.map f ≍ H.map g := by subst ha hb; cases h; rfl
private lemma natTrans_app_heq {A B : Type u} [Category.{u} A] [Category.{u} B] {F G : A ⥤ B}
    (η : F ⟶ G) {x y : A} (h : x = y) : η.app x ≍ η.app y := by subst h; rfl

/-- Object assignment of `PathFamily_C` (`directories.tex` lines 1508–1512). -/
@[expose] noncomputable def pathFamilyObj {Sym : Type u} {C : Cat.{u, u}}
    (d : LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C) : FinFam.{u} C :=
  FinFam.mk (C := C) ((prefixFreePFunctor Sym).B (dtryPaths Sym (d : Dtry Sym C)))
    (dtryPathVal (α := C) d)
lemma pathFamilyObj_def {Sym : Type u} {C : Cat.{u, u}}
    (d : LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C) : pathFamilyObj d =
      FinFam.mk (C := C) ((prefixFreePFunctor Sym).B (dtryPaths Sym (d : Dtry Sym C)))
        (dtryPathVal (α := C) d) := rfl
private lemma pathFamilyMap_src_eq {Sym : Type u} {C : Cat.{u, u}}
    {d₁ d₂ : LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C} (m : d₁ ⟶ d₂) :
    dtryPaths Sym m.1 = dtryPaths Sym (d₁ : Dtry Sym C) :=
  (dtryPaths_map CatMor.src m.1).symm.trans (congrArg (dtryPaths Sym) m.2.1)
private lemma pathFamilyMap_paths_eq {Sym : Type u} {C : Cat.{u, u}}
    {d₁ d₂ : LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C} (m : d₁ ⟶ d₂) :
    dtryPaths Sym (d₁ : Dtry Sym C) = dtryPaths Sym (d₂ : Dtry Sym C) :=
  (pathFamilyMap_src_eq m).symm.trans
    ((dtryPaths_map CatMor.tgt m.1).symm.trans (congrArg (dtryPaths Sym) m.2.2))
private noncomputable def pathFamilyMapHom {Sym : Type u} {C : Cat.{u, u}}
    {d₁ d₂ : LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C} (m : d₁ ⟶ d₂) :
    pathFamilyObj d₁ ⟶ pathFamilyObj d₂ :=
  ObjectProperty.homMk ⟨dtryPathCast (pathFamilyMap_paths_eq m), fun p ↦
    let pm := dtryPathCast (pathFamilyMap_src_eq m).symm p
    eqToHom (dtryPathVal_map_eq_val m.2.1 (p := pm) (q := p) rfl).symm ≫
      (dtryPathVal m.1 pm).2.2 ≫ eqToHom (dtryPathVal_map_eq_val m.2.2 (p := pm)
        (q := dtryPathCast (pathFamilyMap_paths_eq m) p) rfl)⟩
private lemma pathFamilyMapHom_φ_heq {Sym : Type u} {C : Cat.{u, u}}
    {d₁ d₂ : LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C} (m : d₁ ⟶ d₂)
    (p : (prefixFreePFunctor Sym).B (dtryPaths Sym (d₁ : Dtry Sym C)))
    {pm : (prefixFreePFunctor Sym).B (dtryPaths Sym m.1)} (hp : pm.1 = p.1) :
    (pathFamilyMapHom m).hom.φ p ≍ (dtryPathVal m.1 pm).2.2 := by
  cases (Subtype.ext hp : pm = dtryPathCast (pathFamilyMap_src_eq m).symm p)
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq (dtryPathVal m.1 _).2.2 _)
private lemma liftedCat_comp_witness {Sym : Type u} {C : Cat.{u, u}}
    {d₁ d₂ d₃ : LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C}
    (m : d₁ ⟶ d₂) (n : d₂ ⟶ d₃) :
    ∃ l : Dtry Sym (catToInternalCategory C).compDom,
      (dtryMonad Sym).toFunctor.map (catToInternalCategory C).fst l = m.1 ∧
      (dtryMonad Sym).toFunctor.map (catToInternalCategory C).snd l = n.1 ∧
      (dtryMonad Sym).toFunctor.map (catToInternalCategory C).compMor l = (m ≫ n).1 := by
  let EC := catToInternalCategory C; let T := dtryMonad Sym
  let _ := (isCartesianMonad_dtry Sym).preservesPullbacks; let pb := EC.isPullback.map T.toFunctor
  have hmn : (↾fun _ : PUnit.{u + 1} ↦ m.1) ≫ T.toFunctor.map EC.tgt =
      (↾fun _ : PUnit.{u + 1} ↦ n.1) ≫ T.toFunctor.map EC.src := by
    ext ⟨⟩; exact m.2.2.trans n.2.1.symm
  exact ⟨pb.lift _ _ hmn PUnit.unit, congr_hom (pb.lift_fst _ _ hmn) _,
    congr_hom (pb.lift_snd _ _ hmn) _, rfl⟩

/-- `PathFamily_C : DtryCat₀(C) ⥤ FinFam(C)` (`directories.tex` lines 1508–1522). -/
noncomputable def pathFamilyFunctor (Sym : Type u) (C : Cat.{u, u}) :
    LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C ⥤ FinFam.{u} C where
  obj := pathFamilyObj; map := pathFamilyMapHom
  map_id d := finFam_hom_hext (funext fun _ ↦ Subtype.ext rfl) fun p ↦ by
    let pm := dtryPathCast (pathFamilyMap_src_eq (𝟙 d)).symm p
    have hv : (⟨dtryPathVal (α := C) d p, dtryPathVal (α := C) d p,
        𝟙 (dtryPathVal (α := C) d p)⟩ : CatMor C) = dtryPathVal (𝟙 d : d ⟶ d).1 pm :=
      dtryPathVal_map_eq_val (rfl : (dtryMonad Sym).toFunctor.map
        (TypeCat.ofHom fun X : C ↦ (⟨X, X, 𝟙 X⟩ : CatMor C)) d = (𝟙 d : d ⟶ d).1)
        (p := p) (q := pm) rfl
    exact (pathFamilyMapHom_φ_heq (𝟙 d) p (pm := pm) rfl).trans (by rw [← hv]; rfl)
  map_comp {d₁ d₂ d₃} m n := finFam_hom_hext (funext fun _ ↦ Subtype.ext rfl) fun p ↦ by
    obtain ⟨l, hl1, hl2, hlc⟩ := liftedCat_comp_witness m n
    let pm := dtryPathCast (pathFamilyMap_src_eq m).symm p
    let p₂ := dtryPathCast (pathFamilyMap_paths_eq m) p
    let pn := dtryPathCast (pathFamilyMap_src_eq n).symm p₂
    let p₃ := dtryPathCast (pathFamilyMap_paths_eq n) p₂
    let pmn := dtryPathCast (pathFamilyMap_src_eq (m ≫ n)).symm p
    let pl := dtryPathCast ((pathFamilyMap_src_eq m).symm.trans
      ((congrArg (dtryPaths Sym) hl1).symm.trans (dtryPaths_map _ l))) p
    have hm_t := (dtryPathVal_map_eq_val m.2.2 (p := pm) (q := p₂) rfl).symm
    have h12 : (dtryPathVal m.1 pm).2.1 = ((dtryPathVal n.1 pn).1 : C) :=
      hm_t.symm.trans (dtryPathVal_map_eq_val n.2.1 (p := pn) (q := p₂) rfl).symm
    have hL : (pathFamilyMapHom (m ≫ n)).hom.φ p ≍
        (dtryPathVal m.1 pm).2.2 ≫ eqToHom h12 ≫ (dtryPathVal n.1 pn).2.2 := by
      refine (pathFamilyMapHom_φ_heq (m ≫ n) p (pm := pmn) rfl).trans ?_
      rcases q : dtryPathVal l pl with ⟨⟨a, b⟩, hq⟩
      cases (congrArg (·.1.1) q).symm.trans (dtryPathVal_map_eq_val hl1 (p := pl) (q := pm) rfl)
      cases (congrArg (·.1.2) q).symm.trans (dtryPathVal_map_eq_val hl2 (p := pl) (q := pn) rfl)
      rw [(dtryPathVal_map_eq_val hlc (p := pl) (q := pmn) rfl).symm, q]; rfl
    exact hL.trans (heq_comp (C := C) (dtryPathVal_map_eq_val m.2.1 (p := pm) (q := p) rfl).symm
      hm_t (dtryPathVal_map_eq_val n.2.2 (p := pn) (q := p₃) rfl).symm
      (pathFamilyMapHom_φ_heq m p (pm := pm) rfl) ((pathFamilyMapHom_φ_heq n p₂ (pm := pn)
        rfl).trans (eqToHom_comp_heq (C := C) (dtryPathVal n.1 pn).2.2 h12).symm)).symm

@[simp] theorem pathFamilyFunctor_obj (Sym : Type u) (C : Cat.{u, u})
    (d : LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C) :
    (pathFamilyFunctor Sym C).obj d = pathFamilyObj d := by exact rfl
private lemma pathFamilyFunctor_map_eq {Sym : Type u} {C : Cat.{u, u}}
    {d₁ d₂ : LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C} (m : d₁ ⟶ d₂) :
    eqToHom (pathFamilyFunctor_obj Sym C d₁).symm ≫ (pathFamilyFunctor Sym C).map m ≫
      eqToHom (pathFamilyFunctor_obj Sym C d₂) = pathFamilyMapHom m := by
  change _ ≫ pathFamilyMapHom m ≫ _ = _
  exact eq_of_heq ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))
theorem pathFamilyFunctor_map_f_val (Sym : Type u) (C : Cat.{u, u})
    {d₁ d₂ : LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C} (m : d₁ ⟶ d₂)
    (p : (dtryPaths Sym (d₁ : Dtry Sym C)).1) :
    ((eqToHom (pathFamilyFunctor_obj Sym C d₁).symm ≫ (pathFamilyFunctor Sym C).map m ≫
      eqToHom (pathFamilyFunctor_obj Sym C d₂)).hom.f p).1 = p.1 :=
  congrArg (fun z : pathFamilyObj d₁ ⟶ pathFamilyObj d₂ ↦ (z.hom.f p).1)
    (pathFamilyFunctor_map_eq m)
theorem pathFamilyFunctor_map_φ_heq (Sym : Type u) (C : Cat.{u, u})
    {d₁ d₂ : LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C} (m : d₁ ⟶ d₂)
    (p : (dtryPaths Sym (d₁ : Dtry Sym C)).1)
    {pm : (prefixFreePFunctor Sym).B (dtryPaths Sym m.1)} (hp : pm.1 = p.1) :
    (eqToHom (pathFamilyFunctor_obj Sym C d₁).symm ≫ (pathFamilyFunctor Sym C).map m ≫
      eqToHom (pathFamilyFunctor_obj Sym C d₂)).hom.φ p ≍ (dtryPathVal m.1 pm).2.2 := by
  rw [pathFamilyFunctor_map_eq m]; exact pathFamilyMapHom_φ_heq m p hp

/-! ### `(bo, ff)` Factorization `DtryCat(C)` and Diagram Characterization (lines 1513–1538) -/

/-- Category `DtryCat Sym C` from the `(bo, ff)` factorization of `PathFamily_C`. -/
@[ext] structure DtryCat (Sym : Type u) (C : Type u) : Type u where
  /-- Underlying directory tree `Dtry Sym C`. -/ toDtry : Dtry Sym C
noncomputable instance instCategoryDtryCat (Sym : Type u) (C : Type u) [Category.{u} C] :
    Category.{u} (DtryCat Sym C) where
  Hom X Y := pathFamilyObj (C := Cat.of C) X.toDtry ⟶ pathFamilyObj (C := Cat.of C) Y.toDtry
  id X := 𝟙 (pathFamilyObj (C := Cat.of C) X.toDtry); comp f g := f ≫ g
private lemma dtryCat_hom_eq_of_hext {Sym C : Type u} [Category.{u} C]
    {X X' Y Y' : DtryCat Sym C} (hX : X' = X) (hY : Y = Y') (u : X ⟶ Y) (v : X' ⟶ Y')
    (hf : ∀ (p : (dtryPaths Sym X'.toDtry).1) (q : (dtryPaths Sym X.toDtry).1),
      p.1 = q.1 → (v.hom.f p).1 = (u.hom.f q).1)
    (hφ : ∀ (p : (dtryPaths Sym X'.toDtry).1) (q : (dtryPaths Sym X.toDtry).1),
      p.1 = q.1 → v.hom.φ p ≍ u.hom.φ q) : v = eqToHom hX ≫ u ≫ eqToHom hY := by
  subst hX hY; rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact finFam_hom_hext (funext fun p ↦ Subtype.ext (hf p p rfl)) fun p ↦ hφ p p rfl

/-- Bijective-on-objects factor `PathFamily_{bo, C} : DtryCat₀(C) ⥤ DtryCat(C)`. -/
noncomputable def pathFamilyBo (Sym : Type u) (C : Cat.{u, u}) :
    LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C ⥤ DtryCat Sym C where
  obj d := ⟨d⟩; map m := (pathFamilyFunctor Sym C).map m
  map_id d := (pathFamilyFunctor Sym C).map_id d
  map_comp m n := (pathFamilyFunctor Sym C).map_comp m n
@[simp] theorem pathFamilyBo_obj (Sym : Type u) (C : Cat.{u, u})
    (d : LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C) :
    (pathFamilyBo Sym C).obj d = ⟨d⟩ := by exact rfl
theorem pathFamilyBo_map_heq (Sym : Type u) (C : Cat.{u, u})
    {d₁ d₂ : LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C} (m : d₁ ⟶ d₂) :
    (pathFamilyBo Sym C).map m ≍ (pathFamilyFunctor Sym C).map m := by exact HEq.rfl
/-- `pathFamilyBo Sym C` is bijective on objects (`directories.tex` line 1519). -/
theorem bijectiveOnObjects_pathFamilyBo (Sym : Type u) (C : Cat.{u, u}) :
    bijectiveOnObjects (pathFamilyBo Sym C).toCatHom :=
  ⟨fun _ _ h ↦ congrArg DtryCat.toDtry h, fun ⟨d⟩ ↦ ⟨d, rfl⟩⟩
/-- Fully faithful factor `PathFamily_{ff, C} : DtryCat(C) ⥤ FinFam(C)`. -/
noncomputable def pathFamilyFf (Sym : Type u) (C : Cat.{u, u}) :
    DtryCat Sym C ⥤ FinFam.{u} C where
  obj X := pathFamilyObj (C := C) X.toDtry; map f := f; map_id _ := rfl; map_comp _ _ := rfl
@[simp] theorem pathFamilyFf_obj (Sym : Type u) (C : Cat.{u, u}) (X : DtryCat Sym C) :
    (pathFamilyFf Sym C).obj X = pathFamilyObj (C := C) X.toDtry := by exact rfl
theorem pathFamilyFf_map_heq (Sym : Type u) (C : Cat.{u, u}) {X Y : DtryCat Sym C} (f : X ⟶ Y) :
    (pathFamilyFf Sym C).map f ≍ f := by exact HEq.rfl
/-- Fullness and faithfulness witness for `pathFamilyFf Sym C`. -/
noncomputable def pathFamilyFf_fullyFaithful (Sym : Type u) (C : Cat.{u, u}) :
    (pathFamilyFf Sym C).FullyFaithful where
  preimage f := f; map_preimage _ := rfl; preimage_map _ := rfl
/-- `pathFamilyFf Sym C` is fully faithful (`directories.tex` line 1520). -/
theorem fullyFaithful_pathFamilyFf (Sym : Type u) (C : Cat.{u, u}) :
    (pathFamilyFf Sym C).Full ∧ (pathFamilyFf Sym C).Faithful :=
  ⟨(pathFamilyFf_fullyFaithful Sym C).full, (pathFamilyFf_fullyFaithful Sym C).faithful⟩
/-- Factorization identity `PathFamily_{bo, C} ⋙ PathFamily_{ff, C} = PathFamily_C`. -/
theorem pathFamilyBo_comp_pathFamilyFf (Sym : Type u) (C : Cat.{u, u}) :
    pathFamilyBo Sym C ⋙ pathFamilyFf Sym C = pathFamilyFunctor Sym C := by exact rfl
/-- Explicit diagram characterization of morphisms in `DtryCat Sym C` (lines 1524–1538). -/
noncomputable def dtryCatHomEquiv {Sym C : Type u} [Category.{u} C] (X Y : DtryCat Sym C) :
    (X ⟶ Y) ≃ (Σ f₀ : (dtryPaths Sym X.toDtry).1 → (dtryPaths Sym Y.toDtry).1,
        ∀ p, dtryPathVal X.toDtry p ⟶ dtryPathVal Y.toDtry (f₀ p)) where
  toFun α := ⟨α.hom.f, α.hom.φ⟩; invFun p := ObjectProperty.homMk ⟨p.1, p.2⟩
  left_inv _ := rfl; right_inv _ := rfl
theorem dtryCatHomEquiv_apply_fst {Sym C : Type u} [Category.{u} C]
    {X Y : DtryCat Sym C} (α : X ⟶ Y) : (dtryCatHomEquiv X Y α).1 = α.hom.f := by exact rfl
theorem dtryCatHomEquiv_apply_snd {Sym C : Type u} [Category.{u} C] {X Y : DtryCat Sym C}
    (α : X ⟶ Y) (p : (dtryPaths Sym X.toDtry).1) : (dtryCatHomEquiv X Y α).2 p ≍ α.hom.φ p := by
  exact HEq.rfl
theorem dtryCatHomEquiv_symm_f {Sym C : Type u} [Category.{u} C] {X Y : DtryCat Sym C}
    (f₀ : (dtryPaths Sym X.toDtry).1 → (dtryPaths Sym Y.toDtry).1)
    (f₁ : ∀ p, dtryPathVal X.toDtry p ⟶ dtryPathVal Y.toDtry (f₀ p)) :
    ((dtryCatHomEquiv X Y).symm ⟨f₀, f₁⟩).hom.f = f₀ := by exact rfl
theorem dtryCatHomEquiv_symm_φ {Sym C : Type u} [Category.{u} C] {X Y : DtryCat Sym C}
    (f₀ : (dtryPaths Sym X.toDtry).1 → (dtryPaths Sym Y.toDtry).1)
    (f₁ : ∀ p, dtryPathVal X.toDtry p ⟶ dtryPathVal Y.toDtry (f₀ p))
    (p : (dtryPaths Sym X.toDtry).1) :
    ((dtryCatHomEquiv X Y).symm ⟨f₀, f₁⟩).hom.φ p ≍ f₁ p := by exact HEq.rfl

/-! ### Strict 2-Functoriality of `DtryCat` on `Cat.{u, u}` (`directories.tex` lines 2538–2593) -/

private lemma id_heq_id {A : Type u} [Category.{u} A] {x y : A} (h : x = y) :
    𝟙 x ≍ 𝟙 y := by subst h; rfl
private lemma cat_hom₂_ext {A B : Cat.{u, u}} {F G : A ⟶ B} {α β : F ⟶ G}
    (h : ∀ X : A, α.toNatTrans.app X = β.toNatTrans.app X) : α = β :=
  Cat.Hom₂.ext (NatTrans.ext (funext h))
private lemma cat_hom₂_whisker_app {A B : Cat.{u, u}} {F G H K : A ⟶ B}
    {hL : F = G} {hR : H = K} (η : G ⟶ H) (X : A) :
    (eqToHom hL ≫ η ≫ eqToHom hR).toNatTrans.app X =
      eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor hL) X) ≫ η.toNatTrans.app X ≫
        eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor hR) X) := by
  rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.eqToHom_app _ _ hL X, Cat.eqToHom_app _ _ hR X]
/-- Functorial action of `DtryCat Sym` on `F : C ⥤ D`. -/
noncomputable def dtryCatMap (Sym : Type u) {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) : DtryCat Sym C ⥤ DtryCat Sym D :=
  let mapHom {X Y : DtryCat Sym C} (u : X ⟶ Y) :
      (⟨(dtryMonad Sym).toFunctor.map (TypeCat.ofHom F.obj) X.toDtry⟩ : DtryCat Sym D) ⟶
        ⟨(dtryMonad Sym).toFunctor.map (TypeCat.ofHom F.obj) Y.toDtry⟩ :=
    (dtryCatHomEquiv _ _).symm ⟨fun p ↦ dtryPathCast (dtryPaths_map F.obj Y.toDtry).symm
        (u.hom.f (dtryPathCast (dtryPaths_map F.obj X.toDtry) p)), fun p ↦
        let pX := dtryPathCast (dtryPaths_map F.obj X.toDtry) p
        eqToHom (dtryPathVal_map_eq_val (hd := rfl) (p := pX) (q := p) rfl).symm ≫
          F.map (u.hom.φ pX) ≫ eqToHom (dtryPathVal_map_eq_val (hd := rfl)
            (p := u.hom.f pX) (q := dtryPathCast _ (u.hom.f pX)) rfl)⟩
  have hφ : ∀ {X Y : DtryCat Sym C} (u : X ⟶ Y)
      (p : (dtryPaths Sym ((dtryMonad Sym).toFunctor.map (TypeCat.ofHom F.obj) X.toDtry)).1)
      {q : (dtryPaths Sym X.toDtry).1}, p.1 = q.1 → (mapHom u).hom.φ p ≍ F.map (u.hom.φ q) :=
    fun u p q hpq ↦ ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans
      (by have h : dtryPathCast (dtryPaths_map F.obj _) p = q := Subtype.ext hpq; cases h; rfl)
  { obj := fun X ↦ ⟨(dtryMonad Sym).toFunctor.map (TypeCat.ofHom F.obj) X.toDtry⟩, map := mapHom
    map_id := fun X ↦ finFam_hom_hext (funext fun _ ↦ Subtype.ext rfl) fun p ↦ by
      let q := dtryPathCast (dtryPaths_map F.obj X.toDtry) p
      have hid : F.map ((𝟙 X : X ⟶ X).hom.φ q) = 𝟙 (F.obj (dtryPathVal X.toDtry q)) := F.map_id _
      let Y : DtryCat Sym D := ⟨(dtryMonad Sym).toFunctor.map (TypeCat.ofHom F.obj) X.toDtry⟩
      exact ((hφ (𝟙 X) p rfl).trans (heq_of_eq hid)).trans ((id_heq_id
        (dtryPathVal_map F.obj X.toDtry p).symm).trans
        (heq_of_eq (rfl : (𝟙 Y : Y ⟶ Y).hom.φ p = 𝟙 (dtryPathVal Y.toDtry p)).symm))
    map_comp := fun {X Y Z} u v ↦ finFam_hom_hext (funext fun _ ↦ Subtype.ext rfl) fun p ↦ by
      let pX := dtryPathCast (dtryPaths_map F.obj X.toDtry) p; let pY := (mapHom u).hom.f p
      have hL := hφ (u ≫ v) p (q := pX) rfl
      rw [show (u ≫ v).hom.φ pX = u.hom.φ pX ≫ v.hom.φ (u.hom.f pX) from rfl, F.map_comp] at hL
      exact hL.trans (heq_comp (dtryPathVal_map F.obj X.toDtry p)
        (dtryPathVal_map F.obj Y.toDtry pY) (dtryPathVal_map F.obj Z.toDtry ((mapHom v).hom.f pY))
        (hφ u p (q := pX) rfl) (hφ v pY (q := u.hom.f pX) rfl)).symm }
@[simp] theorem dtryCatMap_obj_toDtry (Sym : Type u) {C D : Type u} [Category.{u} C]
    [Category.{u} D] (F : C ⥤ D) (X : DtryCat Sym C) : ((dtryCatMap Sym F).obj X).toDtry =
      (dtryMonad Sym).toFunctor.map (TypeCat.ofHom F.obj) X.toDtry := by exact rfl
theorem dtryCatMap_paths (Sym : Type u) {C D : Type u} [Category.{u} C]
    [Category.{u} D] (F : C ⥤ D) (X : DtryCat Sym C) :
    dtryPaths Sym ((dtryCatMap Sym F).obj X).toDtry = dtryPaths Sym X.toDtry :=
  (congrArg (dtryPaths Sym) (dtryCatMap_obj_toDtry Sym F X)).trans (dtryPaths_map F.obj X.toDtry)
private lemma dtryCatMap_val_eq {Sym C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) (X : DtryCat Sym C) (p : (dtryPaths Sym ((dtryCatMap Sym F).obj X).toDtry).1)
    {q : (dtryPaths Sym X.toDtry).1} (hpq : p.1 = q.1) :
    dtryPathVal ((dtryCatMap Sym F).obj X).toDtry p = F.obj (dtryPathVal X.toDtry q) :=
  (dtryPathVal_map_eq_val (dtryCatMap_obj_toDtry Sym F X).symm hpq.symm).symm
@[simp] theorem dtryCatMap_map_f_val (Sym : Type u) {C D : Type u} [Category.{u} C]
    [Category.{u} D] (F : C ⥤ D) {X Y : DtryCat Sym C} (u : X ⟶ Y)
    (p : (dtryPaths Sym ((dtryCatMap Sym F).obj X).toDtry).1) :
    (((dtryCatMap Sym F).map u).hom.f p).1 = (u.hom.f (dtryPathCast
      (dtryCatMap_paths Sym F X) p)).1 := congrArg (fun z ↦ (u.hom.f z).1) (Subtype.ext rfl)
theorem dtryCatMap_map_φ_heq (Sym : Type u) {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) {X Y : DtryCat Sym C} (u : X ⟶ Y)
    (p : (dtryPaths Sym ((dtryCatMap Sym F).obj X).toDtry).1)
    (q : (dtryPaths Sym X.toDtry).1) (hpq : p.1 = q.1) :
    ((dtryCatMap Sym F).map u).hom.φ p ≍ F.map (u.hom.φ q) :=
  ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans
    (by have h : dtryPathCast (dtryCatMap_paths Sym F X) p = q := Subtype.ext hpq; cases h; rfl)
/-- Action of a natural transformation `α : F ⟶ G` on `dtryCatMap` (lines 2538–2593). -/
noncomputable def dtryCatMap₂ (Sym : Type u) {C D : Cat.{u, u}} {F G : C ⟶ D} (α : F ⟶ G) :
    dtryCatMap Sym F.toFunctor ⟶ dtryCatMap Sym G.toFunctor :=
  let appFn (X : DtryCat Sym C) :
      (dtryCatMap Sym F.toFunctor).obj X ⟶ (dtryCatMap Sym G.toFunctor).obj X :=
    (dtryCatHomEquiv _ _).symm ⟨dtryPathCast ((dtryCatMap_paths Sym F.toFunctor X).trans
        (dtryCatMap_paths Sym G.toFunctor X).symm), fun p ↦
        eqToHom (dtryCatMap_val_eq F.toFunctor X p rfl) ≫ α.toNatTrans.app
          (dtryPathVal X.toDtry (dtryPathCast (dtryCatMap_paths Sym F.toFunctor X) p)) ≫
          eqToHom (dtryCatMap_val_eq G.toFunctor X (dtryPathCast _ p) rfl).symm⟩
  have hφ : ∀ (X : DtryCat Sym C)
      (p : (dtryPaths Sym ((dtryCatMap Sym F.toFunctor).obj X).toDtry).1)
      (q : (dtryPaths Sym X.toDtry).1), p.1 = q.1 →
      (appFn X).hom.φ p ≍ α.toNatTrans.app (dtryPathVal X.toDtry q) := fun X p q hpq ↦
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans
      (by have h : dtryPathCast (dtryCatMap_paths Sym F.toFunctor X) p = q := Subtype.ext hpq
          cases h; rfl)
  { app := appFn
    naturality := fun {X Y} u ↦ finFam_hom_hext (funext fun _ ↦ Subtype.ext rfl) fun p ↦ by
      let pX := dtryPathCast (dtryCatMap_paths Sym F.toFunctor X) p; let pG := (appFn X).hom.f p
      let pY₁ := ((dtryCatMap Sym F.toFunctor).map u).hom.f p
      have hf := dtryCatMap_map_f_val Sym F.toFunctor u p
      have hL := heq_comp (dtryCatMap_val_eq F.toFunctor X p (q := pX) rfl)
        (dtryCatMap_val_eq F.toFunctor Y pY₁ (q := u.hom.f pX) hf)
        (dtryCatMap_val_eq G.toFunctor Y ((appFn Y).hom.f pY₁) (q := u.hom.f pX) hf)
        (dtryCatMap_map_φ_heq Sym F.toFunctor u p pX rfl) (hφ Y pY₁ (u.hom.f pX) hf)
      have hR := heq_comp (dtryCatMap_val_eq F.toFunctor X p (q := pX) rfl)
        (dtryCatMap_val_eq G.toFunctor X pG (q := pX) rfl)
        (dtryCatMap_val_eq G.toFunctor Y (((dtryCatMap Sym G.toFunctor).map u).hom.f pG)
          (q := u.hom.f pX) (dtryCatMap_map_f_val Sym G.toFunctor u pG))
        (hφ X p pX rfl) (dtryCatMap_map_φ_heq Sym G.toFunctor u pG pX rfl)
      exact (hL.trans (heq_of_eq (α.toNatTrans.naturality (u.hom.φ pX)))).trans hR.symm }
@[simp] theorem dtryCatMap₂_app_f_val (Sym : Type u) {C D : Cat.{u, u}} {F G : C ⟶ D} (α : F ⟶ G)
    (X : DtryCat Sym C) (p : (dtryPaths Sym ((dtryCatMap Sym F.toFunctor).obj X).toDtry).1) :
    (((dtryCatMap₂ Sym α).app X).hom.f p).1 = p.1 := by exact rfl
theorem dtryCatMap₂_app_φ_heq (Sym : Type u) {C D : Cat.{u, u}} {F G : C ⟶ D} (α : F ⟶ G)
    (X : DtryCat Sym C) (p : (dtryPaths Sym ((dtryCatMap Sym F.toFunctor).obj X).toDtry).1)
    (q : (dtryPaths Sym X.toDtry).1) (hpq : p.1 = q.1) :
    ((dtryCatMap₂ Sym α).app X).hom.φ p ≍ α.toNatTrans.app (dtryPathVal X.toDtry q) :=
  ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans
    (by have h : dtryPathCast (dtryCatMap_paths Sym F.toFunctor X) p = q := Subtype.ext hpq
        cases h; rfl)
private lemma dtryCat_map_id_eq (Sym : Type u) (C : Cat.{u, u}) :
    (dtryCatMap Sym (Cat.Hom.toFunctor (𝟙 C))).toCatHom = 𝟙 (Cat.of (DtryCat Sym C)) := by
  have hobj : ∀ X : DtryCat Sym C, (dtryCatMap Sym (Cat.Hom.toFunctor (𝟙 C))).obj X = X := fun X ↦
    DtryCat.ext ((dtryCatMap_obj_toDtry Sym _ X).trans
      (congr_hom ((dtryMonad Sym).toFunctor.map_id C) X.toDtry))
  exact Cat.ext <| CategoryTheory.Functor.ext hobj fun {X Y} u ↦ dtryCat_hom_eq_of_hext (hobj X)
    (hobj Y).symm u _ (fun p _ hpq ↦ (dtryCatMap_map_f_val Sym _ u p).trans
      (congrArg (fun z : (dtryPaths Sym X.toDtry).1 ↦ (u.hom.f z).1) (Subtype.ext hpq)))
    (dtryCatMap_map_φ_heq Sym _ u)
private lemma dtryCat_map_comp_eq (Sym : Type u) {A B D : Cat.{u, u}} (F : A ⟶ B) (G : B ⟶ D) :
    (dtryCatMap Sym (F ≫ G).toFunctor).toCatHom =
      (dtryCatMap Sym F.toFunctor).toCatHom ≫ (dtryCatMap Sym G.toFunctor).toCatHom := by
  have hobj : ∀ X : DtryCat Sym A, (dtryCatMap Sym (F ≫ G).toFunctor).obj X =
      (dtryCatMap Sym G.toFunctor).obj ((dtryCatMap Sym F.toFunctor).obj X) := fun X ↦
    DtryCat.ext <| (dtryCatMap_obj_toDtry Sym _ X).trans <| (congr_hom
      ((dtryMonad Sym).toFunctor.map_comp (TypeCat.ofHom F.toFunctor.obj)
        (TypeCat.ofHom G.toFunctor.obj)) X.toDtry).trans <| (congrArg _
      (dtryCatMap_obj_toDtry Sym F.toFunctor X).symm).trans
        (dtryCatMap_obj_toDtry Sym G.toFunctor _).symm
  refine Cat.ext <| CategoryTheory.Functor.ext hobj fun {X Y} u ↦ dtryCat_hom_eq_of_hext (hobj X)
    (hobj Y).symm _ _ (fun p p₁ hpq ↦ (dtryCatMap_map_f_val Sym (F ≫ G).toFunctor u p).trans
      ((congrArg (fun z : (dtryPaths Sym X.toDtry).1 ↦ (u.hom.f z).1) (Subtype.ext hpq)).trans
        ((dtryCatMap_map_f_val Sym F.toFunctor u (dtryPathCast _ p₁)).symm.trans
          (dtryCatMap_map_f_val Sym G.toFunctor _ p₁).symm))) fun p p₁ hpq ↦ ?_
  let q := dtryPathCast (dtryCatMap_paths Sym (F ≫ G).toFunctor X) p
  let r := dtryPathCast (dtryCatMap_paths Sym G.toFunctor _) p₁
  let s := dtryPathCast (dtryCatMap_paths Sym F.toFunctor X) r
  have hG := functor_map_heq G.toFunctor (dtryCatMap_val_eq F.toFunctor X r (q := s) rfl)
    (dtryCatMap_val_eq F.toFunctor Y _ (q := u.hom.f s) (dtryCatMap_map_f_val Sym F.toFunctor u r))
    (dtryCatMap_map_φ_heq Sym F.toFunctor u r s rfl)
  have hqs : (F ≫ G).toFunctor.map (u.hom.φ q) ≍ G.toFunctor.map (F.toFunctor.map (u.hom.φ s)) :=
    (fun s' (h : q = s') ↦ by subst h; rfl : ∀ s' : (dtryPaths Sym X.toDtry).1,
      q = s' → (F ≫ G).toFunctor.map (u.hom.φ q) ≍ G.toFunctor.map (F.toFunctor.map (u.hom.φ s')))
      s (Subtype.ext hpq)
  exact ((dtryCatMap_map_φ_heq Sym (F ≫ G).toFunctor u p q rfl).trans hqs).trans
    ((dtryCatMap_map_φ_heq Sym G.toFunctor _ p₁ r rfl).trans hG).symm
private lemma dtryCat_map₂_id_eq (Sym : Type u) {A B : Cat.{u, u}} (F : A ⟶ B) :
    (dtryCatMap₂ Sym (𝟙 F)).toCatHom₂ = 𝟙 (dtryCatMap Sym F.toFunctor).toCatHom :=
  cat_hom₂_ext fun X ↦ finFam_hom_hext (funext fun _ ↦ Subtype.ext rfl) fun p ↦ by
    let q := dtryPathCast (dtryCatMap_paths Sym F.toFunctor X) p
    have h1 := dtryCatMap₂_app_φ_heq Sym (𝟙 F) X p q rfl
    rw [show (𝟙 F : F ⟶ F).toNatTrans.app (dtryPathVal X.toDtry q) = 𝟙 _ from rfl,
      ← dtryCatMap_val_eq F.toFunctor X p (q := q) rfl] at h1; exact h1
private lemma dtryCat_map₂_comp_eq (Sym : Type u) {A B : Cat.{u, u}} {f g h : A ⟶ B}
    (α : f ⟶ g) (β : g ⟶ h) : (dtryCatMap₂ Sym (α ≫ β)).toCatHom₂ =
      (dtryCatMap₂ Sym α).toCatHom₂ ≫ (dtryCatMap₂ Sym β).toCatHom₂ :=
  cat_hom₂_ext fun X ↦ finFam_hom_hext (funext fun _ ↦ Subtype.ext rfl) fun p ↦ by
    let q := dtryPathCast (dtryCatMap_paths Sym f.toFunctor X) p
    have hL := dtryCatMap₂_app_φ_heq Sym (α ≫ β) X p q rfl
    rw [show (α ≫ β).toNatTrans.app (dtryPathVal X.toDtry q) =
      α.toNatTrans.app _ ≫ _ from rfl] at hL
    exact hL.trans (heq_comp (dtryCatMap_val_eq f.toFunctor X p (q := q) rfl)
      (dtryCatMap_val_eq g.toFunctor X _ (q := q) rfl)
      (dtryCatMap_val_eq h.toFunctor X _ (q := q) rfl) (dtryCatMap₂_app_φ_heq Sym α X p q rfl)
      (dtryCatMap₂_app_φ_heq Sym β X (((dtryCatMap₂ Sym α).app X).hom.f p) q rfl)).symm
private lemma dtryCat_map₂_whisker_left_eq (Sym : Type u) {A B D : Cat.{u, u}} (F : A ⟶ B)
    {G₁ G₂ : B ⟶ D} (α : G₁ ⟶ G₂) :
    (dtryCatMap₂ Sym (F ◁ α)).toCatHom₂ = eqToHom (dtryCat_map_comp_eq Sym F G₁) ≫
      ((dtryCatMap Sym F.toFunctor).toCatHom ◁ (dtryCatMap₂ Sym α).toCatHom₂) ≫
      eqToHom (dtryCat_map_comp_eq Sym F G₂).symm := cat_hom₂_ext fun X ↦ by
  rw [cat_hom₂_whisker_app _ X, Cat.whiskerLeft_app]
  refine dtryCat_hom_eq_of_hext _ _ _ _ (fun _ _ hpq ↦ hpq) fun p q hpq ↦ ?_
  let pX := dtryPathCast (dtryCatMap_paths Sym (F ≫ G₁).toFunctor X) p
  let qF := dtryPathCast (dtryCatMap_paths Sym F.toFunctor X).symm pX
  exact (dtryCatMap₂_app_φ_heq Sym (F ◁ α) X p pX rfl).trans ((natTrans_app_heq α.toNatTrans
    (dtryCatMap_val_eq F.toFunctor X qF (q := pX) rfl).symm).trans
    (dtryCatMap₂_app_φ_heq Sym α _ q qF hpq.symm).symm)
private lemma dtryCat_map₂_whisker_right_eq (Sym : Type u) {A B D : Cat.{u, u}} {p₁ p₂ : A ⟶ B}
    (α : p₁ ⟶ p₂) (q : B ⟶ D) :
    (dtryCatMap₂ Sym (α ▷ q)).toCatHom₂ = eqToHom (dtryCat_map_comp_eq Sym p₁ q) ≫
      ((dtryCatMap₂ Sym α).toCatHom₂ ▷ (dtryCatMap Sym q.toFunctor).toCatHom) ≫
      eqToHom (dtryCat_map_comp_eq Sym p₂ q).symm := cat_hom₂_ext fun X ↦ by
  rw [cat_hom₂_whisker_app _ X, Cat.whiskerRight_app]
  refine dtryCat_hom_eq_of_hext _ _ _ _ (fun p r hpq ↦ (dtryCatMap₂_app_f_val Sym (α ▷ q) X p).trans
    (hpq.trans ((dtryCatMap_map_f_val Sym q.toFunctor _ r).trans
      (dtryCatMap₂_app_f_val Sym α X _)).symm)) fun p r hpq ↦ ?_
  let pX := dtryPathCast (dtryCatMap_paths Sym (p₁ ≫ q).toFunctor X) p
  let r₁ := dtryPathCast (dtryCatMap_paths Sym p₁.toFunctor X).symm pX
  exact (dtryCatMap₂_app_φ_heq Sym (α ▷ q) X p pX rfl).trans ((functor_map_heq q.toFunctor
    (dtryCatMap_val_eq p₁.toFunctor X r₁ (q := pX) rfl).symm (dtryCatMap_val_eq p₂.toFunctor X _
      (q := pX) rfl).symm (dtryCatMap₂_app_φ_heq Sym α X r₁ pX rfl).symm).trans
    (dtryCatMap_map_φ_heq Sym q.toFunctor ((dtryCatMap₂ Sym α).app X) r r₁ hpq.symm).symm)
/-- Strict 2-functor `DtryCat : Cat.{u, u} → Cat.{u, u}` (`directories.tex` lines 2538–2593). -/
noncomputable def dtryCatTwoFunctor (Sym : Type u) : StrictPseudofunctor Cat.{u, u} Cat.{u, u} :=
  StrictPseudofunctor.mk''
    { obj C := Cat.of (DtryCat Sym C), map F := (dtryCatMap Sym F.toFunctor).toCatHom
      map₂ α := (dtryCatMap₂ Sym α).toCatHom₂, map_id C := dtryCat_map_id_eq Sym C
      map_comp F G := dtryCat_map_comp_eq Sym F G, map₂_id F := dtryCat_map₂_id_eq Sym F
      map₂_comp α β := dtryCat_map₂_comp_eq Sym α β
      map₂_whisker_left := fun {_ _ _} F {_ _} α ↦ dtryCat_map₂_whisker_left_eq Sym F α
      map₂_whisker_right := fun {_ _ _ _ _} α q ↦ dtryCat_map₂_whisker_right_eq Sym α q }
@[simp] theorem dtryCatTwoFunctor_obj (Sym : Type u) (C : Cat.{u, u}) :
    (dtryCatTwoFunctor Sym).obj C = Cat.of (DtryCat Sym C) := by exact rfl
theorem dtryCatTwoFunctor_map_heq (Sym : Type u) {C D : Cat.{u, u}} (F : C ⟶ D) :
    (dtryCatTwoFunctor Sym).map F ≍ (dtryCatMap Sym F.toFunctor).toCatHom := by exact HEq.rfl
theorem dtryCatTwoFunctor_map₂_heq (Sym : Type u) {C D : Cat.{u, u}} {F G : C ⟶ D}
    (α : F ⟶ G) : (dtryCatTwoFunctor Sym).map₂ α ≍ (dtryCatMap₂ Sym α).toCatHom₂ := by exact HEq.rfl

/-! ### Proposition 1542: `DtryCat(C) ≌ FinFam(C)` under `[Nontrivial Sym]` -/

/-- Binary-encoded path `[a, ..., a, b]` with `k` copies of `a` followed by `b`. -/
def binaryPath {Sym : Type u} (a b : Sym) (k : ℕ) : Path Sym := List.replicate k a ++ [b]
private lemma binaryPath_injective {Sym : Type u} (a b : Sym) :
    Function.Injective (binaryPath a b) := fun _ _ hij ↦ by
  simpa [binaryPath] using congrArg List.length hij
private lemma isPrefixFreeFinset_binaryPaths {Sym : Type u} [DecidableEq Sym] (a b : Sym)
    (hab : a ≠ b) (n : ℕ) :
    IsPrefixFreeFinset (Finset.univ.image fun k : Fin n ↦ binaryPath a b k.1) := by
  intro p₁ p₂ hp₁ hp₂ hne hpref
  rcases Finset.mem_image.mp hp₁ with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hp₂ with ⟨j, _, rfl⟩
  have hp' := (isPrefix_iff_getElem _ _).mp hpref
  have hlt : i.1 < j.1 := Nat.lt_of_le_of_ne (by simpa [binaryPath] using hp'.1)
    (fun h ↦ hne (congrArg (binaryPath a b) h))
  have hget := hp'.2 i.1 (by simp [binaryPath])
  simp [binaryPath, List.getElem_append_left, hlt] at hget; exact hab hget.symm
private noncomputable def binaryDtrySpec (Sym : Type u) (a b : Sym) (hab : a ≠ b) (n : ℕ) :
    { d : Dtry Sym PUnit.{u + 1} //
      ∀ p : Path Sym, p ∈ (dtryPaths Sym d).1 ↔ ∃ k : Fin n, binaryPath a b k.1 = p } := by
  let _ := Classical.decEq Sym
  let U : Finset (Path Sym) := Finset.univ.image fun k : Fin n ↦ binaryPath a b k.1
  let d₀ : Dtry0 Sym PUnit.{u + 1} := ⟨fun p ↦ if p ∈ U then some PUnit.unit else none,
    U.finite_toSet.subset fun p hp ↦ by by_contra h; simp [h] at hp⟩
  have hmem : ∀ {p}, p ∈ { p | (d₀.1 p).isSome } → p ∈ U := fun hp ↦ by
    by_contra h; simp [d₀, h] at hp
  let ex := fromPathMap_of_isPrefixFree fun p₁ p₂ h₁ h₂ ↦
    isPrefixFreeFinset_binaryPaths a b hab n (hmem h₁) (hmem h₂)
  refine ⟨ex.choose, fun p ↦ ?_⟩; rw [dtryPaths_def]
  change p ∈ (pathMap ex.choose).2.toFinset ↔ _; rw [mem_pathMap_support, ex.choose_spec.2]
  simp only [d₀]
  refine ⟨fun hm ↦ let ⟨k, _, hk⟩ := Finset.mem_image.mp (hmem hm); ⟨k, hk⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  subst hk; rw [ite_eq_left_iff.mpr fun hn ↦
    absurd (Finset.mem_image_of_mem _ (Finset.mem_univ k)) hn]; rfl
/-- Directory `Dtry Sym PUnit.{u + 1}` with `n` leaves along `[a, ..., a, b]` (line 1547). -/
noncomputable def binaryDtry (Sym : Type u) (a b : Sym) (hab : a ≠ b) (n : ℕ) :
    Dtry Sym PUnit.{u + 1} := (binaryDtrySpec Sym a b hab n).1
theorem mem_dtryPaths_binaryDtry_iff (Sym : Type u) (a b : Sym) (hab : a ≠ b) (n : ℕ)
    (p : Path Sym) :
    p ∈ (dtryPaths Sym (binaryDtry Sym a b hab n)).1 ↔ ∃ k : Fin n, binaryPath a b k.1 = p :=
  (binaryDtrySpec Sym a b hab n).2 p
/-- Bijection between the leaves of `binaryDtry Sym a b hab n` and `Fin n` (line 1547). -/
noncomputable def binaryDtryEquivFin (Sym : Type u) (a b : Sym) (hab : a ≠ b) (n : ℕ) :
    (prefixFreePFunctor Sym).B (dtryPaths Sym (binaryDtry Sym a b hab n)) ≃ Fin n :=
  (Equiv.ofBijective (fun k : Fin n ↦ (⟨binaryPath a b k.1,
      (mem_dtryPaths_binaryDtry_iff Sym a b hab n _).mpr ⟨k, rfl⟩⟩ : _))
    ⟨fun _ _ hij ↦ Fin.ext (binaryPath_injective a b (congrArg Subtype.val hij)),
     fun ⟨p, hp⟩ ↦ let ⟨k, hk⟩ := (mem_dtryPaths_binaryDtry_iff Sym a b hab n p).mp hp
       ⟨k, Subtype.ext hk⟩⟩).symm
private noncomputable def finFamEssSurjPair {Sym : Type u} [Nontrivial Sym] {C : Cat.{u, u}}
    (Y : FinFam.{u} C) :
    { p : Σ X : DtryCat Sym C, (prefixFreePFunctor Sym).B (dtryPaths Sym X.toDtry) ≃ Y.obj.I //
      ∀ q, dtryPathVal p.1.toDtry q = Y.obj.obj (p.2 q) } := by
  let hfin := Finite.exists_equiv_fin Y.obj.I; let n : ℕ := hfin.choose
  let eY : Y.obj.I ≃ Fin n := Classical.choice hfin.choose_spec; let ab := exists_pair_ne Sym
  let d₀ := binaryDtry Sym ab.choose ab.choose_spec.choose ab.choose_spec.choose_spec n
  let eB := binaryDtryEquivFin Sym ab.choose ab.choose_spec.choose ab.choose_spec.choose_spec n
  let Xd : Dtry Sym C := (dtryEquivPrefixFree Sym C).symm
    (PFunctor.Obj.mk (dtryPaths Sym d₀) fun q ↦ Y.obj.obj (eY.symm (eB q)))
  have hXeq : dtryEquivPrefixFree Sym C Xd = _ := (dtryEquivPrefixFree Sym C).apply_symm_apply _
  have hU : dtryPaths Sym Xd = dtryPaths Sym d₀ := congrArg PFunctor.Obj.fst hXeq
  exact ⟨⟨⟨Xd⟩, (Equiv.ofBijective (dtryPathCast hU) (dtryPathCast_bijective hU)).trans
    (eB.trans eY.symm)⟩, fun q ↦ prefixFreeObj_snd_congr hXeq q⟩
/-- Proposition 1542 (`directories.tex` lines 1542–1548): `DtryCat Sym C ≌ FinFam.{u} C`. -/
noncomputable def dtryCatEquivFinFam (Sym : Type u) [Nontrivial Sym] (C : Cat.{u, u}) :
    DtryCat Sym C ≌ FinFam.{u} C :=
  equivOfFullyFaithful (pathFamilyFf Sym C) (pathFamilyFf_fullyFaithful Sym C) fun Y ↦
    let ⟨⟨X, e⟩, he⟩ := finFamEssSurjPair (Sym := Sym) Y
    ⟨X, ObjectProperty.isoMk _ (FormalCoproduct.isoOfComponents e fun p ↦ eqToIso (he p))⟩
/-- Proposition 1542: `pathFamilyFf Sym C` is an equivalence under `[Nontrivial Sym]`. -/
theorem isEquivalence_pathFamilyFf (Sym : Type u) [Nontrivial Sym] (C : Cat.{u, u}) :
    (pathFamilyFf Sym C).IsEquivalence := (dtryCatEquivFinFam Sym C).isEquivalence_functor

/-! ### Variants `DtryCat((-)^{op})^{op}` and `DtryCat_≅` (lines 1550–1569) -/

/-- Opposite directory completion `DtryCat((-)^{op})^{op}` (`directories.tex` lines 1550–1559). -/
abbrev DtryCatOp (Sym : Type u) (C : Type u) : Type u := (DtryCat Sym Cᵒᵖ)ᵒᵖ
/-- Explicit diagram characterization of morphisms in `DtryCatOp Sym C`. -/
noncomputable def dtryCatOpHomEquiv {Sym C : Type u} [Category.{u} C] (X Y : DtryCatOp Sym C) :
    (X ⟶ Y) ≃ (Σ f₀ : (dtryPaths Sym Y.unop.toDtry).1 → (dtryPaths Sym X.unop.toDtry).1,
        ∀ p', (dtryPathVal X.unop.toDtry (f₀ p')).unop ⟶ (dtryPathVal Y.unop.toDtry p').unop) where
  toFun α := ⟨(dtryCatHomEquiv Y.unop X.unop α.unop).1,
    fun p' ↦ ((dtryCatHomEquiv Y.unop X.unop α.unop).2 p').unop⟩
  invFun p := Quiver.Hom.op ((dtryCatHomEquiv Y.unop X.unop).symm ⟨p.1, fun p' ↦ (p.2 p').op⟩)
  left_inv _ := rfl; right_inv _ := rfl
theorem dtryCatOpHomEquiv_apply_fst {Sym C : Type u} [Category.{u} C]
    {X Y : DtryCatOp Sym C} (α : X ⟶ Y) :
    (dtryCatOpHomEquiv X Y α).1 = (dtryCatHomEquiv Y.unop X.unop α.unop).1 := by exact rfl
theorem dtryCatOpHomEquiv_apply_snd {Sym C : Type u} [Category.{u} C] {X Y : DtryCatOp Sym C}
    (α : X ⟶ Y) (p' : (dtryPaths Sym Y.unop.toDtry).1) :
    (dtryCatOpHomEquiv X Y α).2 p' ≍ ((dtryCatHomEquiv Y.unop X.unop α.unop).2 p').unop := by
  exact HEq.rfl
/-- Equivalence `DtryCatOp Sym C ≌ FinFamOp.{u} C` under `[Nontrivial Sym]`. -/
noncomputable def dtryCatOpEquivFinFamOp (Sym : Type u) [Nontrivial Sym] (C : Cat.{u, u}) :
    DtryCatOp Sym C ≌ FinFamOp.{u} C := (dtryCatEquivFinFam Sym (Cat.of Cᵒᵖ)).op
/-- Functorial action of `DtryCatOp Sym` on `F : C ⥤ D`. -/
noncomputable def dtryCatOpMap (Sym : Type u) {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) : DtryCatOp Sym C ⥤ DtryCatOp Sym D := (dtryCatMap Sym F.op).op
/-- Action of a natural transformation `α : F ⟶ G` on `dtryCatOpMap`. -/
noncomputable def dtryCatOpMap₂ (Sym : Type u) {C D : Cat.{u, u}} {F G : C ⟶ D} (α : F ⟶ G) :
    dtryCatOpMap Sym F.toFunctor ⟶ dtryCatOpMap Sym G.toFunctor :=
  NatTrans.op (dtryCatMap₂ Sym (NatTrans.op α.toNatTrans).toCatHom₂)
private lemma unop_eqToHom_dtryCat {A : Type u} [Category.{u} A] {x y : Aᵒᵖ} (h : x = y) :
    (eqToHom h).unop = eqToHom (congrArg unop h.symm) := by subst h; rfl
/-- Strict 2-functor `DtryCat((-)^{op})^{op} : Cat.{u, u} → Cat.{u, u}`. -/
noncomputable def dtryCatOpTwoFunctor (Sym : Type u) : StrictPseudofunctor Cat.{u, u} Cat.{u, u} :=
  StrictPseudofunctor.mk''
    { obj C := Cat.of (DtryCatOp Sym C), map F := (dtryCatOpMap Sym F.toFunctor).toCatHom
      map₂ α := (dtryCatOpMap₂ Sym α).toCatHom₂
      map_id C := Cat.Hom.ext (congrArg CategoryTheory.Functor.op
        (congrArg Cat.Hom.toFunctor (dtryCat_map_id_eq Sym (Cat.of Cᵒᵖ))))
      map_comp F G := Cat.Hom.ext (congrArg CategoryTheory.Functor.op (congrArg Cat.Hom.toFunctor
        (dtryCat_map_comp_eq Sym F.toFunctor.op.toCatHom G.toFunctor.op.toCatHom)))
      map₂_id F := cat_hom₂_ext fun X ↦ Quiver.Hom.unop_inj <| congrArg
        (fun η ↦ (Cat.Hom₂.toNatTrans η).app X.unop)
        (dtryCat_map₂_id_eq Sym F.toFunctor.op.toCatHom)
      map₂_comp α β := cat_hom₂_ext fun X ↦ Quiver.Hom.unop_inj <| congrArg
        (fun η ↦ (Cat.Hom₂.toNatTrans η).app X.unop) (dtryCat_map₂_comp_eq Sym
          (NatTrans.op β.toNatTrans).toCatHom₂ (NatTrans.op α.toNatTrans).toCatHom₂)
      map₂_whisker_left {A B D} F {G₁ G₂} α := cat_hom₂_ext fun X ↦ Quiver.Hom.unop_inj <| by
        let Fop := F.toFunctor.op.toCatHom; let αop := (NatTrans.op α.toNatTrans).toCatHom₂
        have h2 := congrArg (fun η ↦ (Cat.Hom₂.toNatTrans η).app X.unop)
          (dtryCat_map₂_whisker_left_eq Sym Fop αop)
        rw [cat_hom₂_whisker_app, Cat.whiskerLeft_app] at h2
        rwa [cat_hom₂_whisker_app _ X, Cat.whiskerLeft_app, unop_comp, unop_comp,
          unop_eqToHom_dtryCat, unop_eqToHom_dtryCat, Category.assoc]
      map₂_whisker_right {A B D p₁ p₂} α q := cat_hom₂_ext fun X ↦ Quiver.Hom.unop_inj <| by
        let qop := q.toFunctor.op.toCatHom; let αop := (NatTrans.op α.toNatTrans).toCatHom₂
        have h2 := congrArg (fun η ↦ (Cat.Hom₂.toNatTrans η).app X.unop)
          (dtryCat_map₂_whisker_right_eq Sym αop qop)
        rw [cat_hom₂_whisker_app, Cat.whiskerRight_app] at h2
        rwa [cat_hom₂_whisker_app _ X, Cat.whiskerRight_app, unop_comp, unop_comp,
          unop_eqToHom_dtryCat, unop_eqToHom_dtryCat, Category.assoc] }

/-- Morphism property on `DtryCat Sym C` selecting bijective path maps `f₀` (lines 1560–1569). -/
def dtryCatBijective (Sym C : Type u) [Category.{u} C] : MorphismProperty (DtryCat Sym C) :=
  fun _ _ f ↦ Function.Bijective f.hom.f
@[simp] theorem dtryCatBijective_iff {Sym C : Type u} [Category.{u} C] {X Y : DtryCat Sym C}
    (f : X ⟶ Y) : dtryCatBijective Sym C f ↔ Function.Bijective f.hom.f := by exact Iff.rfl
instance instIsMultiplicativeDtryCatBijective (Sym C : Type u) [Category.{u} C] :
    (dtryCatBijective Sym C).IsMultiplicative where
  id_mem _ := Function.bijective_id; comp_mem _ _ hf hg := hg.comp hf
/-- Wide subcategory `DtryCat_≅(C)` of directories and bijective-relabeling morphisms. -/
abbrev DtryCatIso (Sym C : Type u) [Category.{u} C] : Type u :=
  WideSubcategory (dtryCatBijective Sym C)
/-- Full and faithful functor `DtryCatIso Sym C ⥤ FinFamIso.{u} C`. -/
noncomputable def dtryCatIsoToFinFamIso (Sym : Type u) (C : Cat.{u, u}) :
    DtryCatIso Sym C ⥤ FinFamIso.{u} C where
  obj X := ⟨(pathFamilyFf Sym C).obj X.obj⟩; map f := ⟨(pathFamilyFf Sym C).map f.hom, f.property⟩
  map_id _ := InducedWideCategory.Hom.ext rfl; map_comp _ _ := InducedWideCategory.Hom.ext rfl
/-- Equivalence `DtryCatIso Sym C ≌ FinFamIso.{u} C` under `[Nontrivial Sym]`. -/
noncomputable def dtryCatIsoEquivFinFamIso (Sym : Type u) [Nontrivial Sym] (C : Cat.{u, u}) :
    DtryCatIso Sym C ≌ FinFamIso.{u} C :=
  equivOfFullyFaithful (dtryCatIsoToFinFamIso Sym C)
    { preimage f := ⟨f.hom, f.property⟩, map_preimage _ := InducedWideCategory.Hom.ext rfl
      preimage_map _ := InducedWideCategory.Hom.ext rfl }
    fun Y ↦ let ⟨⟨X, e⟩, he⟩ := finFamEssSurjPair (Sym := Sym) Y.obj
      ⟨⟨X⟩, WideSubcategory.isoMk (ObjectProperty.isoMk _ (FormalCoproduct.isoOfComponents e
        fun p ↦ eqToIso (he p))) e.bijective e.symm.bijective⟩
/-- Functorial action of `DtryCatIso Sym` on `F : C ⥤ D`. -/
noncomputable def dtryCatIsoMap (Sym : Type u) {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) : DtryCatIso Sym C ⥤ DtryCatIso Sym D where
  obj X := ⟨(dtryCatMap Sym F).obj X.obj⟩
  map {X Y} f := ⟨(dtryCatMap Sym F).map f.hom, (dtryCatBijective_iff _).mpr <| by
    rw [show ((dtryCatMap Sym F).map f.hom).hom.f = fun p ↦ dtryPathCast
      (dtryCatMap_paths Sym F Y.obj).symm (f.hom.hom.f (dtryPathCast
      (dtryCatMap_paths Sym F X.obj) p)) from funext fun p ↦ Subtype.ext
      (dtryCatMap_map_f_val Sym F f.hom p)]
    exact (dtryPathCast_bijective _).comp (f.property.comp (dtryPathCast_bijective _))⟩
  map_id _ := InducedWideCategory.Hom.ext ((dtryCatMap Sym F).map_id _)
  map_comp _ _ := InducedWideCategory.Hom.ext ((dtryCatMap Sym F).map_comp _ _)
/-- Action of a natural transformation `α : F ⟶ G` on `dtryCatIsoMap`. -/
noncomputable def dtryCatIsoMap₂ (Sym : Type u) {C D : Cat.{u, u}} {F G : C ⟶ D} (α : F ⟶ G) :
    dtryCatIsoMap Sym F.toFunctor ⟶ dtryCatIsoMap Sym G.toFunctor where
  app X := ⟨(dtryCatMap₂ Sym α).app X.obj, (dtryCatBijective_iff _).mpr <| by
    rw [show ((dtryCatMap₂ Sym α).app X.obj).hom.f = dtryPathCast ((dtryCatMap_paths Sym
      F.toFunctor X.obj).trans (dtryCatMap_paths Sym G.toFunctor X.obj).symm) from
      funext fun p ↦ Subtype.ext (dtryCatMap₂_app_f_val Sym α X.obj p)]
    exact dtryPathCast_bijective _⟩
  naturality _ _ f := InducedWideCategory.Hom.ext ((dtryCatMap₂ Sym α).naturality f.hom)
private lemma eq_of_comp_dtryCatIso {A : Type u} [Category.{u} A] {Sym C : Type u} [Category.{u} C]
    {F G : A ⥤ DtryCatIso Sym C} (h : F ⋙ wideSubcategoryInclusion (dtryCatBijective Sym C) =
      G ⋙ wideSubcategoryInclusion (dtryCatBijective Sym C)) : F = G :=
  CategoryTheory.Functor.hext (fun X ↦ WideSubcategory.ext (Functor.congr_obj h X))
    fun {X Y} f ↦ (conj_eqToHom_iff_heq (F.map f) (G.map f)
      (WideSubcategory.ext (Functor.congr_obj h X))
      (WideSubcategory.ext (Functor.congr_obj h Y))).mp (InducedWideCategory.Hom.ext (by
        have he := Functor.congr_hom h f; dsimp [wideSubcategoryInclusion] at he
        rwa [WideSubcategory.comp_def, WideSubcategory.comp_def,
          wide_eqToHom_hom, wide_eqToHom_hom]))
/-- Strict 2-functor `DtryCat_≅ : Cat.{u, u} → Cat.{u, u}`. -/
noncomputable def dtryCatIsoTwoFunctor (Sym : Type u) : StrictPseudofunctor Cat.{u, u} Cat.{u, u} :=
  StrictPseudofunctor.mk''
    { obj C := Cat.of (DtryCatIso Sym C), map F := (dtryCatIsoMap Sym F.toFunctor).toCatHom
      map₂ α := (dtryCatIsoMap₂ Sym α).toCatHom₂
      map_id C := Cat.Hom.ext (eq_of_comp_dtryCatIso (congrArg (wideSubcategoryInclusion
        (dtryCatBijective Sym C) ⋙ ·) (congrArg Cat.Hom.toFunctor (dtryCat_map_id_eq Sym C))))
      map_comp {A _ _} F G := Cat.Hom.ext (eq_of_comp_dtryCatIso (congrArg
        (wideSubcategoryInclusion (dtryCatBijective Sym A) ⋙ ·)
        (congrArg Cat.Hom.toFunctor (dtryCat_map_comp_eq Sym F G))))
      map₂_id F := cat_hom₂_ext fun X ↦ InducedWideCategory.Hom.ext
        (congrArg (fun η ↦ (Cat.Hom₂.toNatTrans η).app X.obj) (dtryCat_map₂_id_eq Sym F))
      map₂_comp α β := cat_hom₂_ext fun X ↦ InducedWideCategory.Hom.ext
        (congrArg (fun η ↦ (Cat.Hom₂.toNatTrans η).app X.obj) (dtryCat_map₂_comp_eq Sym α β))
      map₂_whisker_left {A B D} F {G₁ G₂} α := cat_hom₂_ext fun X ↦ by
        rw [cat_hom₂_whisker_app _ X, Cat.whiskerLeft_app]; refine InducedWideCategory.Hom.ext ?_
        have h2 := congrArg (fun η ↦ (Cat.Hom₂.toNatTrans η).app X.obj)
          (dtryCat_map₂_whisker_left_eq Sym F α)
        rw [cat_hom₂_whisker_app, Cat.whiskerLeft_app] at h2
        rwa [WideSubcategory.comp_def, WideSubcategory.comp_def,
          wide_eqToHom_hom, wide_eqToHom_hom]
      map₂_whisker_right {A B D p₁ p₂} α q := cat_hom₂_ext fun X ↦ by
        rw [cat_hom₂_whisker_app _ X, Cat.whiskerRight_app]; refine InducedWideCategory.Hom.ext ?_
        have h2 := congrArg (fun η ↦ (Cat.Hom₂.toNatTrans η).app X.obj)
          (dtryCat_map₂_whisker_right_eq Sym α q)
        rw [cat_hom₂_whisker_app, Cat.whiskerRight_app] at h2
        rwa [WideSubcategory.comp_def, WideSubcategory.comp_def,
          wide_eqToHom_hom, wide_eqToHom_hom] }

/-! ### Non-Vacuity & Sharpness Witness (`directories.tex` lines 1486–1487) -/

private lemma mem_dtryPaths_singleton_iff {Sym α : Type u} (q : Path Sym) (x : α)
    (p : Path Sym) : p ∈ (dtryPaths Sym (Dtry.singleton q x)).1 ↔ p = q := by
  let _ := Classical.decEq Sym; rw [dtryPaths_def]; refine mem_pathMap_support.trans ?_
  rw [pathMap_singleton]; by_cases h : p = q
  · subst h; simp
  · rw [FinitePartialMap.singleton_apply_ne h]; simp [h]
private lemma singleton_dtryPathVal_eq {Sym α : Type u} (q : Path Sym) (x : α)
    (p : (dtryPaths Sym (Dtry.singleton q x)).1) : dtryPathVal (Dtry.singleton q x) p = x := by
  let _ := Classical.decEq Sym; rw [dtryPathVal_def]
  have hs : (pathMap (Dtry.singleton q x)).1 p.1 = some x := by rw [(mem_dtryPaths_singleton_iff
    q x p.1).mp p.2, pathMap_singleton, FinitePartialMap.singleton_apply_eq]
  exact Option.some.inj ((Option.some_get _).trans hs)
/-- Non-vacuity and sharpness witness (`directories.tex` lines 1486–1487): `[false ↦ tt]` and
`[true ↦ tt]` have no morphism in `DtryCat₀`, while morphisms exist in `DtryCat` and
`DtryCatIso`. -/
theorem dtryCat_crossShape_sharpness_witness :
    let Sym := ULift.{0} Bool; let C := Cat.of (Discrete (ULift.{0} Bool))
    let d₁ : Dtry Sym C := Dtry.singleton [ULift.up false] (Discrete.mk (ULift.up true))
    let d₂ : Dtry Sym C := Dtry.singleton [ULift.up true] (Discrete.mk (ULift.up true))
    let d₁₀ : LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C := d₁
    let d₂₀ : LiftedCat (dtryMonad Sym) (isCartesianMonad_dtry Sym) C := d₂
    IsEmpty (d₁₀ ⟶ d₂₀) ∧ Nonempty ((⟨d₁⟩ : DtryCat Sym C) ⟶ ⟨d₂⟩) ∧
      Nonempty ((⟨⟨d₁⟩⟩ : DtryCatIso Sym C) ⟶ ⟨⟨d₂⟩⟩) := by
  intro Sym C d₁ d₂ d₁₀ d₂₀
  let f₀ : (dtryPaths Sym d₁).1 → (dtryPaths Sym d₂).1 :=
    fun _ ↦ ⟨[ULift.up true], (mem_dtryPaths_singleton_iff _ _ _).mpr rfl⟩
  let u : (⟨d₁⟩ : DtryCat Sym C) ⟶ ⟨d₂⟩ := (dtryCatHomEquiv ⟨d₁⟩ ⟨d₂⟩).symm
    ⟨f₀, fun p ↦ eqToHom ((singleton_dtryPathVal_eq _ _ p).trans
        (singleton_dtryPathVal_eq _ _ (f₀ p)).symm)⟩
  refine ⟨⟨fun m ↦ absurd ((mem_dtryPaths_singleton_iff [ULift.up true] _ [ULift.up false]).mp
    ((congrArg (fun U : (prefixFreePFunctor Sym).A ↦ [ULift.up false] ∈ U.1)
      (pathFamilyMap_paths_eq m)).mp ((mem_dtryPaths_singleton_iff _ _ _).mpr rfl)))
    (by decide)⟩, ⟨u⟩, ⟨⟨u, fun a b _ ↦ Subtype.ext (((mem_dtryPaths_singleton_iff _ _
      a.1).mp a.2).trans ((mem_dtryPaths_singleton_iff _ _ b.1).mp b.2).symm), fun b ↦
        ⟨⟨[ULift.up false], (mem_dtryPaths_singleton_iff _ _ _).mpr rfl⟩,
          Subtype.ext ((mem_dtryPaths_singleton_iff _ _ b.1).mp b.2).symm⟩⟩⟩⟩

end Papers.arxiv_2504_19389
