module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Mynard, "On (pre)-approach
   spaces within convergence approach spaces", arXiv:2506.10951v1,
   https://arxiv.org/abs/2506.10951. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Frame.ConvergenceFrame
public import Mathlib.Order.Category.BddLat
public import Mathlib.Order.Category.CompleteLat
public import Mathlib.Order.Category.Frm


/-!
# General Pointfree Convergence Categories `C^Conv`

This module formalizes Definition 25 (`eq:ptfreeCont`) from Section 3.1 of Frédéric Mynard,
*"On (pre)-approach spaces within convergence approach spaces"* (`arXiv:2506.10951v1`) for an
arbitrary concrete category `C` of lattices equipped with a functor `U : C ⥤ BddLat`, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

## Main declarations

- `Papers.arxiv_2506_10951.ConvergenceObj`,
  `Papers.arxiv_2506_10951.preimageFilter`,
  `Papers.arxiv_2506_10951.ConvergenceObj.IsContinuous`,
  `Papers.arxiv_2506_10951.ConvergenceObj.ContinuousHom`,
  `Papers.arxiv_2506_10951.ConvergenceCat`: convergence `C`-objects, preimage filters,
  pointfree continuity (`eq:ptfreeCont`), and the category `C^Conv`.
- `Papers.arxiv_2506_10951.frmToBddLat`,
  `Papers.arxiv_2506_10951.completeLatToBddLat`,
  `Papers.arxiv_2506_10951.convergenceFrameEquivConvergenceObj`,
  `Papers.arxiv_2506_10951.convergenceFrameCatEquivConvergenceCat`: faithful forgetful functors
  from `Frm` and `CompleteLat` to `BddLat` and category equivalence
  `ConvergenceFrameCat ≌ ConvergenceCat frmToBddLat`.

## Source correspondence

- `APinCaprevisedApril25.tex` (`arXiv:2506.10951v1`), §3.1,
  lines 1249–1261: Definition 25 (`eq:ptfreeCont`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2506_10951

open Order Order.ConvergenceFrame CategoryTheory
open scoped Papers.arxiv_2506_10951

universe u v w

section GeneralConvergenceObjects

/-- A convergence `C`-object `(L, lim)` for an arbitrary category `C` equipped with a functor
`U : C ⥤ BddLat`: a monotone map `lim : Order.ProperPFilter (U.obj L) → U.obj L`. -/
structure ConvergenceObj {C : Type u} [Category.{v} C] (U : C ⥤ BddLat.{w}) (L : C) where
  /-- Limit operator sending each proper order filter on `U.obj L` to an element of `U.obj L`. -/
  lim : Order.ProperPFilter (U.obj L) → U.obj L
  /-- Monotonicity of `lim` with respect to filter inclusion. -/
  monotone_lim : Monotone lim

section ConvergenceObjAPI

variable {C : Type u} [Category.{v} C] {U : C ⥤ BddLat.{w}}

/-- Two `ConvergenceObj` structures on `L` are equal iff their `lim` maps agree. -/
@[ext]
lemma ConvergenceObj.ext {L : C} {X₁ X₂ : ConvergenceObj U L}
    (h : ∀ F : Order.ProperPFilter (U.obj L), X₁.lim F = X₂.lim F) : X₁ = X₂ := by
  cases X₁; cases X₂; congr; exact funext h

/-- Monotonicity of `X.lim` along proper filter inclusion `F ≤ G`. -/
lemma ConvergenceObj.lim_mono {L : C} (X : ConvergenceObj U L)
    {F G : Order.ProperPFilter (U.obj L)} (h : F ≤ G) : X.lim F ≤ X.lim G :=
  X.monotone_lim h

/-- Preimage proper filter `φ⁻¹(F) = {l ∈ U.obj L | (U.map φ).hom l ∈ F}` along a `C`-morphism
`φ : L ⟶ L'`. -/
@[expose]
def preimageFilter (U : C ⥤ BddLat.{w}) {L L' : C} (φ : L ⟶ L')
    (F : Order.ProperPFilter (U.obj L')) : Order.ProperPFilter (U.obj L) where
  toPFilter :=
    { dual :=
        { carrier := {l : (U.obj L)ᵒᵈ | (U.map φ).hom (OrderDual.ofDual l) ∈ F}
          lower' := fun _ _ h hx ↦ F.mem_of_le (OrderHomClass.mono (U.map φ).hom h) hx
          nonempty' := ⟨OrderDual.toDual ⊤, by
            change (U.map φ).hom ⊤ ∈ F
            rw [TopHomClass.map_top]
            exact F.top_mem⟩
          directed' := fun a ha b hb ↦
            ⟨OrderDual.toDual (OrderDual.ofDual a ⊓ OrderDual.ofDual b), by
              change (U.map φ).hom (OrderDual.ofDual a ⊓ OrderDual.ofDual b) ∈ F
              rw [InfHomClass.map_inf]
              exact F.inf_mem ha hb, le_sup_left, le_sup_right⟩ } }
  bot_notMem' h := by
    change (U.map φ).hom ⊥ ∈ F at h
    rw [BotHomClass.map_bot] at h
    exact F.bot_notMem h

/-- Membership characterization for `preimageFilter`. -/
@[simp, grind =]
lemma mem_preimageFilter_iff (U : C ⥤ BddLat.{w}) {L L' : C} (φ : L ⟶ L')
    (F : Order.ProperPFilter (U.obj L')) (l : U.obj L) :
    l ∈ preimageFilter U φ F ↔ (U.map φ).hom l ∈ F := Iff.rfl

/-- Monotonicity of `preimageFilter` in the filter argument. -/
lemma preimageFilter_mono (U : C ⥤ BddLat.{w}) {L L' : C} (φ : L ⟶ L')
    {F G : Order.ProperPFilter (U.obj L')} (h : F ≤ G) :
    preimageFilter U φ F ≤ preimageFilter U φ G := fun _ hx ↦ h hx

/-- Preimage filter along the identity morphism `𝟙 L` is the identity on proper filters. -/
@[simp]
lemma preimageFilter_id (U : C ⥤ BddLat.{w}) (L : C) (F : Order.ProperPFilter (U.obj L)) :
    preimageFilter U (𝟙 L) F = F := by
  ext l; rw [mem_preimageFilter_iff, U.map_id]; rfl

/-- Preimage filter reverses composition in `C`. -/
lemma preimageFilter_comp (U : C ⥤ BddLat.{w}) {L L' L'' : C} (φ : L ⟶ L') (ψ : L' ⟶ L'')
    (F : Order.ProperPFilter (U.obj L'')) :
    preimageFilter U (φ ≫ ψ) F = preimageFilter U φ (preimageFilter U ψ F) := by
  ext l; rw [mem_preimageFilter_iff, mem_preimageFilter_iff, mem_preimageFilter_iff,
    U.map_comp]; rfl

/-- Pointfree continuity condition for a `C`-morphism `φ : L ⟶ L'`:
`X'.lim F ≤ U.map φ (X.lim (preimageFilter U φ F))` for all proper filters `F` on `U.obj L'`. -/
@[expose]
def ConvergenceObj.IsContinuous {L L' : C}
    (X : ConvergenceObj U L) (X' : ConvergenceObj U L') (φ : L ⟶ L') : Prop :=
  ∀ F : Order.ProperPFilter (U.obj L'), X'.lim F ≤ U.map φ (X.lim (preimageFilter U φ F))

/-- Unfolding characterization of `ConvergenceObj.IsContinuous`. -/
lemma ConvergenceObj.isContinuous_iff {L L' : C}
    (X : ConvergenceObj U L) (X' : ConvergenceObj U L') (φ : L ⟶ L') :
    X.IsContinuous X' φ ↔
      ∀ F : Order.ProperPFilter (U.obj L'),
        X'.lim F ≤ U.map φ (X.lim (preimageFilter U φ F)) := by rfl

/-- The identity morphism `𝟙 L` is continuous on any convergence `C`-object. -/
lemma ConvergenceObj.isContinuous_id {L : C} (X : ConvergenceObj U L) :
    X.IsContinuous X (𝟙 L) := fun F ↦ by
  have h : U.map (𝟙 L) (X.lim (preimageFilter U (𝟙 L) F)) = X.lim F := by
    rw [preimageFilter_id, U.map_id, CategoryTheory.id_apply]
  exact h.ge

/-- Composition of continuous `C`-morphisms is continuous. -/
lemma ConvergenceObj.IsContinuous.comp {L L' L'' : C}
    {X : ConvergenceObj U L} {X' : ConvergenceObj U L'} {X'' : ConvergenceObj U L''}
    {ψ : L' ⟶ L''} {φ : L ⟶ L'}
    (hψ : X'.IsContinuous X'' ψ) (hφ : X.IsContinuous X' φ) :
    X.IsContinuous X'' (φ ≫ ψ) := fun F ↦ by
  rw [preimageFilter_comp, U.map_comp, CategoryTheory.comp_apply]
  exact (hψ F).trans (OrderHomClass.mono (U.map ψ).hom (hφ (preimageFilter U ψ F)))

end ConvergenceObjAPI

/-- Bundled continuous `C`-morphism between convergence `C`-objects. -/
@[ext]
structure ConvergenceObj.ContinuousHom {C : Type u} [Category.{v} C]
    {U : C ⥤ BddLat.{w}} {L₁ L₂ : C}
    (X₁ : ConvergenceObj U L₁) (X₂ : ConvergenceObj U L₂) where
  /-- Underlying `C`-morphism. -/
  toHom : L₁ ⟶ L₂
  /-- Pointfree continuity condition. -/
  continuous' : X₁.IsContinuous X₂ toHom

/-- Function coercion of `ConvergenceObj.ContinuousHom X₁ X₂` to `U.obj L₁ → U.obj L₂` when
`U` is faithful. -/
scoped instance instFunLikeConvergenceContinuousHom {C : Type u} [Category.{v} C]
    {U : C ⥤ BddLat.{w}} [U.Faithful] {L₁ L₂ : C}
    {X₁ : ConvergenceObj U L₁} {X₂ : ConvergenceObj U L₂} :
    FunLike (ConvergenceObj.ContinuousHom X₁ X₂) (U.obj L₁) (U.obj L₂) where
  coe f := U.map f.toHom
  coe_injective f g h := by
    apply ConvergenceObj.ContinuousHom.ext
    apply U.map_injective
    exact BddLat.ext (congrFun h)

namespace ConvergenceObj.ContinuousHom

variable {C : Type u} [Category.{v} C] {U : C ⥤ BddLat.{w}}

/-- Coercion of `ContinuousHom.mk φ hφ` as a function equals `U.map φ`. -/
@[simp]
lemma coe_mk [U.Faithful] {L₁ L₂ : C} {X₁ : ConvergenceObj U L₁} {X₂ : ConvergenceObj U L₂}
    (φ : L₁ ⟶ L₂) (hφ : X₁.IsContinuous X₂ φ) :
    ⇑(mk φ hφ : ContinuousHom X₁ X₂) = U.map φ := rfl

/-- Identity continuous `C`-morphism on `X`. -/
@[expose]
def id {L : C} (X : ConvergenceObj U L) : ContinuousHom X X where
  toHom := 𝟙 L
  continuous' := isContinuous_id X

/-- Composition of continuous `C`-morphisms. -/
@[expose]
def comp {L₁ L₂ L₃ : C}
    {X₁ : ConvergenceObj U L₁} {X₂ : ConvergenceObj U L₂} {X₃ : ConvergenceObj U L₃}
    (g : ContinuousHom X₂ X₃) (f : ContinuousHom X₁ X₂) : ContinuousHom X₁ X₃ where
  toHom := f.toHom ≫ g.toHom
  continuous' := g.continuous'.comp f.continuous'

/-- Underlying `C`-morphism of `ContinuousHom.id`. -/
@[simp]
lemma toHom_id {L : C} (X : ConvergenceObj U L) : (ContinuousHom.id X).toHom = 𝟙 L := rfl

/-- Underlying `C`-morphism of `ContinuousHom.comp`. -/
@[simp]
lemma toHom_comp {L₁ L₂ L₃ : C}
    {X₁ : ConvergenceObj U L₁} {X₂ : ConvergenceObj U L₂} {X₃ : ConvergenceObj U L₃}
    (g : ContinuousHom X₂ X₃) (f : ContinuousHom X₁ X₂) :
    (g.comp f).toHom = f.toHom ≫ g.toHom := rfl

/-- Evaluation of `ContinuousHom.id`. -/
@[simp]
lemma id_apply [U.Faithful] {L : C} (X : ConvergenceObj U L) (x : U.obj L) :
    ContinuousHom.id X x = x := by
  change U.map (ContinuousHom.id X).toHom x = x
  rw [toHom_id, U.map_id, CategoryTheory.id_apply]

/-- Evaluation of `ContinuousHom.comp`. -/
@[simp]
lemma comp_apply [U.Faithful] {L₁ L₂ L₃ : C}
    {X₁ : ConvergenceObj U L₁} {X₂ : ConvergenceObj U L₂} {X₃ : ConvergenceObj U L₃}
    (g : ContinuousHom X₂ X₃) (f : ContinuousHom X₁ X₂) (x : U.obj L₁) :
    g.comp f x = g (f x) := by
  change U.map (f.toHom ≫ g.toHom) x = U.map g.toHom (U.map f.toHom x)
  rw [U.map_comp, CategoryTheory.comp_apply]

end ConvergenceObj.ContinuousHom

/-- Bundled category `C^Conv` (`ConvergenceCat U`) of convergence `C`-objects and continuous
`C`-morphisms (`APinCaprevisedApril25.tex`, Definition 25). -/
structure ConvergenceCat {C : Type u} [Category.{v} C] (U : C ⥤ BddLat.{w}) where
  /-- Underlying `C`-object. -/
  obj : C
  /-- Convergence structure on `obj`. -/
  str : ConvergenceObj U obj

/-- Type coercion of a `ConvergenceCat U` object to its underlying bounded lattice type. -/
scoped instance instCoeSortConvergenceCat {C : Type u} [Category.{v} C]
    (U : C ⥤ BddLat.{w}) : CoeSort (ConvergenceCat U) (Type w) :=
  ⟨fun X ↦ U.obj X.obj⟩

/-- Category instance on `ConvergenceCat U`. -/
scoped instance instCategoryConvergenceCat {C : Type u} [Category.{v} C]
    (U : C ⥤ BddLat.{w}) : Category.{v} (ConvergenceCat U) where
  Hom X₁ X₂ := ConvergenceObj.ContinuousHom X₁.str X₂.str
  id X := ConvergenceObj.ContinuousHom.id X.str
  comp f g := ConvergenceObj.ContinuousHom.comp g f
  id_comp _ := by apply ConvergenceObj.ContinuousHom.ext; simp
  comp_id _ := by apply ConvergenceObj.ContinuousHom.ext; simp
  assoc _ _ _ := by apply ConvergenceObj.ContinuousHom.ext; simp

/-- Concrete category instance on `ConvergenceCat U` for faithful `U : C ⥤ BddLat`. -/
scoped instance instConcreteCategoryConvergenceCat {C : Type u} [Category.{v} C]
    (U : C ⥤ BddLat.{w}) [U.Faithful] :
    ConcreteCategory (ConvergenceCat U)
      (fun X₁ X₂ ↦ ConvergenceObj.ContinuousHom X₁.str X₂.str) where
  hom f := f
  ofHom f := f
  id_apply x := ConvergenceObj.ContinuousHom.id_apply _ x
  comp_apply f g x := ConvergenceObj.ContinuousHom.comp_apply g f x

namespace ConvergenceCat

variable {C : Type u} [Category.{v} C]

/-- Construct a `ConvergenceCat U` object from a `ConvergenceObj U L`. -/
abbrev of {U : C ⥤ BddLat.{w}} {L : C} (X : ConvergenceObj U L) : ConvergenceCat U := ⟨L, X⟩

/-- Extensionality for morphisms in `ConvergenceCat U`. -/
@[ext]
lemma hom_ext {U : C ⥤ BddLat.{w}} {X₁ X₂ : ConvergenceCat U} {f g : X₁ ⟶ X₂}
    (h : f.toHom = g.toHom) : f = g :=
  ConvergenceObj.ContinuousHom.ext h

/-- Coercion of the identity morphism in `ConvergenceCat U` is `id`. -/
@[simp]
lemma coe_id (U : C ⥤ BddLat.{w}) [U.Faithful] (X : ConvergenceCat U) :
    ((𝟙 X : X ⟶ X) : U.obj X.obj → U.obj X.obj) = id := by
  funext x; exact ConvergenceObj.ContinuousHom.id_apply X.str x

/-- Coercion of a composition in `ConvergenceCat U` is `g ∘ f`. -/
@[simp]
lemma coe_comp (U : C ⥤ BddLat.{w}) [U.Faithful] {X₁ X₂ X₃ : ConvergenceCat U}
    (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) :
    ((f ≫ g : X₁ ⟶ X₃) : U.obj X₁.obj → U.obj X₃.obj) = g ∘ f := by
  funext x; exact ConvergenceObj.ContinuousHom.comp_apply g f x

end ConvergenceCat

/-- Forgetful functor from frames `Frm` to bounded lattices `BddLat`. -/
@[expose]
def frmToBddLat : Frm.{u} ⥤ BddLat.{u} where
  obj L := BddLat.of L
  map f := BddLat.ofHom (f.hom : BoundedLatticeHom _ _)
  map_id _ := BddLat.ext fun _ ↦ rfl
  map_comp _ _ := BddLat.ext fun _ ↦ rfl

/-- `frmToBddLat` is faithful. -/
scoped instance instFaithfulFrmToBddLat : frmToBddLat.{u}.Faithful where
  map_injective {X Y f g} h := by
    apply Frm.ext; intro x; exact ConcreteCategory.congr_hom h x

/-- Forgetful functor from complete lattices `CompleteLat` to bounded lattices `BddLat`. -/
abbrev completeLatToBddLat : CompleteLat.{u} ⥤ BddLat.{u} :=
  forget₂ CompleteLat.{u} BddLat.{u}

/-- `completeLatToBddLat` is faithful. -/
lemma completeLatToBddLat_faithful : completeLatToBddLat.{u}.Faithful :=
  inferInstance

/-- Equivalence between `ConvergenceFrame L` and `ConvergenceObj frmToBddLat (Frm.of L)`. -/
@[expose]
def convergenceFrameEquivConvergenceObj {L : Type u} [Order.Frame L] :
    ConvergenceFrame L ≃ ConvergenceObj frmToBddLat.{u} (Frm.of L) where
  toFun C := ⟨C.lim, C.monotone_lim⟩
  invFun C := ⟨C.lim, C.monotone_lim⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Continuity in `ConvergenceFrame` coincides with `ConvergenceObj.IsContinuous` over
`frmToBddLat`. -/
lemma isContinuous_frame_iff_convergenceObj {L₁ L₂ : Type u} [Order.Frame L₁] [Order.Frame L₂]
    (C₁ : ConvergenceFrame L₁) (C₂ : ConvergenceFrame L₂) (φ : FrameHom L₁ L₂) :
    C₁.IsContinuous C₂ φ ↔
      (convergenceFrameEquivConvergenceObj C₁).IsContinuous
        (convergenceFrameEquivConvergenceObj C₂) (Frm.ofHom φ) := by
  refine ⟨fun h F ↦ ?_, fun h F ↦ ?_⟩
  · have hcomap : F.comap φ = preimageFilter frmToBddLat (Frm.ofHom φ) F :=
      Order.ProperPFilter.ext fun _ ↦ Iff.rfl
    have hF := h F
    rwa [hcomap] at hF
  · have hcomap : preimageFilter frmToBddLat (Frm.ofHom φ) F = F.comap φ :=
      Order.ProperPFilter.ext fun _ ↦ Iff.rfl
    have hF := h F
    rwa [hcomap] at hF

/-- Functor from `ConvergenceFrameCat` to `ConvergenceCat frmToBddLat`. -/
@[expose]
def convergenceFrameCatToConvergenceCat :
    ConvergenceFrameCat.{u} ⥤ ConvergenceCat frmToBddLat.{u} where
  obj C := ConvergenceCat.of (convergenceFrameEquivConvergenceObj C.str)
  map f :=
    ⟨Frm.ofHom f.toFrameHom,
      (isContinuous_frame_iff_convergenceObj _ _ f.toFrameHom).mp f.continuous'⟩
  map_id _ := ConvergenceCat.hom_ext Frm.ofHom_id
  map_comp _ _ := ConvergenceCat.hom_ext (Frm.ofHom_comp _ _)

/-- Functor from `ConvergenceCat frmToBddLat` to `ConvergenceFrameCat`. -/
@[expose]
def convergenceCatToConvergenceFrameCat :
    ConvergenceCat frmToBddLat.{u} ⥤ ConvergenceFrameCat.{u} where
  obj X := @ConvergenceFrameCat.of X.obj.carrier X.obj.str ⟨X.str.lim, X.str.monotone_lim⟩
  map f :=
    ⟨f.toHom.hom, by
      intro F
      have hcomap : F.comap f.toHom.hom = preimageFilter frmToBddLat f.toHom F :=
        Order.ProperPFilter.ext fun _ ↦ Iff.rfl
      have hF := f.continuous' F
      rwa [← hcomap] at hF⟩
  map_id _ := ConvergenceFrameCat.hom_ext fun _ ↦ rfl
  map_comp _ _ := ConvergenceFrameCat.hom_ext fun _ ↦ rfl

/-- Category equivalence `ConvergenceFrameCat ≌ ConvergenceCat frmToBddLat`. -/
@[expose]
def convergenceFrameCatEquivConvergenceCat :
    ConvergenceFrameCat.{u} ≌ ConvergenceCat frmToBddLat.{u} where
  functor := convergenceFrameCatToConvergenceCat
  inverse := convergenceCatToConvergenceFrameCat
  unitIso := NatIso.ofComponents
    (fun _ ↦
      { hom := ⟨FrameHom.id _, fun _ ↦ le_rfl⟩
        inv := ⟨FrameHom.id _, fun _ ↦ le_rfl⟩
        hom_inv_id := ConvergenceFrameCat.hom_ext fun _ ↦ rfl
        inv_hom_id := ConvergenceFrameCat.hom_ext fun _ ↦ rfl })
    (fun _ ↦ ConvergenceFrameCat.hom_ext fun _ ↦ rfl)
  counitIso := NatIso.ofComponents
    (fun X ↦
      { hom := ⟨Frm.ofHom (FrameHom.id _), fun _ ↦ X.str.lim_mono (fun _ h ↦ h)⟩
        inv := ⟨Frm.ofHom (FrameHom.id _), fun _ ↦ X.str.lim_mono (fun _ h ↦ h)⟩
        hom_inv_id := ConvergenceCat.hom_ext (Frm.ext fun _ ↦ rfl)
        inv_hom_id := ConvergenceCat.hom_ext (Frm.ext fun _ ↦ rfl) })
    (fun _ ↦ ConvergenceCat.hom_ext (Frm.ext fun _ ↦ rfl))
  functor_unitIso_comp _ := ConvergenceCat.hom_ext (Frm.ext fun _ ↦ rfl)

end GeneralConvergenceObjects

end Papers.arxiv_2506_10951
