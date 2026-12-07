module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Nicolau Almeida, Guram
   Bezhanishvili, Nick Bezhanishvili, "Esakia order-compactifications and locally Esakia
   spaces", arXiv:2512.22042, https://arxiv.org/abs/2512.22042. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22042.EsakiaCompactifications

/-!
# Locally Esakia Spaces and Upset Esakia Order-Compactifications

Formalization of principal-upset Esakia subspaces of Heyting order-compactifications (Lemma 5.1),
image-finite posets, locally Esakia spaces, and the category $\mathsf{LocEsa}$ together with the
full embedding $\mathsf{Esa} \hookrightarrow \mathsf{LocEsa}$ (Definition 5.2 and Remark 5.3), the
characterization of Heyting order-compactifications in which the base space sits as an upset
(Proposition 5.4), the threefold equivalence characterizing locally Esakia spaces via $\eta_0 X$
(Theorem 5.5), and a non-compact non-discrete locally Esakia space from the first half of Section 5
of Rodrigo Nicolau Almeida, Guram Bezhanishvili, and Nick Bezhanishvili, *Esakia
order-compactifications and locally Esakia spaces* (`arXiv:2512.22042v1`), formalized in Lean under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.22042».IsTopOrderEmbedding.isPMorphism_iff_isUpperSet_range`,
  `Papers.«arxiv-2512.22042».IsTopOrderEmbedding.esakiaIsoIci`:
  equivalence between p-morphisms and upper-set ranges for topological order-embeddings and induced
  order-homeomorphisms on principal upsets.
- `IsHeytingOrderCompactification.compactSpace_and_esakiaSpace_Ici_of_isUpperSet_range`,
  `Papers.«arxiv-2512.22042».IsHeytingOrderCompactification.isImageCompact_of_isUpperSet_range`:
  Lemma 5.1 showing principal upsets are compact Esakia spaces when `X` sits as an upset in `Y`.
- `Papers.«arxiv-2512.22042».IsImageFinite`,
  `Papers.«arxiv-2512.22042».isImageCompact_iff_isImageFinite`,
  `Papers.«arxiv-2512.22042».IsLocallyEsakia`,
  `Papers.«arxiv-2512.22042».isLocallyEsakia_iff_esakiaSpace_and_isImageCompact`,
  `Papers.«arxiv-2512.22042».LocEsaCat`,
  `Papers.«arxiv-2512.22042».locEsaInclusion`,
  `Papers.«arxiv-2512.22042».IsLocallyEsakia.isEsakiaSpace_iff_compactSpace`:
  image-finite posets, locally Esakia spaces, the concrete category $\mathsf{LocEsa}$, and the full
  and faithful inclusion $\mathsf{Esa} \hookrightarrow \mathsf{LocEsa}$ (Definition 5.2 and Remark
  5.3).
- `Papers.«arxiv-2512.22042».IsHeytingOrderCompactification.isUpperSet_range_iff`,
  `Papers.«arxiv-2512.22042».HeytingOrderCompactification.isUpperSet_range_iff`:
  Proposition 5.4 characterizing when $X$ is an upset in a Heyting order-compactification.
- `Papers.«arxiv-2512.22042».locallyEsakia_tfae`,
  `Papers.«arxiv-2512.22042».etaZeroEsakiaOrderCompactification`,
  `Papers.«arxiv-2512.22042».EsakiaCompactificationClass.instOrderTopOfIsLocallyEsakia`,
  `Papers.«arxiv-2512.22042».etaZeroEmbEsakiaHom`:
  Theorem 5.5, largest Esakia order-compactification $\eta_0 X$ in $\mathcal{K}_E(X)$, and the
  canonical continuous p-morphism embedding $X \to \eta_0 X$ for locally Esakia spaces.
- `Papers.«arxiv-2512.22042».exists_isLocallyEsakia_not_compactSpace_not_discreteTopology`:
  intended-domain non-vacuity witness (`ℕᵒᵈ ⊕ PriestleySpectrum (ℕ → Bool)`) that is locally
  Esakia, non-compact, and non-discrete.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2512.22042v1`), Section 5 (lines 1089–1191):
- Lemma 5.1 (lines 1089–1098):
  `IsHeytingOrderCompactification.compactSpace_and_esakiaSpace_Ici_of_isUpperSet_range`,
  `IsHeytingOrderCompactification.isEsakiaSpace_Ici_of_isUpperSet_range`,
  `IsHeytingOrderCompactification.isImageCompact_of_isUpperSet_range`,
  `HeytingOrderCompactification.compactSpace_and_esakiaSpace_Ici_of_isUpperSet_range`.
- Definition 5.2 (lines 1103–1109) and Remark 5.3 (lines 1112–1120):
  `IsImageFinite`, `IsImageFinite.isImageCompact`, `isImageCompact_iff_isImageFinite`,
  `IsEsakiaSpace.isImageCompact`, `IsLocallyEsakia`,
  `isLocallyEsakia_iff_esakiaSpace_and_isImageCompact`, `LocEsaCat`, `locEsaInclusion`,
  `instFullLocEsaInclusion`, `instFaithfulLocEsaInclusion`,
  `IsLocallyEsakia.isEsakiaSpace_iff_compactSpace`.
- Proposition 5.4 (lines 1126–1164): `IsTopOrderEmbedding.isPMorphism_iff_isUpperSet_range`,
  `IsHeytingOrderCompactification.isUpperSet_range_iff`,
  `IsHeytingOrderCompactification.isPMorphism_iff`,
  `HeytingOrderCompactification.isUpperSet_range_iff`.
- Theorem 5.5 (lines 1170–1191):
  `locallyEsakia_tfae`, `etaZeroEsakiaOrderCompactification`,
  `EsakiaCompactificationClass.instOrderTopOfIsLocallyEsakia`, `etaZeroEmbEsakiaHom`.
-/

public section

namespace Papers.arxiv_2512_22042

open CategoryTheory OrderDual Set TopologicalSpace Topology
open scoped EsakiaIso

universe u

/-! ### 1. Topological order-embeddings with upset range and principal-upset Esakia subspaces -/

section UpsetRangeAndPrincipalUpsets

/-- A topological order-embedding `e : X → Y` is a p-morphism if and only if its range is an upper
set in `Y`. -/
theorem IsTopOrderEmbedding.isPMorphism_iff_isUpperSet_range {X Y : Type*} [Preorder X]
    [TopologicalSpace X] [Preorder Y] [TopologicalSpace Y] {e : X → Y}
    (he : IsTopOrderEmbedding e) :
    IsPMorphism e ↔ IsUpperSet (Set.range e) := by
  refine ⟨fun hp ↦ hp.isUpperSet_range, fun hup ↦ isPMorphism_iff.mpr ⟨he.monotone, ?_⟩⟩
  intro x y hxy
  obtain ⟨x', rfl⟩ := hup hxy ⟨x, rfl⟩
  exact ⟨x', he.map_le_iff.mp hxy, rfl⟩

/-- When a topological order-embedding `e : X → Y` has upper-set range in `Y`, `e` restricts for
every `x : X` to an order-homeomorphism `Set.Ici x ≃ₑ Set.Ici (e x)`. -/
@[expose] noncomputable def IsTopOrderEmbedding.esakiaIsoIci {X Y : Type*} [Preorder X]
    [TopologicalSpace X] [Preorder Y] [TopologicalSpace Y] {e : X → Y}
    (he : IsTopOrderEmbedding e) (hup : IsUpperSet (Set.range e)) (x : X) :
    Set.Ici x ≃ₑ Set.Ici (e x) :=
  let f : Set.Ici x → Set.Ici (e x) := fun z ↦ ⟨e z.1, he.monotone z.2⟩
  have hbij : Function.Bijective f :=
    ⟨fun _ _ h ↦ Subtype.ext (he.injective (congrArg Subtype.val h)), fun ⟨_, hxy⟩ ↦
      let ⟨z, hz⟩ := hup hxy ⟨x, rfl⟩
      ⟨⟨z, he.map_le_iff.mp (hz ▸ hxy)⟩, Subtype.ext hz⟩⟩
  let bij : Set.Ici x ≃ Set.Ici (e x) := Equiv.ofBijective f hbij
  { toEquiv := bij
    map_rel_iff' := fun {_ _} ↦ Subtype.mk_le_mk.trans he.map_le_iff
    continuous_toFun := (he.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := continuous_def.mpr fun U hU ↦ by
      obtain ⟨U₀, hU₀, rfl⟩ := isOpen_induced_iff.mp hU
      obtain ⟨W, hW, rfl⟩ := he.isInducing.isOpen_iff.mp hU₀
      have hpre : bij.invFun ⁻¹' (Subtype.val ⁻¹' (e ⁻¹' W)) = Subtype.val ⁻¹' W := by
        ext y
        change (bij (bij.symm y)).1 ∈ W ↔ y.1 ∈ W
        rw [bij.apply_symm_apply]
      rw [hpre]
      exact hW.preimage continuous_subtype_val }

@[simp, grind =] theorem IsTopOrderEmbedding.esakiaIsoIci_apply_coe {X Y : Type*} [Preorder X]
    [TopologicalSpace X] [Preorder Y] [TopologicalSpace Y] {e : X → Y}
    (he : IsTopOrderEmbedding e) (hup : IsUpperSet (Set.range e)) (x : X) (z : Set.Ici x) :
    ((he.esakiaIsoIci hup x z : Set.Ici (e x)) : Y) = e z.1 := rfl

/-- If `e : X → Y` is a Heyting order-compactification whose range is an upper set in `Y`, then
every principal upset `Set.Ici x` in `X` is a compact Esakia space. -/
theorem IsHeytingOrderCompactification.compactSpace_and_esakiaSpace_Ici_of_isUpperSet_range
    {X Y : Type*} [PartialOrder X] [TopologicalSpace X] [PartialOrder Y] [TopologicalSpace Y]
    {e : X → Y} (he : IsHeytingOrderCompactification e) (hup : IsUpperSet (Set.range e))
    (x : X) :
    CompactSpace (Set.Ici x) ∧ EsakiaSpace (Set.Ici x) := by
  have : CompactSpace Y := he.compactSpace
  have : EsakiaSpace Y := he.esakiaSpace
  have : OrderClosedTopology Y := he.isOrderCompactification.orderClosedTopology
  obtain ⟨hcompY, hesaY⟩ :=
    esakiaSpace_of_isClosed_isUpperSet (isClosed_Ici (a := e x)) (IsUpperSet.Ici (e x))
  let φ : Set.Ici x ≃ₑ Set.Ici (e x) := he.isTopOrderEmbedding.esakiaIsoIci hup x
  exact ⟨φ.toHomeomorph.symm.compactSpace, @esakiaSpace_of_esakiaIso _ _ _ _ _ _ hesaY φ⟩

/-- Bundled `IsEsakiaSpace` formulation for principal upsets under a Heyting order-compactification
with upper-set range. -/
theorem IsHeytingOrderCompactification.isEsakiaSpace_Ici_of_isUpperSet_range
    {X Y : Type*} [PartialOrder X] [TopologicalSpace X] [PartialOrder Y] [TopologicalSpace Y]
    {e : X → Y} (he : IsHeytingOrderCompactification e) (hup : IsUpperSet (Set.range e))
    (x : X) :
    IsEsakiaSpace (Set.Ici x) :=
  let ⟨hc, hs⟩ := he.compactSpace_and_esakiaSpace_Ici_of_isUpperSet_range hup x
  ⟨hc, hs⟩

/-- If `e : X → Y` is a Heyting order-compactification whose range is an upper set in `Y`, then
`X` is image-compact. -/
theorem IsHeytingOrderCompactification.isImageCompact_of_isUpperSet_range
    {X Y : Type*} [PartialOrder X] [TopologicalSpace X] [PartialOrder Y] [TopologicalSpace Y]
    {e : X → Y} (he : IsHeytingOrderCompactification e) (hup : IsUpperSet (Set.range e)) :
    IsImageCompact X :=
  ⟨fun x ↦ isCompact_iff_compactSpace.mpr
    (he.compactSpace_and_esakiaSpace_Ici_of_isUpperSet_range hup x).1⟩

/-- Bundled specialization: if `C` is a Heyting order-compactification of `X` in which `C.emb` has
upper-set range, then each principal upset `Set.Ici x` is a compact Esakia space. -/
theorem HeytingOrderCompactification.compactSpace_and_esakiaSpace_Ici_of_isUpperSet_range
    {X : Type u} [PartialOrder X] [TopologicalSpace X] (C : HeytingOrderCompactification X)
    (hup : IsUpperSet (Set.range C.emb)) (x : X) :
    CompactSpace (Set.Ici x) ∧ EsakiaSpace (Set.Ici x) :=
  C.isHeytingOrderCompactification_emb.compactSpace_and_esakiaSpace_Ici_of_isUpperSet_range hup x

/-- Bundled specialization: if `C` is a Heyting order-compactification of `X` in which `C.emb` has
upper-set range, then `X` is image-compact. -/
theorem HeytingOrderCompactification.isImageCompact_of_isUpperSet_range
    {X : Type u} [PartialOrder X] [TopologicalSpace X] (C : HeytingOrderCompactification X)
    (hup : IsUpperSet (Set.range C.emb)) :
    IsImageCompact X :=
  C.isHeytingOrderCompactification_emb.isImageCompact_of_isUpperSet_range hup

end UpsetRangeAndPrincipalUpsets

/-! ### 2. Image-finite posets, locally Esakia spaces, and the category $\mathsf{LocEsa}$ -/

section LocallyEsakiaAndCategory

/-- A preordered type `X` is *image-finite* if every principal upset `Set.Ici x` is finite. -/
@[expose] def IsImageFinite (X : Type*) [Preorder X] : Prop :=
  ∀ x : X, (Set.Ici x).Finite

lemma isImageFinite_def (X : Type*) [Preorder X] :
    IsImageFinite X = ∀ x : X, (Set.Ici x).Finite := rfl

@[simp, grind =] theorem isImageFinite_iff {X : Type*} [Preorder X] :
    IsImageFinite X ↔ ∀ x : X, (Set.Ici x).Finite := Iff.rfl

/-- Every image-finite preordered topological space is image-compact. -/
theorem IsImageFinite.isImageCompact {X : Type*} [Preorder X] [TopologicalSpace X]
    (h : IsImageFinite X) : IsImageCompact X :=
  ⟨fun x ↦ (h x).isCompact⟩

/-- On a discrete preordered topological space `X`, image-compactness is equivalent to
image-finiteness. -/
theorem isImageCompact_iff_isImageFinite {X : Type*} [Preorder X] [TopologicalSpace X]
    [DiscreteTopology X] :
    IsImageCompact X ↔ IsImageFinite X :=
  ⟨fun h x ↦ (h.isCompact_Ici x).finite_of_discrete, fun h ↦ h.isImageCompact⟩

/-- Every compact Esakia space is image-compact. -/
theorem IsEsakiaSpace.isImageCompact {X : Type*} [Preorder X] [TopologicalSpace X]
    [h : IsEsakiaSpace X] : IsImageCompact X := by
  have : CompactSpace X := h.compactSpace
  have : PriestleySpace X := h.esakiaSpace.toPriestleySpace
  infer_instance

/-- A partially ordered topological space `X` is *locally Esakia* if it is
E-order-zero-dimensional and image-compact. -/
class IsLocallyEsakia (X : Type u) [PartialOrder X] [TopologicalSpace X] : Prop
    extends IsEOrderZeroDimensional X, IsImageCompact X

@[grind =] theorem isLocallyEsakia_iff {X : Type u} [PartialOrder X] [TopologicalSpace X] :
    IsLocallyEsakia X ↔ IsEOrderZeroDimensional X ∧ IsImageCompact X :=
  ⟨fun h ↦ ⟨h.toIsEOrderZeroDimensional, h.toIsImageCompact⟩,
   fun ⟨hE, hI⟩ ↦ @IsLocallyEsakia.mk X _ _ hE hI⟩

/-- A partially ordered topological space `X` is locally Esakia if and only if it is
order-zero-dimensional, satisfies `EsakiaSpace X`, and is image-compact. -/
theorem isLocallyEsakia_iff_esakiaSpace_and_isImageCompact {X : Type u} [PartialOrder X]
    [TopologicalSpace X] :
    IsLocallyEsakia X ↔ IsOrderZeroDimensional X ∧ EsakiaSpace X ∧ IsImageCompact X := by
  refine ⟨fun h ↦ ?_, fun ⟨hOZD, hEsa, hIC⟩ ↦ ?_⟩
  · have : IsOrderZeroDimensional X := h.toIsOrderZeroDimensional
    have : IsImageCompact X := h.toIsImageCompact
    exact ⟨inferInstance,
      ((eOrderZeroDimensional_imageCompact_tfae (X := X)).out 3 1).mp h.toIsEOrderZeroDimensional,
      inferInstance⟩
  · have : IsEOrderZeroDimensional X :=
      @EsakiaSpace.instIsEOrderZeroDimensional X _ _ hOZD hEsa
    exact @IsLocallyEsakia.mk X _ _ this hIC

/-- Every locally Esakia space satisfies `EsakiaSpace` (clopen sets have clopen downward closures
and Priestley separation holds). -/
instance (priority := 100) IsLocallyEsakia.toEsakiaSpace {X : Type u} [PartialOrder X]
    [TopologicalSpace X] [IsLocallyEsakia X] : EsakiaSpace X :=
  (isLocallyEsakia_iff_esakiaSpace_and_isImageCompact.mp ‹IsLocallyEsakia X›).2.1

/-- Every compact partially ordered Esakia space is locally Esakia. -/
instance (priority := 100) instIsLocallyEsakiaOfCompactEsakia {X : Type u} [PartialOrder X]
    [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X] : IsLocallyEsakia X :=
  have : IsOrderZeroDimensional X := PriestleySpace.instIsOrderZeroDimensional
  isLocallyEsakia_iff_esakiaSpace_and_isImageCompact.mpr
    ⟨inferInstance, inferInstance, inferInstance⟩

/-- A locally Esakia space is a compact Esakia space (`IsEsakiaSpace`) if and only if it is
compact. -/
theorem IsLocallyEsakia.isEsakiaSpace_iff_compactSpace {X : Type u} [PartialOrder X]
    [TopologicalSpace X] [IsLocallyEsakia X] :
    IsEsakiaSpace X ↔ CompactSpace X :=
  isEsakiaSpace_iff.trans (and_iff_left inferInstance)

/-- A partially ordered topological space is a compact Esakia space if and only if it is locally
Esakia and compact. -/
theorem isEsakiaSpace_iff_isLocallyEsakia_and_compactSpace {X : Type u} [PartialOrder X]
    [TopologicalSpace X] :
    IsEsakiaSpace X ↔ IsLocallyEsakia X ∧ CompactSpace X := by
  refine ⟨fun h ↦ ?_, fun ⟨hL, hC⟩ ↦ ?_⟩
  · have : CompactSpace X := h.compactSpace
    have : EsakiaSpace X := h.esakiaSpace
    exact ⟨inferInstance, inferInstance⟩
  · exact (@IsLocallyEsakia.isEsakiaSpace_iff_compactSpace X _ _ hL).mpr hC

/-- The concrete category $\mathsf{LocEsa}$ of locally Esakia spaces and continuous p-morphisms. -/
structure LocEsaCat where
  /-- The underlying locally Esakia space. -/
  carrier : Type u
  /-- Partial order on `carrier`. -/
  [partialOrder : PartialOrder carrier]
  /-- Topology on `carrier`. -/
  [topSpace : TopologicalSpace carrier]
  [isLocallyEsakia : IsLocallyEsakia carrier]

namespace LocEsaCat

/-- Coercion of an object of `LocEsaCat.{u}` to its underlying carrier type. -/
instance instCoeSort : CoeSort LocEsaCat.{u} (Type u) := ⟨LocEsaCat.carrier⟩

attribute [coe] LocEsaCat.carrier

/-- Partial order on the underlying space of an object of `LocEsaCat.{u}`. -/
instance instPartialOrder (X : LocEsaCat.{u}) : PartialOrder X.carrier := X.partialOrder

/-- Topology on the underlying space of an object of `LocEsaCat.{u}`. -/
instance instTopologicalSpace (X : LocEsaCat.{u}) : TopologicalSpace X.carrier := X.topSpace

/-- Locally Esakia structure on the underlying space of an object of `LocEsaCat.{u}`. -/
instance instIsLocallyEsakia (X : LocEsaCat.{u}) : IsLocallyEsakia X.carrier := X.isLocallyEsakia

/-- Bundle a locally Esakia space as an object of `LocEsaCat.{u}`. -/
abbrev of (X : Type u) [PartialOrder X] [TopologicalSpace X] [IsLocallyEsakia X] :
    LocEsaCat.{u} := ⟨X⟩

theorem coe_of (X : Type u) [PartialOrder X] [TopologicalSpace X] [IsLocallyEsakia X] :
    (of X : Type u) = X := rfl

/-- Bundled morphisms in `LocEsaCat.{u}` wrapping continuous p-morphisms (`EsakiaHom X Y`). -/
@[ext] structure Hom (X Y : LocEsaCat.{u}) where
  /-- The underlying continuous p-morphism `EsakiaHom X Y`. -/
  hom' : EsakiaHom X Y

/-- Category structure on `LocEsaCat.{u}`. -/
instance instCategory : Category LocEsaCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨EsakiaHom.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category structure on `LocEsaCat.{u}` via `EsakiaHom`. -/
instance instConcreteCategory : ConcreteCategory LocEsaCat.{u} (EsakiaHom · ·) where
  hom := Hom.hom'
  ofHom := Hom.mk

/-- Underlying `EsakiaHom` of a morphism in `LocEsaCat.{u}`. -/
abbrev Hom.hom {X Y : LocEsaCat.{u}} (f : Hom X Y) : EsakiaHom X Y :=
  ConcreteCategory.hom (C := LocEsaCat.{u}) f

section Morphisms
variable {X Y : Type u} [PartialOrder X] [TopologicalSpace X] [IsLocallyEsakia X]
  [PartialOrder Y] [TopologicalSpace Y] [IsLocallyEsakia Y]

/-- Bundle an `EsakiaHom X Y` as a morphism in `LocEsaCat.{u}`. -/
abbrev ofHom (f : EsakiaHom X Y) : of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := LocEsaCat.{u}) f

@[simp, grind =] lemma hom_ofHom (f : EsakiaHom X Y) : (ofHom f).hom = f := rfl
@[simp, grind =] lemma ofHom_apply (f : EsakiaHom X Y) (x : X) : (ofHom f) x = f x := rfl
end Morphisms

@[ext] lemma ext {X Y : LocEsaCat.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w

@[ext] lemma hom_ext {X Y : LocEsaCat.{u}} {f g : X ⟶ Y} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf

@[simp] lemma hom_id {X : LocEsaCat.{u}} : (𝟙 X : X ⟶ X).hom = EsakiaHom.id X := rfl

@[simp] lemma hom_comp {X Y Z : LocEsaCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

@[simp] lemma ofHom_hom {X Y : LocEsaCat.{u}} (f : X ⟶ Y) : ofHom (Hom.hom f) = f := rfl

/-- Default inhabitant of `LocEsaCat.{u}` given by `PUnit`. -/
instance instInhabited : Inhabited LocEsaCat.{u} := ⟨of PUnit⟩

/-- Categorical isomorphism in `LocEsaCat.{u}` induced by an `EsakiaIso`. -/
@[expose] def Iso.mk {X Y : LocEsaCat.{u}} (e : X ≃ₑ Y) : X ≅ Y where
  hom := ofHom e.toEsakiaHom
  inv := ofHom e.symm.toEsakiaHom
  hom_inv_id := ext fun x ↦ e.symm_apply_apply x
  inv_hom_id := ext fun y ↦ e.apply_symm_apply y

@[simp] lemma Iso.mk_hom {X Y : LocEsaCat.{u}} (e : X ≃ₑ Y) :
    (Iso.mk e).hom = ofHom e.toEsakiaHom := rfl

@[simp] lemma Iso.mk_inv {X Y : LocEsaCat.{u}} (e : X ≃ₑ Y) :
    (Iso.mk e).inv = ofHom e.symm.toEsakiaHom := rfl

end LocEsaCat

/-- Canonical inclusion functor $\mathsf{Esa} \hookrightarrow \mathsf{LocEsa}$ viewing every
compact Esakia space as a locally Esakia space. -/
@[expose] def locEsaInclusion : EsakiaCat.{u} ⥤ LocEsaCat.{u} where
  obj X := LocEsaCat.of X
  map f := LocEsaCat.ofHom f.hom

@[simp, grind =] lemma locEsaInclusion_obj (X : EsakiaCat.{u}) :
    locEsaInclusion.obj X = LocEsaCat.of X := rfl

@[simp, grind =] lemma locEsaInclusion_map {X Y : EsakiaCat.{u}} (f : X ⟶ Y) :
    locEsaInclusion.map f = LocEsaCat.ofHom f.hom := rfl

/-- Fullness of the subcategory inclusion $\mathsf{Esa} \hookrightarrow \mathsf{LocEsa}$. -/
instance instFullLocEsaInclusion : locEsaInclusion.{u}.Full where
  map_surjective f := ⟨EsakiaCat.ofHom f.hom, rfl⟩

/-- Faithfulness of the subcategory inclusion $\mathsf{Esa} \hookrightarrow \mathsf{LocEsa}$. -/
instance instFaithfulLocEsaInclusion : locEsaInclusion.{u}.Faithful where
  map_injective h := EsakiaCat.hom_ext (congrArg LocEsaCat.Hom.hom h)

end LocallyEsakiaAndCategory

/-! ### 3. Upset characterization of Esakia order-compactifications and $\eta_0 X$ -/

section UpsetCompactificationEquivalence

/-- For any Heyting order-compactification `e : X → Y`, `Set.range e` is an upper set in `Y` if and
only if `X` is image-compact and `e` is an Esakia order-compactification of `X`. -/
theorem IsHeytingOrderCompactification.isUpperSet_range_iff {X Y : Type*} [PartialOrder X]
    [TopologicalSpace X] [PartialOrder Y] [TopologicalSpace Y] {e : X → Y}
    (he : IsHeytingOrderCompactification e) :
    IsUpperSet (Set.range e) ↔ IsImageCompact X ∧ IsEsakiaOrderCompactification e := by
  refine ⟨fun hup ↦ ⟨he.isImageCompact_of_isUpperSet_range hup, he, fun x y hxy ↦ ?_⟩,
    fun ⟨hIC, hEsa⟩ ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := hup hxy ⟨x, rfl⟩
    exact subset_closure ⟨z, he.isTopOrderEmbedding.map_le_iff.mp hxy, rfl⟩
  · rintro a b hab ⟨x, rfl⟩
    have : T2Space Y := he.isOrderCompactification.t2Space
    have hcompact : IsCompact (e '' Set.Ici x) :=
      (hIC.isCompact_Ici x).image he.isTopOrderEmbedding.continuous
    have hcl_eq : closure (e '' Set.Ici x) = e '' Set.Ici x := hcompact.isClosed.closure_eq
    obtain ⟨z, -, rfl⟩ := hcl_eq ▸ hEsa.subset_closure_image_Ici x hab
    exact ⟨z, rfl⟩

/-- For any Heyting order-compactification `e : X → Y`, `e` is a p-morphism if and only if `X` is
image-compact and `e` is an Esakia order-compactification of `X`. -/
theorem IsHeytingOrderCompactification.isPMorphism_iff {X Y : Type*} [PartialOrder X]
    [TopologicalSpace X] [PartialOrder Y] [TopologicalSpace Y] {e : X → Y}
    (he : IsHeytingOrderCompactification e) :
    IsPMorphism e ↔ IsImageCompact X ∧ IsEsakiaOrderCompactification e :=
  he.isTopOrderEmbedding.isPMorphism_iff_isUpperSet_range.trans he.isUpperSet_range_iff

/-- Bundled specialization: for any Heyting order-compactification `C` of `X`, `Set.range C.emb`
is an upper set in `C` if and only if `X` is image-compact and `C.emb` is an Esakia
order-compactification of `X`. -/
theorem HeytingOrderCompactification.isUpperSet_range_iff {X : Type u} [PartialOrder X]
    [TopologicalSpace X] (C : HeytingOrderCompactification X) :
    IsUpperSet (Set.range C.emb) ↔ IsImageCompact X ∧ IsEsakiaOrderCompactification C.emb :=
  C.isHeytingOrderCompactification_emb.isUpperSet_range_iff

/-- Every Esakia order-compactification of an image-compact space embeds the base space as an upper
set. -/
theorem IsEsakiaOrderCompactification.isUpperSet_range {X Y : Type*} [PartialOrder X]
    [TopologicalSpace X] [IsImageCompact X] [PartialOrder Y] [TopologicalSpace Y] {e : X → Y}
    (he : IsEsakiaOrderCompactification e) :
    IsUpperSet (Set.range e) :=
  he.isHeytingOrderCompactification.isUpperSet_range_iff.mpr ⟨inferInstance, he⟩

/-- Every Esakia order-compactification embedding of an image-compact space is a p-morphism. -/
theorem IsEsakiaOrderCompactification.isPMorphism {X Y : Type*} [PartialOrder X]
    [TopologicalSpace X] [IsImageCompact X] [PartialOrder Y] [TopologicalSpace Y] {e : X → Y}
    (he : IsEsakiaOrderCompactification e) :
    IsPMorphism e :=
  he.isHeytingOrderCompactification.isPMorphism_iff.mpr ⟨inferInstance, he⟩

/-- Threefold equivalence for an order-zero-dimensional space `X`: `X` is locally Esakia, `X`
admits an Esakia order-compactification in which `X` sits as an upset, and $\eta_0 X$ is an Esakia
order-compactification in which `X` sits as an upset. -/
theorem locallyEsakia_tfae {X : Type u} [PartialOrder X] [TopologicalSpace X]
    [IsOrderZeroDimensional X] :
    List.TFAE
      [IsLocallyEsakia X,
        ∃ C : EsakiaOrderCompactification X, IsUpperSet (Set.range C.emb),
        IsEsakiaOrderCompactification (PriestleyOrderCompactification.etaZero X).emb ∧
          IsUpperSet (Set.range (PriestleyOrderCompactification.etaZero X).emb)] := by
  tfae_have 1 → 3 := fun h ↦ by
    have : IsImageCompact X := h.toIsImageCompact
    have hEta : IsEsakiaOrderCompactification (PriestleyOrderCompactification.etaZero X).emb :=
      ((eOrderZeroDimensional_imageCompact_tfae (X := X)).out 3 2).mp h.toIsEOrderZeroDimensional
    exact ⟨hEta, hEta.isUpperSet_range⟩
  tfae_have 3 → 2 := fun ⟨hEta, hup⟩ ↦
    ⟨EsakiaOrderCompactification.ofPriestleyOrderCompactification
      (PriestleyOrderCompactification.etaZero X) hEta, hup⟩
  tfae_have 2 → 1 := fun ⟨C, hup⟩ ↦
    isLocallyEsakia_iff.mpr
      ⟨isEOrderZeroDimensional_iff.mpr ⟨C⟩,
        C.isHeytingOrderCompactification_emb.isImageCompact_of_isUpperSet_range hup⟩
  tfae_finish

/-- For any locally Esakia space `X`, the spatial evaluation map
`evalPriestleySpectrum : X → PriestleySpectrum (ClopenUpperSet X)` is an Esakia
order-compactification. -/
theorem IsLocallyEsakia.isEsakiaOrderCompactification_etaZero {X : Type u} [PartialOrder X]
    [TopologicalSpace X] [IsLocallyEsakia X] :
    IsEsakiaOrderCompactification (PriestleyOrderCompactification.etaZero X).emb :=
  ((eOrderZeroDimensional_imageCompact_tfae (X := X)).out 3 2).mp
    ‹IsLocallyEsakia X›.toIsEOrderZeroDimensional

/-- For any locally Esakia space `X`, the range of `evalPriestleySpectrum` is an upper set in
`PriestleySpectrum (ClopenUpperSet X)`. -/
theorem IsLocallyEsakia.isUpperSet_range_evalPriestleySpectrum {X : Type u} [PartialOrder X]
    [TopologicalSpace X] [IsLocallyEsakia X] :
    IsUpperSet (Set.range (evalPriestleySpectrum (X := X))) :=
  (IsLocallyEsakia.isEsakiaOrderCompactification_etaZero (X := X)).isUpperSet_range

/-- On any locally Esakia space `X`, every principal upset `Set.Ici x` is a compact Esakia space. -/
theorem IsLocallyEsakia.compactSpace_and_esakiaSpace_Ici {X : Type u} [PartialOrder X]
    [TopologicalSpace X] [IsLocallyEsakia X] (x : X) :
    CompactSpace (Set.Ici x) ∧ EsakiaSpace (Set.Ici x) :=
  (IsLocallyEsakia.isEsakiaOrderCompactification_etaZero
    (X := X)).isHeytingOrderCompactification.compactSpace_and_esakiaSpace_Ici_of_isUpperSet_range
    IsLocallyEsakia.isUpperSet_range_evalPriestleySpectrum x

/-- For any locally Esakia space `X`, `evalPriestleySpectrum` is a p-morphism into
`PriestleySpectrum (ClopenUpperSet X)`. -/
theorem IsLocallyEsakia.isPMorphism_evalPriestleySpectrum {X : Type u} [PartialOrder X]
    [TopologicalSpace X] [IsLocallyEsakia X] :
    IsPMorphism (evalPriestleySpectrum (X := X)) :=
  (IsOrderZeroDimensional.isTopOrderEmbedding_evalPriestleySpectrum
    (X := X)).isPMorphism_iff_isUpperSet_range.mpr
    IsLocallyEsakia.isUpperSet_range_evalPriestleySpectrum

/-- Bundled canonical Esakia order-compactification $\eta_0 X$ of a locally Esakia space `X`. -/
@[expose] noncomputable def etaZeroEsakiaOrderCompactification (X : Type u) [PartialOrder X]
    [TopologicalSpace X] [IsLocallyEsakia X] : EsakiaOrderCompactification X :=
  EsakiaOrderCompactification.ofPriestleyOrderCompactification
    (PriestleyOrderCompactification.etaZero X)
    IsLocallyEsakia.isEsakiaOrderCompactification_etaZero

@[simp, grind =] theorem carrier_etaZeroEsakiaOrderCompactification (X : Type u) [PartialOrder X]
    [TopologicalSpace X] [IsLocallyEsakia X] :
    (etaZeroEsakiaOrderCompactification X : Type u) = PriestleySpectrum (ClopenUpperSet X) := rfl

@[simp, grind =] theorem etaZeroEsakiaOrderCompactification_emb_apply (X : Type u) [PartialOrder X]
    [TopologicalSpace X] [IsLocallyEsakia X] (x : X) :
    (etaZeroEsakiaOrderCompactification X).emb x = evalPriestleySpectrum x := rfl

@[simp, grind =] theorem toPriestleyOrderCompactification_etaZeroEsakiaOrderCompactification
    (X : Type u) [PartialOrder X] [TopologicalSpace X] [IsLocallyEsakia X] :
    (etaZeroEsakiaOrderCompactification X).toPriestleyOrderCompactification =
      PriestleyOrderCompactification.etaZero X := rfl

/-- Universal maximality of $\eta_0 X$ among all Esakia order-compactifications of a locally Esakia
space `X`. -/
theorem EsakiaOrderCompactification.le_etaZeroEsakiaOrderCompactification {X : Type u}
    [PartialOrder X] [TopologicalSpace X] [IsLocallyEsakia X]
    (C : EsakiaOrderCompactification X) :
    C ≤ etaZeroEsakiaOrderCompactification X := by
  rw [← EsakiaOrderCompactification.toPriestleyOrderCompactification_le_iff,
    toPriestleyOrderCompactification_etaZeroEsakiaOrderCompactification]
  exact PriestleyOrderCompactification.le_etaZero C.toPriestleyOrderCompactification

/-- Top element of $\mathcal{K}_E(X)$ given by $\eta_0 X$ for any locally Esakia space `X`. -/
noncomputable instance EsakiaCompactificationClass.instOrderTopOfIsLocallyEsakia {X : Type u}
    [PartialOrder X] [TopologicalSpace X] [IsLocallyEsakia X] :
    OrderTop (EsakiaCompactificationClass X) where
  top := EsakiaCompactificationClass.mk (etaZeroEsakiaOrderCompactification X)
  le_top c := by
    induction c using EsakiaCompactificationClass.ind with | mk C =>
    exact C.le_etaZeroEsakiaOrderCompactification

/-- Explicit identification of `⊤` in $\mathcal{K}_E(X)$ as the class of $\eta_0 X$. -/
theorem EsakiaCompactificationClass.top_eq_mk_etaZeroEsakiaOrderCompactification {X : Type u}
    [PartialOrder X] [TopologicalSpace X] [IsLocallyEsakia X] :
    (⊤ : EsakiaCompactificationClass X) =
      EsakiaCompactificationClass.mk (etaZeroEsakiaOrderCompactification X) := rfl

/-- Spatial evaluation $X \to \eta_0 X = \mathsf{Spec}(\mathsf{ClopUp}(X))$ bundled as a continuous
p-morphism (`EsakiaHom`) for any locally Esakia space `X`. -/
@[expose] noncomputable def etaZeroEmbEsakiaHom (X : Type u) [PartialOrder X] [TopologicalSpace X]
    [IsLocallyEsakia X] :
    EsakiaHom X (PriestleySpectrum (ClopenUpperSet X)) :=
  (IsLocallyEsakia.isPMorphism_evalPriestleySpectrum (X := X)).toEsakiaHom
    continuous_evalPriestleySpectrum

@[simp, grind =] theorem etaZeroEmbEsakiaHom_apply {X : Type u} [PartialOrder X]
    [TopologicalSpace X] [IsLocallyEsakia X] (x : X) :
    etaZeroEmbEsakiaHom X x = evalPriestleySpectrum x :=
  IsPMorphism.toEsakiaHom_apply _ _ x

end UpsetCompactificationEquivalence

/-! ### 4. Intended-domain non-vacuity: a non-compact, non-discrete locally Esakia space -/

section NonVacuityBenchmark

private lemma isOrderZeroDimensional_of_discrete {X : Type*} [PartialOrder X]
    [TopologicalSpace X] [DiscreteTopology X] : IsOrderZeroDimensional X := by
  have hp : PriestleySpace X :=
    ⟨fun {x y} hxy ↦ ⟨Set.Ici x, isClopen_discrete _, IsUpperSet.Ici x, le_rfl, hxy⟩⟩
  refine @IsOrderZeroDimensional.mk X _ _ hp
    (isTopologicalBasis_of_isOpen_of_nhds (fun _ _ ↦ isOpen_discrete _) fun x W hxW _ ↦ ?_)
  refine ⟨({x} : Set X), ?_, rfl, Set.singleton_subset_iff.mpr hxW⟩
  refine ⟨ClopenUpperSet.ofIsClopen (Set.Ici x) (isClopen_discrete _) (IsUpperSet.Ici x),
    ClopenUpperSet.ofIsClopen (Set.Ioi x) (isClopen_discrete _) (IsUpperSet.Ioi x), ?_⟩
  ext z
  simp only [ClopenUpperSet.coe_ofIsClopen, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Ici,
    Set.mem_Ioi]
  exact ⟨fun h ↦ ⟨h.ge, not_lt_of_ge h.le⟩,
    fun ⟨h1, h2⟩ ↦ ((lt_or_eq_of_le h1).resolve_left h2).symm⟩

private lemma esakiaSpace_of_discrete {X : Type*} [PartialOrder X] [TopologicalSpace X]
    [DiscreteTopology X] : EsakiaSpace X :=
  have : IsOrderZeroDimensional X := isOrderZeroDimensional_of_discrete
  @EsakiaSpace.mk X _ _ inferInstance fun {_} _ ↦ isClopen_discrete _

private lemma isOrderZeroDimensional_sum {X Y : Type*} [PartialOrder X] [TopologicalSpace X]
    [IsOrderZeroDimensional X] [PartialOrder Y] [TopologicalSpace Y]
    [IsOrderZeroDimensional Y] : IsOrderZeroDimensional (X ⊕ Y) where
  isTopologicalBasis_clopenUpperSet_sdiff := by
    refine isTopologicalBasis_of_isOpen_of_nhds
      (by rintro _ ⟨U, V, rfl⟩; exact (U.isClopen.diff V.isClopen).isOpen) fun p W hpW hW ↦ ?_
    cases p with
    | inl x =>
      obtain ⟨U, V, hxUV, hUVW⟩ :=
        IsOrderZeroDimensional.exists_clopenUpperSet_sdiff_of_isOpen
          (hW.preimage continuous_inl) hpW
      let U' : ClopenUpperSet (X ⊕ Y) := ClopenUpperSet.ofIsClopen (Sum.inl '' (U : Set X))
        ⟨isClosedMap_inl _ U.isClopen.isClosed, isOpenMap_inl _ U.isClopen.isOpen⟩
        ((EsakiaHom.inl (X := X) (Y := Y)).image_isUpperSet U.upper)
      let V' : ClopenUpperSet (X ⊕ Y) := ClopenUpperSet.ofIsClopen (Sum.inl '' (V : Set X))
        ⟨isClosedMap_inl _ V.isClopen.isClosed, isOpenMap_inl _ V.isClopen.isOpen⟩
        ((EsakiaHom.inl (X := X) (Y := Y)).image_isUpperSet V.upper)
      refine ⟨(U' : Set (X ⊕ Y)) \ V', ⟨U', V', rfl⟩, ?_, ?_⟩
      · exact ⟨⟨x, hxUV.1, rfl⟩, fun ⟨z, hzV, hz⟩ ↦ hxUV.2 (Sum.inl.inj hz ▸ hzV)⟩
      · rintro _ ⟨⟨z, hzU, rfl⟩, hzV⟩
        exact hUVW ⟨hzU, fun h ↦ hzV ⟨z, h, rfl⟩⟩
    | inr y =>
      obtain ⟨U, V, hyUV, hUVW⟩ :=
        IsOrderZeroDimensional.exists_clopenUpperSet_sdiff_of_isOpen
          (hW.preimage continuous_inr) hpW
      let U' : ClopenUpperSet (X ⊕ Y) := ClopenUpperSet.ofIsClopen (Sum.inr '' (U : Set Y))
        ⟨isClosedMap_inr _ U.isClopen.isClosed, isOpenMap_inr _ U.isClopen.isOpen⟩
        ((EsakiaHom.inr (X := X) (Y := Y)).image_isUpperSet U.upper)
      let V' : ClopenUpperSet (X ⊕ Y) := ClopenUpperSet.ofIsClopen (Sum.inr '' (V : Set Y))
        ⟨isClosedMap_inr _ V.isClopen.isClosed, isOpenMap_inr _ V.isClopen.isOpen⟩
        ((EsakiaHom.inr (X := X) (Y := Y)).image_isUpperSet V.upper)
      refine ⟨(U' : Set (X ⊕ Y)) \ V', ⟨U', V', rfl⟩, ?_, ?_⟩
      · exact ⟨⟨y, hyUV.1, rfl⟩, fun ⟨z, hzV, hz⟩ ↦ hyUV.2 (Sum.inr.inj hz ▸ hzV)⟩
      · rintro _ ⟨⟨z, hzU, rfl⟩, hzV⟩
        exact hUVW ⟨hzU, fun h ↦ hzV ⟨z, h, rfl⟩⟩

private def coordPrimeFilter (n : ℕ) : PriestleySpectrum (ℕ → Bool) where
  toPFilter := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {f : ℕ → Bool | f n = true})
      ⟨⊤, rfl⟩
      (fun f hf g hg ↦ ⟨f ⊓ g, by
        change (f n && g n) = true
        rw [hf, hg]
        rfl, inf_le_left, inf_le_right⟩)
      (fun {f g} hfg hf ↦ by
        cases hgn : g n
        · have hle : f n ≤ g n := hfg n
          rw [hf, hgn] at hle
          exact absurd hle (by decide)
        · exact hgn)
  isPrime' := by
    rw [Order.PFilter.isPrime_iff]
    refine ⟨fun f g hgf hfn hgn ↦ ?_, ⟨⊥, Bool.false_ne_true⟩, fun f hf g hg ↦ ⟨f ⊔ g, ?_,
      le_sup_left, le_sup_right⟩⟩
    · have hle : g n ≤ f n := hgf n
      have hg_true : g n = true := hgn
      cases hfn' : f n
      · rw [hg_true, hfn'] at hle
        exact absurd hle (by decide)
      · exact hfn hfn'
    · change ¬ (f n || g n) = true
      intro hsup
      rcases Bool.or_eq_true (f n) (g n) |>.mp hsup with hfn | hgn
      · exact hf hfn
      · exact hg hgn

private lemma coordPrimeFilter_injective : Function.Injective coordPrimeFilter := by
  intro m n hmn
  by_contra hne
  let f : ℕ → Bool := fun k ↦ decide (k = m)
  have hfm : f ∈ coordPrimeFilter m := show decide (m = m) = true from decide_eq_true rfl
  have hfn : f ∈ coordPrimeFilter n := hmn ▸ hfm
  change decide (n = m) = true at hfn
  exact hne (of_decide_eq_true hfn).symm

/-- Non-vacuity benchmark: `ℕᵒᵈ ⊕ PriestleySpectrum (ℕ → Bool)` (with discrete infinite descending
chain `ℕᵒᵈ` and non-discrete Cantor Priestley spectrum `PriestleySpectrum (ℕ → Bool)`) is a locally
Esakia space that is neither compact nor discrete. -/
theorem isLocallyEsakia_natDual_sum_cantorSpectrum :
    IsLocallyEsakia (ℕᵒᵈ ⊕ PriestleySpectrum (ℕ → Bool)) ∧
      ¬ CompactSpace (ℕᵒᵈ ⊕ PriestleySpectrum (ℕ → Bool)) ∧
      ¬ DiscreteTopology (ℕᵒᵈ ⊕ PriestleySpectrum (ℕ → Bool)) := by
  let S := PriestleySpectrum (ℕ → Bool)
  have hOZD_nat : IsOrderZeroDimensional ℕᵒᵈ := isOrderZeroDimensional_of_discrete
  have hEsa_nat : EsakiaSpace ℕᵒᵈ := esakiaSpace_of_discrete
  have hOZD_S : IsOrderZeroDimensional S := PriestleySpace.instIsOrderZeroDimensional
  have hOZD_sum : IsOrderZeroDimensional (ℕᵒᵈ ⊕ S) := isOrderZeroDimensional_sum
  have hEsa_sum : EsakiaSpace (ℕᵒᵈ ⊕ S) := inferInstance
  have hIC_nat : IsImageCompact ℕᵒᵈ := by
    refine IsImageFinite.isImageCompact fun x ↦ ?_
    let n : ℕ := ofDual x
    have hsub : Set.Ici x ⊆ (toDual '' (Finset.range (n + 1) : Set ℕ)) := by
      intro y hy
      have hyn : ofDual y ≤ n := hy
      exact ⟨ofDual y, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hyn)), rfl⟩
    exact ((Finset.range (n + 1)).finite_toSet.image toDual).subset hsub
  have hIC_sum : IsImageCompact (ℕᵒᵈ ⊕ S) := by
    refine ⟨fun p ↦ ?_⟩
    cases p with
    | inl x =>
      have heq : Set.Ici (Sum.inl x : ℕᵒᵈ ⊕ S) = Sum.inl '' Set.Ici x := by
        ext q
        cases q with
        | inl x' => simp [Sum.inl_le_inl_iff]
        | inr y => simp [Sum.not_inl_le_inr]
      rw [heq]
      exact (hIC_nat.isCompact_Ici x).image continuous_inl
    | inr y =>
      have heq : Set.Ici (Sum.inr y : ℕᵒᵈ ⊕ S) = Sum.inr '' Set.Ici y := by
        ext q
        cases q with
        | inl x => simp [Sum.not_inr_le_inl]
        | inr y' => simp [Sum.inr_le_inr_iff]
      rw [heq]
      exact (isClosed_Ici (a := y)).isCompact.image continuous_inr
  refine ⟨isLocallyEsakia_iff_esakiaSpace_and_isImageCompact.mpr ⟨hOZD_sum, hEsa_sum, hIC_sum⟩,
    fun hcomp ↦ ?_, fun hdisc ↦ ?_⟩
  · have : Infinite ℕᵒᵈ := Infinite.of_injective (toDual : ℕ → ℕᵒᵈ) toDual.injective
    have hcomp_range : IsCompact (Set.range (Sum.inl : ℕᵒᵈ → ℕᵒᵈ ⊕ S)) :=
      isClosed_range_inl.isCompact
    have hcomp_nat : IsCompact (Set.univ : Set ℕᵒᵈ) :=
      IsEmbedding.inl.isCompact_iff.mpr (by simpa using hcomp_range)
    exact Set.infinite_univ hcomp_nat.finite_of_discrete
  · have : DiscreteTopology S := (IsEmbedding.inr (X := ℕᵒᵈ) (Y := S)).discreteTopology
    have : Infinite S := Infinite.of_injective coordPrimeFilter coordPrimeFilter_injective
    exact Set.infinite_univ (isCompact_univ (X := S)).finite_of_discrete

/-- Existence of a locally Esakia space in `Type` that is neither compact nor discrete. -/
theorem exists_isLocallyEsakia_not_compactSpace_not_discreteTopology :
    ∃ (X : Type) (_ : PartialOrder X) (_ : TopologicalSpace X),
      IsLocallyEsakia X ∧ ¬ CompactSpace X ∧ ¬ DiscreteTopology X :=
  ⟨ℕᵒᵈ ⊕ PriestleySpectrum (ℕ → Bool), inferInstance, inferInstance,
    isLocallyEsakia_natDual_sum_cantorSpectrum⟩

end NonVacuityBenchmark

end Papers.arxiv_2512_22042
