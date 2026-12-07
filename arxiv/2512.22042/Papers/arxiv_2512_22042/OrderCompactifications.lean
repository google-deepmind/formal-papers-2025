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

public import Mathlib.Order.Antisymmetrization
public import Papers.arxiv_2512_22042.PriestleyPreliminaries

/-!
# Topological Order-Embeddings and Order-Compactifications

Base definitions and poset structure of order-compactifications from Section 3 of Rodrigo
Nicolau Almeida, Guram Bezhanishvili, and Nick Bezhanishvili, *Esakia order-compactifications and
locally Esakia spaces* (`arXiv:2512.22042v1`), formalized in Lean under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.22042».IsTopOrderEmbedding`,
  `Papers.«arxiv-2512.22042».isTopOrderEmbedding_esakiaIso`,
  `Papers.«arxiv-2512.22042».IsOrderZeroDimensional.isTopOrderEmbedding_evalPriestleySpectrum`:
  topological order-embeddings and the canonical Priestley evaluation order-embedding on
  order-zero-dimensional spaces.
- `Papers.«arxiv-2512.22042».IsOrderCompactification`,
  `Papers.«arxiv-2512.22042».IsNOrderCompactification`,
  `Papers.«arxiv-2512.22042».isNOrderCompactification_iff_subset_closure`: unbundled
  order-compactifications and N-order-compactifications.
- `Papers.«arxiv-2512.22042».OrderCompactification`,
  `Papers.«arxiv-2512.22042».OrderCompactification.Hom`,
  `Papers.«arxiv-2512.22042».OrderCompactification.Equiv`,
  `Papers.«arxiv-2512.22042».OrderCompactification.le_antisymm_iff_nonempty_equiv`,
  `Papers.«arxiv-2512.22042».OrderCompactification.banaschewskiPriestley`,
  `Papers.«arxiv-2512.22042».OrderCompactificationClass`: bundled order-compactifications,
  dominance preorder, canonical Priestley order-compactification $\eta_0 X$, and the poset
  $\mathcal{K}(X)$ of equivalence classes of order-compactifications.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2512.22042v1`):
- Section 3 (lines 301–383, 410–425):
  - Definition 3.1 (lines 301–311): `IsTopOrderEmbedding`, `isTopOrderEmbedding_esakiaIso`.
  - Definition 3.2 and Remark 3.3 (lines 313–326): `IsOrderCompactification`,
    `IsNOrderCompactification`, `isNOrderCompactification_iff_subset_closure`,
    `OrderCompactification`.
  - Definition 3.6 and $\mathcal{K}(X)$ prose (lines 369–380): `OrderCompactification.Hom`,
    `OrderCompactification.Equiv`, `OrderCompactification.instPreorder`,
    `OrderCompactification.le_antisymm_iff_nonempty_equiv`, `OrderCompactificationClass`.
  - Banaschewski–Priestley compactification $\eta_0 X$ (lines 410–425, 489–491):
    `IsOrderZeroDimensional.isTopOrderEmbedding_evalPriestleySpectrum`,
    `OrderCompactification.banaschewskiPriestley`.
-/

public section

namespace Papers.arxiv_2512_22042

open Set TopologicalSpace Topology
open scoped EsakiaIso

universe u

section OrderEmbeddingsAndCompactifications

/-- A map `f : X → Y` between preordered topological spaces is a *topological order-embedding* if
it is a topological embedding and satisfies `x ≤ y ↔ f x ≤ f y` for all `x, y : X`. -/
@[expose] def IsTopOrderEmbedding {X Y : Type*} [Preorder X] [TopologicalSpace X]
    [Preorder Y] [TopologicalSpace Y] (f : X → Y) : Prop :=
  IsEmbedding f ∧ ∀ x y : X, x ≤ y ↔ f x ≤ f y

lemma isTopOrderEmbedding_def {X Y : Type*} [Preorder X] [TopologicalSpace X]
    [Preorder Y] [TopologicalSpace Y] (f : X → Y) :
    IsTopOrderEmbedding f = (IsEmbedding f ∧ ∀ x y : X, x ≤ y ↔ f x ≤ f y) := rfl

@[simp, grind =] theorem isTopOrderEmbedding_iff {X Y : Type*} [Preorder X] [TopologicalSpace X]
    [Preorder Y] [TopologicalSpace Y] {f : X → Y} :
    IsTopOrderEmbedding f ↔ IsEmbedding f ∧ ∀ x y : X, x ≤ y ↔ f x ≤ f y := Iff.rfl

namespace IsTopOrderEmbedding

variable {X Y Z : Type*} [Preorder X] [TopologicalSpace X]
  [Preorder Y] [TopologicalSpace Y] [Preorder Z] [TopologicalSpace Z] {f : X → Y} {g : Y → Z}

protected theorem isEmbedding (hf : IsTopOrderEmbedding f) : IsEmbedding f := hf.1
protected theorem isInducing (hf : IsTopOrderEmbedding f) : IsInducing f := hf.1.isInducing
protected theorem injective (hf : IsTopOrderEmbedding f) : Function.Injective f := hf.1.injective
protected theorem continuous (hf : IsTopOrderEmbedding f) : Continuous f := hf.1.continuous
protected theorem monotone (hf : IsTopOrderEmbedding f) : Monotone f :=
  fun x y hxy ↦ (hf.2 x y).mp hxy
theorem le_iff (hf : IsTopOrderEmbedding f) {x y : X} : x ≤ y ↔ f x ≤ f y := hf.2 x y
theorem map_le_iff (hf : IsTopOrderEmbedding f) {x y : X} : f x ≤ f y ↔ x ≤ y := (hf.2 x y).symm

/-- View a topological order-embedding as a bundled continuous monotone map `X →Co Y`. -/
@[expose] def toContinuousOrderHom (hf : IsTopOrderEmbedding f) : X →Co Y :=
  ⟨⟨f, hf.monotone⟩, hf.continuous⟩

@[simp, grind =] lemma toContinuousOrderHom_apply (hf : IsTopOrderEmbedding f) (x : X) :
    hf.toContinuousOrderHom x = f x := rfl

theorem id : IsTopOrderEmbedding (_root_.id : X → X) := ⟨IsEmbedding.id, fun _ _ ↦ Iff.rfl⟩

theorem comp (hg : IsTopOrderEmbedding g) (hf : IsTopOrderEmbedding f) :
    IsTopOrderEmbedding (g ∘ f) :=
  ⟨hg.isEmbedding.comp hf.isEmbedding, fun _ _ ↦ hf.le_iff.trans hg.le_iff⟩

theorem orderClosedTopology [OrderClosedTopology Y] (hf : IsTopOrderEmbedding f) :
    OrderClosedTopology X :=
  isEmbedding_orderClosedTopology hf.isEmbedding fun _ _ ↦ hf.map_le_iff

theorem priestleySpace [PriestleySpace Y] (hf : IsTopOrderEmbedding f) :
    PriestleySpace X :=
  isEmbedding_priestleySpace hf.isEmbedding fun _ _ ↦ hf.map_le_iff

theorem isOrderZeroDimensional [IsOrderZeroDimensional Y] (hf : IsTopOrderEmbedding f) :
    IsOrderZeroDimensional X :=
  IsOrderZeroDimensional.of_isEmbedding hf.isEmbedding fun _ _ ↦ hf.le_iff

end IsTopOrderEmbedding

/-- Every order-homeomorphism `X ≃ₑ Y` is a topological order-embedding. -/
theorem isTopOrderEmbedding_esakiaIso {X Y : Type*} [Preorder X] [TopologicalSpace X]
    [Preorder Y] [TopologicalSpace Y] (e : X ≃ₑ Y) : IsTopOrderEmbedding e :=
  ⟨e.toHomeomorph.isEmbedding, fun _ _ ↦ e.map_le_map_iff.symm⟩

/-- On any partially ordered order-zero-dimensional space `X`, the spatial evaluation map
`evalPriestleySpectrum : X → PriestleySpectrum (ClopenUpperSet X)` is a topological
order-embedding. -/
theorem IsOrderZeroDimensional.isTopOrderEmbedding_evalPriestleySpectrum {X : Type*}
    [PartialOrder X] [TopologicalSpace X] [IsOrderZeroDimensional X] :
    IsTopOrderEmbedding (evalPriestleySpectrum (X := X)) := by
  refine ⟨⟨⟨le_antisymm continuous_evalPriestleySpectrum.le_induced
    (TopologicalSpace.le_def.mpr fun W hW ↦ ?_)⟩,
    evalPriestleySpectrum_injective⟩, fun _ _ ↦ evalPriestleySpectrum_le_iff.symm⟩
  rw [isOpen_induced_iff]
  have hcov : ∀ x ∈ W, ∃ U V : ClopenUpperSet X,
      x ∈ (U : Set X) \ V ∧ (U : Set X) \ V ⊆ W :=
    fun _ hx ↦ IsOrderZeroDimensional.exists_clopenUpperSet_sdiff_of_isOpen hW hx
  choose U V hxUV hUVW using fun p : W ↦ hcov p.1 p.2
  refine ⟨⋃ p : W, PriestleySpectrum.basicOpen (U p) \ PriestleySpectrum.basicOpen (V p),
    isOpen_iUnion fun p ↦ ((PriestleySpectrum.isClopen_basicOpen (U p)).diff
      (PriestleySpectrum.isClopen_basicOpen (V p))).isOpen, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_sdiff,
    PriestleySpectrum.mem_basicOpen_iff, mem_evalPriestleySpectrum_iff]
  exact ⟨fun ⟨p, hx⟩ ↦ hUVW p hx, fun hxW ↦ ⟨⟨x, hxW⟩, hxUV ⟨x, hxW⟩⟩⟩

/-- A map `e : X → Y` between partially ordered topological spaces is an *order-compactification*
of `X` if `Y` is a Nachbin space, `e` is a topological order-embedding, and `DenseRange e`. -/
@[expose] def IsOrderCompactification {X Y : Type*} [PartialOrder X] [TopologicalSpace X]
    [PartialOrder Y] [TopologicalSpace Y] (e : X → Y) : Prop :=
  CompactSpace Y ∧ OrderClosedTopology Y ∧ IsTopOrderEmbedding e ∧ DenseRange e

lemma isOrderCompactification_def {X Y : Type*} [PartialOrder X] [TopologicalSpace X]
    [PartialOrder Y] [TopologicalSpace Y] (e : X → Y) :
    IsOrderCompactification e =
      (CompactSpace Y ∧ OrderClosedTopology Y ∧ IsTopOrderEmbedding e ∧ DenseRange e) := rfl

@[simp, grind =] theorem isOrderCompactification_iff {X Y : Type*} [PartialOrder X]
    [TopologicalSpace X] [PartialOrder Y] [TopologicalSpace Y] {e : X → Y} :
    IsOrderCompactification e ↔
      CompactSpace Y ∧ OrderClosedTopology Y ∧ IsTopOrderEmbedding e ∧ DenseRange e := Iff.rfl

namespace IsOrderCompactification

variable {X Y : Type*} [PartialOrder X] [TopologicalSpace X]
  [PartialOrder Y] [TopologicalSpace Y] {e : X → Y}

protected theorem compactSpace (he : IsOrderCompactification e) : CompactSpace Y := he.1
protected theorem orderClosedTopology (he : IsOrderCompactification e) : OrderClosedTopology Y :=
  he.2.1
protected theorem isNachbinSpace (he : IsOrderCompactification e) : IsNachbinSpace Y :=
  ⟨he.1, he.2.1⟩
protected theorem t2Space (he : IsOrderCompactification e) : T2Space Y := by
  have := he.orderClosedTopology; infer_instance
protected theorem isTopOrderEmbedding (he : IsOrderCompactification e) : IsTopOrderEmbedding e :=
  he.2.2.1
protected theorem denseRange (he : IsOrderCompactification e) : DenseRange e := he.2.2.2

end IsOrderCompactification

/-- An order-compactification `e : X → Y` is an *N-order-compactification* if
`{p : Y × Y | p.1 ≤ p.2}` equals `closure (Prod.map e e '' {p : X × X | p.1 ≤ p.2})`. -/
@[expose] def IsNOrderCompactification {X Y : Type*} [PartialOrder X] [TopologicalSpace X]
    [PartialOrder Y] [TopologicalSpace Y] (e : X → Y) : Prop :=
  IsOrderCompactification e ∧
    {p : Y × Y | p.1 ≤ p.2} = closure (Prod.map e e '' {p : X × X | p.1 ≤ p.2})

lemma isNOrderCompactification_def {X Y : Type*} [PartialOrder X] [TopologicalSpace X]
    [PartialOrder Y] [TopologicalSpace Y] (e : X → Y) :
    IsNOrderCompactification e =
      (IsOrderCompactification e ∧
        {p : Y × Y | p.1 ≤ p.2} = closure (Prod.map e e '' {p : X × X | p.1 ≤ p.2})) := rfl

@[simp, grind =] theorem isNOrderCompactification_iff {X Y : Type*} [PartialOrder X]
    [TopologicalSpace X] [PartialOrder Y] [TopologicalSpace Y] {e : X → Y} :
    IsNOrderCompactification e ↔
      IsOrderCompactification e ∧
        {p : Y × Y | p.1 ≤ p.2} = closure (Prod.map e e '' {p : X × X | p.1 ≤ p.2}) := Iff.rfl

/-- Since `Y` is order-closed, an order-compactification `e : X → Y` is an N-order-compactification
if and only if `{p : Y × Y | p.1 ≤ p.2} ⊆ closure (Prod.map e e '' {p : X × X | p.1 ≤ p.2})`. -/
theorem isNOrderCompactification_iff_subset_closure {X Y : Type*} [PartialOrder X]
    [TopologicalSpace X] [PartialOrder Y] [TopologicalSpace Y] {e : X → Y} :
    IsNOrderCompactification e ↔
      IsOrderCompactification e ∧
        {p : Y × Y | p.1 ≤ p.2} ⊆ closure (Prod.map e e '' {p : X × X | p.1 ≤ p.2}) := by
  refine ⟨fun ⟨he, heq⟩ ↦ ⟨he, heq.le⟩, fun ⟨he, hsub⟩ ↦ ⟨he, Set.Subset.antisymm hsub ?_⟩⟩
  have : OrderClosedTopology Y := he.orderClosedTopology
  refine isClosed_le_prod.closure_subset_iff.mpr ?_
  rintro _ ⟨⟨x₁, x₂⟩, hx, rfl⟩; exact he.isTopOrderEmbedding.monotone hx

/-- Bundled same-universe order-compactification $(Y, e)$ of `X : Type u`. -/
structure OrderCompactification (X : Type u) [PartialOrder X] [TopologicalSpace X] :
    Type (u + 1) where
  /-- The underlying compact order-closed carrier space $Y$. -/
  carrier : Type u
  /-- Partial order on `carrier`. -/
  [partialOrder : PartialOrder carrier]
  /-- Topology on `carrier`. -/
  [topSpace : TopologicalSpace carrier]
  [compactSpace : CompactSpace carrier]
  [orderClosed : OrderClosedTopology carrier]
  /-- The dense topological order-embedding $e : X \to Y$. -/
  emb : X → carrier
  /-- Proof that `emb` is a topological order-embedding. -/
  isTopOrderEmbedding_emb : IsTopOrderEmbedding emb
  /-- Proof that `emb` has dense range in `carrier`. -/
  denseRange_emb : DenseRange emb

namespace OrderCompactification

section Core

variable {X : Type u} [PartialOrder X] [TopologicalSpace X]

/-- Coercion of a bundled order-compactification to its carrier space. -/
instance instCoeSort : CoeSort (OrderCompactification X) (Type u) :=
  ⟨OrderCompactification.carrier⟩

attribute [coe] OrderCompactification.carrier

/-- Partial order on the carrier space of an `OrderCompactification X`. -/
instance instPartialOrderCarrier (C : OrderCompactification X) : PartialOrder C.carrier :=
  C.partialOrder

/-- Topology on the carrier space of an `OrderCompactification X`. -/
instance instTopologicalSpaceCarrier (C : OrderCompactification X) : TopologicalSpace C.carrier :=
  C.topSpace

/-- Compactness of the carrier space of an `OrderCompactification X`. -/
instance instCompactSpaceCarrier (C : OrderCompactification X) : CompactSpace C.carrier :=
  C.compactSpace

/-- Order-closedness of the carrier space of an `OrderCompactification X`. -/
instance instOrderClosedTopologyCarrier (C : OrderCompactification X) :
    OrderClosedTopology C.carrier :=
  C.orderClosed

/-- Every bundled `OrderCompactification X` satisfies `IsOrderCompactification` on its embedding. -/
theorem isOrderCompactification_emb (C : OrderCompactification X) :
    IsOrderCompactification C.emb :=
  ⟨C.compactSpace, C.orderClosed, C.isTopOrderEmbedding_emb, C.denseRange_emb⟩

/-- The compactification embedding bundled as a continuous monotone map `X →Co C`. -/
@[expose] def embContinuousOrderHom (C : OrderCompactification X) : X →Co C :=
  C.isTopOrderEmbedding_emb.toContinuousOrderHom

@[simp, grind =] lemma embContinuousOrderHom_apply (C : OrderCompactification X) (x : X) :
    C.embContinuousOrderHom x = C.emb x := rfl

/-- A morphism `C₂.Hom C₁` of order-compactifications of `X` (`f ∘ C₂.emb = C₁.emb`). -/
structure Hom (C₂ C₁ : OrderCompactification X) where
  /-- The underlying continuous order-preserving map `C₂ →Co C₁`. -/
  toContinuousOrderHom : C₂ →Co C₁
  /-- Commutation with the compactification embeddings: `f ∘ C₂.emb = C₁.emb`. -/
  comp_emb' : toContinuousOrderHom ∘ C₂.emb = C₁.emb

namespace Hom

/-- Coercion of a morphism of order-compactifications to a function. -/
instance instFunLike {C₂ C₁ : OrderCompactification X} : FunLike (C₂.Hom C₁) C₂ C₁ where
  coe f := f.toContinuousOrderHom
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- Morphisms of order-compactifications are continuous and order-preserving. -/
instance instContinuousOrderHomClass {C₂ C₁ : OrderCompactification X} :
    ContinuousOrderHomClass (C₂.Hom C₁) C₂ C₁ where
  map_monotone f := f.toContinuousOrderHom.monotone'
  map_continuous f := f.toContinuousOrderHom.continuous_toFun

@[ext] theorem ext {C₂ C₁ : OrderCompactification X} {f g : C₂.Hom C₁}
    (h : ∀ y : C₂, f y = g y) : f = g := DFunLike.ext f g h

@[simp, grind =] lemma coe_toContinuousOrderHom {C₂ C₁ : OrderCompactification X}
    (f : C₂.Hom C₁) : (f.toContinuousOrderHom : C₂ → C₁) = f := rfl

/-- Construct a morphism of order-compactifications from pointwise commutation on `X`. -/
@[expose] def mkOfMapEmb {C₂ C₁ : OrderCompactification X} (f : C₂ →Co C₁)
    (hf : ∀ x : X, f (C₂.emb x) = C₁.emb x) : C₂.Hom C₁ := ⟨f, funext hf⟩

@[simp, grind =] lemma mkOfMapEmb_apply {C₂ C₁ : OrderCompactification X} (f : C₂ →Co C₁)
    (hf : ∀ x : X, f (C₂.emb x) = C₁.emb x) (y : C₂) : mkOfMapEmb f hf y = f y := rfl

@[simp, grind =] theorem map_emb {C₂ C₁ : OrderCompactification X} (f : C₂.Hom C₁) (x : X) :
    f (C₂.emb x) = C₁.emb x := congrFun f.comp_emb' x

/-- Identity morphism on an order-compactification. -/
@[expose] def id (C : OrderCompactification X) : C.Hom C :=
  mkOfMapEmb (ContinuousOrderHom.id C) fun _ ↦ rfl

@[simp, grind =] lemma id_apply (C : OrderCompactification X) (y : C) : Hom.id C y = y := rfl

/-- Composition of morphisms of order-compactifications. -/
@[expose] def comp {C₃ C₂ C₁ : OrderCompactification X} (g : C₂.Hom C₁) (f : C₃.Hom C₂) :
    C₃.Hom C₁ :=
  mkOfMapEmb (g.toContinuousOrderHom.comp f.toContinuousOrderHom) fun x ↦ by
    change g (f (C₃.emb x)) = C₁.emb x; rw [f.map_emb, g.map_emb]

@[simp, grind =] lemma comp_apply {C₃ C₂ C₁ : OrderCompactification X}
    (g : C₂.Hom C₁) (f : C₃.Hom C₂) (y : C₃) : g.comp f y = g (f y) := rfl

/-- At most one morphism exists between any two order-compactifications of `X`. -/
instance instSubsingleton (C₂ C₁ : OrderCompactification X) : Subsingleton (C₂.Hom C₁) where
  allEq f g := ext fun y ↦ congrFun (Continuous.ext_on C₂.denseRange_emb (map_continuous f)
    (map_continuous g) (by rintro _ ⟨x, rfl⟩; rw [f.map_emb, g.map_emb])) y

/-- Every morphism of order-compactifications is surjective. -/
theorem surjective {C₂ C₁ : OrderCompactification X} (f : C₂.Hom C₁) :
    Function.Surjective f := by
  rw [← Set.range_eq_univ]
  have hclosed : IsClosed (Set.range f) := (isCompact_range (map_continuous f)).isClosed
  have hsub : Set.range C₁.emb ⊆ Set.range f := by rintro _ ⟨x, rfl⟩; exact ⟨C₂.emb x, f.map_emb x⟩
  exact Set.eq_univ_of_univ_subset <|
    C₁.denseRange_emb.closure_eq ▸ (closure_minimal hsub hclosed)

end Hom

/-- An equivalence of order-compactifications of `X` (`e ∘ C₁.emb = C₂.emb`). -/
structure Equiv (C₁ C₂ : OrderCompactification X) where
  /-- The underlying order-homeomorphism `C₁ ≃ₑ C₂`. -/
  toEsakiaIso : C₁ ≃ₑ C₂
  /-- Commutation with the compactification embeddings: `e ∘ C₁.emb = C₂.emb`. -/
  comp_emb' : toEsakiaIso ∘ C₁.emb = C₂.emb

namespace Equiv

/-- Coercion of an equivalence of order-compactifications to a bijection. -/
instance instEquivLike {C₁ C₂ : OrderCompactification X} : EquivLike (C₁.Equiv C₂) C₁ C₂ where
  coe e := e.toEsakiaIso; inv e := e.toEsakiaIso.symm
  left_inv e := e.toEsakiaIso.left_inv; right_inv e := e.toEsakiaIso.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact EsakiaIso.ext (congrFun h₁)

/-- Equivalences of order-compactifications are order-isomorphisms. -/
instance instOrderIsoClass {C₁ C₂ : OrderCompactification X} :
    OrderIsoClass (C₁.Equiv C₂) C₁ C₂ where
  map_le_map_iff e _ _ := e.toEsakiaIso.map_le_map_iff

@[ext] theorem ext {C₁ C₂ : OrderCompactification X} {e₁ e₂ : C₁.Equiv C₂}
    (h : ∀ y : C₁, e₁ y = e₂ y) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

@[simp, grind =] lemma coe_toEsakiaIso {C₁ C₂ : OrderCompactification X} (e : C₁.Equiv C₂) :
    (e.toEsakiaIso : C₁ → C₂) = e := rfl

/-- Construct an equivalence of order-compactifications from pointwise commutation on `X`. -/
@[expose] def mkOfMapEmb {C₁ C₂ : OrderCompactification X} (e : C₁ ≃ₑ C₂)
    (he : ∀ x : X, e (C₁.emb x) = C₂.emb x) : C₁.Equiv C₂ := ⟨e, funext he⟩

@[simp, grind =] lemma mkOfMapEmb_apply {C₁ C₂ : OrderCompactification X} (e : C₁ ≃ₑ C₂)
    (he : ∀ x : X, e (C₁.emb x) = C₂.emb x) (y : C₁) : mkOfMapEmb e he y = e y := rfl

@[simp, grind =] theorem map_emb {C₁ C₂ : OrderCompactification X} (e : C₁.Equiv C₂) (x : X) :
    e (C₁.emb x) = C₂.emb x := congrFun e.comp_emb' x

/-- Reflexive equivalence of an order-compactification with itself. -/
@[expose] def refl (C : OrderCompactification X) : C.Equiv C :=
  mkOfMapEmb (EsakiaIso.refl C) fun _ ↦ rfl

@[simp, grind =] lemma refl_apply (C : OrderCompactification X) (y : C) :
    Equiv.refl C y = y := rfl

/-- Symmetric inverse of an equivalence of order-compactifications. -/
@[expose] def symm {C₁ C₂ : OrderCompactification X} (e : C₁.Equiv C₂) : C₂.Equiv C₁ :=
  mkOfMapEmb e.toEsakiaIso.symm fun x ↦ by
    rw [← e.map_emb x]; exact e.toEsakiaIso.symm_apply_apply (C₁.emb x)

@[simp, grind =] lemma symm_apply_apply {C₁ C₂ : OrderCompactification X} (e : C₁.Equiv C₂)
    (y : C₁) : e.symm (e y) = y := e.toEsakiaIso.symm_apply_apply y

@[simp, grind =] lemma apply_symm_apply {C₁ C₂ : OrderCompactification X} (e : C₁.Equiv C₂)
    (y : C₂) : e (e.symm y) = y := e.toEsakiaIso.apply_symm_apply y

/-- Transitive composition of equivalences of order-compactifications. -/
@[expose] def trans {C₁ C₂ C₃ : OrderCompactification X} (e₁ : C₁.Equiv C₂) (e₂ : C₂.Equiv C₃) :
    C₁.Equiv C₃ :=
  mkOfMapEmb (e₁.toEsakiaIso.trans e₂.toEsakiaIso) fun x ↦ by
    change e₂ (e₁ (C₁.emb x)) = C₃.emb x; rw [e₁.map_emb, e₂.map_emb]

@[simp, grind =] lemma trans_apply {C₁ C₂ C₃ : OrderCompactification X}
    (e₁ : C₁.Equiv C₂) (e₂ : C₂.Equiv C₃) (y : C₁) : e₁.trans e₂ y = e₂ (e₁ y) := rfl

/-- Forgetful conversion of an equivalence of order-compactifications into a morphism. -/
@[expose] def toHom {C₁ C₂ : OrderCompactification X} (e : C₁.Equiv C₂) : C₁.Hom C₂ :=
  Hom.mkOfMapEmb e.toEsakiaIso.toEsakiaHom.toContinuousOrderHom e.map_emb

@[simp, grind =] lemma toHom_apply {C₁ C₂ : OrderCompactification X} (e : C₁.Equiv C₂) (y : C₁) :
    e.toHom y = e y := rfl

/-- At most one equivalence exists between any two order-compactifications of `X`. -/
instance instSubsingleton (C₁ C₂ : OrderCompactification X) : Subsingleton (C₁.Equiv C₂) where
  allEq e₁ e₂ := ext fun y ↦ DFunLike.congr_fun (Subsingleton.elim e₁.toHom e₂.toHom) y

end Equiv

/-- The natural preorder $(Y_1, e_1) \preceq (Y_2, e_2)$ on order-compactifications of `X`. -/
instance instPreorder : Preorder (OrderCompactification X) where
  le C₁ C₂ := Nonempty (C₂.Hom C₁)
  le_refl C := ⟨Hom.id C⟩
  le_trans _ _ _ := fun ⟨f⟩ ⟨g⟩ ↦ ⟨f.comp g⟩

@[grind =] theorem le_iff_nonempty_hom {C₁ C₂ : OrderCompactification X} :
    C₁ ≤ C₂ ↔ Nonempty (C₂.Hom C₁) := Iff.rfl

theorem le_iff_exists_continuousOrderHom {C₁ C₂ : OrderCompactification X} :
    C₁ ≤ C₂ ↔ ∃ f : C₂ →Co C₁, ∀ x : X, f (C₂.emb x) = C₁.emb x :=
  ⟨fun ⟨f⟩ ↦ ⟨f.toContinuousOrderHom, f.map_emb⟩, fun ⟨f, hf⟩ ↦ ⟨Hom.mkOfMapEmb f hf⟩⟩

/-- Promote mutually inverse morphisms of order-compactifications to an equivalence. -/
@[expose] def Equiv.ofHomPair {C₁ C₂ : OrderCompactification X} (f : C₁.Hom C₂) (g : C₂.Hom C₁) :
    C₁.Equiv C₂ :=
  Equiv.mkOfMapEmb
    { toFun := f, invFun := g
      left_inv := fun y ↦ DFunLike.congr_fun (Subsingleton.elim (g.comp f) (Hom.id C₁)) y
      right_inv := fun z ↦ DFunLike.congr_fun (Subsingleton.elim (f.comp g) (Hom.id C₂)) z
      map_rel_iff' := fun {a b} ↦
        ⟨fun h ↦ by
          have ha : g (f a) = a := DFunLike.congr_fun (Subsingleton.elim (g.comp f) (Hom.id C₁)) a
          have hb : g (f b) = b := DFunLike.congr_fun (Subsingleton.elim (g.comp f) (Hom.id C₁)) b
          exact ha ▸ hb ▸ OrderHomClass.mono g h,
         fun h ↦ OrderHomClass.mono f h⟩
      continuous_toFun := map_continuous f, continuous_invFun := map_continuous g }
    f.map_emb

@[simp, grind =] lemma Equiv.ofHomPair_apply {C₁ C₂ : OrderCompactification X}
    (f : C₁.Hom C₂) (g : C₂.Hom C₁) (y : C₁) : Equiv.ofHomPair f g y = f y := rfl

/-- Mutual dominance `C₁ ≤ C₂ ∧ C₂ ≤ C₁` holds if and only if `C₁` and `C₂` are equivalent
order-compactifications of `X`. -/
theorem le_antisymm_iff_nonempty_equiv {C₁ C₂ : OrderCompactification X} :
    (C₁ ≤ C₂ ∧ C₂ ≤ C₁) ↔ Nonempty (C₁.Equiv C₂) :=
  ⟨fun ⟨⟨g⟩, ⟨f⟩⟩ ↦ ⟨Equiv.ofHomPair f g⟩, fun ⟨e⟩ ↦ ⟨⟨e.symm.toHom⟩, ⟨e.toHom⟩⟩⟩

end Core

/-- Canonical Priestley order-compactification $\eta_0 X = \mathsf{Spec}(\mathsf{ClopUp}(X))$ of an
order-zero-dimensional partially ordered space `X`. -/
@[expose] noncomputable def banaschewskiPriestley (X : Type u) [PartialOrder X] [TopologicalSpace X]
    [IsOrderZeroDimensional X] : OrderCompactification X where
  carrier := PriestleySpectrum (ClopenUpperSet X)
  emb := evalPriestleySpectrum
  isTopOrderEmbedding_emb := IsOrderZeroDimensional.isTopOrderEmbedding_evalPriestleySpectrum
  denseRange_emb := denseRange_evalPriestleySpectrum

@[simp, grind =] lemma carrier_banaschewskiPriestley (X : Type u) [PartialOrder X]
    [TopologicalSpace X] [IsOrderZeroDimensional X] :
    (banaschewskiPriestley X).carrier = PriestleySpectrum (ClopenUpperSet X) := rfl

@[simp, grind =] lemma banaschewskiPriestley_emb_apply (X : Type u) [PartialOrder X]
    [TopologicalSpace X] [IsOrderZeroDimensional X] (x : X) :
    (banaschewskiPriestley X).emb x = evalPriestleySpectrum x := rfl

end OrderCompactification

/-- The poset $\mathcal{K}(X)$ of equivalence classes of order-compactifications of `X`. -/
@[expose] def OrderCompactificationClass (X : Type u) [PartialOrder X] [TopologicalSpace X] :
    Type (u + 1) :=
  Antisymmetrization (OrderCompactification X) (· ≤ ·)

namespace OrderCompactificationClass

variable {X : Type u} [PartialOrder X] [TopologicalSpace X]

/-- Induced partial order on equivalence classes of order-compactifications of `X`. -/
instance instPartialOrder : PartialOrder (OrderCompactificationClass X) :=
  instPartialOrderAntisymmetrization

/-- Equivalence class in $\mathcal{K}(X)$ represented by an order-compactification `C`. -/
@[expose] def mk (C : OrderCompactification X) : OrderCompactificationClass X :=
  toAntisymmetrization (· ≤ ·) C

/-- Chosen representative order-compactification of an equivalence class in $\mathcal{K}(X)$. -/
@[expose] noncomputable def out (c : OrderCompactificationClass X) : OrderCompactification X :=
  ofAntisymmetrization (· ≤ ·) c

/-- Induction principle on `OrderCompactificationClass X`. -/
theorem ind {motive : OrderCompactificationClass X → Prop}
    (mk : ∀ C : OrderCompactification X, motive (mk C)) (c : OrderCompactificationClass X) :
    motive c := Quotient.inductionOn' c mk

@[simp, grind =] theorem mk_out (c : OrderCompactificationClass X) : mk c.out = c :=
  toAntisymmetrization_ofAntisymmetrization (· ≤ ·) c

@[simp, grind =] theorem mk_le_mk_iff {C₁ C₂ : OrderCompactification X} :
    mk C₁ ≤ mk C₂ ↔ C₁ ≤ C₂ := Iff.rfl

@[simp, grind =] theorem out_le_out_iff {c₁ c₂ : OrderCompactificationClass X} :
    c₁.out ≤ c₂.out ↔ c₁ ≤ c₂ := ofAntisymmetrization_le_ofAntisymmetrization_iff

@[simp, grind =] theorem mk_eq_mk_iff {C₁ C₂ : OrderCompactification X} :
    mk C₁ = mk C₂ ↔ Nonempty (C₁.Equiv C₂) :=
  (toAntisymmetrization_eq (· ≤ ·) C₁ C₂).trans OrderCompactification.le_antisymm_iff_nonempty_equiv

end OrderCompactificationClass

end OrderEmbeddingsAndCompactifications

end Papers.arxiv_2512_22042
