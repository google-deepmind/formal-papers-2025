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

public import PaperLib.Topology.ApproachSpace.ConvergenceApproach
public import PaperLib.Topology.ApproachSpace.Pointfree
public import Papers.arxiv_2506_10951.PointfreeConvergenceCat


/-!
# General Contravariant Embeddings `V^{(-)}` (Proposition 26)

This module formalizes Proposition 26 (`prop:Vfunctor`, `eq:limlambda`) from Section 3.1 of
Frédéric Mynard, *"On (pre)-approach spaces within convergence approach spaces"*
(`arXiv:2506.10951v1`) for an arbitrary `V^{(-)}`-compatible category `C` of complete lattices
and a `C`-object `V` with `card V ≥ 2` (`Nontrivial V`), together with the `[0, 1]` specialization
on `CapCat` and concrete witnesses for `Frm` and `CompleteLat`. All results are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

## Main declarations

- `Papers.arxiv_2506_10951.VCapSpace`,
  `Papers.arxiv_2506_10951.IsVContraction`,
  `Papers.arxiv_2506_10951.VContraction`,
  `Papers.arxiv_2506_10951.VCapCat`: `V`-valued convergence approach spaces and contractions.
- `Papers.arxiv_2506_10951.thetaV`,
  `Papers.arxiv_2506_10951.thetaV_injective`,
  `Papers.arxiv_2506_10951.thetaPreimageV`,
  `Papers.arxiv_2506_10951.thetaImageV`,
  `Papers.arxiv_2506_10951.thetaPreimageV_thetaImageV`: `V`-valued indicator bridge for
  `Nontrivial V` (`card V ≥ 2`).
- `Papers.arxiv_2506_10951.VCompatibleData`,
  `Papers.arxiv_2506_10951.generalPointfreeLimit`,
  `Papers.arxiv_2506_10951.isContinuous_powMap_of_isVContraction`,
  `Papers.arxiv_2506_10951.generalPointfreeFunctor`,
  `Papers.arxiv_2506_10951.generalPointfreeFunctor_faithful`,
  `Papers.arxiv_2506_10951.generalPointfreeLimit_injective`: general contravariant embedding
  `V^{(-)} : VCapCat V ⥤ (ConvergenceCat U)ᵒᵖ` (`prop:Vfunctor`, `eq:limlambda`).
- `Papers.arxiv_2506_10951.unitIntervalPointfreeFunctor`,
  `Papers.arxiv_2506_10951.unitIntervalPointfreeFunctor_faithful`,
  `Papers.arxiv_2506_10951.frmVCompatibleData`,
  `Papers.arxiv_2506_10951.completeLatVCompatibleData`,
  `Papers.arxiv_2506_10951.unitIntervalPointfreeFunctor_frm_lim`: `[0, 1]` specialization on
  `CapCat` and concrete `Frm`/`CompleteLat` witnesses.

## Source correspondence

- `APinCaprevisedApril25.tex` (`arXiv:2506.10951v1`), §3.1,
  lines 1280–1306: Proposition 26 (`prop:Vfunctor`, `eq:limlambda`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2506_10951

open Filter Topology Topology.ConvergenceApproachSpace Order CategoryTheory
open scoped Papers.arxiv_2506_10951

universe u v w w' t

section GeneralPointfreeFunctor

/-- A `V`-valued convergence approach space (`V`-Cap object) for a complete lattice `V`:
a map `limit : Filter X → X → V` satisfying `limit (pure x) x = ⊤` and antitonicity in the
filter argument (`APinCaprevisedApril25.tex`, Section 3.1). -/
structure VCapSpace (V : Type w) [CompleteLattice V] (X : Type t) where
  /-- Limit operator `λ : Filter X → X → V`. -/
  limit : Filter X → X → V
  /-- Centeredness at principal ultrafilters: `λ(pure x)(x) = ⊤`. -/
  pure_limit : ∀ x : X, limit (pure x) x = ⊤
  /-- Antitonicity in the filter argument: `F ≤ G → λ G ≤ λ F`. -/
  antitone_limit : Antitone limit

section VCapSpaceAPI

variable {V : Type w} [CompleteLattice V]

/-- Two `VCapSpace` structures on `X` coincide iff their `limit` maps agree. -/
@[ext]
lemma VCapSpace.ext {X : Type t} {S₁ S₂ : VCapSpace V X}
    (h : ∀ F : Filter X, S₁.limit F = S₂.limit F) : S₁ = S₂ := by
  cases S₁; cases S₂; congr; exact funext h

/-- The bottom filter `⊥` converges to `⊤` at every point. -/
lemma VCapSpace.limit_bot {X : Type t} (S : VCapSpace V X) (x : X) :
    S.limit (⊥ : Filter X) x = ⊤ :=
  top_unique ((S.pure_limit x).symm.le.trans (S.antitone_limit bot_le x))

/-- A function `f : X → Y` is a `V`-contraction from `S_X` to `S_Y` if
`S_X.limit F x ≤ S_Y.limit (Filter.map f F) (f x)` for all `F : Filter X` and `x : X`. -/
@[expose]
def IsVContraction {X : Type t} {Y : Type w'}
    (S_X : VCapSpace V X) (S_Y : VCapSpace V Y) (f : X → Y) : Prop :=
  ∀ (F : Filter X) (x : X), S_X.limit F x ≤ S_Y.limit (Filter.map f F) (f x)

/-- Unfolding characterization of `IsVContraction`. -/
lemma isVContraction_iff {X : Type t} {Y : Type w'}
    (S_X : VCapSpace V X) (S_Y : VCapSpace V Y) (f : X → Y) :
    IsVContraction S_X S_Y f ↔
      ∀ (F : Filter X) (x : X), S_X.limit F x ≤ S_Y.limit (Filter.map f F) (f x) := by rfl

/-- The identity map is a `V`-contraction. -/
lemma isVContraction_id {X : Type t} (S : VCapSpace V X) : IsVContraction S S id := fun F x ↦ by
  have h : S.limit (Filter.map id F) (id x) = S.limit F x := by
    rw [Filter.map_id, id_eq]
  exact h.ge

/-- Composition of `V`-contractions is a `V`-contraction. -/
lemma IsVContraction.comp {X : Type t} {Y : Type w'} {Z : Type u}
    {S_X : VCapSpace V X} {S_Y : VCapSpace V Y} {S_Z : VCapSpace V Z}
    {g : Y → Z} {f : X → Y}
    (hg : IsVContraction S_Y S_Z g) (hf : IsVContraction S_X S_Y f) :
    IsVContraction S_X S_Z (g ∘ f) := fun F x ↦ by
  rw [← Filter.map_map]; exact (hf F x).trans (hg (Filter.map f F) (f x))

end VCapSpaceAPI

/-- Bundled `V`-contraction between `VCapSpace` structures. -/
@[ext]
structure VContraction {V : Type w} [CompleteLattice V] {X : Type t} {Y : Type w'}
    (S_X : VCapSpace V X) (S_Y : VCapSpace V Y) where
  /-- Underlying function. -/
  toFun : X → Y
  /-- Contractivity proof. -/
  isVContraction_toFun : IsVContraction S_X S_Y toFun

/-- Function coercion of `VContraction S_X S_Y` to `X → Y`. -/
scoped instance instFunLikeVContraction {V : Type w} [CompleteLattice V] {X : Type t} {Y : Type w'}
    {S_X : VCapSpace V X} {S_Y : VCapSpace V Y} :
    FunLike (VContraction S_X S_Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

namespace VContraction

variable {V : Type w} [CompleteLattice V]

/-- Coercion of `VContraction.mk f hf` equals `f`. -/
@[simp]
lemma coe_mk {X : Type t} {Y : Type w'} {S_X : VCapSpace V X} {S_Y : VCapSpace V Y}
    (f : X → Y) (hf : IsVContraction S_X S_Y f) :
    ((⟨f, hf⟩ : VContraction S_X S_Y) : X → Y) = f := rfl

/-- Identity `V`-contraction on `S`. -/
@[expose]
def id {X : Type t} (S : VCapSpace V X) : VContraction S S where
  toFun := _root_.id
  isVContraction_toFun := isVContraction_id S

/-- Composition of `V`-contractions. -/
@[expose]
def comp {X : Type t} {Y : Type w'} {Z : Type u}
    {S_X : VCapSpace V X} {S_Y : VCapSpace V Y} {S_Z : VCapSpace V Z}
    (g : VContraction S_Y S_Z) (f : VContraction S_X S_Y) : VContraction S_X S_Z where
  toFun := g.toFun ∘ f.toFun
  isVContraction_toFun := g.isVContraction_toFun.comp f.isVContraction_toFun

/-- Evaluation of `VContraction.id`. -/
@[simp]
lemma id_apply {X : Type t} (S : VCapSpace V X) (x : X) : VContraction.id S x = x := rfl

/-- Evaluation of `VContraction.comp`. -/
@[simp]
lemma comp_apply {X : Type t} {Y : Type w'} {Z : Type u}
    {S_X : VCapSpace V X} {S_Y : VCapSpace V Y} {S_Z : VCapSpace V Z}
    (g : VContraction S_Y S_Z) (f : VContraction S_X S_Y) (x : X) :
    g.comp f x = g (f x) := rfl

end VContraction

/-- Bundled category `VCapCat V` of `V`-valued convergence approach spaces and `V`-contractions. -/
structure VCapCat.{t₁, w₁} (V : Type w₁) [CompleteLattice V] where
  /-- Underlying carrier type. -/
  carrier : Type t₁
  /-- `V`-valued convergence approach structure on `carrier`. -/
  str : VCapSpace V carrier

/-- Type coercion of a `VCapCat V` object to its carrier type. -/
scoped instance instCoeSortVCapCat {V : Type w} [CompleteLattice V] :
    CoeSort (VCapCat.{t, w} V) (Type t) :=
  ⟨VCapCat.carrier⟩

/-- Category instance on `VCapCat V`. -/
scoped instance instCategoryVCapCat {V : Type w} [CompleteLattice V] :
    Category.{t} (VCapCat.{t, w} V) where
  Hom X Y := VContraction X.str Y.str
  id X := VContraction.id X.str
  comp f g := VContraction.comp g f
  id_comp _ := by apply VContraction.ext; rfl
  comp_id _ := by apply VContraction.ext; rfl
  assoc _ _ _ := by apply VContraction.ext; rfl

/-- Concrete category instance on `VCapCat V`. -/
scoped instance instConcreteCategoryVCapCat {V : Type w} [CompleteLattice V] :
    ConcreteCategory (VCapCat.{t, w} V) (fun X Y ↦ VContraction X.str Y.str) where
  hom f := f
  ofHom f := f

namespace VCapCat

variable {V : Type w} [CompleteLattice V]

/-- Construct a `VCapCat V` object from a `VCapSpace V X`. -/
abbrev of {X : Type t} (S : VCapSpace V X) : VCapCat.{t, w} V := ⟨X, S⟩

/-- Extensionality for morphisms in `VCapCat V`. -/
@[ext]
lemma hom_ext {X Y : VCapCat.{t, w} V} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  VContraction.ext (funext h)

/-- Coercion of the identity morphism in `VCapCat V` is `id`. -/
@[simp]
lemma coe_id (X : VCapCat.{t, w} V) : ((𝟙 X : X ⟶ X) : X → X) = id := rfl

/-- Coercion of a composition in `VCapCat V` is `g ∘ f`. -/
@[simp]
lemma coe_comp {X Y Z : VCapCat.{t, w} V} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((f ≫ g : X ⟶ Z) : X → Z) = g ∘ f := rfl

end VCapCat

section ThetaVBridge

/-- In a complete lattice `V`, `⊥ ≠ ⊤` holds iff `V` is nontrivial (`card V ≥ 2`). -/
lemma bot_ne_top_iff_nontrivial (V : Type w) [CompleteLattice V] :
    (⊥ : V) ≠ ⊤ ↔ Nontrivial V :=
  ⟨fun h ↦ ⟨⟨⊥, ⊤, h⟩⟩, fun _ ↦ bot_ne_top⟩

/-- `Nontrivial V` holds iff `V` has at least two distinct elements (`card V ≥ 2`). -/
lemma nontrivial_iff_exists_ne (V : Type w) : Nontrivial V ↔ ∃ a b : V, a ≠ b :=
  nontrivial_iff

/-- `V`-valued indicator function `θ_A : X → V` taking `⊤` on `A` and `⊥` outside `A`. -/
@[expose]
noncomputable def thetaV (V : Type w) [CompleteLattice V] {X : Type t} (A : Set X) (x : X) :
    V := by
  classical
  exact if x ∈ A then ⊤ else ⊥

/-- Definitional unfolding of `thetaV`. -/
lemma thetaV_def (V : Type w) [CompleteLattice V] {X : Type t} (A : Set X) (x : X) :
    thetaV V A x = @ite V (x ∈ A) (Classical.propDecidable _) ⊤ ⊥ := rfl

/-- Evaluation of `thetaV` at a member of `A`. -/
@[simp, grind =]
lemma thetaV_apply_mem {V : Type w} [CompleteLattice V] {X : Type t}
    {A : Set X} {x : X} (hx : x ∈ A) : thetaV V A x = ⊤ := by
  classical
  exact (thetaV_def V A x).trans (ite_eq_left_iff.mpr fun h ↦ absurd hx h)

/-- Evaluation of `thetaV` outside `A`. -/
@[simp, grind =]
lemma thetaV_apply_notMem {V : Type w} [CompleteLattice V] {X : Type t}
    {A : Set X} {x : X} (hx : x ∉ A) : thetaV V A x = ⊥ := by
  classical
  exact (thetaV_def V A x).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hx)

/-- Indicator of the empty set is `⊥`. -/
@[simp]
lemma thetaV_empty (V : Type w) [CompleteLattice V] {X : Type t} :
    thetaV V (∅ : Set X) = ⊥ := by
  funext x; rw [thetaV_apply_notMem (Set.notMem_empty x), Pi.bot_apply]

/-- Indicator of `Set.univ` is `⊤`. -/
@[simp]
lemma thetaV_univ (V : Type w) [CompleteLattice V] {X : Type t} :
    thetaV V (Set.univ : Set X) = ⊤ := by
  funext x; rw [thetaV_apply_mem (Set.mem_univ x), Pi.top_apply]

/-- `thetaV` preserves binary intersections as pointwise infima. -/
lemma thetaV_inter (V : Type w) [CompleteLattice V] {X : Type t} (A B : Set X) :
    thetaV V (A ∩ B) = thetaV V A ⊓ thetaV V B := by
  funext x; by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha, hb]

/-- Monotonicity of `thetaV` in the set argument. -/
lemma thetaV_mono (V : Type w) [CompleteLattice V] {X : Type t} {A B : Set X} (h : A ⊆ B) :
    thetaV V A ≤ thetaV V B := fun x ↦ by
  by_cases hx : x ∈ A
  · rw [thetaV_apply_mem hx, thetaV_apply_mem (h hx)]
  · rw [thetaV_apply_notMem hx]; exact bot_le

/-- Order-embedding property of `thetaV` when `V` is nontrivial (`card V ≥ 2`). -/
@[simp]
lemma thetaV_le_thetaV_iff {V : Type w} [CompleteLattice V] [Nontrivial V] {X : Type t}
    {A B : Set X} : thetaV V A ≤ thetaV V B ↔ A ⊆ B := by
  refine ⟨fun h x hx ↦ ?_, thetaV_mono V⟩
  by_contra hnx
  have hle := h x
  rw [thetaV_apply_mem hx, thetaV_apply_notMem hnx] at hle
  exact not_le_of_gt (bot_lt_top : (⊥ : V) < ⊤) hle

/-- Equality criterion for `thetaV` when `V` is nontrivial. -/
@[simp]
lemma thetaV_inj {V : Type w} [CompleteLattice V] [Nontrivial V] {X : Type t}
    {A B : Set X} : thetaV V A = thetaV V B ↔ A = B := by
  rw [le_antisymm_iff, Set.Subset.antisymm_iff, thetaV_le_thetaV_iff, thetaV_le_thetaV_iff]

/-- Injectivity of `thetaV V : Set X → X → V` when `V` is nontrivial (`card V ≥ 2`). -/
lemma thetaV_injective (V : Type w) [CompleteLattice V] [Nontrivial V] (X : Type t) :
    Function.Injective (@thetaV V _ X) := fun _ _ h ↦ thetaV_inj.mp h

variable {V : Type w} [CompleteLattice V] {X : Type t}

/-- Set-theoretic filter `θ⁻(G) = {A ⊆ X | θ_A ∈ G}` induced by a proper order filter `G` on
`X → V`. -/
@[expose]
def thetaPreimageV (G : Order.ProperPFilter (X → V)) : Filter X where
  sets := {A : Set X | thetaV V A ∈ G}
  univ_sets := by change thetaV V Set.univ ∈ G; rw [thetaV_univ]; exact G.top_mem
  sets_of_superset {_ _} hA hAB := G.mem_of_le (thetaV_mono V hAB) hA
  inter_sets {_ _} hA hB := by
    change thetaV V (_ ∩ _) ∈ G; rw [thetaV_inter]; exact G.inf_mem hA hB

/-- Definitional unfolding of `thetaPreimageV`. -/
lemma thetaPreimageV_def (G : Order.ProperPFilter (X → V)) :
    (thetaPreimageV G).sets = {A : Set X | thetaV V A ∈ G} := rfl

/-- Membership characterization for `thetaPreimageV`. -/
@[simp, grind =]
lemma mem_thetaPreimageV_iff {G : Order.ProperPFilter (X → V)} {A : Set X} :
    A ∈ thetaPreimageV G ↔ thetaV V A ∈ G := Iff.rfl

/-- Every `thetaPreimageV G` is a proper (`NeBot`) filter on `X`. -/
scoped instance instNeBotThetaPreimageV (G : Order.ProperPFilter (X → V)) :
    (thetaPreimageV G).NeBot := by
  refine Filter.neBot_iff.mpr fun h ↦ G.bot_notMem ?_
  rw [← thetaV_empty V]; change (∅ : Set X) ∈ thetaPreimageV G; rw [h]; trivial

/-- `thetaPreimageV` reverses order on proper filters. -/
lemma thetaPreimageV_anti {G₁ G₂ : Order.ProperPFilter (X → V)} (h : G₁ ≤ G₂) :
    thetaPreimageV G₂ ≤ thetaPreimageV G₁ := fun _ hA ↦ h hA

variable [Nontrivial V]

/-- Proper order filter `θ[F] = {h : X → V | {x | h x = ⊤} ∈ F}` on `X → V` generated by
`{θ_A | A ∈ F}` for a `NeBot` filter `F : Filter X`. -/
@[expose]
def thetaImageV (F : Filter X) [F.NeBot] : Order.ProperPFilter (X → V) where
  toPFilter :=
    { dual :=
        { carrier := {h : (X → V)ᵒᵈ | {x : X | OrderDual.ofDual h x = ⊤} ∈ F}
          lower' := fun _ _ hfg hf ↦ Filter.mem_of_superset hf fun x hx ↦
            top_unique (hx.symm.le.trans (hfg x))
          nonempty' := ⟨OrderDual.toDual ⊤, by
            have huniv : {x : X | (⊤ : X → V) x = ⊤} = Set.univ := by
              ext x; exact iff_true_intro rfl
            change {x : X | (⊤ : X → V) x = ⊤} ∈ F; rw [huniv]; exact Filter.univ_mem⟩
          directed' := fun f hf g hg ↦
            ⟨OrderDual.toDual (OrderDual.ofDual f ⊓ OrderDual.ofDual g), by
              have hinter : {x : X | (OrderDual.ofDual f ⊓ OrderDual.ofDual g) x = ⊤} =
                  {x : X | OrderDual.ofDual f x = ⊤} ∩
                    {x : X | OrderDual.ofDual g x = ⊤} := by
                ext x
                simp only [Set.mem_ofPred_eq, Pi.inf_apply, Set.mem_inter_iff]
                exact inf_eq_top_iff
              change {x : X | (OrderDual.ofDual f ⊓ OrderDual.ofDual g) x = ⊤} ∈ F
              rw [hinter]; exact Filter.inter_mem hf hg, le_sup_left, le_sup_right⟩ } }
  bot_notMem' h := by
    have hempty : {x : X | (⊥ : X → V) x = ⊤} = ∅ := by
      ext x; change (⊥ : V) = ⊤ ↔ False; exact iff_of_false bot_ne_top id
    change {x : X | (⊥ : X → V) x = ⊤} ∈ F at h
    rw [hempty] at h; exact ‹F.NeBot›.ne (Filter.empty_mem_iff_bot.mp h)

/-- Definitional unfolding of `thetaImageV`. -/
lemma thetaImageV_def (F : Filter X) [F.NeBot] :
    (thetaImageV (V := V) F : Set (X → V)) = {h : X → V | {x | h x = ⊤} ∈ F} := rfl

/-- Membership characterization for `thetaImageV`. -/
@[simp, grind =]
lemma mem_thetaImageV_iff {F : Filter X} [F.NeBot] {h : X → V} :
    h ∈ thetaImageV (V := V) F ↔ {x : X | h x = ⊤} ∈ F := Iff.rfl

/-- `thetaImageV` reverses order on `NeBot` filters. -/
lemma thetaImageV_anti {F₁ F₂ : Filter X} [F₁.NeBot] [F₂.NeBot] (h : F₁ ≤ F₂) :
    thetaImageV (V := V) F₂ ≤ thetaImageV (V := V) F₁ := fun _ hf ↦ h hf

/-- `thetaPreimageV` is left inverse to `thetaImageV`. -/
@[simp]
lemma thetaPreimageV_thetaImageV (F : Filter X) [F.NeBot] :
    thetaPreimageV (thetaImageV (V := V) F) = F := by
  ext A
  rw [mem_thetaPreimageV_iff, mem_thetaImageV_iff]
  have heq : {x : X | thetaV V A x = ⊤} = A := by
    ext x
    change thetaV V A x = ⊤ ↔ x ∈ A
    by_cases hx : x ∈ A
    · rw [thetaV_apply_mem hx]; exact ⟨fun _ ↦ hx, fun _ ↦ rfl⟩
    · rw [thetaV_apply_notMem hx]; exact iff_of_false bot_ne_top hx
  rw [heq]

end ThetaVBridge

section MapProperPFilterAPI

variable {L₁ : Type*} {L₂ : Type*} [Preorder L₁] [OrderBot L₁] [Preorder L₂] [OrderBot L₂]

/-- Transport a proper order filter along an order isomorphism `e : L₁ ≃o L₂`. -/
@[expose]
def mapProperPFilter (e : L₁ ≃o L₂) (G : Order.ProperPFilter L₁) : Order.ProperPFilter L₂ where
  toPFilter :=
    { dual :=
        { carrier := {y : L₂ᵒᵈ | e.symm (OrderDual.ofDual y) ∈ G}
          lower' := fun _ _ h hy ↦ G.mem_of_le (e.symm.monotone h) hy
          nonempty' :=
            let ⟨a, ha⟩ := G.nonempty
            ⟨OrderDual.toDual (e a), by
              change e.symm (e a) ∈ G; rwa [e.symm_apply_apply]⟩
          directed' := fun x hx y hy ↦ by
            obtain ⟨c, hc, hcx, hcy⟩ := G.directed _ hx _ hy
            refine ⟨OrderDual.toDual (e c), ?_, ?_, ?_⟩
            · change e.symm (e c) ∈ G; rwa [e.symm_apply_apply]
            · change e c ≤ OrderDual.ofDual x
              exact (e.monotone hcx).trans_eq (e.apply_symm_apply _)
            · change e c ≤ OrderDual.ofDual y
              exact (e.monotone hcy).trans_eq (e.apply_symm_apply _) } }
  bot_notMem' h := by
    change e.symm ⊥ ∈ G at h
    have hle : e.symm (⊥ : L₂) ≤ ⊥ := by
      have h1 := e.symm.monotone (bot_le : (⊥ : L₂) ≤ e ⊥); rwa [e.symm_apply_apply] at h1
    exact G.bot_notMem (G.mem_of_le hle h)

/-- Membership characterization for `mapProperPFilter`. -/
@[simp, grind =]
lemma mem_mapProperPFilter_iff (e : L₁ ≃o L₂) (G : Order.ProperPFilter L₁) (y : L₂) :
    y ∈ mapProperPFilter e G ↔ e.symm y ∈ G := Iff.rfl

/-- Applying `mapProperPFilter e.symm` cancels `mapProperPFilter e`. -/
@[simp]
lemma mapProperPFilter_symm (e : L₁ ≃o L₂) (G : Order.ProperPFilter L₁) :
    mapProperPFilter e.symm (mapProperPFilter e G) = G := by
  ext x; simp

/-- Applying `mapProperPFilter e` cancels `mapProperPFilter e.symm`. -/
@[simp]
lemma mapProperPFilter_self (e : L₁ ≃o L₂) (G : Order.ProperPFilter L₂) :
    mapProperPFilter e (mapProperPFilter e.symm G) = G := by
  ext x; simp

/-- Monotonicity of `mapProperPFilter` in the filter argument. -/
lemma mapProperPFilter_mono (e : L₁ ≃o L₂) {G₁ G₂ : Order.ProperPFilter L₁} (h : G₁ ≤ G₂) :
    mapProperPFilter e G₁ ≤ mapProperPFilter e G₂ := by
  intro y hy; rw [mem_mapProperPFilter_iff] at hy ⊢; exact h hy

end MapProperPFilterAPI

/-- Compatibility data witnessing that `(C, U)` is `V^{(-)}`-compatible: each `X : Type t` has
a `C`-object `powObj X` with `U.obj (powObj X) ≃o (X → V)`, and each map `f : X → Y` induces a
`C`-morphism `powMap f : powObj Y ⟶ powObj X` realized by precomposition `h ↦ h ∘ f`
(`APinCaprevisedApril25.tex`, Section 3.1, Proposition 26). -/
structure VCompatibleData.{u₁, v₁, w₁', w₁, t₁} {C : Type u₁} [Category.{v₁} C]
    (U : C ⥤ BddLat.{w₁'}) (V : Type w₁) [CompleteLattice V] where
  /-- Power object `V^X` in `C`. -/
  powObj : Type t₁ → C
  /-- Pointwise order isomorphism `U.obj (powObj X) ≃o (X → V)`. -/
  powIso : ∀ X : Type t₁, U.obj (powObj X) ≃o (X → V)
  /-- Contravariant precomposition morphism `V^{(-)}(f) : powObj Y ⟶ powObj X`. -/
  powMap : ∀ {X Y : Type t₁}, (X → Y) → (powObj Y ⟶ powObj X)
  /-- Compatibility of `U.map (powMap f)` with function precomposition `h ↦ h ∘ f`. -/
  powIso_powMap : ∀ {X Y : Type t₁} (f : X → Y) (h : U.obj (powObj Y)),
    powIso X (U.map (powMap f) h) = (powIso Y h) ∘ f

namespace VCompatibleData

variable {C : Type u} [Category.{v} C] {U : C ⥤ BddLat.{w'}} {V : Type w} [CompleteLattice V]

/-- Membership witness of `V` inside `C` via `powObj PUnit`: `U.obj (powObj PUnit) ≃o V`. -/
@[expose]
def isoV (data : VCompatibleData.{u, v, w', w, t} U V) :
    U.obj (data.powObj PUnit.{t + 1}) ≃o V :=
  (data.powIso PUnit.{t + 1}).trans
    { toFun := fun f ↦ f PUnit.unit
      invFun := fun v _ ↦ v
      left_inv := fun _ ↦ funext fun ⟨⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := ⟨fun h ⟨⟩ ↦ h, fun h ↦ h PUnit.unit⟩ }

/-- `powMap id` equals the identity morphism on `powObj X` when `U` is faithful. -/
lemma powMap_id (U : C ⥤ BddLat.{w'}) [U.Faithful]
    (data : VCompatibleData.{u, v, w', w, t} U V) (X : Type t) :
    data.powMap (id : X → X) = 𝟙 (data.powObj X) := by
  apply U.map_injective; apply BddLat.ext; intro h; apply (data.powIso X).injective
  rw [data.powIso_powMap, U.map_id, CategoryTheory.id_apply]; rfl

/-- `powMap` reverses function composition in `C` when `U` is faithful. -/
lemma powMap_comp (U : C ⥤ BddLat.{w'}) [U.Faithful]
    (data : VCompatibleData.{u, v, w', w, t} U V)
    {X Y Z : Type t} (g : Y → Z) (f : X → Y) :
    data.powMap (g ∘ f) = data.powMap g ≫ data.powMap f := by
  apply U.map_injective; apply BddLat.ext; intro h; apply (data.powIso X).injective
  rw [data.powIso_powMap, U.map_comp, CategoryTheory.comp_apply,
    data.powIso_powMap, data.powIso_powMap]; rfl

end VCompatibleData

section GeneralEmbedding

variable {C : Type u} [Category.{v} C] {U : C ⥤ BddLat.{w'}} {V : Type w} [CompleteLattice V]

/-- Pointfree convergence `C`-object `(V^X, lim_λ)` induced by a `VCapSpace V X` via
`lim_λ(F) = λ(θ⁻(F))` (`APinCaprevisedApril25.tex`, Proposition 26, `eq:limlambda`). -/
@[expose]
def generalPointfreeLimit (data : VCompatibleData.{u, v, w', w, t} U V)
    {X : Type t} (S : VCapSpace V X) : ConvergenceObj U (data.powObj X) where
  lim F := (data.powIso X).symm (S.limit (thetaPreimageV (mapProperPFilter (data.powIso X) F)))
  monotone_lim _ _ hFG := (data.powIso X).symm.monotone
    (S.antitone_limit (thetaPreimageV_anti (mapProperPFilter_mono (data.powIso X) hFG)))

/-- Evaluation formula for `(generalPointfreeLimit data S).lim`. -/
@[simp]
lemma generalPointfreeLimit_lim (data : VCompatibleData.{u, v, w', w, t} U V)
    {X : Type t} (S : VCapSpace V X) (F : Order.ProperPFilter (U.obj (data.powObj X))) :
    (generalPointfreeLimit data S).lim F =
      (data.powIso X).symm (S.limit (thetaPreimageV (mapProperPFilter (data.powIso X) F))) := rfl

/-- `thetaPreimageV` intertwines `preimageFilter U (data.powMap f)` with `Filter.map f`. -/
lemma thetaPreimageV_preimageFilter_powMap (data : VCompatibleData.{u, v, w', w, t} U V)
    {X Y : Type t} (f : X → Y) (G : Order.ProperPFilter (U.obj (data.powObj X))) :
    thetaPreimageV (mapProperPFilter (data.powIso Y) (preimageFilter U (data.powMap f) G)) =
      Filter.map f (thetaPreimageV (mapProperPFilter (data.powIso X) G)) := by
  ext A
  rw [mem_thetaPreimageV_iff, mem_mapProperPFilter_iff, mem_preimageFilter_iff,
    Filter.mem_map, mem_thetaPreimageV_iff, mem_mapProperPFilter_iff]
  have heq : (data.powIso X).symm (thetaV V (f ⁻¹' A)) =
      (U.map (data.powMap f)).hom ((data.powIso Y).symm (thetaV V A)) := by
    apply (data.powIso X).injective; rw [OrderIso.apply_symm_apply]
    change _ = data.powIso X (U.map (data.powMap f) ((data.powIso Y).symm (thetaV V A)))
    rw [data.powIso_powMap, OrderIso.apply_symm_apply]
    funext x
    by_cases hx : f x ∈ A
    · have hpre : x ∈ f ⁻¹' A := hx
      rw [thetaV_apply_mem hpre, Function.comp_apply, thetaV_apply_mem hx]
    · have hpre : x ∉ f ⁻¹' A := hx
      rw [thetaV_apply_notMem hpre, Function.comp_apply, thetaV_apply_notMem hx]
  rw [heq]

variable [Nontrivial V]

/-- `f : X → Y` is a `V`-contraction iff `data.powMap f` is continuous from
`generalPointfreeLimit data S_Y` to `generalPointfreeLimit data S_X`. -/
theorem isVContraction_iff_isContinuous_powMap (data : VCompatibleData.{u, v, w', w, t} U V)
    {X Y : Type t} (S_X : VCapSpace V X) (S_Y : VCapSpace V Y) (f : X → Y) :
    IsVContraction S_X S_Y f ↔
      (generalPointfreeLimit data S_Y).IsContinuous
        (generalPointfreeLimit data S_X) (data.powMap f) := by
  rw [isVContraction_iff, ConvergenceObj.isContinuous_iff]
  refine ⟨fun hf G ↦ ?_, fun hcont F x ↦ ?_⟩
  · rw [← (data.powIso X).le_iff_le, generalPointfreeLimit_lim, OrderIso.apply_symm_apply,
      data.powIso_powMap, generalPointfreeLimit_lim, OrderIso.apply_symm_apply,
      thetaPreimageV_preimageFilter_powMap]
    exact fun x ↦ hf (thetaPreimageV (mapProperPFilter (data.powIso X) G)) x
  · by_cases hF : F.NeBot
    · let G : Order.ProperPFilter (U.obj (data.powObj X)) :=
        mapProperPFilter (data.powIso X).symm (thetaImageV F)
      have hG := hcont G
      rw [← (data.powIso X).le_iff_le, generalPointfreeLimit_lim, OrderIso.apply_symm_apply,
        data.powIso_powMap, generalPointfreeLimit_lim, OrderIso.apply_symm_apply,
        thetaPreimageV_preimageFilter_powMap] at hG
      have hpre : thetaPreimageV (mapProperPFilter (data.powIso X) G) = F := by simp [G]
      rw [hpre] at hG; exact hG x
    · have hbot : F = ⊥ := Filter.not_neBot.mp hF
      subst hbot; rw [S_X.limit_bot, Filter.map_bot, S_Y.limit_bot]

/-- A `V`-contraction `f : X → Y` induces a continuous morphism
`data.powMap f : powObj Y ⟶ powObj X` (`APinCaprevisedApril25.tex`, Proposition 26). -/
lemma isContinuous_powMap_of_isVContraction (data : VCompatibleData.{u, v, w', w, t} U V)
    {X Y : Type t} {S_X : VCapSpace V X} {S_Y : VCapSpace V Y} {f : X → Y}
    (hf : IsVContraction S_X S_Y f) :
    (generalPointfreeLimit data S_Y).IsContinuous
      (generalPointfreeLimit data S_X) (data.powMap f) :=
  (isVContraction_iff_isContinuous_powMap data S_X S_Y f).mp hf

/-- `generalPointfreeLimit` is injective on `VCapSpace V X` structures on a fixed carrier
`X` (`APinCaprevisedApril25.tex`, Proposition 26). -/
theorem generalPointfreeLimit_injective (data : VCompatibleData.{u, v, w', w, t} U V)
    {X : Type t} {S₁ S₂ : VCapSpace V X}
    (h : generalPointfreeLimit data S₁ = generalPointfreeLimit data S₂) : S₁ = S₂ := by
  refine VCapSpace.ext fun F ↦ funext fun x ↦ ?_
  by_cases hF : F.NeBot
  · let G : Order.ProperPFilter (U.obj (data.powObj X)) :=
      mapProperPFilter (data.powIso X).symm (thetaImageV F)
    have hlim := congrArg (fun L : ConvergenceObj U (data.powObj X) ↦ data.powIso X (L.lim G)) h
    rw [generalPointfreeLimit_lim, generalPointfreeLimit_lim,
      OrderIso.apply_symm_apply, OrderIso.apply_symm_apply] at hlim
    have hpre : thetaPreimageV (mapProperPFilter (data.powIso X) G) = F := by simp [G]
    rw [hpre] at hlim; exact congrFun hlim x
  · have hbot : F = ⊥ := Filter.not_neBot.mp hF
    subst hbot; rw [S₁.limit_bot, S₂.limit_bot]

end GeneralEmbedding

/-- General contravariant functor `V^{(-)} : VCapCat V ⥤ (ConvergenceCat U)ᵒᵖ`
(`APinCaprevisedApril25.tex`, Proposition 26). -/
@[expose]
def generalPointfreeFunctor {C : Type u} [Category.{v} C] (U : C ⥤ BddLat.{w'}) [U.Faithful]
    (V : Type w) [CompleteLattice V] [Nontrivial V] (data : VCompatibleData.{u, v, w', w, t} U V) :
    VCapCat.{t, w} V ⥤ (ConvergenceCat U)ᵒᵖ where
  obj X := Opposite.op (ConvergenceCat.of (generalPointfreeLimit data X.str))
  map f := Quiver.Hom.op
    (⟨data.powMap f.toFun, isContinuous_powMap_of_isVContraction data f.isVContraction_toFun⟩ :
      ConvergenceObj.ContinuousHom (generalPointfreeLimit data _) (generalPointfreeLimit data _))
  map_id X := Quiver.Hom.unop_inj (ConvergenceCat.hom_ext (data.powMap_id U X.carrier))
  map_comp f g := Quiver.Hom.unop_inj (ConvergenceCat.hom_ext (data.powMap_comp U g.toFun f.toFun))

/-- `generalPointfreeFunctor` is faithful (`APinCaprevisedApril25.tex`, Proposition 26). -/
theorem generalPointfreeFunctor_faithful {C : Type u} [Category.{v} C]
    (U : C ⥤ BddLat.{w'}) [U.Faithful] (V : Type w) [CompleteLattice V] [Nontrivial V]
    (data : VCompatibleData.{u, v, w', w, t} U V) :
    (generalPointfreeFunctor U V data).Faithful where
  map_injective {X Y f g} h := by
    have hhom : data.powMap f.toFun = data.powMap g.toFun := congrArg (fun k ↦ k.unop.toHom) h
    apply VCapCat.hom_ext; intro x
    have hx := congrArg (fun φ : data.powObj Y ⟶ data.powObj X ↦
      data.powIso X (U.map φ ((data.powIso Y).symm (thetaV V {f.toFun x})))) hhom
    rw [data.powIso_powMap, data.powIso_powMap, OrderIso.apply_symm_apply] at hx
    have hxx := congrFun hx x
    rw [Function.comp_apply, Function.comp_apply,
      thetaV_apply_mem (Set.mem_singleton (f.toFun x))] at hxx
    by_contra hne
    have hbot : thetaV V {f.toFun x} (g.toFun x) = ⊥ :=
      thetaV_apply_notMem (fun hmem ↦ hne (Set.mem_singleton_iff.mp hmem).symm)
    rw [hbot] at hxx; exact top_ne_bot hxx

/-- View a `ConvergenceApproachSpace X` as a `VCapSpace unitInterval X`. -/
@[expose]
noncomputable def vCapSpaceOfConvergenceApproach (X : Type t) [ConvergenceApproachSpace X] :
    VCapSpace unitInterval X where
  limit := ConvergenceApproachSpace.limit
  pure_limit := ConvergenceApproachSpace.pure_limit
  antitone_limit _ _ h := ConvergenceApproachSpace.antitone_limit h

/-- Functor `CapCat.{t} ⥤ VCapCat.{t, 0} unitInterval`. -/
@[expose]
noncomputable def capToVCap : CapCat.{t} ⥤ VCapCat.{t, 0} unitInterval where
  obj X := VCapCat.of (vCapSpaceOfConvergenceApproach X.carrier)
  map f := ⟨f.toFun, (isContraction_iff f.toFun).mp f.isContraction⟩
  map_id _ := VCapCat.hom_ext fun _ ↦ rfl
  map_comp _ _ := VCapCat.hom_ext fun _ ↦ rfl

/-- `capToVCap` is faithful. -/
theorem capToVCap_faithful : capToVCap.{t}.Faithful where
  map_injective {X Y f g} h := by
    apply CapCat.hom_ext; intro x
    exact congrArg (fun k : capToVCap.obj X ⟶ capToVCap.obj Y ↦ k.toFun x) h

/-- Specialization of `generalPointfreeFunctor` to `V = unitInterval`: contravariant embedding
`unitInterval^{(-)} : CapCat.{t} ⥤ (ConvergenceCat U)ᵒᵖ` for any `unitInterval^{(-)}`-compatible
category `(C, U)`. -/
@[expose]
noncomputable def unitIntervalPointfreeFunctor {C : Type u} [Category.{v} C]
    (U : C ⥤ BddLat.{w'}) [U.Faithful] (data : VCompatibleData.{u, v, w', 0, t} U unitInterval) :
    CapCat.{t} ⥤ (ConvergenceCat U)ᵒᵖ :=
  capToVCap.{t} ⋙ generalPointfreeFunctor U unitInterval data

/-- `unitIntervalPointfreeFunctor` is faithful. -/
theorem unitIntervalPointfreeFunctor_faithful {C : Type u} [Category.{v} C]
    (U : C ⥤ BddLat.{w'}) [U.Faithful] (data : VCompatibleData.{u, v, w', 0, t} U unitInterval) :
    (unitIntervalPointfreeFunctor U data).Faithful := by
  have _ : capToVCap.{t}.Faithful := capToVCap_faithful.{t}
  have _ : (generalPointfreeFunctor U unitInterval data).Faithful :=
    generalPointfreeFunctor_faithful U unitInterval data
  exact Functor.Faithful.comp _ _

/-- Concrete `V^{(-)}`-compatibility witness for `Frm` (`frmToBddLat`) and any frame `V`. -/
@[expose]
def frmVCompatibleData.{w₁, t₁} (V : Type w₁) [Order.Frame V] :
    VCompatibleData.{max t₁ w₁ + 1, max t₁ w₁, max t₁ w₁, w₁, t₁}
      frmToBddLat.{max t₁ w₁} V where
  powObj X := Frm.of (X → V)
  powIso X := OrderIso.refl (X → V)
  powMap f := Frm.ofHom
    { toFun := fun h ↦ h ∘ f
      map_inf' := fun _ _ ↦ rfl
      map_top' := rfl
      map_sSup' := fun S ↦ by
        funext x; rw [Function.comp_apply, sSup_apply, sSup_apply]
        refine le_antisymm (iSup_le fun g ↦ le_iSup (fun (h : (fun k : _ → V ↦ k ∘ f) '' S) ↦
          h.1 x) ⟨g.1 ∘ f, g.1, g.2, rfl⟩) (iSup_le fun h ↦ ?_)
        rcases h.2 with ⟨g, hgS, hg⟩; rw [← hg]; exact le_iSup (fun (k : S) ↦ k.1 (f x)) ⟨g, hgS⟩ }
  powIso_powMap _ _ := rfl

/-- Concrete `V^{(-)}`-compatibility witness for `CompleteLat` (`completeLatToBddLat`) and any
complete lattice `V`. -/
@[expose]
def completeLatVCompatibleData.{w₁, t₁} (V : Type w₁) [CompleteLattice V] :
    VCompatibleData.{max t₁ w₁ + 1, max t₁ w₁, max t₁ w₁, w₁, t₁}
      completeLatToBddLat.{max t₁ w₁} V where
  powObj X := CompleteLat.of (X → V)
  powIso X := OrderIso.refl (X → V)
  powMap f :=
    { toFun := fun h ↦ h ∘ f
      map_sSup' := fun S ↦ by
        funext x; rw [Function.comp_apply, sSup_apply, sSup_apply]
        refine le_antisymm (iSup_le fun g ↦ le_iSup (fun (h : (fun k : _ → V ↦ k ∘ f) '' S) ↦
          h.1 x) ⟨g.1 ∘ f, g.1, g.2, rfl⟩) (iSup_le fun h ↦ ?_)
        rcases h.2 with ⟨g, hgS, hg⟩; rw [← hg]; exact le_iSup (fun (k : S) ↦ k.1 (f x)) ⟨g, hgS⟩
      map_sInf' := fun S ↦ by
        funext x; rw [Function.comp_apply, sInf_apply, sInf_apply]
        refine le_antisymm (le_iInf fun h ↦ ?_) (le_iInf fun g ↦ iInf_le
          (fun (h : (fun k : _ → V ↦ k ∘ f) '' S) ↦ h.1 x) ⟨g.1 ∘ f, g.1, g.2, rfl⟩)
        rcases h.2 with ⟨g, hgS, hg⟩; rw [← hg]; exact iInf_le (fun (k : S) ↦ k.1 (f x)) ⟨g, hgS⟩ }
  powIso_powMap _ _ := rfl

/-- On `Frm` with `V = unitInterval`, `unitIntervalPointfreeFunctor` recovers `pointfreeFunctor`
on limits. -/
lemma unitIntervalPointfreeFunctor_frm_lim (X : CapCat.{t})
    (F : Order.ProperPFilter (X → unitInterval)) :
    ((unitIntervalPointfreeFunctor frmToBddLat.{t} (frmVCompatibleData.{0, t} unitInterval)).obj
      X).unop.str.lim F = (pointfreeLimit X).lim F := by
  have hpre : thetaPreimageV (mapProperPFilter (OrderIso.refl (X → unitInterval)) F) =
      thetaPreimage F := by
    ext A
    rw [mem_thetaPreimageV_iff, mem_mapProperPFilter_iff, mem_thetaPreimage_iff]
    change thetaV unitInterval A ∈ F ↔ theta A ∈ F
    have htheta : thetaV unitInterval A = theta A := by
      funext x
      by_cases hx : x ∈ A
      · rw [thetaV_apply_mem hx, theta_apply_mem hx]; rfl
      · rw [thetaV_apply_notMem hx, theta_apply_notMem hx]; rfl
    rw [htheta]
  exact congrArg (fun G ↦ @ConvergenceApproachSpace.limit X X.str G) hpre

end GeneralPointfreeFunctor

end Papers.arxiv_2506_10951
