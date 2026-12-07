module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, "Fixed-Point Traps and
   Identity Emergence in Educational Feedback Systems", arXiv:2505.21038 (v1),
   https://arxiv.org/abs/2505.21038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.SetTheory.Ordinal.Basic

import Mathlib.CategoryTheory.Functor.EpiMono

/-!
# Exam-Grade Collapse Systems and Lambek's Fixed-Point Lemma

Formalizes Sections 1 and 2 of Faruk Alpay, *Fixed-Point Traps and Identity Emergence in
Educational Feedback Systems* (`arXiv:2505.21038v1`).

## Main declarations

* `Papers.arxiv_2505_21038.IsEndofunctorFixedPoint`: fixed-point objects `X ≅ φ.obj X` of an
  endofunctor `φ : C ⥤ C`.
* `Papers.arxiv_2505_21038.TransfiniteChain`: ordinal-indexed transfinite iteration chain of an
  endofunctor starting at an initial object with coherent transition morphisms.
* `Papers.arxiv_2505_21038.lambek_str_isIso` and
  `Papers.arxiv_2505_21038.lambek_fixedPoint`: Lambek's Lemma establishing that the structure
  morphism of an initial `φ`-algebra is an isomorphism, making its carrier a fixed point of `φ`.
* `Papers.arxiv_2505_21038.IsFoldMorph`: fold (entropy-reducing collapse) morphisms, defined as
  non-invertible epimorphisms strictly decreasing an ordinal complexity measure `h`.
* `Papers.arxiv_2505_21038.IsIsoInvariant`: isomorphism invariance of an ordinal complexity
  measure on objects of a category.
* `Papers.arxiv_2505_21038.ExamGradeCollapseSystem`: an exam-grade collapse system (EGCS)
  consisting of a category `C` with an initial object, an ordinal complexity measure `entropy`, a
  generative endofunctor `gen`, a collapse endofunctor `collapse`, and a natural transformation
  `collapseNat : gen ⟶ gen ⋙ collapse` whose components are folds.
* `Papers.arxiv_2505_21038.ExamGradeCollapseSystem.entropy_reduction`: strict entropy decrease
  along every component of `collapseNat`.

## Source correspondence

* Definitions 1.1 and 1.2 (`arXiv:2505.21038v1`, Section 1): modeled directly on Mathlib's
  `CategoryTheory.Category`, `CategoryTheory.Functor`, `CategoryTheory.Endofunctor.Algebra`, and
  `CategoryTheory.Limits.IsInitial`.
* Definition 1.3 (`arXiv:2505.21038v1`, Section 1): `IsEndofunctorFixedPoint` and
  `TransfiniteChain`.
* Lemma 1.1 (`arXiv:2505.21038v1`, Section 1): `lambek_str_isIso`, `lambekIso`, and
  `lambek_fixedPoint`.
* Definition 2.1 (`arXiv:2505.21038v1`, Section 2): `IsFoldMorph`.
* Definition 2.2 (`arXiv:2505.21038v1`, Section 2): `ExamGradeCollapseSystem`.
* Proposition 2.1 (`arXiv:2505.21038v1`, Section 2): `ExamGradeCollapseSystem.entropy_reduction`.
-/

public section

universe w v u

open CategoryTheory

namespace Papers.arxiv_2505_21038

section EndofunctorFixedPoints

variable {C : Type u} [Category.{v} C]

/-- An object `X : C` is a fixed point of an endofunctor `φ : C ⥤ C` if `X` is isomorphic to
`φ.obj X`. -/
def IsEndofunctorFixedPoint (φ : C ⥤ C) (X : C) : Prop :=
  Nonempty (X ≅ φ.obj X)

@[simp]
theorem isEndofunctorFixedPoint_iff {φ : C ⥤ C} {X : C} :
    IsEndofunctorFixedPoint φ X ↔ Nonempty (X ≅ φ.obj X) :=
  Iff.rfl

/-- Fixed points of an endofunctor are preserved under categorical isomorphism. -/
theorem IsEndofunctorFixedPoint.of_iso {φ : C ⥤ C} {X Y : C} (hX : IsEndofunctorFixedPoint φ X)
    (e : X ≅ Y) : IsEndofunctorFixedPoint φ Y := by
  rcases hX with ⟨i⟩
  exact ⟨e.symm ≪≫ i ≪≫ φ.mapIso e⟩

/-- Restriction of an ordinal-indexed diagram to stages strictly below `o`. -/
@[expose] def ordinalPrefixDiagram (chain : Ordinal.{w} ⥤ C) (o : Ordinal.{w}) :
    { α : Ordinal.{w} // α < o } ⥤ C where
  obj i := chain.obj i.1
  map f := chain.map (homOfLE (leOfHom f))
  map_comp _ _ := by
    rw [← Functor.map_comp]
    rfl

/-- Canonical cocone with vertex `chain.obj o` over all strictly earlier stages `α < o`. -/
@[expose] def ordinalPrefixCocone (chain : Ordinal.{w} ⥤ C) (o : Ordinal.{w}) :
    Limits.Cocone (ordinalPrefixDiagram chain o) where
  pt := chain.obj o
  ι :=
    { app := fun i ↦ chain.map (homOfLE (le_of_lt i.2))
      naturality := fun _ _ _ ↦ by
        dsimp [ordinalPrefixDiagram]
        rw [← Functor.map_comp, Category.comp_id]
        rfl }

/-- An ordinal-indexed transfinite `φ`-chain starting from an initial object `chain.obj 0`,
advancing by `φ` at successor ordinals with coherent transition morphisms, and taking colimits
at limit ordinals. -/
structure TransfiniteChain (φ : C ⥤ C) where
  /-- The ordinal-indexed diagram of stages of the chain. -/
  chain : Ordinal.{w} ⥤ C
  /-- Stage `0` is an initial object of `C`. -/
  init : Limits.IsInitial (chain.obj 0)
  /-- Successor stages apply `φ` up to canonical isomorphism. -/
  succIso : ∀ α : Ordinal.{w}, chain.obj (Order.succ α) ≅ φ.obj (chain.obj α)
  /-- Limit stages are colimits of all strictly earlier stages. -/
  limitColimit : ∀ (o : Ordinal.{w}), Order.IsSuccLimit o →
    Limits.IsColimit (ordinalPrefixCocone chain o)
  /-- Successor transition maps commute with `φ.map` under `succIso`. -/
  succ_map_coh : ∀ α : Ordinal.{w},
    chain.map (homOfLE (Order.le_succ (Order.succ α))) ≫ (succIso (Order.succ α)).hom =
      (succIso α).hom ≫ φ.map (chain.map (homOfLE (Order.le_succ α)))
  /-- Limit-to-successor transition maps are induced by the colimit cocone via `succIso`. -/
  limit_succ_coh : ∀ (o : Ordinal.{w}) (ho : Order.IsSuccLimit o) (α : Ordinal.{w})
    (hα : α < o),
    chain.map (homOfLE (le_trans (ho.succ_lt hα).le (Order.le_succ o))) ≫ (succIso o).hom =
      (succIso α).hom ≫ φ.map (chain.map (homOfLE hα.le))

/-- A transfinite `φ`-chain converges at ordinal stage `stage` when `chain.obj stage` is a fixed
point of `φ`. -/
def TransfiniteChain.ConvergesAt {φ : C ⥤ C} (c : TransfiniteChain.{w} φ) (stage : Ordinal.{w}) :
    Prop :=
  IsEndofunctorFixedPoint φ (c.chain.obj stage)

@[simp]
theorem TransfiniteChain.convergesAt_iff {φ : C ⥤ C} (c : TransfiniteChain.{w} φ)
    (stage : Ordinal.{w}) :
    c.ConvergesAt stage ↔ IsEndofunctorFixedPoint φ (c.chain.obj stage) :=
  by rfl

/-- Convergence of a transfinite `φ`-chain at `stage` yields a fixed-point object of `φ`. -/
theorem TransfiniteChain.fixedPoint_of_convergesAt {φ : C ⥤ C} {c : TransfiniteChain.{w} φ}
    {stage : Ordinal.{w}} (hc : c.ConvergesAt stage) :
    IsEndofunctorFixedPoint φ (c.chain.obj stage) :=
  hc

/-- Lambek's Lemma: the structure morphism `A.str : φ.obj A.a ⟶ A.a` of an initial `φ`-algebra is
an isomorphism. -/
theorem lambek_str_isIso {φ : C ⥤ C} {A : Endofunctor.Algebra φ} (hA : Limits.IsInitial A) :
    IsIso A.str :=
  Endofunctor.Algebra.Initial.str_isIso hA

/-- The carrier of an initial `φ`-algebra is canonically isomorphic to `φ.obj A.a`. -/
noncomputable def lambekIso {φ : C ⥤ C} {A : Endofunctor.Algebra φ} (hA : Limits.IsInitial A) :
    A.a ≅ φ.obj A.a :=
  have : IsIso A.str := lambek_str_isIso hA
  (asIso A.str).symm

/-- Lambek's Lemma (fixed-point form): the carrier of any initial `φ`-algebra is a fixed point of
`φ`. -/
theorem lambek_fixedPoint {φ : C ⥤ C} {A : Endofunctor.Algebra φ} (hA : Limits.IsInitial A) :
    IsEndofunctorFixedPoint φ A.a :=
  ⟨lambekIso hA⟩

end EndofunctorFixedPoints

section CollapseSystems

variable {C : Type u} [Category.{v} C]

/-- A morphism `f : X ⟶ Y` is a fold (or entropy-reducing collapse) with respect to an ordinal
complexity measure `h : C → Ordinal.{w}` if `f` is a non-invertible epimorphism with
`h Y < h X`. -/
def IsFoldMorph (h : C → Ordinal.{w}) {X Y : C} (f : X ⟶ Y) : Prop :=
  Epi f ∧ ¬ IsIso f ∧ h Y < h X

@[simp]
theorem isFoldMorph_iff {h : C → Ordinal.{w}} {X Y : C} {f : X ⟶ Y} :
    IsFoldMorph h f ↔ Epi f ∧ ¬ IsIso f ∧ h Y < h X :=
  Iff.rfl

/-- Every fold morphism is an epimorphism. -/
theorem IsFoldMorph.epi {h : C → Ordinal.{w}} {X Y : C} {f : X ⟶ Y} (hf : IsFoldMorph h f) :
    Epi f :=
  hf.1

/-- No fold morphism is an isomorphism. -/
theorem IsFoldMorph.not_isIso {h : C → Ordinal.{w}} {X Y : C} {f : X ⟶ Y} (hf : IsFoldMorph h f) :
    ¬ IsIso f :=
  hf.2.1

/-- Every fold morphism strictly decreases the ordinal complexity measure `h`. -/
theorem IsFoldMorph.entropy_lt {h : C → Ordinal.{w}} {X Y : C} {f : X ⟶ Y}
    (hf : IsFoldMorph h f) : h Y < h X :=
  hf.2.2

/-- An ordinal complexity measure `h : C → Ordinal.{w}` is isomorphism-invariant if isomorphic
objects have equal complexity. -/
def IsIsoInvariant (h : C → Ordinal.{w}) : Prop :=
  ∀ {X Y : C}, Nonempty (X ≅ Y) → h X = h Y

@[simp]
theorem isIsoInvariant_iff {h : C → Ordinal.{w}} :
    IsIsoInvariant h ↔ ∀ {X Y : C}, Nonempty (X ≅ Y) → h X = h Y :=
  Iff.rfl

/-- Isomorphic objects have equal complexity under an isomorphism-invariant measure. -/
theorem IsIsoInvariant.eq_of_iso {h : C → Ordinal.{w}} (hh : IsIsoInvariant h) {X Y : C}
    (e : X ≅ Y) : h X = h Y :=
  hh ⟨e⟩

/-- Objects of strictly different complexity under an isomorphism-invariant measure cannot be
isomorphic. -/
theorem IsIsoInvariant.not_iso_of_lt {h : C → Ordinal.{w}} (hh : IsIsoInvariant h) {X Y : C}
    (hlt : h Y < h X) : IsEmpty (Y ≅ X) :=
  ⟨fun e ↦ ne_of_lt hlt (hh.eq_of_iso e)⟩

/-- Domain and codomain of a fold morphism cannot be isomorphic when `h` is
isomorphism-invariant. -/
theorem IsFoldMorph.not_iso {h : C → Ordinal.{w}} (hh : IsIsoInvariant h) {X Y : C} {f : X ⟶ Y}
    (hf : IsFoldMorph h f) : IsEmpty (Y ≅ X) :=
  hh.not_iso_of_lt hf.entropy_lt

/-- An Exam-Grade Collapse System (EGCS) on a category `C` with an initial object consists of an
ordinal complexity measure `entropy`, a generative endofunctor `gen` (`φ`), a collapse endofunctor
`collapse` (`E`), and a natural transformation `collapseNat : gen ⟶ gen ⋙ collapse` (`ε`) whose
components `collapseNat.app X` are fold morphisms for every object `X`. -/
structure ExamGradeCollapseSystem (C : Type u) [Category.{v} C] where
  /-- Existence of an initial object in `C`. -/
  hasInitial : Limits.HasInitial C
  /-- Ordinal complexity ("entropy") assigned to objects of `C`. -/
  entropy : C → Ordinal.{w}
  /-- Generative learning endofunctor `φ : C ⥤ C`. -/
  gen : C ⥤ C
  /-- Collapse (examination and grading) endofunctor `E : C ⥤ C`. -/
  collapse : C ⥤ C
  /-- Natural collapse transformation `ε : φ ⟶ E ∘ φ`. -/
  collapseNat : gen ⟶ gen ⋙ collapse
  /-- Every component `ε_X : φ(X) ⟶ E(φ(X))` is a fold morphism. -/
  component_fold : ∀ X : C, IsFoldMorph entropy (collapseNat.app X)

/-- The composite feedback endofunctor `F = E ∘ φ` (`gen ⋙ collapse`) of an EGCS. -/
@[expose] def ExamGradeCollapseSystem.composite (sys : ExamGradeCollapseSystem.{w} C) : C ⥤ C :=
  sys.gen ⋙ sys.collapse

@[simp]
theorem ExamGradeCollapseSystem.composite_obj (sys : ExamGradeCollapseSystem.{w} C) (X : C) :
    sys.composite.obj X = sys.collapse.obj (sys.gen.obj X) :=
  rfl

@[simp]
theorem ExamGradeCollapseSystem.composite_map (sys : ExamGradeCollapseSystem.{w} C) {X Y : C}
    (f : X ⟶ Y) :
    sys.composite.map f = sys.collapse.map (sys.gen.map f) :=
  rfl

/-- Strict entropy decrease at every object `X`: `entropy (E (φ X)) < entropy (φ X)`. -/
theorem ExamGradeCollapseSystem.entropy_lt_gen (sys : ExamGradeCollapseSystem.{w} C) (X : C) :
    sys.entropy (sys.composite.obj X) < sys.entropy (sys.gen.obj X) :=
  (sys.component_fold X).entropy_lt

/-- Entropy Reduction: in an EGCS, every component `collapseNat.app X` is a fold morphism and
strictly reduces entropy from `gen.obj X` to `composite.obj X`. -/
theorem ExamGradeCollapseSystem.entropy_reduction (sys : ExamGradeCollapseSystem.{w} C) (X : C) :
    IsFoldMorph sys.entropy (sys.collapseNat.app X) ∧
      sys.entropy (sys.composite.obj X) < sys.entropy (sys.gen.obj X) :=
  ⟨sys.component_fold X, sys.entropy_lt_gen X⟩

/-- When `entropy` is isomorphism-invariant, `composite.obj X` is never isomorphic to
`gen.obj X`. -/
theorem ExamGradeCollapseSystem.composite_not_iso_gen (sys : ExamGradeCollapseSystem.{w} C)
    (hh : IsIsoInvariant sys.entropy) (X : C) :
    IsEmpty (sys.composite.obj X ≅ sys.gen.obj X) :=
  hh.not_iso_of_lt (sys.entropy_lt_gen X)

/-- When `entropy` is isomorphism-invariant and `C` is nonempty, `composite` is not naturally
isomorphic to `gen`. -/
theorem ExamGradeCollapseSystem.not_natIso_composite_gen (sys : ExamGradeCollapseSystem.{w} C)
    [Nonempty C] (hh : IsIsoInvariant sys.entropy) :
    IsEmpty (sys.composite ≅ sys.gen) := by
  refine ⟨fun α ↦ ?_⟩
  obtain ⟨X⟩ := ‹Nonempty C›
  exact (sys.composite_not_iso_gen hh X).false (α.app X)

end CollapseSystems

end Papers.arxiv_2505_21038
