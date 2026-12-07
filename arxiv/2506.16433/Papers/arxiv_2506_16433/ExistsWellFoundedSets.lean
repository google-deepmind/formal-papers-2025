module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "Coinductive
   well-foundedness", arXiv:2506.16433 (v2), https://arxiv.org/abs/2506.16433v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Papers.arxiv_2506_16433.BishopSetsAndNat

import Mathlib.Data.Fin.Basic

/-!
# Existentially Well-Founded Sets and Categorical Constructions

This module formalizes Section 6 Part 1 (`\label{sec: wfs}`, `Constructive_LNP2.tex:1620-1737`) of
Iosif Petrakis, *Coinductive well-foundedness* (`arXiv:2506.16433v2`), under standard Lean axioms:
`(\mathbf{SetExtIneqRel}, \mathbf{StrExtFunRel})`, its full subcategory
`(\exists\mathbf{WFSet}, \mathbf{StrExtFunRel})`, minimal-logic irreflexivity and strong emptiness
of subsets without minimal elements and of descending sequence ranges, pullback along
`StrExtFunRel`, induced subsets, the Boolean object `\mathcal{B}`, and binary products.

## Main declarations

- `SetExtIneqRel`, `StrExtFunRel`, `StrExtRelHom`, `forgetSetExtIneqRelToSetExtIneq`,
  `SetExtIneqRel.nat`, `SetExtIneqRel.bool2`.
- `CoindStep`, `SetExtIneqRel.IsExistsWF`, `SetExtIneqRel.IsForallWF`,
  `SetExtIneqRel.IsForallOrWF`, `SetExtIneqRel.IsForallWF.isExistsWF`,
  `SetExtIneqRel.IsExistsWF.isForallWF`, `ExistsWFSet`, `forgetExistsWFSetToSetExtIneqRel`.
- `SetExtIneq.strongEmpty`, `SetExtIneq.IsStronglyEmpty`, `SetExtIneqRel.HasNoMinimal`,
  `SetExtIneqRel.IsExistsWF.negNat_lt_self`,
  `SetExtIneqRel.IsExistsWF.isStronglyEmpty_of_hasNoMinimal`, `SetExtIneqRel.seqRange`,
  `SetExtIneqRel.IsExistsWF.isStronglyEmpty_seqRange_of_descending`.
- `SetExtIneqRel.IsExistsWF.of_strExtFunRel`, `SetExtIneqRel.subset`, `ExistsWFSet.subset`,
  `ExistsWFSet.bool2`, `SetExtIneqRel.prod`, `ExistsWFSet.prod`,
  `SetExtIneqRel.prodBinaryFanIsLimit`, `ExistsWFSet.prodBinaryFanIsLimit`, `rawProdNe`.

## Source correspondence

- `\label{def: rel}` (`Constructive_LNP2.tex:1629-1633`): `SetExtIneqRel`,
  `SetExtIneqRel.IsDichotomous`, `SetExtIneqRel.IsStrong`, `StrExtFunRel`, `StrExtRelHom`,
  `forgetSetExtIneqRelToSetExtIneq`, `SetExtIneqRel.nat`, `SetExtIneqRel.bool2`.
- `\label{def: ewfs}` (`Constructive_LNP2.tex:1640-1650`, `1679-1684`): `CoindStep`,
  `SetExtIneqRel.IsExistsWF`, `SetExtIneqRel.IsForallWF`, `SetExtIneqRel.IsForallOrWF`,
  `SetExtIneqRel.IsForallWF.isExistsWF`, `SetExtIneqRel.IsExistsWF.isForallWF`,
  `SetExtIneqRel.nat_isForallWF`, `SetExtIneqRel.nat_isExistsWF`, `ExistsWFSet`,
  `ExistsWFSet.Hom`, `forgetExistsWFSetToSetExtIneqRel`, `ExistsWFSet.nat`.
- `\label{prp: basic1}` (`Constructive_LNP2.tex:1651-1672`): `SetExtIneq.strongEmpty`,
  `SetExtIneq.IsStronglyEmpty`, `SetExtIneqRel.HasNoMinimal`,
  `SetExtIneqRel.IsExistsWF.negNat_lt_self`, `SetExtIneqRel.IsExistsWF.lt_irrefl`,
  `SetExtIneqRel.IsExistsWF.isStronglyEmpty_of_hasNoMinimal`, `SetExtIneqRel.seqRange`,
  `SetExtIneqRel.IsExistsWF.isStronglyEmpty_seqRange_of_descending`,
  `SetExtIneqRel.IsExistsWF.not_exists_descending_seq`.
- `\label{prp: basic2}`(i)–(iii) (`Constructive_LNP2.tex:1687-1697`, `1709-1719`, `1735-1736`):
  `SetExtIneqRel.IsExistsWF.of_strExtFunRel`, `SetExtIneqRel.IsStrong.of_strExtFunRel`,
  `SetExtIneqRel.subset`, `SetExtIneqRel.subsetIncl`, `SetExtIneqRel.IsExistsWF.subset`,
  `ExistsWFSet.subset`, `SetExtIneqRel.bool2ToNat`, `SetExtIneqRel.bool2_isExistsWF`,
  `ExistsWFSet.bool2`, `SetExtIneqRel.prod`, `SetExtIneqRel.prodFst`, `SetExtIneqRel.prodSnd`,
  `SetExtIneqRel.prod_isExistsWF_left`, `SetExtIneqRel.prod_isExistsWF_right`, `ExistsWFSet.prod`,
  `SetExtIneqRel.prod_isStrong_left`, `SetExtIneqRel.prod_isStrong_right`,
  `SetExtIneqRel.prodLift`, `SetExtIneqRel.prodBinaryFanIsLimit`,
  `ExistsWFSet.prodBinaryFanIsLimit`.

## Formalization Notes

- `Constructive_LNP2.tex:1695` (`\label{prp: basic2}`(iii)): `(x, y) \neq_{X \times Y} (x', y')`
  is printed with `y <_Y y'` instead of `y \neq_Y y'`. On `\mathcal{N} \times \mathcal{N}`, this
  raw formula (`rawProdNe`) violates symmetry (`rawProdNe_not_symm_nat`) and strong extensionality
  of `\mathrm{pr}_Y` (`rawProdNe_snd_not_strongExt_nat`); `SetExtIneqRel.prod` uses
  `x \neq_X x' \vee y \neq_Y y'`, matching `Constructive_LNP2.tex:1735-1736`.
-/

public section

namespace Papers.arxiv_2506_16433

open CategoryTheory

universe u v w

/-! ### 1. Sets with an extensional inequality and relation -/

/-- An object of `\mathbf{SetExtIneqRel}`: `(X, =_X, \neq_X) ∈ \mathbf{SetExtIneq}` equipped
with an extensional binary relation `<_X`. -/
@[ext] structure SetExtIneqRel : Type (u + 1) extends SetExtIneq.{u} where
  /-- Primitive binary relation `<_X` on `X`. -/
  lt : toBishopSet → toBishopSet → Prop
  /-- Extensionality of `<_X` with respect to `=_X`. -/
  lt_congr' : ∀ ⦃x x' y y' : toBishopSet⦄, x ≈ x' → y ≈ y' → lt x y → lt x' y'

/-- Coercion of `SetExtIneqRel` to its underlying carrier type. -/
instance instCoeSortSetExtIneqRel : CoeSort SetExtIneqRel.{u} (Type u) :=
  ⟨fun X ↦ X.toBishopSet.carrier⟩
/-- Canonical `Setoid` instance on `SetExtIneqRel`. -/
instance instSetoidSetExtIneqRel (X : SetExtIneqRel.{u}) : Setoid X := X.toBishopSet.setoid

namespace SetExtIneqRel

lemma lt_congr (X : SetExtIneqRel.{u}) {x x' y y' : X} (hx : x ≈ x') (hy : y ≈ y')
    (hlt : X.lt x y) : X.lt x' y' := X.lt_congr' hx hy hlt
lemma lt_iff_of_rel (X : SetExtIneqRel.{u}) {x x' y y' : X} (hx : x ≈ x') (hy : y ≈ y') :
    X.lt x y ↔ X.lt x' y' :=
  ⟨fun h ↦ X.lt_congr hx hy h, fun h ↦ X.lt_congr (Setoid.symm hx) (Setoid.symm hy) h⟩

/-- Dichotomy of `<_X` with respect to `\neq_X`: `x \neq_X x' → x <_X x' ∨ x' <_X x`. -/
def IsDichotomous (X : SetExtIneqRel.{u}) : Prop :=
  ∀ ⦃x x' : X⦄, X.ne x x' → X.lt x x' ∨ X.lt x' x
lemma isDichotomous_def (X : SetExtIneqRel.{u}) :
    X.IsDichotomous = ∀ ⦃x x' : X⦄, X.ne x x' → X.lt x x' ∨ X.lt x' x := by rfl
@[simp] lemma isDichotomous_iff (X : SetExtIneqRel.{u}) :
    X.IsDichotomous ↔ ∀ ⦃x x' : X⦄, X.ne x x' → X.lt x x' ∨ X.lt x' x := by rfl

/-- Strongness of `<_X` with respect to `\neq_X`: `x <_X x' → x \neq_X x'`. -/
def IsStrong (X : SetExtIneqRel.{u}) : Prop := ∀ ⦃x x' : X⦄, X.lt x x' → X.ne x x'
lemma isStrong_def (X : SetExtIneqRel.{u}) :
    X.IsStrong = ∀ ⦃x x' : X⦄, X.lt x x' → X.ne x x' := by rfl
@[simp] lemma isStrong_iff (X : SetExtIneqRel.{u}) :
    X.IsStrong ↔ ∀ ⦃x x' : X⦄, X.lt x x' → X.ne x x' := by rfl

/-- Canonical natural-number object `\mathcal{N} := (ℕ, =, ≠, <)` in `\mathbf{SetExtIneqRel}`. -/
@[expose] def nat : SetExtIneqRel.{0} where
  toSetExtIneq := SetExtIneq.nat
  lt (x y : ℕ) := x < y
  lt_congr' _ _ _ _ hx hy hlt :=
    (BishopSet.ofEq_rel _ _).mp hx ▸ (BishopSet.ofEq_rel _ _).mp hy ▸ hlt
@[simp] lemma nat_lt (x y : ℕ) : nat.lt x y ↔ x < y := Iff.rfl
/-- `\mathcal{N}` is strong (`x < y → x ≠ y`). -/
theorem nat_isStrong : nat.IsStrong := by
  rw [isStrong_iff]; exact fun (x : ℕ) (x' : ℕ) h ↦ (SetExtIneq.nat_ne x x').mpr (nat_ne_of_lt h)
/-- `\mathcal{N}` is dichotomous (`x ≠ y → x < y ∨ y < x`). -/
theorem nat_isDichotomous : nat.IsDichotomous := by
  rw [isDichotomous_iff]
  exact fun (x : ℕ) (x' : ℕ) h ↦ nat_lt_or_gt_of_ne ((SetExtIneq.nat_ne x x').mp h)

/-- Canonical two-element Boolean object `\mathcal{B} := (\mathbb{2}, =, ≠, <)` on `Fin 2`. -/
@[expose] def bool2 : SetExtIneqRel.{0} where
  toSetExtIneq := SetExtIneq.bool2
  lt (x y : Fin 2) := x < y
  lt_congr' _ _ _ _ hx hy hlt :=
    (BishopSet.ofEq_rel _ _).mp hx ▸ (BishopSet.ofEq_rel _ _).mp hy ▸ hlt
@[simp] lemma bool2_lt (x y : Fin 2) : bool2.lt x y ↔ x < y := Iff.rfl
/-- `\mathcal{B}` is strong (`i < j → i ≠ j`). -/
theorem bool2_isStrong : bool2.IsStrong := by
  rw [isStrong_iff]
  exact fun (x : Fin 2) (x' : Fin 2) h ↦ (SetExtIneq.bool2_ne x x').mpr (Fin.ne_of_lt h)
/-- `\mathcal{B}` is dichotomous (`i ≠ j → i < j ∨ j < i`). -/
theorem bool2_isDichotomous : bool2.IsDichotomous := by
  rw [isDichotomous_iff]; exact fun (x : Fin 2) (x' : Fin 2) h ↦
    Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne ((SetExtIneq.bool2_ne x x').mp h))

end SetExtIneqRel

/-- A strongly extensional relation-preserving function `f ∈ \mathbf{StrExtFunRel}(X, Y)`. -/
@[ext] structure StrExtFunRel (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v}) :
    Type (max u v) where
  /-- Underlying strongly extensional function. -/
  toStrExtFun : StrExtFun X.toSetIneq Y.toSetIneq
  /-- Preservation of the strict relation: `X.lt x x' → Y.lt (f x) (f x')`. -/
  map_lt' : ∀ ⦃x x' : X⦄, X.lt x x' → Y.lt (toStrExtFun x) (toStrExtFun x')

/-- `FunLike` coercion for `StrExtFunRel`. -/
instance instFunLikeStrExtFunRel {X : SetExtIneqRel.{u}} {Y : SetExtIneqRel.{v}} :
    FunLike (StrExtFunRel X Y) X.toBishopSet.carrier Y.toBishopSet.carrier where
  coe f := f.toStrExtFun
  coe_injective f g h := by cases f; cases g; congr 1; exact DFunLike.ext _ _ (congrFun h)

namespace StrExtFunRel

variable {X : SetExtIneqRel.{u}} {Y : SetExtIneqRel.{v}} {Z : SetExtIneqRel.{w}}

@[simp] lemma coe_toStrExtFun (f : StrExtFunRel X Y) (x : X) : f.toStrExtFun x = f x := rfl
lemma map_rel (f : StrExtFunRel X Y) {x x' : X} (h : x ≈ x') : f x ≈ f x' :=
  f.toStrExtFun.map_rel h
lemma strongExt (f : StrExtFunRel X Y) {x x' : X} (h : Y.ne (f x) (f x')) : X.ne x x' :=
  f.toStrExtFun.strongExt h
lemma map_lt (f : StrExtFunRel X Y) {x x' : X} (h : X.lt x x') : Y.lt (f x) (f x') := f.map_lt' h

/-- Pointwise equivalence on `StrExtFunRel X Y`. -/
instance instSetoid : Setoid (StrExtFunRel X Y) where
  r f g := ∀ x : X, f x ≈ g x
  iseqv := ⟨fun f x ↦ Setoid.refl (f x), fun h x ↦ Setoid.symm (h x),
    fun h₁ h₂ x ↦ Setoid.trans (h₁ x) (h₂ x)⟩
@[simp] lemma rel_iff (f g : StrExtFunRel X Y) : f ≈ g ↔ ∀ x : X, f x ≈ g x := Iff.rfl

/-- Identity map in `StrExtFunRel X X`. -/
def id (X : SetExtIneqRel.{u}) : StrExtFunRel X X where
  toStrExtFun := StrExtFun.id X.toSetIneq
  map_lt' _ _ h := by rw [StrExtFun.id_apply, StrExtFun.id_apply]; exact h
@[simp] lemma id_apply (X : SetExtIneqRel.{u}) (x : X) : id X x = x :=
  StrExtFun.id_apply X.toSetIneq x

/-- Composition of `StrExtFunRel` maps. -/
def comp (g : StrExtFunRel Y Z) (f : StrExtFunRel X Y) : StrExtFunRel X Z where
  toStrExtFun := g.toStrExtFun.comp f.toStrExtFun
  map_lt' _ _ h := by rw [StrExtFun.comp_apply, StrExtFun.comp_apply]; exact g.map_lt (f.map_lt h)
@[simp] lemma comp_apply (g : StrExtFunRel Y Z) (f : StrExtFunRel X Y) (x : X) :
    g.comp f x = g (f x) := StrExtFun.comp_apply g.toStrExtFun f.toStrExtFun x

end StrExtFunRel

/-- Morphisms in `(\mathbf{SetExtIneqRel}, \mathbf{StrExtFunRel})`: `StrExtFunRel` modulo
pointwise equivalence, wrapped as a 1-field structure for `CategoryTheory.Category`. -/
@[ext] structure StrExtRelHom (X Y : SetExtIneqRel.{u}) : Type u where
  /-- Construct a `StrExtRelHom` from a quotient class. -/
  ofQuot ::
  /-- Underlying quotient class of a `StrExtFunRel`. -/
  val : Quotient (StrExtFunRel.instSetoid (X := X) (Y := Y))

namespace StrExtRelHom

/-- Quotient morphism associated to a `StrExtFunRel`. -/
def ofFun {X Y : SetExtIneqRel.{u}} (f : StrExtFunRel X Y) : StrExtRelHom X Y :=
  ⟨Quotient.mk StrExtFunRel.instSetoid f⟩
@[simp] lemma ofFun_eq_iff {X Y : SetExtIneqRel.{u}} (f g : StrExtFunRel X Y) :
    ofFun f = ofFun g ↔ ∀ x : X, f x ≈ g x := by
  rw [StrExtRelHom.ext_iff]; exact Quotient.eq (r := StrExtFunRel.instSetoid)

/-- Composition of `StrExtRelHom` morphisms. -/
def comp {X Y Z : SetExtIneqRel.{u}} (f : StrExtRelHom X Y) (g : StrExtRelHom Y Z) :
    StrExtRelHom X Z :=
  ⟨Quotient.liftOn₂ f.val g.val (fun f' g' ↦ Quotient.mk StrExtFunRel.instSetoid (g'.comp f'))
    fun f₁ _ _ g₂ hf hg ↦ Quotient.sound fun x ↦ by
      rw [StrExtFunRel.comp_apply, StrExtFunRel.comp_apply]
      exact Setoid.trans (hg (f₁ x)) (g₂.map_rel (hf x))⟩
@[simp] lemma comp_ofFun {X Y Z : SetExtIneqRel.{u}} (f : StrExtFunRel X Y)
    (g : StrExtFunRel Y Z) : comp (ofFun f) (ofFun g) = ofFun (g.comp f) := by rfl

/-- Forgetful map sending a `StrExtRelHom` to its underlying morphism in `SetExtIneq`. -/
def toSetExtIneqHom {X Y : SetExtIneqRel.{u}} (f : StrExtRelHom X Y) :
    X.toSetExtIneq ⟶ Y.toSetExtIneq :=
  Quotient.liftOn f.val (fun f' ↦ SetExtIneq.homOf f'.toStrExtFun)
    fun _ _ h ↦ (SetExtIneq.homOf_eq_iff _ _).mpr h
@[simp] lemma toSetExtIneqHom_ofFun {X Y : SetExtIneqRel.{u}} (f : StrExtFunRel X Y) :
    toSetExtIneqHom (ofFun f) = SetExtIneq.homOf f.toStrExtFun := by rfl

end StrExtRelHom

/-- Category instance for `(\mathbf{SetExtIneqRel}, \mathbf{StrExtFunRel})`. -/
instance instCategorySetExtIneqRel : Category.{u, u + 1} SetExtIneqRel.{u} where
  Hom := StrExtRelHom
  id X := StrExtRelHom.ofFun (StrExtFunRel.id X)
  comp := StrExtRelHom.comp
  id_comp f := by
    rcases f with ⟨q⟩; induction q using Quotient.inductionOn with | h _ =>
    refine (StrExtRelHom.ofFun_eq_iff _ _).mpr fun x ↦ ?_
    rw [StrExtFunRel.comp_apply, StrExtFunRel.id_apply]
  comp_id f := by
    rcases f with ⟨q⟩; induction q using Quotient.inductionOn with | h _ =>
    refine (StrExtRelHom.ofFun_eq_iff _ _).mpr fun x ↦ ?_
    rw [StrExtFunRel.comp_apply, StrExtFunRel.id_apply]
  assoc f g h := by
    rcases f with ⟨qf⟩; rcases g with ⟨qg⟩; rcases h with ⟨qh⟩
    induction qf using Quotient.inductionOn with | h f' =>
    induction qg using Quotient.inductionOn with | h g' =>
    induction qh using Quotient.inductionOn with | h h' =>
    refine (StrExtRelHom.ofFun_eq_iff _ _).mpr fun x ↦ ?_
    simp only [StrExtFunRel.comp_apply]; exact Setoid.refl (h' (g' (f' x)))

/-- Forgetful functor `(\mathbf{SetExtIneqRel}, \mathbf{StrExtFunRel}) \to
(\mathbf{SetExtIneq}, \mathbf{StrExtFun})`. -/
def forgetSetExtIneqRelToSetExtIneq : SetExtIneqRel.{u} ⥤ SetExtIneq.{u} where
  obj X := X.toSetExtIneq
  map f := f.toSetExtIneqHom
  map_id X := SetExtIneq.homOf_id X.toSetExtIneq
  map_comp f g := by
    rcases f with ⟨qf⟩; rcases g with ⟨qg⟩
    induction qf using Quotient.inductionOn with | h f' =>
    induction qg using Quotient.inductionOn with | h g' =>
    exact SetExtIneq.homOf_comp f'.toStrExtFun g'.toStrExtFun

/-- Faithfulness of `forgetSetExtIneqRelToSetExtIneq`. -/
instance instFaithfulForgetSetExtIneqRelToSetExtIneq :
    (forgetSetExtIneqRelToSetExtIneq.{u}).Faithful where
  map_injective {X Y} f g h := by
    rcases f with ⟨qf⟩; rcases g with ⟨qg⟩
    induction qf using Quotient.inductionOn with | h f' =>
    induction qg using Quotient.inductionOn with | h g' =>
    exact (StrExtRelHom.ofFun_eq_iff f' g').mpr ((SetExtIneq.homOf_eq_iff _ _).mp h)

/-! ### 2. Existentially and universally well-founded sets -/

/-- The coinductive step condition `Q(x) \stackrel{<_X}{\Rightarrow} P(x)` on `X`. -/
def CoindStep (X : SetExtIneqRel.{u}) (Q P : X → Prop) : Prop :=
  ∀ x : X, Q x → P x ∨ ∃ x' : X, X.lt x' x ∧ Q x'
lemma coindStep_def (X : SetExtIneqRel.{u}) (Q P : X → Prop) :
    CoindStep X Q P = ∀ x : X, Q x → P x ∨ ∃ x' : X, X.lt x' x ∧ Q x' := by rfl
@[simp] lemma coindStep_iff (X : SetExtIneqRel.{u}) (Q P : X → Prop) :
    CoindStep X Q P ↔ ∀ x : X, Q x → P x ∨ ∃ x' : X, X.lt x' x ∧ Q x' := by rfl

namespace SetExtIneqRel

/-- Existential (coinductive) well-foundedness `\exists\mathrm{WF}_X`. -/
def IsExistsWF (X : SetExtIneqRel.{u}) : Prop :=
  ∀ ⦃Q P : X → Prop⦄, IsExtPred Q → IsExtPred P → CoindStep X Q P → (∃ x : X, Q x) → ∃ x : X, P x
lemma isExistsWF_def (X : SetExtIneqRel.{u}) :
    X.IsExistsWF = ∀ ⦃Q P : X → Prop⦄, IsExtPred Q → IsExtPred P →
      CoindStep X Q P → (∃ x : X, Q x) → ∃ x : X, P x := by rfl
@[simp] lemma isExistsWF_iff (X : SetExtIneqRel.{u}) :
    X.IsExistsWF ↔ ∀ ⦃Q P : X → Prop⦄, IsExtPred Q → IsExtPred P →
      CoindStep X Q P → (∃ x : X, Q x) → ∃ x : X, P x := by rfl

/-- Standard universal well-founded induction `\forall\mathrm{WF}_X` for extensional formulas. -/
def IsForallWF (X : SetExtIneqRel.{u}) : Prop :=
  ∀ ⦃P : X → Prop⦄, IsExtPred P → (∀ x : X, (∀ x' : X, X.lt x' x → P x') → P x) → ∀ x : X, P x
lemma isForallWF_def (X : SetExtIneqRel.{u}) :
    X.IsForallWF = ∀ ⦃P : X → Prop⦄, IsExtPred P →
      (∀ x : X, (∀ x' : X, X.lt x' x → P x') → P x) → ∀ x : X, P x := by rfl
@[simp] lemma isForallWF_iff (X : SetExtIneqRel.{u}) :
    X.IsForallWF ↔ ∀ ⦃P : X → Prop⦄, IsExtPred P →
      (∀ x : X, (∀ x' : X, X.lt x' x → P x') → P x) → ∀ x : X, P x := by rfl

/-- Mines–Richman–Ruitenburg `(\forall, \vee)\text{-}\mathrm{WF}_X` for extensional formulas. -/
def IsForallOrWF (X : SetExtIneqRel.{u}) : Prop :=
  ∀ ⦃P : X → Prop⦄, IsExtPred P →
    (∀ x : X, P x ∨ ∃ x' : X, X.lt x' x ∧ (P x' → P x)) → ∀ x : X, P x
lemma isForallOrWF_def (X : SetExtIneqRel.{u}) :
    X.IsForallOrWF = ∀ ⦃P : X → Prop⦄, IsExtPred P →
      (∀ x : X, P x ∨ ∃ x' : X, X.lt x' x ∧ (P x' → P x)) → ∀ x : X, P x := by rfl
@[simp] lemma isForallOrWF_iff (X : SetExtIneqRel.{u}) :
    X.IsForallOrWF ↔ ∀ ⦃P : X → Prop⦄, IsExtPred P →
      (∀ x : X, P x ∨ ∃ x' : X, X.lt x' x ∧ (P x' → P x)) → ∀ x : X, P x := by rfl

/-- Universal well-foundedness constructively implies `(\forall, \vee)`-well-foundedness. -/
theorem IsForallWF.isForallOrWF {X : SetExtIneqRel.{u}} (h : X.IsForallWF) : X.IsForallOrWF := by
  rw [isForallWF_iff] at h; rw [isForallOrWF_iff]
  exact fun _ hP hstep ↦ h hP fun x ih ↦ (hstep x).elim id fun ⟨x', hx', hpx⟩ ↦ hpx (ih x' hx')

/-- Constructive implication `\forall\mathrm{WF}_X \Rightarrow \exists\mathrm{WF}_X` via
Coquand's extensional predicate `R(x) := (Q(x) ∧ CoindStep X Q P) → ∃ z, P(z)`. -/
theorem IsForallWF.isExistsWF {X : SetExtIneqRel.{u}} (h : X.IsForallWF) : X.IsExistsWF := by
  rw [isForallWF_iff] at h; rw [isExistsWF_iff]; intro Q P hQ _ hstep ⟨x₀, hx₀⟩
  let R : X → Prop := fun x ↦ Q x ∧ CoindStep X Q P → ∃ z : X, P z
  have hR : IsExtPred R := by
    rw [isExtPred_iff]; exact fun _ _ hxy hrx ⟨hy, hc⟩ ↦ hrx ⟨(hQ.iff_of_rel hxy).mpr hy, hc⟩
  refine h hR (fun x ih ⟨hqx, hc⟩ ↦ ?_) x₀ ⟨hx₀, hstep⟩
  exact ((coindStep_iff X Q P).mp hc x hqx).elim (fun hpx ↦ ⟨x, hpx⟩)
    fun ⟨x', hx'x, hqx'⟩ ↦ ih x' hx'x ⟨hqx', hc⟩

/-- Classical converse `\exists\mathrm{WF}_X \Rightarrow \forall\mathrm{WF}_X` via
`Q'(x) := ¬ P(x)` and `P'(x) := P(x) ∧ ¬ P(x)`. -/
theorem IsExistsWF.isForallWF {X : SetExtIneqRel.{u}} (h : X.IsExistsWF) : X.IsForallWF := by
  rw [isExistsWF_iff] at h; rw [isForallWF_iff]
  intro P hP hind x₀; refine Classical.byContradiction fun hnx₀ ↦ ?_
  have hQ' : IsExtPred (fun x : X ↦ ¬ P x) := by
    rw [isExtPred_iff]; exact fun _ _ hxy hnx hpy ↦ hnx ((hP.iff_of_rel hxy).mpr hpy)
  have hP' : IsExtPred (fun x : X ↦ P x ∧ ¬ P x) := by
    rw [isExtPred_iff]; exact fun _ _ hxy ⟨hpx, hnx⟩ ↦
      ⟨(hP.iff_of_rel hxy).mp hpx, fun hpy ↦ hnx ((hP.iff_of_rel hxy).mpr hpy)⟩
  have hcoind : CoindStep X (fun x ↦ ¬ P x) (fun x ↦ P x ∧ ¬ P x) := by
    rw [coindStep_iff]; intro x hnx
    rcases Classical.em (∃ x' : X, X.lt x' x ∧ ¬ P x') with hex | hno
    · exact Or.inr hex
    · exact Or.inl ⟨hind x fun x' hx' ↦
        Classical.byContradiction fun hnx' ↦ hno ⟨x', hx', hnx'⟩, hnx⟩
  rcases h hQ' hP' hcoind ⟨x₀, hnx₀⟩ with ⟨_, hpz, hnpz⟩; exact hnpz hpz

/-- `\mathcal{N}` satisfies universal well-founded induction `\forall\mathrm{WF}_{\mathbb{N}}`. -/
theorem nat_isForallWF : nat.IsForallWF := by
  rw [isForallWF_iff]; intro P _ hind (x : ℕ)
  exact WellFounded.induction Nat.lt_wfRel.wf x fun (y : ℕ) ih ↦ hind y ih

/-- `\mathcal{N}` is an existentially well-founded set (`\exists\mathrm{WF}_{\mathbb{N}}`). -/
theorem nat_isExistsWF : nat.IsExistsWF := nat_isForallWF.isExistsWF

end SetExtIneqRel

/-- An object of `\exists\mathbf{WFSet}`: an object of `\mathbf{SetExtIneqRel}` satisfying
`\exists\mathrm{WF}_X`. -/
@[ext] structure ExistsWFSet : Type (u + 1) extends SetExtIneqRel.{u} where
  /-- Proof that `toSetExtIneqRel` satisfies `\exists\mathrm{WF}_X`. -/
  existsWF' : toSetExtIneqRel.IsExistsWF

/-- Coercion of `ExistsWFSet` to its underlying carrier type. -/
instance instCoeSortExistsWFSet : CoeSort ExistsWFSet.{u} (Type u) :=
  ⟨fun X ↦ X.toBishopSet.carrier⟩

/-- Canonical `Setoid` instance on `ExistsWFSet`. -/
instance instSetoidExistsWFSet (X : ExistsWFSet.{u}) : Setoid X := X.toBishopSet.setoid

namespace ExistsWFSet

/-- Morphism wrapper for the full subcategory `(\exists\mathbf{WFSet}, \mathbf{StrExtFunRel})`. -/
@[ext] structure Hom (X Y : ExistsWFSet.{u}) : Type u where
  /-- Construct a morphism from an underlying `StrExtRelHom`. -/
  ofStrExtRelHom ::
  /-- Underlying `StrExtRelHom` on `toSetExtIneqRel`. -/
  hom : StrExtRelHom X.toSetExtIneqRel Y.toSetExtIneqRel

end ExistsWFSet

/-- Category instance for `(\exists\mathbf{WFSet}, \mathbf{StrExtFunRel})`. -/
instance instCategoryExistsWFSet : Category.{u, u + 1} ExistsWFSet.{u} where
  Hom := ExistsWFSet.Hom
  id X := ⟨StrExtRelHom.ofFun (StrExtFunRel.id X.toSetExtIneqRel)⟩
  comp f g := ⟨StrExtRelHom.comp f.hom g.hom⟩
  id_comp {X _} f := ExistsWFSet.Hom.ext (Category.id_comp (X := X.toSetExtIneqRel) f.hom)
  comp_id {_ Y} f := ExistsWFSet.Hom.ext (Category.comp_id (Y := Y.toSetExtIneqRel) f.hom)
  assoc {W X Y Z} f g h := ExistsWFSet.Hom.ext
    (Category.assoc (W := W.toSetExtIneqRel) (X := X.toSetExtIneqRel)
      (Y := Y.toSetExtIneqRel) (Z := Z.toSetExtIneqRel) f.hom g.hom h.hom)

namespace ExistsWFSet

lemma isExistsWF (X : ExistsWFSet.{u}) : X.toSetExtIneqRel.IsExistsWF := X.existsWF'

/-- Construct a morphism in `ExistsWFSet` from a `StrExtFunRel`. -/
def homOf {X Y : ExistsWFSet.{u}} (f : StrExtFunRel X.toSetExtIneqRel Y.toSetExtIneqRel) :
    X ⟶ Y := ⟨StrExtRelHom.ofFun f⟩
@[simp] lemma homOf_eq_iff {X Y : ExistsWFSet.{u}}
    (f g : StrExtFunRel X.toSetExtIneqRel Y.toSetExtIneqRel) :
    homOf (X := X) (Y := Y) f = homOf (X := X) (Y := Y) g ↔ ∀ x : X, f x ≈ g x := by
  change (Hom.ofStrExtRelHom (StrExtRelHom.ofFun f) =
    Hom.ofStrExtRelHom (StrExtRelHom.ofFun g)) ↔ _
  rw [Hom.ext_iff, StrExtRelHom.ofFun_eq_iff]
@[simp] lemma homOf_id (X : ExistsWFSet.{u}) :
    homOf (X := X) (Y := X) (StrExtFunRel.id X.toSetExtIneqRel) = 𝟙 X := by rfl
@[simp] lemma homOf_comp {X Y Z : ExistsWFSet.{u}}
    (f : StrExtFunRel X.toSetExtIneqRel Y.toSetExtIneqRel)
    (g : StrExtFunRel Y.toSetExtIneqRel Z.toSetExtIneqRel) :
    homOf (X := X) (Y := Z) (g.comp f) =
      homOf (X := X) (Y := Y) f ≫ homOf (X := Y) (Y := Z) g := by rfl

lemma hom_ind {X Y : ExistsWFSet.{u}} {motive : (X ⟶ Y) → Prop}
    (h : ∀ f : StrExtFunRel X.toSetExtIneqRel Y.toSetExtIneqRel,
      motive (homOf (X := X) (Y := Y) f)) (q : X ⟶ Y) : motive q := by
  rcases q with ⟨⟨q⟩⟩; induction q using Quotient.inductionOn with | h f' => exact h f'

/-- Canonical natural-number object `\mathcal{N}` in `\exists\mathbf{WFSet}`. -/
@[expose] def nat : ExistsWFSet.{0} := ⟨SetExtIneqRel.nat, SetExtIneqRel.nat_isExistsWF⟩

end ExistsWFSet

/-- Forgetful functor `(\exists\mathbf{WFSet}, \mathbf{StrExtFunRel}) \to
(\mathbf{SetExtIneqRel}, \mathbf{StrExtFunRel})`. -/
def forgetExistsWFSetToSetExtIneqRel : ExistsWFSet.{u} ⥤ SetExtIneqRel.{u} where
  obj X := X.toSetExtIneqRel
  map f := ⟨f.hom.val⟩

/-- Faithfulness of `forgetExistsWFSetToSetExtIneqRel`. -/
instance instFaithfulForgetExistsWFSetToSetExtIneqRel :
    (forgetExistsWFSetToSetExtIneqRel.{u}).Faithful where
  map_injective {X Y} f g h := by
    rcases f with ⟨⟨qf⟩⟩; rcases g with ⟨⟨qg⟩⟩
    injection h with hval; exact ExistsWFSet.Hom.ext (StrExtRelHom.ext hval)

/-- Fullness of `forgetExistsWFSetToSetExtIneqRel`. -/
instance instFullForgetExistsWFSetToSetExtIneqRel :
    (forgetExistsWFSetToSetExtIneqRel.{u}).Full where
  map_surjective f := ⟨⟨⟨f.val⟩⟩, by cases f; rfl⟩

/-! ### 3. Irreflexivity, minimal elements, and descending sequences -/

namespace SetExtIneq

/-- The strong empty extensional subset `\emptyset^{\neq}_X := \{x ∈ X \mid x \neq_X x\}`. -/
def strongEmpty (X : SetExtIneq.{u}) : ExtSet X.toBishopSet where
  carrier := {x : X | X.ne x x}
  mem_congr' _ _ hxy hx := X.ne_congr hxy hxy hx
@[simp] lemma mem_strongEmpty (X : SetExtIneq.{u}) (x : X) :
    x ∈ X.strongEmpty ↔ X.ne x x := ExtSet.mem_mk _ _ x

/-- Strong emptiness of an extensional subset `A ⊆ X`: `A ⊆ \{x ∈ X \mid x \neq_X x\}`. -/
def IsStronglyEmpty {X : SetExtIneq.{u}} (A : ExtSet X.toBishopSet) : Prop := A ≤ X.strongEmpty
lemma isStronglyEmpty_def {X : SetExtIneq.{u}} (A : ExtSet X.toBishopSet) :
    X.IsStronglyEmpty A = (A ≤ X.strongEmpty) := by rfl
@[simp] lemma isStronglyEmpty_iff {X : SetExtIneq.{u}} (A : ExtSet X.toBishopSet) :
    X.IsStronglyEmpty A ↔ ∀ ⦃x : X⦄, x ∈ A → X.ne x x := by
  change (∀ ⦃x : X⦄, x ∈ A → x ∈ X.strongEmpty) ↔ _; simp only [mem_strongEmpty]

end SetExtIneq

namespace SetExtIneqRel

/-- Positive formulation that `A ⊆ X` has no minimal elements: `∀ x ∈ A, ∃ y ∈ A, y <_X x`. -/
def HasNoMinimal {X : SetExtIneqRel.{u}} (A : ExtSet X.toBishopSet) : Prop :=
  ∀ x ∈ A, ∃ y ∈ A, X.lt y x
lemma hasNoMinimal_def {X : SetExtIneqRel.{u}} (A : ExtSet X.toBishopSet) :
    X.HasNoMinimal A = ∀ x ∈ A, ∃ y ∈ A, X.lt y x := by rfl
@[simp] lemma hasNoMinimal_iff {X : SetExtIneqRel.{u}} (A : ExtSet X.toBishopSet) :
    X.HasNoMinimal A ↔ ∀ x ∈ A, ∃ y ∈ A, X.lt y x := by rfl

/-- Minimal-logic irreflexivity `\neg_{\mathbb{N}} (x <_X x)` on an `\exists`-well-founded set,
proved without *ex falso quodlibet* using `Q(z) := z <_X z` and `P(z) := \bot_{\mathbb{N}}`. -/
theorem IsExistsWF.negNat_lt_self {X : SetExtIneqRel.{u}} (hX : X.IsExistsWF) (x : X) :
    negNat (X.lt x x) := by
  rw [negNat_def]; intro hxx
  have hQ : IsExtPred (fun z : X ↦ X.lt z z) := by
    rw [isExtPred_iff]; exact fun _ _ hzw hzz ↦ X.lt_congr hzw hzw hzz
  have hP : IsExtPred (fun _ : X ↦ botNat) := by rw [isExtPred_iff]; exact fun _ _ _ hb ↦ hb
  have hstep : CoindStep X (fun z ↦ X.lt z z) (fun _ ↦ botNat) := by
    rw [coindStep_iff]; exact fun z hzz ↦ Or.inr ⟨z, hzz, hzz⟩
  rcases (isExistsWF_iff X).mp hX hQ hP hstep ⟨x, hxx⟩ with ⟨_, hbot⟩; exact hbot

/-- Standard negation form of irreflexivity `¬ (x <_X x)` on an `\exists`-well-founded set. -/
theorem IsExistsWF.lt_irrefl {X : SetExtIneqRel.{u}} (hX : X.IsExistsWF) (x : X) :
    ¬ X.lt x x := (not_iff_negNat (X.lt x x)).mpr (hX.negNat_lt_self x)

/-- Every extensional subset of an `\exists`-well-founded set with no minimal elements is
strongly empty, proved without *ex falso quodlibet* via `P(z) := z =_X x_0 ∧ z \neq_X z`. -/
theorem IsExistsWF.isStronglyEmpty_of_hasNoMinimal {X : SetExtIneqRel.{u}} (hX : X.IsExistsWF)
    {A : ExtSet X.toBishopSet} (hA : X.HasNoMinimal A) : X.toSetExtIneq.IsStronglyEmpty A := by
  rw [SetExtIneq.isStronglyEmpty_iff]; intro x₀ hx₀
  have hP : IsExtPred (fun z : X ↦ z ≈ x₀ ∧ X.ne z z) := by
    rw [isExtPred_iff]; exact fun _ _ hzw ⟨hzx₀, hzz⟩ ↦
      ⟨Setoid.trans (Setoid.symm hzw) hzx₀, X.ne_congr hzw hzw hzz⟩
  have hstep : CoindStep X (fun z ↦ z ∈ A) (fun z ↦ z ≈ x₀ ∧ X.ne z z) := by
    rw [coindStep_iff]; intro z hz
    rcases (hasNoMinimal_iff A).mp hA z hz with ⟨y, hyA, hyz⟩; exact Or.inr ⟨y, hyz, hyA⟩
  rcases (isExistsWF_iff X).mp hX A.isExtPred hP hstep ⟨x₀, hx₀⟩ with ⟨_, hzx₀, hzz⟩
  exact X.ne_congr hzx₀ hzx₀ hzz

/-- The extensional range `{x ∈ X \mid ∃ n : ℕ, x =_X s n}` of a sequence `s : ℕ → X`. -/
def seqRange {X : SetExtIneqRel.{u}} (s : ℕ → X) : ExtSet X.toBishopSet where
  carrier := {x : X | ∃ n : ℕ, x ≈ s n}
  mem_congr' := fun _ _ hxy ⟨n, hxn⟩ ↦ ⟨n, Setoid.trans (Setoid.symm hxy) hxn⟩
@[simp] lemma mem_seqRange {X : SetExtIneqRel.{u}} (s : ℕ → X) (x : X) :
    x ∈ X.seqRange s ↔ ∃ n : ℕ, x ≈ s n := ExtSet.mem_mk _ _ x

/-- The extensional range of an infinite descending sequence has no minimal elements. -/
theorem hasNoMinimal_seqRange_of_descending {X : SetExtIneqRel.{u}} {s : ℕ → X}
    (hs : ∀ n : ℕ, X.lt (s (n + 1)) (s n)) : X.HasNoMinimal (X.seqRange s) := by
  simp only [hasNoMinimal_iff, mem_seqRange]; rintro x ⟨n, hxn⟩
  exact ⟨s (n + 1), ⟨n + 1, Setoid.refl (s (n + 1))⟩,
    X.lt_congr (Setoid.refl _) (Setoid.symm hxn) (hs n)⟩

/-- If `s : ℕ → X` is an infinite descending sequence in an `\exists`-well-founded set `X`,
then its extensional range `{s n \mid n ∈ ℕ}` is strongly empty. -/
theorem IsExistsWF.isStronglyEmpty_seqRange_of_descending {X : SetExtIneqRel.{u}}
    (hX : X.IsExistsWF) {s : ℕ → X} (hs : ∀ n : ℕ, X.lt (s (n + 1)) (s n)) :
    X.toSetExtIneq.IsStronglyEmpty (X.seqRange s) :=
  hX.isStronglyEmpty_of_hasNoMinimal (hasNoMinimal_seqRange_of_descending hs)

/-- An `\exists`-well-founded set admits no infinite descending sequence `s : ℕ → X`. -/
theorem IsExistsWF.not_exists_descending_seq {X : SetExtIneqRel.{u}} (hX : X.IsExistsWF) :
    ¬ ∃ s : ℕ → X, ∀ n : ℕ, X.lt (s (n + 1)) (s n) := by
  rintro ⟨s, hs⟩
  exact X.toSetIneq.ne_self_false (s 0)
    ((SetExtIneq.isStronglyEmpty_iff (X.seqRange s)).mp
      (hX.isStronglyEmpty_seqRange_of_descending hs)
      ((mem_seqRange s (s 0)).mpr ⟨0, Setoid.refl (s 0)⟩))

/-! ### 4. Transfer along `StrExtFunRel`, subsets, `\mathcal{B}`, and binary products -/

/-- Pullback of existential well-foundedness along `f : Z → X` in `StrExtFunRel` via
`Q_{f, X}(x) := ∃ z, f z =_X x ∧ Q_Z(z)` and `P_{f, X}(x) := ∃ z, f z =_X x ∧ P_Z(z)`. -/
theorem IsExistsWF.of_strExtFunRel {Z : SetExtIneqRel.{u}} {X : SetExtIneqRel.{v}}
    (hX : X.IsExistsWF) (f : StrExtFunRel Z X) : Z.IsExistsWF := by
  rw [isExistsWF_iff] at hX ⊢; intro QZ PZ _ _ hstepZ ⟨z₀, hz₀⟩
  let Qf : X → Prop := fun x ↦ ∃ z : Z, f z ≈ x ∧ QZ z
  let Pf : X → Prop := fun x ↦ ∃ z : Z, f z ≈ x ∧ PZ z
  have hQf : IsExtPred Qf := by
    rw [isExtPred_iff]; exact fun _ _ hxx' ⟨z, hfz, hqz⟩ ↦ ⟨z, Setoid.trans hfz hxx', hqz⟩
  have hPf : IsExtPred Pf := by
    rw [isExtPred_iff]; exact fun _ _ hxx' ⟨z, hfz, hpz⟩ ↦ ⟨z, Setoid.trans hfz hxx', hpz⟩
  have hstepX : CoindStep X Qf Pf := by
    rw [coindStep_iff] at hstepZ ⊢; rintro x ⟨z, hfzx, hqz⟩
    rcases hstepZ z hqz with hpz | ⟨z', hz'z, hqz'⟩
    · exact Or.inl ⟨z, hfzx, hpz⟩
    · exact Or.inr ⟨f z', X.lt_congr (Setoid.refl _) hfzx (f.map_lt hz'z),
        z', Setoid.refl (f z'), hqz'⟩
  rcases hX hQf hPf hstepX ⟨f z₀, z₀, Setoid.refl (f z₀), hz₀⟩ with ⟨_, z, _, hpz⟩
  exact ⟨z, hpz⟩

/-- Pullback of strongness along a morphism `f : Z → X` in `StrExtFunRel`. -/
theorem IsStrong.of_strExtFunRel {Z : SetExtIneqRel.{u}} {X : SetExtIneqRel.{v}}
    (hX : X.IsStrong) (f : StrExtFunRel Z X) : Z.IsStrong := by
  rw [isStrong_iff] at hX ⊢; exact fun _ _ hlt ↦ f.strongExt (hX (f.map_lt hlt))

/-- Induced `SetExtIneqRel` structure on a subset `A : Set X`. -/
@[expose] def subset (X : SetExtIneqRel.{u}) (A : Set X) : SetExtIneqRel.{u} where
  toBishopSet := @BishopSet.of {x : X // x ∈ A} (Setoid.comap Subtype.val X.toBishopSet.setoid)
  ne a b := X.ne a.1 b.1
  irrefl' _ _ heq hne := X.toSetIneq.irrefl heq hne
  symm' _ _ hne := X.toSetIneq.ne_symm hne
  ne_congr' _ _ _ _ ha hb hne := X.ne_congr ha hb hne
  lt a b := X.lt a.1 b.1
  lt_congr' _ _ _ _ ha hb hlt := X.lt_congr ha hb hlt
@[simp] lemma subset_rel_iff (X : SetExtIneqRel.{u}) (A : Set X) (a b : X.subset A) :
    a ≈ b ↔ a.1 ≈ b.1 := Iff.rfl
@[simp] lemma subset_ne (X : SetExtIneqRel.{u}) (A : Set X) (a b : X.subset A) :
    (X.subset A).ne a b ↔ X.ne a.1 b.1 := Iff.rfl
@[simp] lemma subset_lt (X : SetExtIneqRel.{u}) (A : Set X) (a b : X.subset A) :
    (X.subset A).lt a b ↔ X.lt a.1 b.1 := Iff.rfl

/-- Canonical inclusion `(A, =_A, \neq_A, <_A) \hookrightarrow X` in `StrExtFunRel`. -/
def subsetIncl (X : SetExtIneqRel.{u}) (A : Set X) : StrExtFunRel (X.subset A) X where
  toStrExtFun := ⟨⟨Subtype.val, fun _ _ h ↦ h⟩, fun _ _ h ↦ h⟩
  map_lt' _ _ h := h
@[simp] lemma subsetIncl_apply (X : SetExtIneqRel.{u}) (A : Set X) (a : X.subset A) :
    X.subsetIncl A a = a.1 := by rfl

/-- Any subset of an `\exists`-well-founded set with the restricted structure is
`\exists`-well-founded. -/
theorem IsExistsWF.subset {X : SetExtIneqRel.{u}} (hX : X.IsExistsWF) (A : Set X) :
    (X.subset A).IsExistsWF := hX.of_strExtFunRel (X.subsetIncl A)

/-- Any subset of a strong `SetExtIneqRel` is strong. -/
theorem IsStrong.subset {X : SetExtIneqRel.{u}} (hX : X.IsStrong) (A : Set X) :
    (X.subset A).IsStrong := hX.of_strExtFunRel (X.subsetIncl A)

/-- Canonical `StrExtFunRel` embedding `\mathcal{B} \hookrightarrow \mathcal{N}` (`i ↦ i.val`). -/
def bool2ToNat : StrExtFunRel bool2 nat where
  toStrExtFun := ⟨⟨Fin.val, fun (i j : Fin 2) h ↦
      (BishopSet.ofEq_rel _ _).mpr (congrArg Fin.val ((BishopSet.ofEq_rel i j).mp h))⟩,
    fun (i j : Fin 2) h ↦ (SetExtIneq.bool2_ne i j).mpr
      (Fin.ne_of_val_ne ((SetExtIneq.nat_ne _ _).mp h))⟩
  map_lt' _ _ h := h
@[simp] lemma bool2ToNat_apply (i : Fin 2) : bool2ToNat i = (i : ℕ) := by rfl

/-- The Boolean object `\mathcal{B}` is existentially well-founded. -/
theorem bool2_isExistsWF : bool2.IsExistsWF := nat_isExistsWF.of_strExtFunRel bool2ToNat

/-- Coordinatewise `Setoid` on `X × Y` for `X, Y ∈ \mathbf{SetExtIneqRel}`. -/
@[expose] def prodSetoid (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v}) : Setoid (X × Y) where
  r p q := p.1 ≈ q.1 ∧ p.2 ≈ q.2
  iseqv := ⟨fun p ↦ ⟨Setoid.refl p.1, Setoid.refl p.2⟩,
    fun h ↦ ⟨Setoid.symm h.1, Setoid.symm h.2⟩,
    fun h₁ h₂ ↦ ⟨Setoid.trans h₁.1 h₂.1, Setoid.trans h₁.2 h₂.2⟩⟩

/-- Binary product `X × Y` in `\mathbf{SetExtIneqRel}` with coordinatewise equality, disjunctive
inequality `x \neq_X x' ∨ y \neq_Y y'`, and conjunctive relation `x <_X x' ∧ y <_Y y'`. -/
@[expose] def prod (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v}) : SetExtIneqRel.{max u v} where
  toBishopSet := @BishopSet.of (X × Y) (prodSetoid X Y)
  ne p q := X.ne p.1 q.1 ∨ Y.ne p.2 q.2
  irrefl' _ _ heq hne := hne.elim (X.toSetIneq.irrefl heq.1) (Y.toSetIneq.irrefl heq.2)
  symm' _ _ hne := hne.elim (Or.inl ∘ X.toSetIneq.ne_symm) (Or.inr ∘ Y.toSetIneq.ne_symm)
  ne_congr' _ _ _ _ hp hq hne :=
    hne.elim (Or.inl ∘ X.ne_congr hp.1 hq.1) (Or.inr ∘ Y.ne_congr hp.2 hq.2)
  lt p q := X.lt p.1 q.1 ∧ Y.lt p.2 q.2
  lt_congr' _ _ _ _ hp hq hlt := ⟨X.lt_congr hp.1 hq.1 hlt.1, Y.lt_congr hp.2 hq.2 hlt.2⟩
@[simp] lemma prod_rel_iff (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v}) (p q : X.prod Y) :
    p ≈ q ↔ p.1 ≈ q.1 ∧ p.2 ≈ q.2 := Iff.rfl
@[simp] lemma prod_ne (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v}) (p q : X.prod Y) :
    (X.prod Y).ne p q ↔ X.ne p.1 q.1 ∨ Y.ne p.2 q.2 := Iff.rfl
@[simp] lemma prod_lt (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v}) (p q : X.prod Y) :
    (X.prod Y).lt p q ↔ X.lt p.1 q.1 ∧ Y.lt p.2 q.2 := Iff.rfl

/-- First projection `\mathrm{pr}_X : X × Y → X` in `StrExtFunRel`. -/
def prodFst (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v}) : StrExtFunRel (X.prod Y) X where
  toStrExtFun := ⟨⟨Prod.fst, fun _ _ h ↦ h.1⟩, fun _ _ h ↦ Or.inl h⟩
  map_lt' _ _ h := h.1
@[simp] lemma prodFst_apply (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v}) (p : X.prod Y) :
    prodFst X Y p = p.1 := by rfl

/-- Second projection `\mathrm{pr}_Y : X × Y → Y` in `StrExtFunRel`. -/
def prodSnd (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v}) : StrExtFunRel (X.prod Y) Y where
  toStrExtFun := ⟨⟨Prod.snd, fun _ _ h ↦ h.2⟩, fun _ _ h ↦ Or.inr h⟩
  map_lt' _ _ h := h.2
@[simp] lemma prodSnd_apply (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v}) (p : X.prod Y) :
    prodSnd X Y p = p.2 := by rfl

/-- If `X` is `\exists`-well-founded, then `X × Y` is `\exists`-well-founded. -/
theorem prod_isExistsWF_left {X : SetExtIneqRel.{u}} {Y : SetExtIneqRel.{v}}
    (hX : X.IsExistsWF) : (X.prod Y).IsExistsWF := hX.of_strExtFunRel (prodFst X Y)

/-- If `Y` is `\exists`-well-founded, then `X × Y` is `\exists`-well-founded. -/
theorem prod_isExistsWF_right {X : SetExtIneqRel.{u}} {Y : SetExtIneqRel.{v}}
    (hY : Y.IsExistsWF) : (X.prod Y).IsExistsWF := hY.of_strExtFunRel (prodSnd X Y)

/-- If `X` is strong, then `X × Y` is strong. -/
theorem prod_isStrong_left {X : SetExtIneqRel.{u}} {Y : SetExtIneqRel.{v}}
    (hX : X.IsStrong) : (X.prod Y).IsStrong := hX.of_strExtFunRel (prodFst X Y)

/-- If `Y` is strong, then `X × Y` is strong. -/
theorem prod_isStrong_right {X : SetExtIneqRel.{u}} {Y : SetExtIneqRel.{v}}
    (hY : Y.IsStrong) : (X.prod Y).IsStrong := hY.of_strExtFunRel (prodSnd X Y)

/-- Universal pairing map `\langle f, g \rangle : T → X × Y` in `StrExtFunRel`. -/
def prodLift {T : SetExtIneqRel.{w}} {X : SetExtIneqRel.{u}} {Y : SetExtIneqRel.{v}}
    (f : StrExtFunRel T X) (g : StrExtFunRel T Y) : StrExtFunRel T (X.prod Y) where
  toStrExtFun := ⟨⟨fun t ↦ (f t, g t), fun _ _ h ↦ ⟨f.map_rel h, g.map_rel h⟩⟩,
    fun _ _ h ↦ h.elim (fun hx ↦ f.strongExt hx) (fun hy ↦ g.strongExt hy)⟩
  map_lt' _ _ h := ⟨f.map_lt h, g.map_lt h⟩
@[simp] lemma prodLift_apply {T : SetExtIneqRel.{w}} {X : SetExtIneqRel.{u}}
    {Y : SetExtIneqRel.{v}} (f : StrExtFunRel T X) (g : StrExtFunRel T Y) (t : T) :
    prodLift f g t = (f t, g t) := by rfl

/-- Quotient-level universal pairing morphism `T ⟶ X × Y` in `SetExtIneqRel`. -/
def prodLiftHom {T X Y : SetExtIneqRel.{u}} (f : T ⟶ X) (g : T ⟶ Y) : T ⟶ X.prod Y :=
  ⟨Quotient.liftOn₂ f.val g.val
    (fun f' g' ↦ Quotient.mk StrExtFunRel.instSetoid (prodLift f' g'))
    fun _ _ _ _ hf hg ↦ Quotient.sound fun t ↦ ⟨hf t, hg t⟩⟩
@[simp] lemma prodLiftHom_ofFun {T X Y : SetExtIneqRel.{u}}
    (f : StrExtFunRel T X) (g : StrExtFunRel T Y) :
    prodLiftHom (StrExtRelHom.ofFun f) (StrExtRelHom.ofFun g) =
      StrExtRelHom.ofFun (prodLift f g) := by rfl

private lemma prodLiftHom_fst {T X Y : SetExtIneqRel.{u}} (f : T ⟶ X) (g : T ⟶ Y) :
    prodLiftHom f g ≫ StrExtRelHom.ofFun (prodFst X Y) = f := by
  rcases f with ⟨qf⟩; rcases g with ⟨qg⟩
  induction qf using Quotient.inductionOn with | h _ =>
  induction qg using Quotient.inductionOn with | h _ =>
  refine (StrExtRelHom.ofFun_eq_iff _ _).mpr fun _ ↦ ?_
  rw [StrExtFunRel.comp_apply, prodFst_apply, prodLift_apply]
private lemma prodLiftHom_snd {T X Y : SetExtIneqRel.{u}} (f : T ⟶ X) (g : T ⟶ Y) :
    prodLiftHom f g ≫ StrExtRelHom.ofFun (prodSnd X Y) = g := by
  rcases f with ⟨qf⟩; rcases g with ⟨qg⟩
  induction qf using Quotient.inductionOn with | h _ =>
  induction qg using Quotient.inductionOn with | h _ =>
  refine (StrExtRelHom.ofFun_eq_iff _ _).mpr fun _ ↦ ?_
  rw [StrExtFunRel.comp_apply, prodSnd_apply, prodLift_apply]
private lemma prodLiftHom_uniq {T X Y : SetExtIneqRel.{u}} (f : T ⟶ X) (g : T ⟶ Y)
    (m : T ⟶ X.prod Y) (hm₁ : m ≫ StrExtRelHom.ofFun (prodFst X Y) = f)
    (hm₂ : m ≫ StrExtRelHom.ofFun (prodSnd X Y) = g) : m = prodLiftHom f g := by
  rcases f with ⟨qf⟩; rcases g with ⟨qg⟩; rcases m with ⟨qm⟩
  induction qf using Quotient.inductionOn with | h _ =>
  induction qg using Quotient.inductionOn with | h _ =>
  induction qm using Quotient.inductionOn with | h _ =>
  have h₁ := (StrExtRelHom.ofFun_eq_iff _ _).mp hm₁
  have h₂ := (StrExtRelHom.ofFun_eq_iff _ _).mp hm₂
  refine (StrExtRelHom.ofFun_eq_iff _ _).mpr fun t ↦ ?_
  have h₁t := h₁ t; rw [StrExtFunRel.comp_apply, prodFst_apply] at h₁t
  have h₂t := h₂ t; rw [StrExtFunRel.comp_apply, prodSnd_apply] at h₂t; exact ⟨h₁t, h₂t⟩

/-- Binary product cone `X × Y` with projections `\mathrm{pr}_X` and `\mathrm{pr}_Y` in
`SetExtIneqRel`. -/
def prodBinaryFan (X Y : SetExtIneqRel.{u}) : Limits.BinaryFan X Y :=
  Limits.BinaryFan.mk (P := X.prod Y)
    (StrExtRelHom.ofFun (prodFst X Y)) (StrExtRelHom.ofFun (prodSnd X Y))

/-- `X.prod Y` is a categorical binary product of `X` and `Y` in `SetExtIneqRel`. -/
def prodBinaryFanIsLimit (X Y : SetExtIneqRel.{u}) : Limits.IsLimit (prodBinaryFan X Y) :=
  Limits.BinaryFan.IsLimit.mk (prodBinaryFan X Y)
    (fun f g ↦ prodLiftHom f g) (fun f g ↦ prodLiftHom_fst f g) (fun f g ↦ prodLiftHom_snd f g)
    (fun f g m hm₁ hm₂ ↦ prodLiftHom_uniq f g m hm₁ hm₂)

end SetExtIneqRel

namespace ExistsWFSet

/-- Restricted `\exists`-well-founded set on a subset `A : Set X`. -/
@[expose] def subset (X : ExistsWFSet.{u}) (A : Set X) : ExistsWFSet.{u} :=
  ⟨X.toSetExtIneqRel.subset A, X.isExistsWF.subset A⟩

/-- Canonical two-element Boolean object `\mathcal{B}` in `\exists\mathbf{WFSet}`. -/
@[expose] def bool2 : ExistsWFSet.{0} := ⟨SetExtIneqRel.bool2, SetExtIneqRel.bool2_isExistsWF⟩

/-- Binary product of two `\exists`-well-founded sets. -/
@[expose] def prod (X : ExistsWFSet.{u}) (Y : ExistsWFSet.{v}) : ExistsWFSet.{max u v} :=
  ⟨X.toSetExtIneqRel.prod Y.toSetExtIneqRel, SetExtIneqRel.prod_isExistsWF_left X.isExistsWF⟩

/-- Binary product cone `X × Y` with projections `\mathrm{pr}_X` and `\mathrm{pr}_Y` in
`ExistsWFSet`. -/
def prodBinaryFan (X Y : ExistsWFSet.{u}) : Limits.BinaryFan X Y :=
  Limits.BinaryFan.mk (P := X.prod Y)
    (homOf (SetExtIneqRel.prodFst X.toSetExtIneqRel Y.toSetExtIneqRel))
    (homOf (SetExtIneqRel.prodSnd X.toSetExtIneqRel Y.toSetExtIneqRel))

/-- `X.prod Y` is a categorical binary product of `X` and `Y` in `ExistsWFSet`. -/
def prodBinaryFanIsLimit (X Y : ExistsWFSet.{u}) : Limits.IsLimit (prodBinaryFan X Y) :=
  Limits.BinaryFan.IsLimit.mk (prodBinaryFan X Y)
    (fun f g ↦ ⟨SetExtIneqRel.prodLiftHom f.hom g.hom⟩)
    (fun f g ↦ Hom.ext (SetExtIneqRel.prodLiftHom_fst f.hom g.hom))
    (fun f g ↦ Hom.ext (SetExtIneqRel.prodLiftHom_snd f.hom g.hom))
    (fun f g m hm₁ hm₂ ↦ Hom.ext (SetExtIneqRel.prodLiftHom_uniq f.hom g.hom m.hom
      (congrArg Hom.hom hm₁) (congrArg Hom.hom hm₂)))

end ExistsWFSet

/-! ### 5. Counterexample for the unedited product inequality formula -/

/-- The unedited product inequality formula `x \neq_X x' ∨ y <_Y y'` with `<_Y` in place of
`\neq_Y`. -/
def rawProdNe (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v}) (p q : X × Y) : Prop :=
  X.ne p.1 q.1 ∨ Y.lt p.2 q.2
lemma rawProdNe_def (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v}) (p q : X × Y) :
    rawProdNe X Y p q = (X.ne p.1 q.1 ∨ Y.lt p.2 q.2) := by rfl
@[simp] lemma rawProdNe_iff (X : SetExtIneqRel.{u}) (Y : SetExtIneqRel.{v}) (p q : X × Y) :
    rawProdNe X Y p q ↔ X.ne p.1 q.1 ∨ Y.lt p.2 q.2 := by rfl

/-- On `\mathcal{N} × \mathcal{N}`, `rawProdNe` holds for `((0, 0), (0, 1))` but fails for
`((0, 1), (0, 0))`, refuting symmetry `(\mathrm{Ineq}_2)`. -/
theorem rawProdNe_not_symm_nat :
    rawProdNe SetExtIneqRel.nat SetExtIneqRel.nat ((0 : ℕ), (0 : ℕ)) ((0 : ℕ), (1 : ℕ)) ∧
      ¬ rawProdNe SetExtIneqRel.nat SetExtIneqRel.nat ((0 : ℕ), (1 : ℕ)) ((0 : ℕ), (0 : ℕ)) := by
  refine ⟨Or.inr ((SetExtIneqRel.nat_lt 0 1).mpr (by decide)), ?_⟩
  rw [rawProdNe_iff]; rintro (h1 | h2)
  · exact ((SetExtIneq.nat_ne 0 0).mp h1) rfl
  · exact Nat.not_lt_zero 1 ((SetExtIneqRel.nat_lt 1 0).mp h2)

/-- Under `rawProdNe` on `\mathcal{N} × \mathcal{N}`, `Prod.snd` fails strong extensionality at
`p = (0, 1)` and `q = (0, 0)`. -/
theorem rawProdNe_snd_not_strongExt_nat :
    ¬ (∀ p q : ℕ × ℕ, SetExtIneqRel.nat.ne p.2 q.2 →
      rawProdNe SetExtIneqRel.nat SetExtIneqRel.nat p q) :=
  fun h ↦ rawProdNe_not_symm_nat.2 (h (0, 1) (0, 0) ((SetExtIneq.nat_ne 1 0).mpr (by decide)))

end Papers.arxiv_2506_16433
