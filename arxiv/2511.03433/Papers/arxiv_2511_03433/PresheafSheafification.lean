module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arvid Siqveland, "Categorical construction
   of Schemes", arXiv:2511.03433, https://arxiv.org/abs/2511.03433v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.CategoryTheory.ConcreteCategory.ReflectsIso
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.FreeRing
public import Mathlib.Topology.Order
public import Mathlib.Topology.Sheaves.Sheaf
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Topology.Sheaves.SheafCondition.OpensLeCover
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Presheaves, Corepresentability, and Sheafification on Topological Spaces

This module formalizes Section 2 of Arvid Siqveland, *Categorical construction of Schemes*
(`arXiv:2511.03433v1`), on canonical `Mathlib` carriers.

We work with presheaves `F : TopCat.Presheaf C X` valued in concrete categories `C` whose
forgetful functor `forget C : C ⥤ Type*` is corepresentable by an object `P : C`
(`(forget C).CorepresentableBy P`), verify the paper's corepresenting witnesses for groups
(`GrpCat`), abelian groups (`AddCommGrpCat`), associative rings (`RingCat`), and commutative
rings (`CommRingCat`), formalize Definition 1 via corepresented separation and gluing
(`IsCorepresentedSheaf` and the zero-morphism form `IsAbelianCorepresentedSheaf`), and prove
equivalence with `TopCat.Presheaf.IsSheaf`.

We further establish the universal property of sheafification (`associatedSheaf`,
`toAssociatedSheaf`, `associatedSheaf_universal`, Lemma 1 / Definition 2) and the stalk
isomorphism `(associatedSheaf F).presheaf.stalk x ≅ F.stalk x` (`associatedSheafStalkIso`,
Definition 3 / Lemma 2). Finally, we formalize counterexamples and a sufficient positive
condition for the proof of Lemma 1 regarding inverse limits over strictly contained open subsets.

All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_03433.grpCatCorepresentableBy`,
  `Papers.arxiv_2511_03433.addCommGrpCatCorepresentableBy`,
  `Papers.arxiv_2511_03433.ringCatCorepresentableBy`, and
  `Papers.arxiv_2511_03433.commRingCatCorepresentableBy`: corepresentability of forgetful
  functors for `GrpCat`, `AddCommGrpCat`, `RingCat`, and `CommRingCat`.
* `Papers.arxiv_2511_03433.IsCorepresentedSeparated`,
  `Papers.arxiv_2511_03433.IsCorepresentedGluing`,
  `Papers.arxiv_2511_03433.IsCorepresentedSheaf`, and
  `Papers.arxiv_2511_03433.IsAbelianCorepresentedSheaf`: Definition 1 sheaf conditions via
  maps out of a corepresenting object `P`.
* `Papers.arxiv_2511_03433.isCorepresentedSheaf_iff_isSheaf` and
  `Papers.arxiv_2511_03433.isAbelianCorepresentedSheaf_iff_isSheaf`: equivalence of
  corepresented sheaf conditions with `TopCat.Presheaf.IsSheaf`.
* `Papers.arxiv_2511_03433.associatedSheaf`,
  `Papers.arxiv_2511_03433.toAssociatedSheaf`, and
  `Papers.arxiv_2511_03433.associatedSheaf_universal`: Lemma 1 and Definition 2.
* `Papers.arxiv_2511_03433.strictSubopenLimitObj`,
  `Papers.arxiv_2511_03433.strictSubopenLimit_not_iso_constantSheaf`,
  `Papers.arxiv_2511_03433.not_isSheaf_strictSubopenLimitPresheaf_constantSheaf`, and
  `Papers.arxiv_2511_03433.strictSubopenLimit_isIso_of_iSup_eq`: counterexamples and
  sufficient positive condition for the strict-subopen limit formula in Lemma 1's proof.
* `Papers.arxiv_2511_03433.stalk_universal`,
  `Papers.arxiv_2511_03433.associatedSheafStalkIso`, and
  `Papers.arxiv_2511_03433.germ_comp_associatedSheafStalkIso_inv`: Definition 3 and Lemma 2.

## Source correspondence

* `S250.tex` (`arXiv:2511.03433v1`), Section 2, lines 43–83.

## Formalization Notes

* In `S250.tex` (`arXiv:2511.03433v1`, Section 2, lines 64–70),
  the proof of Lemma 1 proposes defining the associated sheaf by
  $\mathcal{F}(U) = \varprojlim_{V \subsetneq U} F(V)$, taking the limit over strictly
  contained open subsets $V \subsetneq U$. This fails even when $F$ is already a sheaf: on
  a discrete two-point space $X = \mathrm{ULift}\,\mathrm{Bool}$ and the open singleton
  $U = \{\mathrm{true}\}$, the only strictly smaller open subset is $V = \emptyset$, so
  $\varprojlim_{V \subsetneq U} F(V) \cong F(\emptyset) = 0$ is terminal, whereas for the
  constant sheaf $\underline{\mathbb{Z}}$ we have $F(U) \cong \mathbb{Z} \neq 0$
  (`strictSubopenLimit_not_iso_constantSheaf`), and the resulting presheaf
  `strictSubopenLimitPresheaf F.presheaf` itself fails to be a sheaf
  (`not_isSheaf_strictSubopenLimitPresheaf_constantSheaf`). The limit formula does recover
  $F(U)$ when $F$ is a sheaf and $U$ is covered by its strictly contained open subsets,
  $U = \bigcup_{V \subsetneq U} V$ (`strictSubopenLimit_isIso_of_iSup_eq`), while general
  sheafification is given by `CategoryTheory.presheafToSheaf` (`associatedSheaf`).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopologicalSpace.Opens

namespace Papers.arxiv_2511_03433

section CorepresentableConcreteCategories

universe u

/-- Corepresentability of the forgetful functor on `GrpCat.{u}` by
`ULift.{u} (Multiplicative ℤ)`. -/
def grpCatCorepresentableBy :
    (forget GrpCat.{u}).CorepresentableBy (GrpCat.of (ULift.{u} (Multiplicative ℤ))) :=
  Functor.corepresentableByEquiv.symm GrpCat.coyonedaObjIsoForget

/-- The free group on one generator in universe `u` is multiplicatively isomorphic to
`ULift.{u} (Multiplicative ℤ)`. -/
def freeGroupPUnitEquivULiftMultiplicativeInt :
    FreeGroup PUnit.{u + 1} ≃* ULift.{u} (Multiplicative ℤ) :=
  FreeGroup.mulEquivIntOfUnique.trans MulEquiv.ulift.symm

/-- Isomorphism in `GrpCat.{u}` between the free group on one element and
`ULift.{u} (Multiplicative ℤ)`. -/
def grpCatFreeGroupPUnitIso :
    GrpCat.of (FreeGroup PUnit.{u + 1}) ≅ GrpCat.of (ULift.{u} (Multiplicative ℤ)) :=
  freeGroupPUnitEquivULiftMultiplicativeInt.toGrpIso

/-- Corepresentability of `forget GrpCat.{u}` by the free group on one generator
`FreeGroup PUnit.{u + 1}`. -/
def grpCatFreeGroupCorepresentableBy :
    (forget GrpCat.{u}).CorepresentableBy (GrpCat.of (FreeGroup PUnit.{u + 1})) where
  homEquiv {G} :=
    { toFun := fun φ ↦ φ (FreeGroup.of PUnit.unit)
      invFun := fun g ↦ GrpCat.ofHom (FreeGroup.lift (fun _ ↦ g))
      left_inv := fun φ ↦ by
        ext x
        simp
      right_inv := fun g ↦ by
        simp }
  homEquiv_comp {G G'} g f := rfl

/-- Corepresentability of the forgetful functor on `AddCommGrpCat.{u}` by `ULift.{u} ℤ`. -/
def addCommGrpCatCorepresentableBy :
    (forget AddCommGrpCat.{u}).CorepresentableBy (AddCommGrpCat.of (ULift.{u} ℤ)) :=
  Functor.corepresentableByEquiv.symm AddCommGrpCat.coyonedaObjIsoForget

@[simp]
theorem addCommGrpCatCorepresentableBy_homEquiv_zero (G : AddCommGrpCat.{u}) :
    addCommGrpCatCorepresentableBy.homEquiv (0 : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ G) = 0 := by
  change (AddCommGrpCat.coyonedaObjIsoForget.hom.app G)
    (0 : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ G) = 0
  dsimp [AddCommGrpCat.coyonedaObjIsoForget]
  change (uliftZMultiplesHom G.carrier).symm (0 : ULift.{u} ℤ →+ G.carrier) = 0
  rw [Equiv.symm_apply_eq]
  ext
  simp

/-- Corepresentability of the forgetful functor on `RingCat.{u}` by the free ring on one
generator `FreeRing PUnit.{u + 1}`. -/
def ringCatCorepresentableBy :
    (forget RingCat.{u}).CorepresentableBy (RingCat.of (FreeRing PUnit.{u + 1})) where
  homEquiv {R} :=
    { toFun := fun φ ↦ φ (FreeRing.of PUnit.unit)
      invFun := fun r ↦ RingCat.ofHom (FreeRing.lift (fun _ ↦ r))
      left_inv := fun φ ↦ by
        ext x
        simp
      right_inv := fun r ↦ by
        simp }
  homEquiv_comp {R R'} g f := rfl

/-- Ring isomorphism between `FreeRing PUnit.{u + 1}` and `ULift.{u} ℤ[X]`, witnessing that
the free ring on one generator is the univariate integer polynomial ring `ℤ[x]`. -/
def freeRingPUnitEquivULiftPolynomialInt : FreeRing PUnit.{u + 1} ≃+* ULift.{u} (Polynomial ℤ) :=
  _root_.freeRingPUnitEquivPolynomialInt.trans ULift.ringEquiv.symm

/-- Isomorphism in `RingCat.{u}` between `FreeRing PUnit.{u + 1}` and `ULift.{u} ℤ[X]`. -/
def ringCatFreeRingPUnitIsoULiftPolynomialInt :
    RingCat.of (FreeRing PUnit.{u + 1}) ≅ RingCat.of (ULift.{u} (Polynomial ℤ)) :=
  freeRingPUnitEquivULiftPolynomialInt.toRingCatIso

/-- Isomorphism in `RingCat.{0}` between `FreeRing PUnit.{1}` and `ℤ[X]`. -/
def ringCatFreeRingPUnitIsoPolynomialInt :
    RingCat.of (FreeRing PUnit.{1}) ≅ RingCat.of (Polynomial ℤ) :=
  (_root_.freeRingPUnitEquivPolynomialInt).toRingCatIso

/-- Corepresentability of `forget RingCat.{0}` directly by the integer polynomial ring
`ℤ[X]`. -/
def ringCatPolynomialCorepresentableBy :
    (forget RingCat.{0}).CorepresentableBy (RingCat.of (Polynomial ℤ)) where
  homEquiv {R} :=
    (Iso.homCongr ringCatFreeRingPUnitIsoPolynomialInt.symm (Iso.refl R)).trans
      ringCatCorepresentableBy.homEquiv
  homEquiv_comp {R R'} g f := by
    simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id,
      ← Category.assoc, ringCatCorepresentableBy.homEquiv_comp]

/-- Corepresentability of the forgetful functor on `CommRingCat.{u}` by
`FreeCommRing PUnit.{u + 1}`. -/
def commRingCatCorepresentableBy :
    (forget CommRingCat.{u}).CorepresentableBy (CommRingCat.of (FreeCommRing PUnit.{u + 1})) where
  homEquiv {R} :=
    { toFun := fun φ ↦ φ (FreeCommRing.of PUnit.unit)
      invFun := fun r ↦ CommRingCat.ofHom (FreeCommRing.lift (fun _ ↦ r))
      left_inv := fun φ ↦ by
        ext x
        simp
      right_inv := fun r ↦ by
        simp }
  homEquiv_comp {R R'} g f := rfl

/-- Corepresentability of the forgetful functor on `CommRingCat.{u}` by
`MvPolynomial PUnit.{u + 1} ℤ`. -/
def commRingCatMvPolynomialCorepresentableBy :
    (forget CommRingCat.{u}).CorepresentableBy
      (CommRingCat.of (MvPolynomial PUnit.{u + 1} ℤ)) where
  homEquiv {R} :=
    { toFun := fun φ ↦ φ (MvPolynomial.X PUnit.unit)
      invFun := fun r ↦
        CommRingCat.ofHom (MvPolynomial.eval₂Hom (Int.castRingHom R) (fun _ ↦ r))
      left_inv := fun φ ↦ by
        apply CommRingCat.hom_ext
        ext x
        · simp
        · simp
      right_inv := fun r ↦ by
        simp }
  homEquiv_comp {R R'} g f := rfl

/-- Isomorphism in `CommRingCat.{u}` between `FreeCommRing PUnit.{u + 1}` and
`MvPolynomial PUnit.{u + 1} ℤ`. -/
def commRingCatFreeCommRingIsoMvPolynomial :
    CommRingCat.of (FreeCommRing PUnit.{u + 1}) ≅
      CommRingCat.of (MvPolynomial PUnit.{u + 1} ℤ) :=
  (freeCommRingEquivMvPolynomialInt PUnit.{u + 1}).toCommRingCatIso

end CorepresentableConcreteCategories

section DefinitionOne

universe w v u t

/-- Separation condition (generalized without zero morphisms) with respect to a corepresenting
object `P : C`: two morphisms `P ⟶ F(U)` agreeing on every member of an open cover of `U` are
equal. -/
def IsCorepresentedSeparated {C : Type u} [Category.{v} C] {X : TopCat.{w}} (P : C)
    (F : TopCat.Presheaf C X) : Prop :=
  ∀ (U : Opens X) {ι : Type w} (V : ι → Opens X) (hVU : ∀ i, V i ≤ U),
    U ≤ iSup V → ∀ s₁ s₂ : P ⟶ F.obj (op U),
      (∀ i, s₁ ≫ F.map (homOfLE (hVU i)).op = s₂ ≫ F.map (homOfLE (hVU i)).op) → s₁ = s₂

theorem isCorepresentedSeparated_def {C : Type u} [Category.{v} C] {X : TopCat.{w}} (P : C)
    (F : TopCat.Presheaf C X) :
    IsCorepresentedSeparated P F ↔
      ∀ (U : Opens X) {ι : Type w} (V : ι → Opens X) (hVU : ∀ i, V i ≤ U),
        U ≤ iSup V → ∀ s₁ s₂ : P ⟶ F.obj (op U),
          (∀ i, s₁ ≫ F.map (homOfLE (hVU i)).op = s₂ ≫ F.map (homOfLE (hVU i)).op) → s₁ = s₂ :=
  Iff.rfl

/-- Gluing condition (Definition 1, (2)) with respect to a corepresenting object `P : C`: every
pairwise compatible family `s_i : P ⟶ F(V_i)` on an open cover `{V_i}` of `U` lifts to a section
`s : P ⟶ F(U)`. -/
def IsCorepresentedGluing {C : Type u} [Category.{v} C] {X : TopCat.{w}} (P : C)
    (F : TopCat.Presheaf C X) : Prop :=
  ∀ (U : Opens X) {ι : Type w} (V : ι → Opens X) (hVU : ∀ i, V i ≤ U),
    U ≤ iSup V → ∀ s : ∀ i, P ⟶ F.obj (op (V i)),
      (∀ i j,
        s i ≫ F.map (Opens.infLELeft (V i) (V j)).op =
          s j ≫ F.map (Opens.infLERight (V i) (V j)).op) →
      ∃ t : P ⟶ F.obj (op U), ∀ i, t ≫ F.map (homOfLE (hVU i)).op = s i

theorem isCorepresentedGluing_def {C : Type u} [Category.{v} C] {X : TopCat.{w}} (P : C)
    (F : TopCat.Presheaf C X) :
    IsCorepresentedGluing P F ↔
      ∀ (U : Opens X) {ι : Type w} (V : ι → Opens X) (hVU : ∀ i, V i ≤ U),
        U ≤ iSup V → ∀ s : ∀ i, P ⟶ F.obj (op (V i)),
          (∀ i j,
            s i ≫ F.map (Opens.infLELeft (V i) (V j)).op =
              s j ≫ F.map (Opens.infLERight (V i) (V j)).op) →
          ∃ t : P ⟶ F.obj (op U), ∀ i, t ≫ F.map (homOfLE (hVU i)).op = s i :=
  Iff.rfl

/-- Corepresented sheaf condition (generalized Definition 1) for a presheaf `F` with respect to
an object `P : C`. -/
def IsCorepresentedSheaf {C : Type u} [Category.{v} C] {X : TopCat.{w}} (P : C)
    (F : TopCat.Presheaf C X) : Prop :=
  IsCorepresentedSeparated P F ∧ IsCorepresentedGluing P F

theorem isCorepresentedSheaf_def {C : Type u} [Category.{v} C] {X : TopCat.{w}} (P : C)
    (F : TopCat.Presheaf C X) :
    IsCorepresentedSheaf P F ↔ IsCorepresentedSeparated P F ∧ IsCorepresentedGluing P F :=
  Iff.rfl

/-- Literal separation condition (1) of Definition 1 using zero morphisms: if `s : P ⟶ F(U)`
restricts to `0` on every `V_i` in an open cover of `U`, then `s = 0`. -/
def IsZeroCorepresentedSeparated {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {X : TopCat.{w}} (P : C) (F : TopCat.Presheaf C X) : Prop :=
  ∀ (U : Opens X) {ι : Type w} (V : ι → Opens X) (hVU : ∀ i, V i ≤ U),
    U ≤ iSup V → ∀ s : P ⟶ F.obj (op U),
      (∀ i, s ≫ F.map (homOfLE (hVU i)).op = 0) → s = 0

theorem isZeroCorepresentedSeparated_def {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {X : TopCat.{w}} (P : C) (F : TopCat.Presheaf C X) :
    IsZeroCorepresentedSeparated P F ↔
      ∀ (U : Opens X) {ι : Type w} (V : ι → Opens X) (hVU : ∀ i, V i ≤ U),
        U ≤ iSup V → ∀ s : P ⟶ F.obj (op U),
          (∀ i, s ≫ F.map (homOfLE (hVU i)).op = 0) → s = 0 :=
  Iff.rfl

/-- Literal Definition 1 sheaf condition for presheaves valued in categories with zero morphisms
(such as abelian groups). -/
def IsAbelianCorepresentedSheaf {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {X : TopCat.{w}} (P : C) (F : TopCat.Presheaf C X) : Prop :=
  IsZeroCorepresentedSeparated P F ∧ IsCorepresentedGluing P F

theorem isAbelianCorepresentedSheaf_def {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {X : TopCat.{w}} (P : C) (F : TopCat.Presheaf C X) :
    IsAbelianCorepresentedSheaf P F ↔
      IsZeroCorepresentedSeparated P F ∧ IsCorepresentedGluing P F :=
  Iff.rfl

theorem isZeroCorepresentedSeparated_iff_isCorepresentedSeparated
    {C : Type u} [Category.{v} C] [Preadditive C] {X : TopCat.{w}} (P : C)
    (F : TopCat.Presheaf C X) :
    IsZeroCorepresentedSeparated P F ↔ IsCorepresentedSeparated P F := by
  constructor
  · intro h U ι V hVU hcov s₁ s₂ hs
    apply sub_eq_zero.mp
    refine h U V hVU hcov (s₁ - s₂) fun i ↦ ?_
    rw [Preadditive.sub_comp, hs i, sub_self]
  · intro h U ι V hVU hcov s hs
    refine h U V hVU hcov s 0 fun i ↦ ?_
    rw [hs i, Limits.zero_comp]

theorem isAbelianCorepresentedSheaf_iff_isCorepresentedSheaf
    {C : Type u} [Category.{v} C] [Preadditive C] {X : TopCat.{w}} (P : C)
    (F : TopCat.Presheaf C X) :
    IsAbelianCorepresentedSheaf P F ↔ IsCorepresentedSheaf P F := by
  rw [isAbelianCorepresentedSheaf_def, isCorepresentedSheaf_def,
    isZeroCorepresentedSeparated_iff_isCorepresentedSeparated]

private lemma corepresentable_homEquiv_nat {C : Type u} [Category.{v} C] {FC : C → C → Type*}
    {CC : C → Type t} [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{t} C FC]
    {P : C} (e : (forget C).CorepresentableBy P) {A B : C} (g : A ⟶ B) (f : P ⟶ A) :
    e.homEquiv (f ≫ g) = g (e.homEquiv f) :=
  e.homEquiv_comp g f

private lemma corepresentable_homEquiv_symm_nat {C : Type u} [Category.{v} C] {FC : C → C → Type*}
    {CC : C → Type t} [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{t} C FC]
    {P : C} (e : (forget C).CorepresentableBy P) {A B : C} (g : A ⟶ B) (x : ToType A) :
    e.homEquiv.symm x ≫ g = e.homEquiv.symm (g x) :=
  e.homEquiv_symm_comp x g

/-- Equivalence between the corepresented sheaf condition (Definition 1) and
`TopCat.Presheaf.IsSheaf` for any concrete category whose forgetful functor is corepresentable,
preserves limits, and reflects isomorphisms. -/
theorem isCorepresentedSheaf_iff_isSheaf
    {C : Type u} [Category.{v} C] {FC : C → C → Type*} {CC : C → Type t}
    [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{t} C FC]
    [HasLimitsOfSize.{w, w} C] [PreservesLimitsOfSize.{w, w} (forget C)]
    [(forget C).ReflectsIsomorphisms]
    {P : C} (e : (forget C).CorepresentableBy P)
    {X : TopCat.{w}} (F : TopCat.Presheaf C X) :
    IsCorepresentedSheaf P F ↔ F.IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  constructor
  · rintro ⟨hsep, hglue⟩ ι V sf hcpt
    have hcompat :
        ∀ i j,
          e.homEquiv.symm (sf i) ≫ F.map (Opens.infLELeft (V i) (V j)).op =
            e.homEquiv.symm (sf j) ≫ F.map (Opens.infLERight (V i) (V j)).op := by
      intro i j
      rw [corepresentable_homEquiv_symm_nat, corepresentable_homEquiv_symm_nat, hcpt i j]
    obtain ⟨t, ht⟩ := hglue (iSup V) V (fun i ↦ le_iSup V i) le_rfl
      (fun i ↦ e.homEquiv.symm (sf i)) hcompat
    refine ⟨e.homEquiv t, ?_, ?_⟩
    · intro i
      have hti := congr_arg e.homEquiv (ht i)
      rw [corepresentable_homEquiv_nat, Equiv.apply_symm_apply] at hti
      exact hti
    · intro y hy
      apply e.homEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      refine hsep (iSup V) V (fun i ↦ le_iSup V i) le_rfl (e.homEquiv.symm y) t fun i ↦ ?_
      have hyi : F.map (homOfLE (le_iSup V i)).op y = sf i := hy i
      rw [corepresentable_homEquiv_symm_nat, hyi, ht i]
  · intro hU
    refine ⟨?_, ?_⟩
    · intro U ι V hVU hcov s₁ s₂ hs
      have hUeq : U = iSup V := le_antisymm hcov (iSup_le hVU)
      let iiso : F.obj (op U) ≅ F.obj (op (iSup V)) := F.mapIso (eqToIso hUeq.symm).op
      let sf : ∀ i, ToType (F.obj (op (V i))) :=
        fun i ↦ e.homEquiv (s₁ ≫ F.map (homOfLE (hVU i)).op)
      have hcpt : TopCat.Presheaf.IsCompatible F V sf := by
        intro i j
        dsimp [sf]
        rw [← corepresentable_homEquiv_nat, ← corepresentable_homEquiv_nat, Category.assoc,
          Category.assoc, ← F.map_comp, ← F.map_comp]
        rfl
      obtain ⟨g, -, hg_uniq⟩ := hU V sf hcpt
      have h1 : e.homEquiv (s₁ ≫ iiso.hom) = g := by
        refine hg_uniq _ fun i ↦ ?_
        rw [← corepresentable_homEquiv_nat, Category.assoc]
        have hcomp : iiso.hom ≫ F.map (Opens.leSupr V i).op = F.map (homOfLE (hVU i)).op := by
          dsimp [iiso]
          rw [← F.map_comp]
          rfl
        rw [hcomp]
      have h2 : e.homEquiv (s₂ ≫ iiso.hom) = g := by
        refine hg_uniq _ fun i ↦ ?_
        rw [← corepresentable_homEquiv_nat, Category.assoc]
        have hcomp : iiso.hom ≫ F.map (Opens.leSupr V i).op = F.map (homOfLE (hVU i)).op := by
          dsimp [iiso]
          rw [← F.map_comp]
          rfl
        rw [hcomp, ← hs i]
      have heq := e.homEquiv.injective (h1.trans h2.symm)
      exact (cancel_mono iiso.hom).mp heq
    · intro U ι V hVU hcov s hs
      have hUeq : U = iSup V := le_antisymm hcov (iSup_le hVU)
      let sf : ∀ i, ToType (F.obj (op (V i))) := fun i ↦ e.homEquiv (s i)
      have hcpt : TopCat.Presheaf.IsCompatible F V sf := by
        intro i j
        dsimp [sf]
        rw [← corepresentable_homEquiv_nat, ← corepresentable_homEquiv_nat, hs i j]
      obtain ⟨g, hg, -⟩ := hU V sf hcpt
      refine ⟨e.homEquiv.symm g ≫ F.map (eqToHom hUeq).op, fun i ↦ ?_⟩
      rw [Category.assoc, ← F.map_comp]
      have hcomp :
          F.map ((eqToHom hUeq).op ≫ (homOfLE (hVU i)).op) =
            F.map (Opens.leSupr V i).op :=
        rfl
      rw [hcomp, corepresentable_homEquiv_symm_nat, hg i, Equiv.symm_apply_apply]

/-- Equivalence between literal Definition 1 (`IsAbelianCorepresentedSheaf`) and
`TopCat.Presheaf.IsSheaf` in any preadditive concrete category with corepresentable forgetful
functor. -/
theorem isAbelianCorepresentedSheaf_iff_isSheaf
    {C : Type u} [Category.{v} C] [Preadditive C] {FC : C → C → Type*} {CC : C → Type t}
    [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{t} C FC]
    [HasLimitsOfSize.{w, w} C] [PreservesLimitsOfSize.{w, w} (forget C)]
    [(forget C).ReflectsIsomorphisms]
    {P : C} (e : (forget C).CorepresentableBy P)
    {X : TopCat.{w}} (F : TopCat.Presheaf C X) :
    IsAbelianCorepresentedSheaf P F ↔ F.IsSheaf :=
  (isAbelianCorepresentedSheaf_iff_isCorepresentedSheaf P F).trans
    (isCorepresentedSheaf_iff_isSheaf e F)

/-- Specialization of Definition 1 to presheaves of abelian groups (`AddCommGrpCat.{u}`)
corepresented by `ULift.{u} ℤ`. -/
theorem isAbelianCorepresentedSheaf_addCommGrpCat_iff_isSheaf
    {X : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} X) :
    IsAbelianCorepresentedSheaf (AddCommGrpCat.of (ULift.{u} ℤ)) F ↔ F.IsSheaf :=
  isAbelianCorepresentedSheaf_iff_isSheaf addCommGrpCatCorepresentableBy F

end DefinitionOne

section Sheafification

universe w v u

/-- Definition 2 (`S250.tex:73-74`): the sheaf associated to a presheaf `F : TopCat.Presheaf C X`.
-/
@[expose]
def associatedSheaf {C : Type u} [Category.{v} C] {X : TopCat.{w}}
    [HasWeakSheafify (Opens.grothendieckTopology X) C]
    (F : TopCat.Presheaf C X) : TopCat.Sheaf C X :=
  (CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) C).obj F

theorem associatedSheaf_def {C : Type u} [Category.{v} C] {X : TopCat.{w}}
    [HasWeakSheafify (Opens.grothendieckTopology X) C] (F : TopCat.Presheaf C X) :
    associatedSheaf F =
      (CategoryTheory.presheafToSheaf (Opens.grothendieckTopology X) C).obj F :=
  rfl

/-- Canonical morphism `θ : F ⟶ (associatedSheaf F).presheaf` from Lemma 1. -/
@[expose]
def toAssociatedSheaf {C : Type u} [Category.{v} C] {X : TopCat.{w}}
    [HasWeakSheafify (Opens.grothendieckTopology X) C]
    (F : TopCat.Presheaf C X) : F ⟶ (associatedSheaf F).presheaf :=
  CategoryTheory.toSheafify (Opens.grothendieckTopology X) F

theorem toAssociatedSheaf_def {C : Type u} [Category.{v} C] {X : TopCat.{w}}
    [HasWeakSheafify (Opens.grothendieckTopology X) C] (F : TopCat.Presheaf C X) :
    toAssociatedSheaf F = CategoryTheory.toSheafify (Opens.grothendieckTopology X) F :=
  rfl

/-- Unique extension of a presheaf morphism `φ : F ⟶ G.presheaf` into a sheaf `G` through
`associatedSheaf F`. -/
@[expose]
def associatedSheafLift {C : Type u} [Category.{v} C] {X : TopCat.{w}}
    [HasWeakSheafify (Opens.grothendieckTopology X) C]
    (F : TopCat.Presheaf C X) {G : TopCat.Sheaf C X} (φ : F ⟶ G.presheaf) :
    associatedSheaf F ⟶ G :=
  ⟨CategoryTheory.sheafifyLift (Opens.grothendieckTopology X) φ G.2⟩

theorem associatedSheafLift_def {C : Type u} [Category.{v} C] {X : TopCat.{w}}
    [HasWeakSheafify (Opens.grothendieckTopology X) C]
    (F : TopCat.Presheaf C X) {G : TopCat.Sheaf C X} (φ : F ⟶ G.presheaf) :
    associatedSheafLift F φ =
      ⟨CategoryTheory.sheafifyLift (Opens.grothendieckTopology X) φ G.2⟩ :=
  rfl

@[reassoc (attr := simp)]
theorem toAssociatedSheaf_comp_associatedSheafLift {C : Type u} [Category.{v} C] {X : TopCat.{w}}
    [HasWeakSheafify (Opens.grothendieckTopology X) C]
    (F : TopCat.Presheaf C X) {G : TopCat.Sheaf C X} (φ : F ⟶ G.presheaf) :
    toAssociatedSheaf F ≫ (associatedSheafLift F φ).1 = φ :=
  CategoryTheory.toSheafify_sheafifyLift (Opens.grothendieckTopology X) φ G.2

theorem associatedSheafLift_unique {C : Type u} [Category.{v} C] {X : TopCat.{w}}
    [HasWeakSheafify (Opens.grothendieckTopology X) C]
    (F : TopCat.Presheaf C X) {G : TopCat.Sheaf C X} (φ : F ⟶ G.presheaf)
    (ψ : associatedSheaf F ⟶ G) (hψ : toAssociatedSheaf F ≫ ψ.1 = φ) :
    ψ = associatedSheafLift F φ := by
  apply CategoryTheory.Sheaf.hom_ext
  exact CategoryTheory.sheafifyLift_unique (Opens.grothendieckTopology X) φ G.2 ψ.1 hψ

/-- Lemma 1 (`S250.tex:61-62`): universal property of the associated
sheaf `associatedSheaf F`. -/
theorem associatedSheaf_universal {C : Type u} [Category.{v} C] {X : TopCat.{w}}
    [HasWeakSheafify (Opens.grothendieckTopology X) C]
    (F : TopCat.Presheaf C X) (G : TopCat.Sheaf C X) (φ : F ⟶ G.presheaf) :
    ∃! ψ : associatedSheaf F ⟶ G, toAssociatedSheaf F ≫ ψ.1 = φ :=
  ⟨associatedSheafLift F φ, toAssociatedSheaf_comp_associatedSheafLift F φ,
    fun ψ hψ ↦ associatedSheafLift_unique F φ ψ hψ⟩

example (X : TopCat.{u}) : HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  inferInstance

example (X : TopCat.{u}) : HasSheafify (Opens.grothendieckTopology X) RingCat.{u} :=
  inferInstance

example (X : TopCat.{u}) : HasSheafify (Opens.grothendieckTopology X) CommRingCat.{u} :=
  inferInstance

end Sheafification

section StrictSubopenLimitDiscrepancy

universe w v u

/-- Inclusion functor from the poset of strictly contained open subsets `{V : Opens X // V < U}`
into `Opens X`. -/
@[expose]
def strictSubopenFunctor {X : TopCat.{w}} (U : Opens X) :
    {V : Opens X // V < U} ⥤ Opens X where
  obj V := V.1
  map f := homOfLE f.le

@[simp]
theorem strictSubopenFunctor_obj {X : TopCat.{w}} (U : Opens X) (V : {V : Opens X // V < U}) :
    (strictSubopenFunctor U).obj V = V.1 :=
  rfl

@[simp]
theorem strictSubopenFunctor_map {X : TopCat.{w}} (U : Opens X) {V W : {V : Opens X // V < U}}
    (f : V ⟶ W) :
    (strictSubopenFunctor U).map f = homOfLE f.le :=
  rfl

/-- Inverse limit object `lim_{V ⊂neq U} F(V)` appearing in the paper's proof of Lemma 1
(`S250.tex:64`). -/
@[expose]
def strictSubopenLimitObj {C : Type u} [Category.{v} C] {X : TopCat.{w}}
    (F : TopCat.Presheaf C X) (U : Opens X)
    [Limits.HasLimit ((strictSubopenFunctor U).op ⋙ F)] : C :=
  Limits.limit ((strictSubopenFunctor U).op ⋙ F)

theorem strictSubopenLimitObj_def {C : Type u} [Category.{v} C] {X : TopCat.{w}}
    (F : TopCat.Presheaf C X) (U : Opens X)
    [Limits.HasLimit ((strictSubopenFunctor U).op ⋙ F)] :
    strictSubopenLimitObj F U = Limits.limit ((strictSubopenFunctor U).op ⋙ F) :=
  rfl

/-- Natural cone with vertex `F(U)` over `(strictSubopenFunctor U).op ⋙ F`. -/
@[expose]
def strictSubopenCone {C : Type u} [Category.{v} C] {X : TopCat.{w}}
    (F : TopCat.Presheaf C X) (U : Opens X) :
    Limits.Cone ((strictSubopenFunctor U).op ⋙ F) where
  pt := F.obj (op U)
  π :=
    { app := fun V ↦ F.map (homOfLE V.unop.2.le).op
      naturality := fun V W f ↦ by
        dsimp
        rw [Category.id_comp, ← F.map_comp]
        rfl }

/-- Canonical restriction morphism `F(U) ⟶ lim_{V ⊂neq U} F(V)`. -/
@[expose]
def toStrictSubopenLimit {C : Type u} [Category.{v} C] {X : TopCat.{w}}
    (F : TopCat.Presheaf C X) (U : Opens X)
    [Limits.HasLimit ((strictSubopenFunctor U).op ⋙ F)] :
    F.obj (op U) ⟶ strictSubopenLimitObj F U :=
  Limits.limit.lift ((strictSubopenFunctor U).op ⋙ F) (strictSubopenCone F U)

theorem toStrictSubopenLimit_def {C : Type u} [Category.{v} C] {X : TopCat.{w}}
    (F : TopCat.Presheaf C X) (U : Opens X)
    [Limits.HasLimit ((strictSubopenFunctor U).op ⋙ F)] :
    toStrictSubopenLimit F U =
      Limits.limit.lift ((strictSubopenFunctor U).op ⋙ F) (strictSubopenCone F U) :=
  rfl

@[simp]
theorem toStrictSubopenLimit_π {C : Type u} [Category.{v} C] {X : TopCat.{w}}
    (F : TopCat.Presheaf C X) (U : Opens X)
    [Limits.HasLimit ((strictSubopenFunctor U).op ⋙ F)] (V : ({V : Opens X // V < U})ᵒᵖ) :
    toStrictSubopenLimit F U ≫ Limits.limit.π ((strictSubopenFunctor U).op ⋙ F) V =
      F.map (homOfLE V.unop.2.le).op :=
  Limits.limit.lift_π (strictSubopenCone F U) V

/-- The presheaf `U ↦ lim_{V ⊂neq U} F(V)` constructed in the proof of Lemma 1 (`S250.tex:64`). -/
@[expose]
def strictSubopenLimitPresheaf {C : Type u} [Category.{v} C] {X : TopCat.{w}}
    [∀ U : Opens X, Limits.HasLimitsOfShape ({V : Opens X // V < U})ᵒᵖ C]
    (F : TopCat.Presheaf C X) : TopCat.Presheaf C X where
  obj U := strictSubopenLimitObj F U.unop
  map {U W} f :=
    Limits.limit.lift ((strictSubopenFunctor W.unop).op ⋙ F)
      { pt := Limits.limit ((strictSubopenFunctor U.unop).op ⋙ F)
        π :=
          { app := fun V ↦
              Limits.limit.π ((strictSubopenFunctor U.unop).op ⋙ F)
                (op ⟨V.unop.1, lt_of_lt_of_le V.unop.2 f.unop.le⟩)
            naturality := fun V Z g ↦
              (Category.id_comp _).trans
                (Limits.limit.w ((strictSubopenFunctor U.unop).op ⋙ F)
                  (homOfLE g.unop.le :
                    (⟨Z.unop.1, lt_of_lt_of_le Z.unop.2 f.unop.le⟩ :
                      {V : Opens X // V < U.unop}) ⟶
                    ⟨V.unop.1, lt_of_lt_of_le V.unop.2 f.unop.le⟩).op).symm } }
  map_id U := by
    apply Limits.limit.hom_ext
    intro V
    refine (Limits.limit.lift_π _ V).trans ?_
    exact (Category.id_comp _).symm
  map_comp {U V W} f g := by
    apply Limits.limit.hom_ext
    intro Z
    refine (Limits.limit.lift_π _ Z).trans ?_
    refine Eq.symm ((Category.assoc _ _ _).trans ?_)
    refine (congr_arg
      ((_ : Limits.limit ((strictSubopenFunctor U.unop).op ⋙ F) ⟶
        Limits.limit ((strictSubopenFunctor V.unop).op ⋙ F)) ≫ ·)
      (Limits.limit.lift_π _ Z)).trans ?_
    exact Limits.limit.lift_π _
      (op ⟨Z.unop.1, lt_of_lt_of_le Z.unop.2 g.unop.le⟩ : ({S : Opens X // S < V.unop})ᵒᵖ)

theorem strictSubopenLimitPresheaf_obj {C : Type u} [Category.{v} C] {X : TopCat.{w}}
    [∀ U : Opens X, Limits.HasLimitsOfShape ({V : Opens X // V < U})ᵒᵖ C]
    (F : TopCat.Presheaf C X) (U : (Opens X)ᵒᵖ) :
    (strictSubopenLimitPresheaf F).obj U = strictSubopenLimitObj F U.unop :=
  rfl

private def strictSubopenEquivOpensLeCover {X : TopCat.{w}} (U : Opens X) :
    {V : Opens X // V < U} ≌
      TopCat.Presheaf.SheafCondition.OpensLeCover (fun V : {V : Opens X // V < U} ↦ V.1) where
  functor :=
    { obj := fun V ↦ ⟨V.1, ⟨V, le_rfl⟩⟩
      map := fun f ↦ ObjectProperty.homMk (homOfLE f.le) }
  inverse :=
    { obj := fun W ↦ ⟨W.obj, lt_of_le_of_lt W.property.choose_spec W.property.choose.2⟩
      map := fun f ↦ homOfLE f.hom.le }
  unitIso := NatIso.ofComponents (fun _ ↦ eqToIso rfl) (fun _ ↦ rfl)
  counitIso := NatIso.ofComponents (fun _ ↦ eqToIso rfl) (fun _ ↦ rfl)

/-- Positive repair for Lemma 1's proof: if `F` is a sheaf and `U` is covered by its strictly
contained open subsets (`U = ⨆ V < U, V`), then `strictSubopenCone F U` is a limit cone and
`toStrictSubopenLimit F U : F(U) ⟶ lim_{V ⊂neq U} F(V)` is an isomorphism. -/
def strictSubopenConeIsLimitOfISupEq {C : Type u} [Category.{v} C] {X : TopCat.{w}}
    (F : TopCat.Presheaf C X) (hF : F.IsSheaf) (U : Opens X)
    (hU : U = ⨆ V : {V : Opens X // V < U}, V.1) :
    Limits.IsLimit (strictSubopenCone F U) := by
  let cover : {V : Opens X // V < U} → Opens X := fun V ↦ V.1
  have hlim :
      Limits.IsLimit
        (F.mapCone (TopCat.Presheaf.SheafCondition.opensLeCoverCocone cover).op) :=
    ((TopCat.Presheaf.isSheaf_iff_isSheafOpensLeCover F).mp hF cover).some
  let e := strictSubopenEquivOpensLeCover U
  have hlim' :
      Limits.IsLimit
        ((F.mapCone (TopCat.Presheaf.SheafCondition.opensLeCoverCocone cover).op).whisker
          e.op.functor) :=
    Limits.IsLimit.whiskerEquivalence hlim e.op
  have hc :
      (F.mapCone (TopCat.Presheaf.SheafCondition.opensLeCoverCocone cover).op).whisker
          e.op.functor ≅
        strictSubopenCone F U :=
    Limits.Cone.ext (F.mapIso (eqToIso hU).op) fun V ↦ by
      dsimp [strictSubopenCone, TopCat.Presheaf.SheafCondition.opensLeCoverCocone, e,
        strictSubopenEquivOpensLeCover]
      rw [← F.map_comp]
      rfl
  exact Limits.IsLimit.ofIsoLimit hlim' hc

/-- Under the strict-subopen covering condition `U = ⨆ V < U, V`, the canonical map
`F(U) ⟶ strictSubopenLimitObj F U` is an isomorphism whenever `F` is a sheaf. -/
theorem strictSubopenLimit_isIso_of_iSup_eq {C : Type u} [Category.{v} C] {X : TopCat.{w}}
    (F : TopCat.Presheaf C X) (hF : F.IsSheaf) (U : Opens X)
    (hU : U = ⨆ V : {V : Opens X // V < U}, V.1)
    [Limits.HasLimit ((strictSubopenFunctor U).op ⋙ F)] :
    IsIso (toStrictSubopenLimit F U) := by
  let hlim := strictSubopenConeIsLimitOfISupEq F hF U hU
  have heq :
      toStrictSubopenLimit F U =
        (Limits.IsLimit.conePointUniqueUpToIso hlim (Limits.limit.isLimit _)).hom := by
    refine Limits.limit.hom_ext fun V ↦ ?_
    exact (toStrictSubopenLimit_π F U V).trans
      (Limits.IsLimit.conePointUniqueUpToIso_hom_comp hlim (Limits.limit.isLimit _) V).symm
  rw [heq]
  exact (Limits.IsLimit.conePointUniqueUpToIso hlim (Limits.limit.isLimit _)).isIso_hom

private lemma addCommGrpCat_subsingleton_of_isTerminal {A : AddCommGrpCat.{u}}
    (hA : Limits.IsTerminal A) : Subsingleton A := by
  refine ⟨fun x y ↦ ?_⟩
  let e : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ A := hA.from _
  have hx : addCommGrpCatCorepresentableBy.homEquiv.symm x = e := hA.hom_ext _ _
  have hy : addCommGrpCatCorepresentableBy.homEquiv.symm y = e := hA.hom_ext _ _
  exact addCommGrpCatCorepresentableBy.homEquiv.symm.injective (hx.trans hy.symm)

private def openSingletonInitial {X : TopCat.{u}} [DiscreteTopology X] (x₀ : X) :
    let U : Opens X := ⟨{x₀}, isOpen_discrete _⟩
    Limits.IsInitial (⟨U, Set.mem_singleton x₀⟩ : OpenNhds x₀) :=
  Limits.IsInitial.ofUniqueHom
    (fun W ↦ homOfLE (fun y hy ↦ by
      rw [Set.mem_singleton_iff.mp hy]
      exact W.2))
    (fun _ _ ↦ Subsingleton.elim _ _)

/-- Discrepancy counterexample for the proof of Lemma 1 (`S250.tex:64-70`): on the discrete
two-point space `X = ULift.{u} Bool` at the open singleton `U = {ULift.up true}`, the constant
sheaf `F = constantSheaf (ULift.{u} ℤ)` has nontrivial sections `F(U) ≅ ULift.{u} ℤ`, whereas
`strictSubopenLimitObj F U ≅ F(⊥)` is terminal and subsingleton. Consequently `F(U)` is not
isomorphic to `strictSubopenLimitObj F U`, and `strictSubopenLimitPresheaf F` is not isomorphic
to `F`. -/
theorem strictSubopenLimit_not_iso_constantSheaf :
    let X : TopCat.{u} := TopCat.of (ULift.{u} Bool)
    let U : Opens X := ⟨{ULift.up true}, isOpen_discrete _⟩
    let F : TopCat.Sheaf AddCommGrpCat.{u} X :=
      (CategoryTheory.constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))
    Subsingleton (strictSubopenLimitObj (C := AddCommGrpCat.{u}) F.presheaf U : Type u) ∧
      Nontrivial (F.presheaf.obj (op U) : Type u) ∧
      IsEmpty (strictSubopenLimitObj (C := AddCommGrpCat.{u}) F.presheaf U ≅
        F.presheaf.obj (op U)) ∧
      ¬ IsIso (toStrictSubopenLimit (C := AddCommGrpCat.{u}) F.presheaf U) := by
  intro X U F
  let Vbot : {V : Opens X // V < U} :=
    ⟨⊥, lt_of_le_of_ne bot_le (fun h ↦ by
      have : ULift.up true ∈ (⊥ : Opens X) := h ▸ Set.mem_singleton (ULift.up true)
      exact this)⟩
  have huniq : ∀ V : {V : Opens X // V < U}, V = Vbot := by
    intro V
    apply Subtype.ext
    apply SetLike.ext
    intro y
    constructor
    · intro hy
      have hyU : y = ULift.up true := Set.mem_singleton_iff.mp (V.2.le hy)
      subst hyU
      have hUleV : U ≤ V.1 := fun z hz ↦ by
        rw [Set.mem_singleton_iff.mp hz]
        exact hy
      exact False.elim (not_le_of_gt V.2 hUleV)
    · intro hy
      exact False.elim hy
  have hinitOp : Limits.IsInitial (op Vbot : ({V : Opens X // V < U})ᵒᵖ) :=
    Limits.IsInitial.ofUniqueHom
      (fun V ↦ (homOfLE (by rw [huniq V.unop])).op)
      (fun _ _ ↦ Subsingleton.elim _ _)
  let D := (strictSubopenFunctor U).op ⋙ F.presheaf
  have hlimIso :
      strictSubopenLimitObj (C := AddCommGrpCat.{u}) F.presheaf U ≅ F.presheaf.obj (op ⊥) :=
    Limits.IsLimit.conePointUniqueUpToIso
      (Limits.limit.isLimit D) (Limits.limitOfDiagramInitial hinitOp D)
  have htermLim :
      Limits.IsTerminal (strictSubopenLimitObj (C := AddCommGrpCat.{u}) F.presheaf U) :=
    (TopCat.Sheaf.isTerminalOfEmpty F).ofIso hlimIso.symm
  have hsub :
      Subsingleton (strictSubopenLimitObj (C := AddCommGrpCat.{u}) F.presheaf U : Type u) :=
    addCommGrpCat_subsingleton_of_isTerminal htermLim
  let x₀ : X := ULift.up true
  have htermNhds :
      Limits.IsTerminal (op (⟨U, Set.mem_singleton x₀⟩ : OpenNhds x₀)) :=
    (openSingletonInitial x₀).op
  let constP : TopCat.Presheaf AddCommGrpCat.{u} X :=
    (Functor.const (Opens X)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))
  have hstalkF :
      F.presheaf.stalk x₀ ≅ F.presheaf.obj (op U) :=
    Limits.IsColimit.coconePointUniqueUpToIso
      (Limits.colimit.isColimit ((OpenNhds.inclusion x₀).op ⋙ F.presheaf))
      (Limits.colimitOfDiagramTerminal htermNhds ((OpenNhds.inclusion x₀).op ⋙ F.presheaf))
  have hstalkConst :
      constP.stalk x₀ ≅ AddCommGrpCat.of (ULift.{u} ℤ) :=
    Limits.IsColimit.coconePointUniqueUpToIso
      (Limits.colimit.isColimit ((OpenNhds.inclusion x₀).op ⋙ constP))
      (Limits.colimitOfDiagramTerminal htermNhds ((OpenNhds.inclusion x₀).op ⋙ constP))
  have hstalkIso : F.presheaf.stalk x₀ ≅ constP.stalk x₀ :=
    have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x₀ AddCommGrpCat.{u} constP
    (asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x₀).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) constP))).symm
  have hFU : F.presheaf.obj (op U) ≅ AddCommGrpCat.of (ULift.{u} ℤ) :=
    hstalkF.symm.trans (hstalkIso.trans hstalkConst)
  have hnontriv : Nontrivial (F.presheaf.obj (op U) : Type u) := by
    refine ⟨⟨hFU.inv (ULift.up 0), hFU.inv (ULift.up 1), fun h ↦ ?_⟩⟩
    have h' := congr_arg hFU.hom h
    simp only [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply] at h'
    exact Int.zero_ne_one (congr_arg ULift.down h')
  have hnoiso :
      IsEmpty (strictSubopenLimitObj (C := AddCommGrpCat.{u}) F.presheaf U ≅
        F.presheaf.obj (op U)) :=
    ⟨fun e ↦ by
      obtain ⟨a, b, hab⟩ := hnontriv
      have ha : e.hom (e.inv a) = a := by
        rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
      have hb : e.hom (e.inv b) = b := by
        rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
      exact hab (ha.symm.trans (congr_arg e.hom (hsub.elim (e.inv a) (e.inv b)) |>.trans hb))⟩
  refine ⟨hsub, hnontriv, hnoiso, fun hiso ↦ ?_⟩
  exact hnoiso.false (asIso (toStrictSubopenLimit (C := AddCommGrpCat.{u}) F.presheaf U)).symm

/-- Corollary of `strictSubopenLimit_not_iso_constantSheaf`: the presheaf
`strictSubopenLimitPresheaf F.presheaf` is not isomorphic to `F.presheaf`. -/
theorem strictSubopenLimitPresheaf_not_iso_constantSheaf :
    let X : TopCat.{u} := TopCat.of (ULift.{u} Bool)
    let F : TopCat.Sheaf AddCommGrpCat.{u} X :=
      (CategoryTheory.constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))
    IsEmpty (strictSubopenLimitPresheaf F.presheaf ≅ F.presheaf) := by
  intro X F
  refine ⟨fun e ↦ ?_⟩
  let U : Opens X := ⟨{ULift.up true}, isOpen_discrete _⟩
  exact strictSubopenLimit_not_iso_constantSheaf.2.2.1.false (e.app (op U))

private theorem subsingleton_strictSubopenLimitObj_singleton
    (F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of (ULift.{u} Bool))) (b : Bool) :
    let X : TopCat.{u} := TopCat.of (ULift.{u} Bool)
    let U : Opens X := ⟨{ULift.up b}, isOpen_discrete _⟩
    Subsingleton (strictSubopenLimitObj (C := AddCommGrpCat.{u}) F.presheaf U : Type u) := by
  intro X U
  let Vbot : {V : Opens X // V < U} :=
    ⟨⊥, lt_of_le_of_ne bot_le (fun h ↦ by
      have : ULift.up b ∈ (⊥ : Opens X) := h ▸ Set.mem_singleton (ULift.up b)
      exact this)⟩
  have huniq : ∀ V : {V : Opens X // V < U}, V = Vbot := by
    intro V
    apply Subtype.ext
    apply SetLike.ext
    intro y
    constructor
    · intro hy
      have hyU : y = ULift.up b := Set.mem_singleton_iff.mp (V.2.le hy)
      subst hyU
      have hUleV : U ≤ V.1 := fun z hz ↦ by
        rw [Set.mem_singleton_iff.mp hz]
        exact hy
      exact False.elim (not_le_of_gt V.2 hUleV)
    · intro hy
      exact False.elim hy
  have hinitOp : Limits.IsInitial (op Vbot : ({V : Opens X // V < U})ᵒᵖ) :=
    Limits.IsInitial.ofUniqueHom
      (fun V ↦ (homOfLE (by rw [huniq V.unop])).op)
      (fun _ _ ↦ Subsingleton.elim _ _)
  let D := (strictSubopenFunctor U).op ⋙ F.presheaf
  have hlimIso :
      strictSubopenLimitObj (C := AddCommGrpCat.{u}) F.presheaf U ≅ F.presheaf.obj (op ⊥) :=
    Limits.IsLimit.conePointUniqueUpToIso
      (Limits.limit.isLimit D) (Limits.limitOfDiagramInitial hinitOp D)
  have htermLim :
      Limits.IsTerminal (strictSubopenLimitObj (C := AddCommGrpCat.{u}) F.presheaf U) :=
    (TopCat.Sheaf.isTerminalOfEmpty F).ofIso hlimIso.symm
  exact addCommGrpCat_subsingleton_of_isTerminal htermLim

/-- Direct refutation of the claim in Lemma 1's proof (`S250.tex:64`) that the presheaf
`U ↦ lim_{V ⊂neq U} F(V)` is a sheaf: on `X = ULift.{u} Bool`, for the constant sheaf
`F = constantSheaf (ULift.{u} ℤ)`, `strictSubopenLimitPresheaf F.presheaf` fails separation
on the cover of `⊤` by the two open singletons `{true}` and `{false}`. -/
theorem not_isSheaf_strictSubopenLimitPresheaf_constantSheaf :
    let X : TopCat.{u} := TopCat.of (ULift.{u} Bool)
    let F : TopCat.Sheaf AddCommGrpCat.{u} X :=
      (CategoryTheory.constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))
    ¬ (strictSubopenLimitPresheaf F.presheaf).IsSheaf := by
  intro X F hsheaf
  let U₀ : Opens X := ⟨{ULift.up true}, isOpen_discrete _⟩
  have hnontriv : Nontrivial (F.presheaf.obj (op U₀) : Type u) :=
    strictSubopenLimit_not_iso_constantSheaf.2.1
  obtain ⟨a, b, hab⟩ := hnontriv
  have hy₀ : ∃ y₀ : F.presheaf.obj (op U₀), y₀ ≠ 0 := by
    by_cases ha : a = 0
    · exact ⟨b, fun hb ↦ hab (ha.trans hb.symm)⟩
    · exact ⟨a, ha⟩
  obtain ⟨y₀, hy₀_ne⟩ := hy₀
  let V : ULift.{u} Bool → Opens X := fun b ↦ ⟨{b}, isOpen_discrete _⟩
  have hsup : (⨆ b : ULift.{u} Bool, V b) = ⊤ :=
    le_antisymm le_top fun x _ ↦ Opens.mem_iSup.mpr ⟨x, rfl⟩
  let sfF : ∀ b : ULift.{u} Bool, F.presheaf.obj (op (V b)) := fun ⟨b⟩ ↦
    match b with
    | false => 0
    | true => y₀
  have hcptF : F.presheaf.IsCompatible V sfF := by
    intro b₁ b₂
    by_cases hb : b₁ = b₂
    · subst hb
      rfl
    · have hbot : V b₁ ⊓ V b₂ = ⊥ := by
        apply SetLike.coe_injective
        ext x
        simp only [Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, Opens.coe_bot,
          Set.mem_empty_iff_false, iff_false, not_and, V]
        intro h₁ h₂
        have heq₁ : x = b₁ := Set.mem_singleton_iff.mp h₁
        have heq₂ : x = b₂ := Set.mem_singleton_iff.mp h₂
        exact hb (heq₁.symm.trans heq₂)
      have hterm : Limits.IsTerminal (F.presheaf.obj (op (V b₁ ⊓ V b₂))) :=
        (TopCat.Sheaf.isTerminalOfEmpty F).ofIso (F.presheaf.mapIso (eqToIso hbot).op)
      exact (addCommGrpCat_subsingleton_of_isTerminal hterm).elim _ _
  have hFglue := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing F.presheaf).mp F.property
  obtain ⟨s_sup, hs_sup, -⟩ := hFglue V sfF hcptF
  let s_top : F.presheaf.obj (op ⊤) := F.presheaf.map (eqToHom hsup.symm).op s_sup
  have hU₀_lt : U₀ < ⊤ := lt_of_le_of_ne le_top fun h ↦ by
    have hmem : ULift.up false ∈ U₀ := h ▸ trivial
    exact Bool.false_ne_true (congr_arg ULift.down (Set.mem_singleton_iff.mp hmem))
  have hs_top_res : F.presheaf.map (homOfLE hU₀_lt.le).op s_top = y₀ := by
    dsimp only [s_top]
    rw [← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
    have hcomp :
        (eqToHom hsup.symm).op ≫ (homOfLE hU₀_lt.le).op =
          (Opens.leSupr V (ULift.up true)).op := rfl
    rw [hcomp]
    exact hs_sup (ULift.up true)
  let G : TopCat.Presheaf AddCommGrpCat.{u} X := strictSubopenLimitPresheaf F.presheaf
  have huniq_glue := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing G).mp hsheaf
  let s : G.obj (op ⊤) := toStrictSubopenLimit F.presheaf ⊤ s_top
  let sf : ∀ b : ULift.{u} Bool, G.obj (op (V b)) := fun _ ↦ 0
  have hcpt : G.IsCompatible V sf := fun _ _ ↦ by
    dsimp only [sf]
    rw [map_zero, map_zero]
  have hs_glue : G.IsGluing V sf (G.map (eqToHom hsup).op s) := fun b ↦
    (subsingleton_strictSubopenLimitObj_singleton F b.down).elim _ _
  have h0_glue : G.IsGluing V sf 0 := fun b ↦ map_zero _
  have heq_sup : G.map (eqToHom hsup).op s = 0 :=
    (huniq_glue V sf hcpt).unique hs_glue h0_glue
  have hs_zero : s = 0 := by
    have hback := congr_arg (G.map (eqToHom hsup.symm).op) heq_sup
    rw [map_zero, ← ConcreteCategory.comp_apply, ← G.map_comp] at hback
    have hid : (eqToHom hsup).op ≫ (eqToHom hsup.symm).op = 𝟙 (op (⊤ : Opens X)) := by
      rw [← op_comp, eqToHom_trans, eqToHom_refl, op_id]
    rw [hid, G.map_id, ConcreteCategory.id_apply] at hback
    exact hback
  have hπ := congr_arg
    (Limits.limit.π ((strictSubopenFunctor (⊤ : Opens X)).op ⋙ F.presheaf)
      (op ⟨U₀, hU₀_lt⟩)) hs_zero
  have hπ0 :
      (Limits.limit.π ((strictSubopenFunctor (⊤ : Opens X)).op ⋙ F.presheaf)
        (op ⟨U₀, hU₀_lt⟩)) (0 : G.obj (op ⊤)) = 0 := by
    dsimp only [G, strictSubopenLimitPresheaf, strictSubopenLimitObj]
    exact map_zero _
  have hπ1 :
      (Limits.limit.π ((strictSubopenFunctor (⊤ : Opens X)).op ⋙ F.presheaf)
        (op ⟨U₀, hU₀_lt⟩)) s = y₀ := by
    change (toStrictSubopenLimit F.presheaf ⊤ ≫
      Limits.limit.π ((strictSubopenFunctor (⊤ : Opens X)).op ⋙ F.presheaf)
        (op ⟨U₀, hU₀_lt⟩)) s_top = y₀
    rw [toStrictSubopenLimit_π]
    exact hs_top_res
  exact hy₀_ne (hπ1.symm.trans (hπ.trans hπ0))

end StrictSubopenLimitDiscrepancy

section StalksAndLemmaTwo

universe v u

/-- Universal property of the stalk `F.stalk x` (`Definition 3`, `S250.tex:76-77`) as the colimit
of `F` over open neighborhoods of `x`. -/
theorem stalk_universal {C : Type u} [Category.{v} C] [Limits.HasColimits C]
    {X : TopCat.{v}} (F : TopCat.Presheaf C X) (x : X) {Y : C}
    (s : ∀ U : OpenNhds x, F.obj (op U.1) ⟶ Y)
    (hs : ∀ {U V : OpenNhds x} (f : U ⟶ V), F.map f.op ≫ s U = s V) :
    ∃! φ : F.stalk x ⟶ Y, ∀ U : OpenNhds x, F.germ U.1 x U.2 ≫ φ = s U := by
  let c : Limits.Cocone ((OpenNhds.inclusion x).op ⋙ F) :=
    { pt := Y
      ι :=
        { app := fun U ↦ s U.unop
          naturality := fun U V f ↦ by
            dsimp [OpenNhds.inclusion]
            rw [Category.comp_id]
            exact hs f.unop } }
  refine ⟨Limits.colimit.desc _ c, fun U ↦ Limits.colimit.ι_desc c (op U), fun φ hφ ↦ ?_⟩
  apply F.stalk_hom_ext
  intro U hxU
  rw [hφ (⟨U, hxU⟩ : OpenNhds x)]
  exact (Limits.colimit.ι_desc c (op (⟨U, hxU⟩ : OpenNhds x))).symm

/-- `toAssociatedSheaf F` induces an isomorphism on stalks at every point `x : X`. -/
theorem toAssociatedSheaf_stalk_isIso {C : Type u} [Category.{v} C] [Limits.HasColimits C]
    [Limits.HasTerminal C] {X : TopCat.{v}}
    [HasWeakSheafify (Opens.grothendieckTopology X) C]
    (F : TopCat.Presheaf C X) (x : X) :
    IsIso ((TopCat.Presheaf.stalkFunctor C x).map (toAssociatedSheaf F)) :=
  TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x C F

/-- Lemma 2 (`S250.tex:79-83`): for every presheaf `F` and point `x : X`,
the stalk of `associatedSheaf F` at `x` is canonically isomorphic to `F.stalk x`. -/
@[expose]
def associatedSheafStalkIso {C : Type u} [Category.{v} C] [Limits.HasColimits C]
    [Limits.HasTerminal C] {X : TopCat.{v}}
    [HasWeakSheafify (Opens.grothendieckTopology X) C]
    (F : TopCat.Presheaf C X) (x : X) :
    (associatedSheaf F).presheaf.stalk x ≅ F.stalk x :=
  have := toAssociatedSheaf_stalk_isIso F x
  (asIso ((TopCat.Presheaf.stalkFunctor C x).map (toAssociatedSheaf F))).symm

theorem associatedSheafStalkIso_inv {C : Type u} [Category.{v} C] [Limits.HasColimits C]
    [Limits.HasTerminal C] {X : TopCat.{v}}
    [HasWeakSheafify (Opens.grothendieckTopology X) C]
    (F : TopCat.Presheaf C X) (x : X) :
    (associatedSheafStalkIso F x).inv =
      (TopCat.Presheaf.stalkFunctor C x).map (toAssociatedSheaf F) :=
  rfl

@[reassoc (attr := simp)]
theorem germ_comp_associatedSheafStalkIso_inv {C : Type u} [Category.{v} C] [Limits.HasColimits C]
    [Limits.HasTerminal C] {X : TopCat.{v}}
    [HasWeakSheafify (Opens.grothendieckTopology X) C]
    (F : TopCat.Presheaf C X) (x : X) (U : Opens X) (hx : x ∈ U) :
    F.germ U x hx ≫ (associatedSheafStalkIso F x).inv =
      (toAssociatedSheaf F).app (op U) ≫ (associatedSheaf F).presheaf.germ U x hx := by
  rw [associatedSheafStalkIso_inv]
  exact TopCat.Presheaf.stalkFunctor_map_germ U x hx (toAssociatedSheaf F)

@[reassoc (attr := simp)]
theorem toAssociatedSheaf_germ_comp_associatedSheafStalkIso_hom
    {C : Type u} [Category.{v} C] [Limits.HasColimits C] [Limits.HasTerminal C]
    {X : TopCat.{v}} [HasWeakSheafify (Opens.grothendieckTopology X) C]
    (F : TopCat.Presheaf C X) (x : X) (U : Opens X) (hx : x ∈ U) :
    (toAssociatedSheaf F).app (op U) ≫
        (associatedSheaf F).presheaf.germ U x hx ≫ (associatedSheafStalkIso F x).hom =
      F.germ U x hx := by
  rw [← Category.assoc, ← germ_comp_associatedSheafStalkIso_inv, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

end StalksAndLemmaTwo

end Papers.arxiv_2511_03433
