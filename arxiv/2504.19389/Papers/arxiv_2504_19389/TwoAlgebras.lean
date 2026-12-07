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

public import Papers.arxiv_2504_19389.BoffFactorization
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.CategoryTheory.Category.Cat.Op
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# 2-Algebras, Morphisms, Transformations, and Strict Monoidal Categories

Section 3.4 (`directories.tex` lines 1571–1788) of Lynch–Lohmayer (`arXiv:2504.19389v2`):
`TwoAlgebra`, `freeTwoAlgebra`, `StrictTwoAlgebraHom`, `PseudoTwoAlgebraHom`, `LaxTwoAlgebraHom`,
`ColaxTwoAlgebraHom`, `laxTwoAlgebraHomAsArrowSquare`, `TwoAlgebraTrans`, `TwoAlgCat` (`Bicategory`
and `Bicategory.Strict`), `StrictMonoidalCategory`, and `CatTwoMonad.op2`.
-/

public section

namespace Papers.arxiv_2504_19389

open CategoryTheory Category Bicategory

universe v u w

/-! ### `CatTwoMonad` Accessors and `HEq` Whiskering Helpers -/

/-- Cleanly typed unit component `C ⟶ M.obj C` of a `CatTwoMonad` (`M.η.app C`). -/
@[expose] def CatTwoMonad.ηApp (M : CatTwoMonad.{v, u}) (C : Cat.{v, u}) :
    C ⟶ M.toStrictPseudofunctor.obj C := M.η.app C
/-- Cleanly typed multiplication component `M.obj (M.obj C) ⟶ M.obj C` (`M.μ.app C`). -/
@[expose] def CatTwoMonad.μApp (M : CatTwoMonad.{v, u}) (C : Cat.{v, u}) :
    M.toStrictPseudofunctor.obj (M.toStrictPseudofunctor.obj C) ⟶
      M.toStrictPseudofunctor.obj C := M.μ.app C

theorem CatTwoMonad.η_naturality (M : CatTwoMonad.{v, u}) {C D : Cat.{v, u}} (F : C ⟶ D) :
    F ≫ M.ηApp D = M.ηApp C ≫ M.toStrictPseudofunctor.map F := M.η.naturality F
theorem CatTwoMonad.μ_naturality (M : CatTwoMonad.{v, u}) {C D : Cat.{v, u}} (F : C ⟶ D) :
    M.toStrictPseudofunctor.map (M.toStrictPseudofunctor.map F) ≫ M.μApp D =
      M.μApp C ≫ M.toStrictPseudofunctor.map F := M.μ.naturality F
theorem CatTwoMonad.μApp_assoc (M : CatTwoMonad.{v, u}) (C : Cat.{v, u}) :
    M.toStrictPseudofunctor.map (M.μApp C) ≫ M.μApp C =
      M.μApp (M.toStrictPseudofunctor.obj C) ≫ M.μApp C := M.assoc C
theorem CatTwoMonad.left_unit_app (M : CatTwoMonad.{v, u}) (C : Cat.{v, u}) :
    M.ηApp (M.toStrictPseudofunctor.obj C) ≫ M.μApp C = 𝟙 _ := M.left_unit C
theorem CatTwoMonad.right_unit_app (M : CatTwoMonad.{v, u}) (C : Cat.{v, u}) :
    M.toStrictPseudofunctor.map (M.ηApp C) ≫ M.μApp C = 𝟙 _ := M.right_unit C

private lemma heq_wl {B : Type*} [Bicategory B] {a b c : B} {f₁ f₂ : a ⟶ b} (hf : f₁ = f₂)
    {g₁ g₂ g₁' g₂' : b ⟶ c} (hg₁ : g₁ = g₁') (hg₂ : g₂ = g₂') {η : g₁ ⟶ g₂} {η' : g₁' ⟶ g₂'}
    (hη : η ≍ η') : f₁ ◁ η ≍ f₂ ◁ η' := by subst hf hg₁ hg₂; cases hη; rfl
private lemma heq_wr {B : Type*} [Bicategory B] {a b c : B} {f₁ f₂ f₁' f₂' : a ⟶ b}
    (hf₁ : f₁ = f₁') (hf₂ : f₂ = f₂') {η : f₁ ⟶ f₂} {η' : f₁' ⟶ f₂'} (hη : η ≍ η')
    {g₁ g₂ : b ⟶ c} (hg : g₁ = g₂) : η ▷ g₁ ≍ η' ▷ g₂ := by subst hf₁ hf₂ hg; cases hη; rfl
private lemma eq_iff_heq {X Y Z : Sort w} {a₁ b₁ : X} {a₂ : Y} {b₂ : Z}
    (ha : a₁ ≍ a₂) (hb : b₁ ≍ b₂) : (a₁ = b₁) ↔ (a₂ ≍ b₂) :=
  ⟨fun h ↦ ha.symm.trans ((heq_of_eq h).trans hb), fun h ↦ eq_of_heq (ha.trans (h.trans hb.symm))⟩
private lemma heq_comp_mid {C : Type*} [Category* C] {a b b' c a' d c' : C}
    {f : a ⟶ b} (hb : b = b') {g : b' ⟶ c} {f' : a' ⟶ d} {g' : d ⟶ c'} (ha : a = a')
    (hbd : b = d) (hc : c = c') (hf : f ≍ f') (hg : g ≍ g') :
    f ≫ eqToHom hb ≫ g ≍ f' ≫ g' := by subst ha hb hbd hc; cases hf; cases hg; simp
private lemma heq_comp_mid2 {C : Type*} [Category* C] {a b b' c a' d d' c' : C}
    {f : a ⟶ b} (hb : b = b') {g : b' ⟶ c} {f' : a' ⟶ d} (hd : d = d') {g' : d' ⟶ c'}
    (ha : a = a') (hbd : b = d) (hc : c = c') (hf : f ≍ f') (hg : g ≍ g') :
    f ≫ eqToHom hb ≫ g ≍ f' ≫ eqToHom hd ≫ g' := by
  subst ha hb hd hbd hc; cases hf; cases hg; simp
private lemma heq_comp_tail {C : Type*} [Category* C] {a b c d e : C} {f : a ⟶ b}
    (hb : b = c) {g : c ⟶ d} (hd : d = e) :
    f ≫ eqToHom hb ≫ g ≫ eqToHom hd ≍ f ≫ eqToHom hb ≫ g := by subst hd; simp
private lemma eqToHom_heq_id_of_eq {C : Type*} [Category* C] {a b c : C}
    (ha : a = c) (hb : b = c) (h : a = b) : eqToHom h ≍ 𝟙 c := by subst ha hb; simp
private lemma heq_wl_eqToHom {C : Type*} [Bicategory C] {X Y Z : C} (f : X ⟶ Y)
    {g₁ g₁' g₂ g₃ : Y ⟶ Z} (h : g₁' = g₁) (a : g₁ ⟶ g₂) (b : g₂ ⟶ g₃) :
    f ◁ (eqToHom h ≫ a ≫ b) ≍ (f ◁ a) ≫ (f ◁ b) := by subst h; simp
private lemma heq_eqToHom_wr_comp {C : Type*} [Bicategory C] {X Y Z : C} {a a' : X ⟶ Y}
    (h : a' = a) (g : Y ⟶ Z) {d : X ⟶ Z} (k : a ≫ g ⟶ d) : eqToHom h ▷ g ≫ k ≍ k := by
  subst h; simp
private lemma heq_eqToHom_comp_wr {C : Type*} [Bicategory C] {X Y Z : C} {a₁ a₂ b₁ b₂ : X ⟶ Y}
    (h₁ : a₁ = a₂) (h₂ : b₁ = b₂) (x : a₂ ⟶ b₁) (g : Y ⟶ Z) {d₂ : X ⟶ Z} (k : b₂ ≫ g ⟶ d₂)
    {d₁ : X ⟶ Z} (hd : d₁ = b₂ ≫ g) {l : a₂ ≫ g ⟶ d₁} (hl : x ▷ g ≍ l) :
    (eqToHom h₁ ≫ x ≫ eqToHom h₂) ▷ g ≫ k ≍ l ≫ eqToHom hd ≫ k := by
  subst h₁ h₂ hd; cases hl; simp
private lemma heq_comp_swap {C : Type*} [Category* C]
    {a a' a'' b₁ b₂ c c' d₁ d₂ d₁' d₃ e e' e'' f f' : C} {L₁ : a ⟶ c} {L₂ : c ⟶ e}
    {M₁ : a' ⟶ b₁} (hb : b₁ = b₂) {M₂ : b₂ ⟶ c'} {M₃ : c' ⟶ d₁} (hd : d₁ = d₂) {M₄ : d₂ ⟶ e'}
    {M₂' : b₂ ⟶ d₁'} {M₃' : d₁' ⟶ d₃} (hd' : d₃ = d₂) {R₁ : a'' ⟶ f} (hf : f = f') {R₂ : f' ⟶ e''}
    (ha : a = a') (ha' : a' = a'') (hc : c = c') (he : e = e') (he' : e' = e'') (hfd : f = d₁')
    (h1 : L₁ ≍ M₁ ≫ eqToHom hb ≫ M₂) (h2 : L₂ ≍ M₃ ≫ eqToHom hd ≫ M₄) (hex : M₂ ≫ M₃ ≍ M₂' ≫ M₃')
    (hR₁ : R₁ ≍ M₁ ≫ eqToHom hb ≫ M₂') (hR₂ : M₃' ≫ eqToHom hd' ≫ M₄ ≍ R₂) :
    L₁ ≫ L₂ ≍ R₁ ≫ eqToHom hf ≫ R₂ := by
  subst ha ha' hc he he' hf hfd hb hd hd'
  simp only [eqToHom_refl, Category.id_comp, heq_eq_eq] at h1 h2 hex hR₁ hR₂ ⊢
  rw [h1, h2, hR₁, ← hR₂]
  rw [Category.assoc M₁, ← Category.assoc M₂, hex, Category.assoc M₂', ← Category.assoc M₁]

section StrictBicatHelpers
open Bicategory.Strict
variable {B : Type*} [Bicategory B] [Bicategory.Strict B]
private lemma bicat_id_wl {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : 𝟙 a ◁ η ≍ η := by
  rw [Bicategory.id_whiskerLeft, leftUnitor_eqToIso, leftUnitor_eqToIso]; simp
private lemma bicat_wr_id {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : η ▷ 𝟙 b ≍ η := by
  rw [Bicategory.whiskerRight_id, rightUnitor_eqToIso, rightUnitor_eqToIso]; simp
private lemma bicat_comp_wl {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} (η : h ⟶ h') :
    (f ≫ g) ◁ η ≍ f ◁ g ◁ η := by
  rw [Bicategory.comp_whiskerLeft, associator_eqToIso, associator_eqToIso]; simp
private lemma bicat_wr_comp {a b c d : B} {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) (h : c ⟶ d) :
    η ▷ (g ≫ h) ≍ η ▷ g ▷ h := by
  rw [Bicategory.whiskerRight_comp, associator_eqToIso, associator_eqToIso]; simp
private lemma bicat_w_assoc {a b c d : B} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') (h : c ⟶ d) :
    (f ◁ η) ▷ h ≍ f ◁ (η ▷ h) := by
  rw [Bicategory.whisker_assoc, associator_eqToIso, associator_eqToIso]; simp
private lemma map₂_wl (T : StrictPseudofunctor Cat.{v, u} Cat.{v, u})
    {a b c : Cat.{v, u}} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    T.map₂ (f ◁ η) ≍ T.map f ◁ T.map₂ η := by
  rw [T.map₂_whisker_left, T.mapComp_eq_eqToIso, T.mapComp_eq_eqToIso]; simp
private lemma map₂_wr (T : StrictPseudofunctor Cat.{v, u} Cat.{v, u})
    {a b c : Cat.{v, u}} {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    T.map₂ (η ▷ g) ≍ T.map₂ η ▷ T.map g := by
  rw [T.map₂_whisker_right, T.mapComp_eq_eqToIso, T.mapComp_eq_eqToIso]; simp
end StrictBicatHelpers

/-! ### Section 1: 2-Algebras and Free 2-Algebras (Definition 1579, Example 1646) -/

/-- Definition 1579: A 2-algebra for a strict 2-monad `M` on `Cat.{v, u}` is a category `obj`
with a structure functor `alg : M.obj obj ⟶ obj` satisfying strict associativity and unitality. -/
@[ext] structure TwoAlgebra (M : CatTwoMonad.{v, u}) where
  /-- Carrier category of the 2-algebra. -/
  obj : Cat.{v, u}
  /-- Action functor `M.obj obj ⟶ obj`. -/
  alg : M.toStrictPseudofunctor.obj obj ⟶ obj
  /-- Strict associativity diagram `M(alg) ≫ alg = μ_obj ≫ alg`. -/
  assoc : M.toStrictPseudofunctor.map alg ≫ alg = M.μ.app obj ≫ alg := by cat_disch
  /-- Strict unitality diagram `η_obj ≫ alg = 𝟙 obj`. -/
  unit : M.η.app obj ≫ alg = 𝟙 obj := by cat_disch

attribute [reassoc] TwoAlgebra.assoc TwoAlgebra.unit

/-- Unitality axiom `M.η.app A.obj ≫ A.alg = 𝟙 A.obj` of a `TwoAlgebra`. -/
@[simp] theorem TwoAlgebra.unit_eq {M : CatTwoMonad.{v, u}} (A : TwoAlgebra M) :
    M.η.app A.obj ≫ A.alg = 𝟙 A.obj := A.unit

@[reassoc] theorem TwoAlgebra.ηApp_unit {M : CatTwoMonad.{v, u}} (A : TwoAlgebra M) :
    M.ηApp A.obj ≫ A.alg = 𝟙 A.obj := A.unit
@[reassoc] theorem TwoAlgebra.μApp_assoc {M : CatTwoMonad.{v, u}} (A : TwoAlgebra M) :
    M.toStrictPseudofunctor.map A.alg ≫ A.alg = M.μApp A.obj ≫ A.alg := A.assoc

/-- Convert a `TwoAlgebra M` to an Eilenberg–Moore algebra for `M.toMonad`. -/
@[expose] def TwoAlgebra.toMonadAlgebra {M : CatTwoMonad.{v, u}} (A : TwoAlgebra M) :
    M.toMonad.Algebra where A := A.obj; a := A.alg; unit := A.unit; assoc := A.assoc.symm
@[simp] theorem TwoAlgebra.toMonadAlgebra_A {M : CatTwoMonad.{v, u}} (A : TwoAlgebra M) :
    A.toMonadAlgebra.A = A.obj := rfl
@[simp] theorem TwoAlgebra.toMonadAlgebra_a {M : CatTwoMonad.{v, u}} (A : TwoAlgebra M) :
    A.toMonadAlgebra.a = A.alg := rfl

/-- Example 1646: The free `M`-algebra on `C : Cat.{v, u}`, with carrier `M C` and `M.μ.app C`. -/
@[expose] def freeTwoAlgebra (M : CatTwoMonad.{v, u}) (C : Cat.{v, u}) : TwoAlgebra M where
  obj := M.toStrictPseudofunctor.obj C; alg := M.μ.app C; assoc := M.assoc C; unit := M.left_unit C
@[simp] theorem freeTwoAlgebra_obj (M : CatTwoMonad.{v, u}) (C : Cat.{v, u}) :
    (freeTwoAlgebra M C).obj = M.toStrictPseudofunctor.obj C := rfl
@[simp] theorem freeTwoAlgebra_alg (M : CatTwoMonad.{v, u}) (C : Cat.{v, u}) :
    (freeTwoAlgebra M C).alg = M.μ.app C := rfl

/-! ### Section 2: Strict, Pseudo, Lax, and Colax `M`-Morphisms (Definition 1664) -/

theorem TwoAlgebra.map_map_comp_μ_alg {M : CatTwoMonad.{v, u}} (B : TwoAlgebra M)
    {C : Cat.{v, u}} (F : C ⟶ B.obj) :
    (M.toStrictPseudofunctor.map (M.toStrictPseudofunctor.map F) ≫ M.μApp B.obj) ≫ B.alg =
      M.toStrictPseudofunctor.map (M.toStrictPseudofunctor.map F ≫ B.alg) ≫ B.alg := by
  rw [M.toStrictPseudofunctor.map_comp]; exact congrArg (_ ≫ ·) B.assoc.symm
theorem TwoAlgebra.map_comp_alg_hom {M : CatTwoMonad.{v, u}} (A : TwoAlgebra M)
    {D E : Cat.{v, u}} (F : A.obj ⟶ D) (G : M.toStrictPseudofunctor.obj D ⟶ E) :
    M.toStrictPseudofunctor.map (A.alg ≫ F) ≫ G =
      M.toStrictPseudofunctor.map A.alg ≫ M.toStrictPseudofunctor.map F ≫ G := by
  rw [M.toStrictPseudofunctor.map_comp, Category.assoc]
theorem TwoAlgebra.map_alg_comp_hom {M : CatTwoMonad.{v, u}} (A : TwoAlgebra M)
    {D : Cat.{v, u}} (F : A.obj ⟶ D) :
    M.toStrictPseudofunctor.map A.alg ≫ A.alg ≫ F = M.μApp A.obj ≫ A.alg ≫ F :=
  congrArg (· ≫ F) A.assoc
theorem TwoAlgebra.hom_eq_comp_η_alg {M : CatTwoMonad.{v, u}} (B : TwoAlgebra M)
    {C : Cat.{v, u}} (F : C ⟶ B.obj) : F = (F ≫ M.ηApp B.obj) ≫ B.alg :=
  (Category.comp_id F).symm.trans (congrArg (F ≫ ·) B.unit.symm)
theorem TwoAlgebra.η_alg_comp_hom {M : CatTwoMonad.{v, u}} (A : TwoAlgebra M)
    {D : Cat.{v, u}} (F : A.obj ⟶ D) : M.ηApp A.obj ≫ A.alg ≫ F = F :=
  (congrArg (· ≫ F) A.unit).trans (Category.id_comp F)

/-- Definition 1664 (strict): a strict `M`-morphism `(A, B)` is a functor `F : A.obj ⟶ B.obj`
strictly commuting with the algebra structure maps. -/
@[ext] structure StrictTwoAlgebraHom {M : CatTwoMonad.{v, u}} (A B : TwoAlgebra M) where
  /-- Underlying functor between 2-algebra carriers. -/
  toCatHom : A.obj ⟶ B.obj
  /-- Strict commutation `M(F) ≫ B.alg = A.alg ≫ F`. -/
  comm : M.toStrictPseudofunctor.map toCatHom ≫ B.alg = A.alg ≫ toCatHom := by cat_disch

/-- Definition 1664 (pseudo): a pseudo `M`-morphism equips `F : A.obj ⟶ B.obj` with a
2-isomorphism `M(F) ≫ B.alg ≅ A.alg ≫ F` satisfying associativity and unitality coherences. -/
@[ext] structure PseudoTwoAlgebraHom {M : CatTwoMonad.{v, u}} (A B : TwoAlgebra M) where
  /-- Underlying functor between 2-algebra carriers. -/
  toCatHom : A.obj ⟶ B.obj
  /-- Structural 2-isomorphism `M(F) ≫ B.alg ≅ A.alg ≫ F`. -/
  barIso : M.toStrictPseudofunctor.map toCatHom ≫ B.alg ≅ A.alg ≫ toCatHom
  /-- Associativity coherence for `barIso`. -/
  assoc : eqToHom (CatTwoMonad.μ_naturality M toCatHom) ▷ B.alg ≫ M.μApp A.obj ◁ barIso.hom =
    eqToHom (TwoAlgebra.map_map_comp_μ_alg B toCatHom) ≫ M.toStrictPseudofunctor.map₂ barIso.hom ▷
      B.alg ≫ eqToHom (TwoAlgebra.map_comp_alg_hom A toCatHom B.alg) ≫
      M.toStrictPseudofunctor.map A.alg ◁ barIso.hom ≫
      eqToHom (TwoAlgebra.map_alg_comp_hom A toCatHom) := by cat_disch
  /-- Unitality coherence for `barIso`. -/
  unit : eqToHom (TwoAlgebra.hom_eq_comp_η_alg B toCatHom) ≫ eqToHom (CatTwoMonad.η_naturality M
      toCatHom) ▷ B.alg ≫ M.ηApp A.obj ◁ barIso.hom ≫
      eqToHom (TwoAlgebra.η_alg_comp_hom A toCatHom) = 𝟙 toCatHom := by cat_disch

/-- Definition 1664 (lax): a lax `M`-morphism equips `F : A.obj ⟶ B.obj` with a 2-cell
`bar : M(F) ≫ B.alg ⟶ A.alg ≫ F` satisfying associativity and unitality coherences. -/
@[ext] structure LaxTwoAlgebraHom {M : CatTwoMonad.{v, u}} (A B : TwoAlgebra M) where
  /-- Underlying functor between 2-algebra carriers. -/
  toCatHom : A.obj ⟶ B.obj
  /-- Structural 2-cell `M(F) ≫ B.alg ⟶ A.alg ≫ F`. -/
  bar : M.toStrictPseudofunctor.map toCatHom ≫ B.alg ⟶ A.alg ≫ toCatHom
  /-- Associativity coherence for `bar`. -/
  assoc : eqToHom (CatTwoMonad.μ_naturality M toCatHom) ▷ B.alg ≫ M.μApp A.obj ◁ bar =
    eqToHom (TwoAlgebra.map_map_comp_μ_alg B toCatHom) ≫ M.toStrictPseudofunctor.map₂ bar ▷ B.alg ≫
      eqToHom (TwoAlgebra.map_comp_alg_hom A toCatHom B.alg) ≫
      M.toStrictPseudofunctor.map A.alg ◁ bar ≫
      eqToHom (TwoAlgebra.map_alg_comp_hom A toCatHom) := by cat_disch
  /-- Unitality coherence for `bar`. -/
  unit : eqToHom (TwoAlgebra.hom_eq_comp_η_alg B toCatHom) ≫ eqToHom (CatTwoMonad.η_naturality M
      toCatHom) ▷ B.alg ≫ M.ηApp A.obj ◁ bar ≫
      eqToHom (TwoAlgebra.η_alg_comp_hom A toCatHom) = 𝟙 toCatHom := by cat_disch

/-- Definition 1664 (colax): a colax `M`-morphism equips `F : A.obj ⟶ B.obj` with a 2-cell
`bar : A.alg ≫ F ⟶ M(F) ≫ B.alg` satisfying dual associativity and unitality coherences. -/
@[ext] structure ColaxTwoAlgebraHom {M : CatTwoMonad.{v, u}} (A B : TwoAlgebra M) where
  /-- Underlying functor between 2-algebra carriers. -/
  toCatHom : A.obj ⟶ B.obj
  /-- Structural 2-cell `A.alg ≫ F ⟶ M(F) ≫ B.alg`. -/
  bar : A.alg ≫ toCatHom ⟶ M.toStrictPseudofunctor.map toCatHom ≫ B.alg
  /-- Associativity coherence for `bar`. -/
  assoc : M.μApp A.obj ◁ bar ≫ eqToHom (CatTwoMonad.μ_naturality M toCatHom).symm ▷ B.alg =
    eqToHom (TwoAlgebra.map_alg_comp_hom A toCatHom).symm ≫ M.toStrictPseudofunctor.map A.alg ◁
      bar ≫ eqToHom (TwoAlgebra.map_comp_alg_hom A toCatHom B.alg).symm ≫
      M.toStrictPseudofunctor.map₂ bar ▷ B.alg ≫
      eqToHom (TwoAlgebra.map_map_comp_μ_alg B toCatHom).symm := by cat_disch
  /-- Unitality coherence for `bar`. -/
  unit : eqToHom (TwoAlgebra.η_alg_comp_hom A toCatHom).symm ≫ M.ηApp A.obj ◁ bar ≫
      eqToHom (CatTwoMonad.η_naturality M toCatHom).symm ▷ B.alg ≫
      eqToHom (TwoAlgebra.hom_eq_comp_η_alg B toCatHom).symm = 𝟙 toCatHom := by cat_disch

theorem LaxTwoAlgebraHom.ext' {M : CatTwoMonad.{v, u}} {A B : TwoAlgebra M}
    {F G : LaxTwoAlgebraHom A B} (h : F.toCatHom = G.toCatHom) (hbar : F.bar ≍ G.bar) :
    F = G := by cases F; cases G; simp only at h hbar; subst h; cases hbar; rfl

/-- Identity strict `M`-morphism on `A : TwoAlgebra M`. -/
@[expose] def StrictTwoAlgebraHom.id {M : CatTwoMonad.{v, u}} (A : TwoAlgebra M) :
    StrictTwoAlgebraHom A A where
  toCatHom := 𝟙 A.obj
  comm := by rw [M.toStrictPseudofunctor.map_id, Category.id_comp, Category.comp_id]
/-- Composition of strict `M`-morphisms. -/
@[expose] def StrictTwoAlgebraHom.comp {M : CatTwoMonad.{v, u}} {A B C : TwoAlgebra M}
    (F : StrictTwoAlgebraHom A B) (G : StrictTwoAlgebraHom B C) :
    StrictTwoAlgebraHom A C where
  toCatHom := F.toCatHom ≫ G.toCatHom
  comm := by rw [M.toStrictPseudofunctor.map_comp, Category.assoc, G.comm, ← Category.assoc,
    F.comm, Category.assoc]
@[simp] theorem StrictTwoAlgebraHom.id_toCatHom {M : CatTwoMonad.{v, u}} (A : TwoAlgebra M) :
    (StrictTwoAlgebraHom.id A).toCatHom = 𝟙 A.obj := rfl
@[simp] theorem StrictTwoAlgebraHom.comp_toCatHom {M : CatTwoMonad.{v, u}}
    {A B C : TwoAlgebra M} (F : StrictTwoAlgebraHom A B) (G : StrictTwoAlgebraHom B C) :
    (F.comp G).toCatHom = F.toCatHom ≫ G.toCatHom := rfl

instance instCategoryTwoAlgebra {M : CatTwoMonad.{v, u}} : Category (TwoAlgebra M) where
  Hom := StrictTwoAlgebraHom; id := StrictTwoAlgebraHom.id; comp := StrictTwoAlgebraHom.comp
  id_comp f := StrictTwoAlgebraHom.ext (Category.id_comp f.toCatHom)
  comp_id f := StrictTwoAlgebraHom.ext (Category.comp_id f.toCatHom)
  assoc f g h := StrictTwoAlgebraHom.ext (Category.assoc f.toCatHom g.toCatHom h.toCatHom)

/-- View a strict `M`-morphism as a pseudo `M`-morphism via `eqToIso`. -/
@[expose] def StrictTwoAlgebraHom.toPseudo {M : CatTwoMonad.{v, u}} {A B : TwoAlgebra M}
    (F : StrictTwoAlgebraHom A B) : PseudoTwoAlgebraHom A B where
  toCatHom := F.toCatHom; barIso := eqToIso F.comm
  assoc := by simp only [eqToIso.hom, PrelaxFunctor.map₂_eqToHom, eqToHom_whiskerRight,
    whiskerLeft_eqToHom, eqToHom_trans]
  unit := by simp only [eqToIso.hom, eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans,
    eqToHom_refl]
/-- Forget the invertibility witness of a pseudo `M`-morphism to obtain a lax `M`-morphism. -/
@[expose] def PseudoTwoAlgebraHom.toLax {M : CatTwoMonad.{v, u}} {A B : TwoAlgebra M}
    (F : PseudoTwoAlgebraHom A B) : LaxTwoAlgebraHom A B where
  toCatHom := F.toCatHom; bar := F.barIso.hom; assoc := F.assoc; unit := F.unit
/-- Invert the structure 2-isomorphism of a pseudo `M`-morphism to obtain a colax `M`-morphism. -/
@[expose] def PseudoTwoAlgebraHom.toColax {M : CatTwoMonad.{v, u}} {A B : TwoAlgebra M}
    (F : PseudoTwoAlgebraHom A B) : ColaxTwoAlgebraHom A B where
  toCatHom := F.toCatHom; bar := F.barIso.inv
  assoc := by
    let L := whiskerRightIso (eqToIso (M.μ_naturality F.toCatHom)) B.alg ≪≫
      whiskerLeftIso (M.μApp A.obj) F.barIso
    let R := eqToIso (TwoAlgebra.map_map_comp_μ_alg B F.toCatHom) ≪≫
      whiskerRightIso (M.toStrictPseudofunctor.map₂Iso F.barIso) B.alg ≪≫
      eqToIso (TwoAlgebra.map_comp_alg_hom A F.toCatHom B.alg) ≪≫
      whiskerLeftIso (M.toStrictPseudofunctor.map A.alg) F.barIso ≪≫
      eqToIso (TwoAlgebra.map_alg_comp_hom A F.toCatHom)
    simpa only [L, R, Iso.trans_inv, eqToIso.inv, PrelaxFunctor.map₂Iso_inv, whiskerLeftIso_inv,
      whiskerRightIso_inv, Category.assoc] using congrArg Iso.inv (Iso.ext (by
        simpa only [L, R, Iso.trans_hom, eqToIso.hom, PrelaxFunctor.map₂Iso_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom, Category.assoc] using F.assoc) : L = R)
  unit := by
    let U := eqToIso (TwoAlgebra.hom_eq_comp_η_alg B F.toCatHom) ≪≫
      whiskerRightIso (eqToIso (M.η_naturality F.toCatHom)) B.alg ≪≫
      whiskerLeftIso (M.ηApp A.obj) F.barIso ≪≫ eqToIso (TwoAlgebra.η_alg_comp_hom A F.toCatHom)
    simpa only [U, Iso.trans_inv, Iso.refl_inv, eqToIso.inv, whiskerLeftIso_inv,
      whiskerRightIso_inv, Category.assoc] using congrArg Iso.inv (Iso.ext (by
        simpa only [U, Iso.trans_hom, Iso.refl_hom, eqToIso.hom, whiskerLeftIso_hom,
          whiskerRightIso_hom, Category.assoc] using F.unit) : U = Iso.refl F.toCatHom)
/-- View a strict `M`-morphism as a lax `M`-morphism. -/
@[expose] def StrictTwoAlgebraHom.toLax {M : CatTwoMonad.{v, u}} {A B : TwoAlgebra M}
    (F : StrictTwoAlgebraHom A B) : LaxTwoAlgebraHom A B := F.toPseudo.toLax
/-- View a strict `M`-morphism as a colax `M`-morphism. -/
@[expose] def StrictTwoAlgebraHom.toColax {M : CatTwoMonad.{v, u}} {A B : TwoAlgebra M}
    (F : StrictTwoAlgebraHom A B) : ColaxTwoAlgebraHom A B := F.toPseudo.toColax

@[simp] theorem StrictTwoAlgebraHom.toPseudo_toCatHom {M : CatTwoMonad.{v, u}}
    {A B : TwoAlgebra M} (F : StrictTwoAlgebraHom A B) : F.toPseudo.toCatHom = F.toCatHom := rfl
@[simp] theorem StrictTwoAlgebraHom.toPseudo_barIso_hom {M : CatTwoMonad.{v, u}}
    {A B : TwoAlgebra M} (F : StrictTwoAlgebraHom A B) :
    F.toPseudo.barIso.hom = eqToHom F.comm := rfl
@[simp] theorem PseudoTwoAlgebraHom.toLax_toCatHom {M : CatTwoMonad.{v, u}}
    {A B : TwoAlgebra M} (F : PseudoTwoAlgebraHom A B) : F.toLax.toCatHom = F.toCatHom := rfl
@[simp] theorem PseudoTwoAlgebraHom.toLax_bar {M : CatTwoMonad.{v, u}}
    {A B : TwoAlgebra M} (F : PseudoTwoAlgebraHom A B) : F.toLax.bar = F.barIso.hom := rfl
@[simp] theorem PseudoTwoAlgebraHom.toColax_toCatHom {M : CatTwoMonad.{v, u}}
    {A B : TwoAlgebra M} (F : PseudoTwoAlgebraHom A B) : F.toColax.toCatHom = F.toCatHom := rfl
@[simp] theorem PseudoTwoAlgebraHom.toColax_bar {M : CatTwoMonad.{v, u}}
    {A B : TwoAlgebra M} (F : PseudoTwoAlgebraHom A B) : F.toColax.bar = F.barIso.inv := rfl
@[simp] theorem StrictTwoAlgebraHom.toLax_toCatHom {M : CatTwoMonad.{v, u}}
    {A B : TwoAlgebra M} (F : StrictTwoAlgebraHom A B) : F.toLax.toCatHom = F.toCatHom := rfl
@[simp] theorem StrictTwoAlgebraHom.toLax_bar {M : CatTwoMonad.{v, u}}
    {A B : TwoAlgebra M} (F : StrictTwoAlgebraHom A B) : F.toLax.bar = eqToHom F.comm := rfl
@[simp] theorem StrictTwoAlgebraHom.toColax_toCatHom {M : CatTwoMonad.{v, u}}
    {A B : TwoAlgebra M} (F : StrictTwoAlgebraHom A B) : F.toColax.toCatHom = F.toCatHom := rfl
@[simp] theorem StrictTwoAlgebraHom.toColax_bar {M : CatTwoMonad.{v, u}}
    {A B : TwoAlgebra M} (F : StrictTwoAlgebraHom A B) :
    F.toColax.bar = eqToHom F.comm.symm := rfl

/-- Identity lax `M`-morphism on `A : TwoAlgebra M`. -/
@[expose] def LaxTwoAlgebraHom.id {M : CatTwoMonad.{v, u}} (A : TwoAlgebra M) :
    LaxTwoAlgebraHom A A := (StrictTwoAlgebraHom.id A).toLax
/-- Identity colax `M`-morphism on `A : TwoAlgebra M`. -/
@[expose] def ColaxTwoAlgebraHom.id {M : CatTwoMonad.{v, u}} (A : TwoAlgebra M) :
    ColaxTwoAlgebraHom A A := (StrictTwoAlgebraHom.id A).toColax
@[simp] theorem LaxTwoAlgebraHom.id_toCatHom {M : CatTwoMonad.{v, u}} (A : TwoAlgebra M) :
    (LaxTwoAlgebraHom.id A).toCatHom = 𝟙 A.obj := rfl
@[simp] theorem LaxTwoAlgebraHom.id_bar {M : CatTwoMonad.{v, u}} (A : TwoAlgebra M) :
    (LaxTwoAlgebraHom.id A).bar = eqToHom (by
      rw [M.toStrictPseudofunctor.map_id, Category.id_comp, Category.comp_id] :
      M.toStrictPseudofunctor.map (𝟙 A.obj) ≫ A.alg = A.alg ≫ 𝟙 A.obj) := rfl
@[simp] theorem ColaxTwoAlgebraHom.id_toCatHom {M : CatTwoMonad.{v, u}} (A : TwoAlgebra M) :
    (ColaxTwoAlgebraHom.id A).toCatHom = 𝟙 A.obj := rfl
@[simp] theorem ColaxTwoAlgebraHom.id_bar {M : CatTwoMonad.{v, u}} (A : TwoAlgebra M) :
    (ColaxTwoAlgebraHom.id A).bar = eqToHom (by
      rw [M.toStrictPseudofunctor.map_id, Category.id_comp, Category.comp_id] :
      A.alg ≫ 𝟙 A.obj = M.toStrictPseudofunctor.map (𝟙 A.obj) ≫ A.alg) := rfl

private lemma laxAssoc_iff_heq {M : CatTwoMonad.{v, u}} {A B : TwoAlgebra M}
    {F : A.obj ⟶ B.obj} {bar : M.toStrictPseudofunctor.map F ≫ B.alg ⟶ A.alg ≫ F} :
    (eqToHom (CatTwoMonad.μ_naturality M F) ▷ B.alg ≫ M.μApp A.obj ◁ bar =
      eqToHom (TwoAlgebra.map_map_comp_μ_alg B F) ≫ M.toStrictPseudofunctor.map₂ bar ▷ B.alg ≫
        eqToHom (TwoAlgebra.map_comp_alg_hom A F B.alg) ≫
        M.toStrictPseudofunctor.map A.alg ◁ bar ≫ eqToHom (TwoAlgebra.map_alg_comp_hom A F)) ↔
      (M.μApp A.obj ◁ bar ≍ M.toStrictPseudofunctor.map₂ bar ▷ B.alg ≫
        eqToHom (TwoAlgebra.map_comp_alg_hom A F B.alg) ≫
        M.toStrictPseudofunctor.map A.alg ◁ bar) :=
  eq_iff_heq (by rw [eqToHom_whiskerRight]; simp [eqToHom_comp_heq_iff])
    (by simp only [eqToHom_comp_heq_iff]; exact heq_comp_tail _ _)

private lemma laxUnit_iff_heq {M : CatTwoMonad.{v, u}} {A B : TwoAlgebra M}
    {F : A.obj ⟶ B.obj} {bar : M.toStrictPseudofunctor.map F ≫ B.alg ⟶ A.alg ≫ F} :
    (eqToHom (TwoAlgebra.hom_eq_comp_η_alg B F) ≫ eqToHom (CatTwoMonad.η_naturality M F) ▷ B.alg ≫
      M.ηApp A.obj ◁ bar ≫ eqToHom (TwoAlgebra.η_alg_comp_hom A F) = 𝟙 F) ↔
      M.ηApp A.obj ◁ bar ≍ 𝟙 F :=
  eq_iff_heq (by rw [eqToHom_whiskerRight, eqToHom_trans_assoc, ← Category.assoc]
                 simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]; exact HEq.rfl) HEq.rfl

/-- Composition of lax `M`-morphisms. -/
@[expose] def LaxTwoAlgebraHom.comp {M : CatTwoMonad.{v, u}} {A B C : TwoAlgebra M}
    (F : LaxTwoAlgebraHom A B) (G : LaxTwoAlgebraHom B C) : LaxTwoAlgebraHom A C where
  toCatHom := F.toCatHom ≫ G.toCatHom
  bar := eqToHom (by rw [M.toStrictPseudofunctor.map_comp, Category.assoc]) ≫
    M.toStrictPseudofunctor.map F.toCatHom ◁ G.bar ≫ F.bar ▷ G.toCatHom
  assoc := by
    refine laxAssoc_iff_heq.mpr ?_; let T := M.toStrictPseudofunctor
    have midEq : T.map (T.map F.toCatHom) ≫ T.map (B.alg ≫ G.toCatHom) ≫ C.alg =
        T.map (T.map F.toCatHom ≫ B.alg) ≫ T.map G.toCatHom ≫ C.alg := by
      rw [T.map_comp, Category.assoc, ← Category.assoc (T.map (T.map F.toCatHom)), ← T.map_comp]
    have hdEq : T.map (A.alg ≫ F.toCatHom) ≫ B.alg ≫ G.toCatHom =
        T.map A.alg ≫ T.map F.toCatHom ≫ B.alg ≫ G.toCatHom := by rw [T.map_comp, Category.assoc]
    have hg₁ : M.μApp B.obj ≫ T.map G.toCatHom ≫ C.alg =
        T.map (T.map G.toCatHom ≫ C.alg) ≫ C.alg := by
      rw [← Category.assoc, ← M.μ_naturality, TwoAlgebra.map_map_comp_μ_alg]
    have h1r : T.map₂ (eqToHom (by rw [T.map_comp, Category.assoc] :
            T.map (F.toCatHom ≫ G.toCatHom) ≫ C.alg =
              T.map F.toCatHom ≫ T.map G.toCatHom ≫ C.alg) ≫
          T.map F.toCatHom ◁ G.bar ≫ F.bar ▷ G.toCatHom) ▷ C.alg ≍
        T.map (T.map F.toCatHom) ◁ (T.map₂ G.bar ▷ C.alg) ≫
          eqToHom midEq ≫ T.map₂ F.bar ▷ (T.map G.toCatHom ≫ C.alg) := by
      simp only [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_eqToHom, T.map₂_whisker_left,
        T.map₂_whisker_right, StrictPseudofunctor.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv,
        comp_whiskerRight, eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc,
        eqToHom_comp_heq_iff]
      exact (heq_comp_tail _ _).trans (heq_comp_mid2 _ midEq rfl (Category.assoc _ _ _) rfl
        (bicat_w_assoc _ _ _) (bicat_wr_comp _ _ _).symm)
    have hEx1 := ((bicat_comp_wl _ _ _).symm.trans
      ((heq_wl (M.μ_naturality F.toCatHom).symm rfl rfl (HEq.refl G.bar)).trans
        ((bicat_comp_wl _ _ _).trans (heq_wl rfl hg₁
          (TwoAlgebra.map_alg_comp_hom B G.toCatHom).symm (laxAssoc_iff_heq.mp G.assoc))))).trans
      (by simp only [whiskerLeft_comp, whiskerLeft_eqToHom]
          exact heq_comp_mid2 _ midEq rfl rfl (by rw [T.map_comp, Category.assoc]) HEq.rfl
            ((bicat_comp_wl _ _ _).symm.trans
              (heq_wl (T.map_comp _ _).symm rfl rfl (HEq.refl G.bar))))
    have hEx2 := ((bicat_w_assoc (M.μApp A.obj) F.bar G.toCatHom).symm.trans
      (heq_wr (by rw [← Category.assoc, ← M.μ_naturality, TwoAlgebra.map_map_comp_μ_alg])
        (TwoAlgebra.map_alg_comp_hom A F.toCatHom).symm (laxAssoc_iff_heq.mp F.assoc) rfl)).trans
      (by simp only [comp_whiskerRight, eqToHom_whiskerRight]
          exact heq_comp_mid2 _ hdEq (by rw [T.map_comp, Category.assoc]) (Category.assoc _ _ _) rfl
            (bicat_wr_comp _ _ _).symm (bicat_w_assoc _ _ _))
    have hbC : M.μApp A.obj ≫ T.map F.toCatHom ≫ B.alg ≫ G.toCatHom =
        T.map (T.map F.toCatHom ≫ B.alg) ≫ B.alg ≫ G.toCatHom := by
      rw [← Category.assoc, ← M.μ_naturality, Category.assoc, ← Category.assoc _ B.alg,
        ← B.μApp_assoc]
      simp only [T, M.toStrictPseudofunctor.map_comp, Category.assoc]
    have haEq : M.μApp A.obj ≫ T.map F.toCatHom ≫ T.map G.toCatHom ≫ C.alg =
        T.map (T.map F.toCatHom) ≫ T.map (T.map G.toCatHom ≫ C.alg) ≫ C.alg := by
      rw [← Category.assoc, ← M.μ_naturality, Category.assoc, ← Category.assoc (M.μApp B.obj),
        ← M.μ_naturality, TwoAlgebra.map_map_comp_μ_alg]
    have hcEq : M.μApp A.obj ≫ (A.alg ≫ F.toCatHom) ≫ G.toCatHom =
        T.map A.alg ≫ (A.alg ≫ F.toCatHom) ≫ G.toCatHom := by
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← A.μApp_assoc]
    have hR2 : T.map (A.alg ≫ F.toCatHom) ◁ G.bar ≫ eqToHom hdEq ≫
        T.map A.alg ◁ (F.bar ▷ G.toCatHom) ≍
        T.map A.alg ◁ (eqToHom (by rw [T.map_comp, Category.assoc] :
            T.map (F.toCatHom ≫ G.toCatHom) ≫ C.alg =
              T.map F.toCatHom ≫ T.map G.toCatHom ≫ C.alg) ≫
          T.map F.toCatHom ◁ G.bar ≫ F.bar ▷ G.toCatHom) := by
      have h1 : T.map (A.alg ≫ F.toCatHom) ◁ G.bar ≍ T.map A.alg ◁ T.map F.toCatHom ◁ G.bar :=
        (heq_wl (T.map_comp A.alg F.toCatHom) rfl rfl (HEq.refl G.bar)).trans
          (bicat_comp_wl (T.map A.alg) (T.map F.toCatHom) G.bar)
      exact (heq_comp_mid hdEq (by rw [T.map_comp, Category.assoc]) hdEq rfl h1 HEq.rfl).trans
        (heq_wl_eqToHom (T.map A.alg) _ _ _).symm
    have haEq' : T.map (T.map F.toCatHom) ≫ T.map (T.map G.toCatHom ≫ C.alg) ≫ C.alg =
        T.map (T.map (F.toCatHom ≫ G.toCatHom) ≫ C.alg) ≫ C.alg := by
      rw [← Category.assoc, ← T.map_comp, ← Category.assoc, ← T.map_comp]
    have hSwap := heq_comp_swap midEq hdEq hdEq
      (TwoAlgebra.map_comp_alg_hom A (F.toCatHom ≫ G.toCatHom) C.alg) haEq haEq' hbC hcEq rfl
      (by dsimp only [T]; rw [← Category.assoc, M.toStrictPseudofunctor.map_comp, Category.assoc])
      hEx1 hEx2 (heq_of_eq (whisker_exchange (T.map₂ F.bar) G.bar)) h1r hR2
    exact (heq_wl_eqToHom (M.μApp A.obj) _ _ _).trans hSwap
  unit := by
    refine laxUnit_iff_heq.mpr ?_; let T := M.toStrictPseudofunctor
    have hηC : M.ηApp B.obj ≫ T.map G.toCatHom ≫ C.alg = G.toCatHom := by
      rw [← Category.assoc, ← M.η_naturality, Category.assoc, C.ηApp_unit, Category.comp_id]
    have hηFB : M.ηApp A.obj ≫ T.map F.toCatHom ≫ B.alg = F.toCatHom := by
      rw [← Category.assoc, ← M.η_naturality, Category.assoc, B.ηApp_unit, Category.comp_id]
    refine (heq_wl_eqToHom (M.ηApp A.obj) _ _ _).trans ((heq_comp
      (by rw [← Category.assoc, ← M.η_naturality, Category.assoc, hηC])
      (by rw [← Category.assoc, ← M.η_naturality, Category.assoc, B.ηApp_unit_assoc G.toCatHom])
      (A.ηApp_unit_assoc (F.toCatHom ≫ G.toCatHom))
      ((bicat_comp_wl _ _ _).symm.trans ((heq_wl (M.η_naturality F.toCatHom).symm rfl rfl
        (HEq.refl G.bar)).trans ((bicat_comp_wl _ _ _).trans
          (heq_wl rfl hηC (B.ηApp_unit_assoc G.toCatHom) (laxUnit_iff_heq.mp G.unit)))))
      ((bicat_w_assoc (M.ηApp A.obj) F.bar G.toCatHom).symm.trans
        (heq_wr hηFB (A.ηApp_unit_assoc F.toCatHom) (laxUnit_iff_heq.mp F.unit) rfl))).trans
      (heq_of_eq (by rw [whiskerLeft_id, id_whiskerRight, Category.comp_id])))

@[simp] theorem LaxTwoAlgebraHom.comp_toCatHom {M : CatTwoMonad.{v, u}} {A B C : TwoAlgebra M}
    (F : LaxTwoAlgebraHom A B) (G : LaxTwoAlgebraHom B C) :
    (F.comp G).toCatHom = F.toCatHom ≫ G.toCatHom := rfl
@[simp] theorem LaxTwoAlgebraHom.comp_bar {M : CatTwoMonad.{v, u}} {A B C : TwoAlgebra M}
    (F : LaxTwoAlgebraHom A B) (G : LaxTwoAlgebraHom B C) :
    (F.comp G).bar =
      eqToHom (by dsimp [comp_toCatHom]; rw [M.toStrictPseudofunctor.map_comp, Category.assoc]) ≫
        M.toStrictPseudofunctor.map F.toCatHom ◁ G.bar ≫ F.bar ▷ G.toCatHom := rfl

/-! ### Section 3: Lax Morphisms as Algebras in `Arrow Cat` (`directories.tex` l. 1753) -/

/-- The lifted endofunctor of a `CatTwoMonad` on `Arrow Cat.{v, u}`. -/
@[expose] def catTwoMonadArrowFunctor (M : CatTwoMonad.{v, u}) :
    Arrow Cat.{v, u} ⥤ Arrow Cat.{v, u} := M.toStrictPseudofunctor.toFunctor.mapArrow

/-- A lax commutative square between two arrows in `Cat.{v, u}`, i.e. a 1-morphism in `Cat^→`. -/
@[ext] structure CatLaxSquare (f g : Arrow Cat.{v, u}) where
  /-- Left vertical functor `f.left ⟶ g.left`. -/
  left : f.left ⟶ g.left
  /-- Right vertical functor `f.right ⟶ g.right`. -/
  right : f.right ⟶ g.right
  /-- Filling 2-cell `f.hom ≫ right ⟶ left ≫ g.hom`. -/
  cell : f.hom ≫ right ⟶ left ≫ g.hom

theorem CatLaxSquare.ext' {f g : Arrow Cat.{v, u}} {s t : CatLaxSquare f g}
    (hl : s.left = t.left) (hr : s.right = t.right) (hc : s.cell ≍ t.cell) : s = t := by
  cases s; cases t; simp only at hl hr hc; subst hl hr; cases hc; rfl

/-- Identity lax square on `f : Arrow Cat.{v, u}`. -/
@[expose] def CatLaxSquare.id (f : Arrow Cat.{v, u}) : CatLaxSquare f f where
  left := 𝟙 f.left; right := 𝟙 f.right; cell := eqToHom (by rw [Category.comp_id, Category.id_comp])
/-- Vertical composition of lax squares in `Arrow Cat.{v, u}`. -/
@[expose] def CatLaxSquare.comp {f g h : Arrow Cat.{v, u}}
    (s : CatLaxSquare f g) (t : CatLaxSquare g h) : CatLaxSquare f h where
  left := s.left ≫ t.left; right := s.right ≫ t.right; cell := s.cell ▷ t.right ≫ s.left ◁ t.cell
/-- Action of a strict 2-monad `M` on a lax square in `Arrow Cat.{v, u}`. -/
@[expose] def CatLaxSquare.mapM (M : CatTwoMonad.{v, u}) {f g : Arrow Cat.{v, u}}
    (s : CatLaxSquare f g) :
    CatLaxSquare ((catTwoMonadArrowFunctor M).obj f) ((catTwoMonadArrowFunctor M).obj g) where
  left := M.toStrictPseudofunctor.map s.left; right := M.toStrictPseudofunctor.map s.right
  cell := eqToHom (M.toStrictPseudofunctor.map_comp f.hom s.right).symm ≫
    M.toStrictPseudofunctor.map₂ s.cell ≫ eqToHom (M.toStrictPseudofunctor.map_comp s.left g.hom)
/-- Unit lax square `η_f : f ⟶ M(f)` in `Arrow Cat.{v, u}`. -/
@[expose] def CatLaxSquare.eta (M : CatTwoMonad.{v, u}) (f : Arrow Cat.{v, u}) :
    CatLaxSquare f ((catTwoMonadArrowFunctor M).obj f) where
  left := M.ηApp f.left; right := M.ηApp f.right; cell := eqToHom (CatTwoMonad.η_naturality M f.hom)
/-- Multiplication lax square `μ_f : M(M(f)) ⟶ M(f)` in `Arrow Cat.{v, u}`. -/
@[expose] def CatLaxSquare.mu (M : CatTwoMonad.{v, u}) (f : Arrow Cat.{v, u}) :
    CatLaxSquare ((catTwoMonadArrowFunctor M).obj ((catTwoMonadArrowFunctor M).obj f))
      ((catTwoMonadArrowFunctor M).obj f) where
  left := M.μApp f.left; right := M.μApp f.right; cell := eqToHom (CatTwoMonad.μ_naturality M f.hom)

/-- A lax `M`-algebra structure on an object `F : Arrow Cat.{v, u}` (`directories.tex` l. 1753). -/
@[ext] structure CatLaxArrowAlgebra (M : CatTwoMonad.{v, u}) (F : Arrow Cat.{v, u}) where
  /-- Structure lax square `M(F) ⟶ F`. -/
  struct : CatLaxSquare ((catTwoMonadArrowFunctor M).obj F) F
  /-- Associativity coherence for `struct`. -/
  assoc : (CatLaxSquare.mu M F).comp struct = (struct.mapM M).comp struct
  /-- Unitality coherence for `struct`. -/
  unit : (CatLaxSquare.eta M F).comp struct = CatLaxSquare.id F

private lemma catLaxArrow_assoc_iff_heq {M : CatTwoMonad.{v, u}} {F : Arrow Cat.{v, u}}
    (S : CatLaxSquare ((catTwoMonadArrowFunctor M).obj F) F) :
    ((CatLaxSquare.mu M F).comp S).cell ≍ ((S.mapM M).comp S).cell ↔
      M.μApp F.left ◁ S.cell ≍ M.toStrictPseudofunctor.map₂ S.cell ▷ S.right ≫
        eqToHom (by erw [M.toStrictPseudofunctor.map_comp, Category.assoc] :
          M.toStrictPseudofunctor.map (S.left ≫ F.hom) ≫ S.right =
            M.toStrictPseudofunctor.map S.left ≫ M.toStrictPseudofunctor.map F.hom ≫ S.right) ≫
        M.toStrictPseudofunctor.map S.left ◁ S.cell :=
  let hL := heq_eqToHom_wr_comp (M.μ_naturality F.hom) S.right (M.μApp F.left ◁ S.cell)
  let hR := heq_eqToHom_comp_wr (M.toStrictPseudofunctor.map_comp _ _).symm
    (M.toStrictPseudofunctor.map_comp S.left F.hom) (M.toStrictPseudofunctor.map₂ S.cell) S.right
    (M.toStrictPseudofunctor.map S.left ◁ S.cell)
    (by erw [M.toStrictPseudofunctor.map_comp, Category.assoc]) HEq.rfl
  ⟨fun h ↦ hL.symm.trans (h.trans hR), fun h ↦ hL.trans (h.trans hR.symm)⟩

private lemma catLaxArrow_unit_iff_heq {M : CatTwoMonad.{v, u}} {F : Arrow Cat.{v, u}}
    (S : CatLaxSquare ((catTwoMonadArrowFunctor M).obj F) F) :
    ((CatLaxSquare.eta M F).comp S).cell ≍ (CatLaxSquare.id F).cell ↔
      M.ηApp F.left ◁ S.cell ≍ 𝟙 F.hom :=
  let hL := heq_eqToHom_wr_comp (M.η_naturality F.hom) S.right (M.ηApp F.left ◁ S.cell)
  let hid := eqToHom_heq_id_of_eq (Category.comp_id F.hom) (Category.id_comp F.hom)
    (by rw [Category.comp_id, Category.id_comp] : F.hom ≫ 𝟙 F.right = 𝟙 F.left ≫ F.hom)
  ⟨fun h ↦ hL.symm.trans (h.trans hid), fun h ↦ hL.trans (h.trans hid.symm)⟩

/-- Characterization of lax `M`-morphisms (`directories.tex` l. 1753): triples `(A, B, F)`
correspond bijectively to lax `M`-algebras on `Arrow Cat.{v, u}`. -/
def laxTwoAlgebraHomAsArrowSquare (M : CatTwoMonad.{v, u}) :
    (Σ (A B : TwoAlgebra M), LaxTwoAlgebraHom A B) ≃
      Σ (F : Arrow Cat.{v, u}), CatLaxArrowAlgebra M F where
  toFun p := ⟨Arrow.mk p.2.2.toCatHom,
    { struct := { left := p.1.alg, right := p.2.1.alg, cell := p.2.2.bar }
      assoc := CatLaxSquare.ext' p.1.assoc.symm p.2.1.assoc.symm
        ((catLaxArrow_assoc_iff_heq _).mpr (laxAssoc_iff_heq.mp p.2.2.assoc))
      unit := CatLaxSquare.ext' p.1.unit p.2.1.unit
        ((catLaxArrow_unit_iff_heq _).mpr (laxUnit_iff_heq.mp p.2.2.unit)) }⟩
  invFun q :=
    ⟨{ obj := q.1.left, alg := q.2.struct.left, assoc := (congrArg CatLaxSquare.left q.2.assoc).symm
       unit := congrArg CatLaxSquare.left q.2.unit },
     { obj := q.1.right, alg := q.2.struct.right
       assoc := (congrArg CatLaxSquare.right q.2.assoc).symm
       unit := congrArg CatLaxSquare.right q.2.unit },
     { toCatHom := q.1.hom, bar := q.2.struct.cell
       assoc := laxAssoc_iff_heq.mpr ((catLaxArrow_assoc_iff_heq _).mp (by rw [q.2.assoc]))
       unit := laxUnit_iff_heq.mpr ((catLaxArrow_unit_iff_heq _).mp (by rw [q.2.unit])) }⟩
  left_inv := by rintro ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩; rfl
  right_inv := by rintro ⟨⟨_, _, _⟩, ⟨⟨_, _, _⟩, _, _⟩⟩; rfl

/-! ### Section 4: `M`-Transformations and the Strict 2-Category `TwoAlgCat` (Definition 1759) -/

/-- Definition 1759: an `M`-transformation `α : F ⟶ G` between lax `M`-morphisms `A ⟶ B` is a
2-morphism `toCatHom₂ : F.toCatHom ⟶ G.toCatHom` in `Cat.{v, u}` commuting with `F.bar` and
`G.bar`. -/
@[ext] structure TwoAlgebraTrans {M : CatTwoMonad.{v, u}} {A B : TwoAlgebra M}
    (F G : LaxTwoAlgebraHom A B) where
  /-- Underlying 2-cell `F.toCatHom ⟶ G.toCatHom` in `Cat.{v, u}`. -/
  toCatHom₂ : F.toCatHom ⟶ G.toCatHom
  /-- Compatibility of `toCatHom₂` with `F.bar` and `G.bar`. -/
  comm : F.bar ≫ A.alg ◁ toCatHom₂ =
    M.toStrictPseudofunctor.map₂ toCatHom₂ ▷ B.alg ≫ G.bar := by cat_disch

/-- Identity `M`-transformation on a lax `M`-morphism. -/
@[expose] def TwoAlgebraTrans.id {M : CatTwoMonad.{v, u}} {A B : TwoAlgebra M}
    (F : LaxTwoAlgebraHom A B) : TwoAlgebraTrans F F where
  toCatHom₂ := 𝟙 F.toCatHom; comm := by simp
/-- Vertical composition of `M`-transformations. -/
@[expose] def TwoAlgebraTrans.comp {M : CatTwoMonad.{v, u}} {A B : TwoAlgebra M}
    {F G H : LaxTwoAlgebraHom A B} (α : TwoAlgebraTrans F G) (β : TwoAlgebraTrans G H) :
    TwoAlgebraTrans F H where
  toCatHom₂ := α.toCatHom₂ ≫ β.toCatHom₂
  comm := by rw [whiskerLeft_comp, ← Category.assoc, α.comm, Category.assoc, β.comm,
    ← Category.assoc, ← comp_whiskerRight, ← M.toStrictPseudofunctor.map₂_comp]

instance instCategoryLaxTwoAlgebraHom {M : CatTwoMonad.{v, u}} (A B : TwoAlgebra M) :
    Category (LaxTwoAlgebraHom A B) where
  Hom := TwoAlgebraTrans; id := TwoAlgebraTrans.id; comp := TwoAlgebraTrans.comp
  id_comp α := TwoAlgebraTrans.ext (Category.id_comp α.toCatHom₂)
  comp_id α := TwoAlgebraTrans.ext (Category.comp_id α.toCatHom₂)
  assoc α β γ := TwoAlgebraTrans.ext (Category.assoc α.toCatHom₂ β.toCatHom₂ γ.toCatHom₂)

@[simp] theorem TwoAlgebraTrans.id_toCatHom₂ {M : CatTwoMonad.{v, u}} {A B : TwoAlgebra M}
    (F : LaxTwoAlgebraHom A B) : (𝟙 F : F ⟶ F).toCatHom₂ = 𝟙 F.toCatHom := rfl
@[simp] theorem TwoAlgebraTrans.comp_toCatHom₂ {M : CatTwoMonad.{v, u}} {A B : TwoAlgebra M}
    {F G H : LaxTwoAlgebraHom A B} (α : F ⟶ G) (β : G ⟶ H) :
    (α ≫ β).toCatHom₂ = α.toCatHom₂ ≫ β.toCatHom₂ := rfl
@[simp] theorem TwoAlgebraTrans.eqToHom_toCatHom₂ {M : CatTwoMonad.{v, u}} {A B : TwoAlgebra M}
    {F G : LaxTwoAlgebraHom A B} (h : F = G) :
    (eqToHom h).toCatHom₂ = eqToHom (congrArg LaxTwoAlgebraHom.toCatHom h) := by cases h; rfl

/-- Left whiskering of `M`-transformations along a lax `M`-morphism. -/
@[expose] def TwoAlgebraTrans.whiskerLeft {M : CatTwoMonad.{v, u}} {A B C : TwoAlgebra M}
    (F : LaxTwoAlgebraHom A B) {G₁ G₂ : LaxTwoAlgebraHom B C} (α : G₁ ⟶ G₂) :
    F.comp G₁ ⟶ F.comp G₂ where
  toCatHom₂ := F.toCatHom ◁ α.toCatHom₂
  comm := by
    let T := M.toStrictPseudofunctor
    let f := F.toCatHom; let g₁ := G₁.toCatHom; let g₂ := G₂.toCatHom
    refine eq_of_heq ?_
    have h4 : T.map f ◁ G₁.bar ≫ T.map f ◁ (B.alg ◁ α.toCatHom₂) =
        T.map f ◁ (T.map₂ α.toCatHom₂ ▷ C.alg) ≫ T.map f ◁ G₂.bar := by
      rw [← whiskerLeft_comp, α.comm, whiskerLeft_comp]
    have h5 := (bicat_w_assoc (T.map f) (T.map₂ α.toCatHom₂) C.alg).symm.trans
      (heq_wr (by rw [T.map_comp]) (by rw [T.map_comp]) (map₂_wl T f α.toCatHom₂).symm rfl)
    dsimp only [LaxTwoAlgebraHom.comp]; simp only [Category.assoc, eqToHom_comp_heq_iff]
    have s1 := heq_comp rfl rfl rfl (HEq.refl (T.map f ◁ G₁.bar))
      ((heq_comp rfl rfl rfl (HEq.refl (F.bar ▷ g₁))
        (bicat_comp_wl A.alg f α.toCatHom₂).symm).trans
        (heq_of_eq (whisker_exchange F.bar α.toCatHom₂).symm))
    have s2 := (heq_of_eq (Category.assoc _ _ _).symm).trans
      (heq_comp rfl rfl rfl ((heq_comp rfl rfl rfl (HEq.refl (T.map f ◁ G₁.bar))
        (bicat_comp_wl (T.map f) B.alg α.toCatHom₂)).trans (heq_of_eq h4)) (HEq.refl (F.bar ▷ g₂)))
    have s3 := (heq_comp_mid (by rw [T.map_comp, Category.assoc] :
          T.map (f ≫ g₂) ≫ C.alg = T.map f ≫ T.map g₂ ≫ C.alg)
        (by rw [T.map_comp, Category.assoc]) (by rw [T.map_comp, Category.assoc])
        rfl h5.symm (HEq.refl (T.map f ◁ G₂.bar ≫ F.bar ▷ g₂))).symm
    exact s1.trans (s2.trans ((heq_of_eq (Category.assoc _ _ _)).trans s3))

/-- Right whiskering of `M`-transformations along a lax `M`-morphism. -/
@[expose] def TwoAlgebraTrans.whiskerRight {M : CatTwoMonad.{v, u}} {A B C : TwoAlgebra M}
    {F₁ F₂ : LaxTwoAlgebraHom A B} (α : F₁ ⟶ F₂) (G : LaxTwoAlgebraHom B C) :
    F₁.comp G ⟶ F₂.comp G where
  toCatHom₂ := α.toCatHom₂ ▷ G.toCatHom
  comm := by
    let T := M.toStrictPseudofunctor
    let f₁ := F₁.toCatHom; let f₂ := F₂.toCatHom; let g := G.toCatHom
    refine eq_of_heq ?_
    have h2 : F₁.bar ▷ g ≫ (A.alg ◁ α.toCatHom₂) ▷ g =
        (T.map₂ α.toCatHom₂ ▷ B.alg) ▷ g ≫ F₂.bar ▷ g := by
      rw [← comp_whiskerRight, α.comm, comp_whiskerRight]
    have h5 := (bicat_wr_comp (T.map₂ α.toCatHom₂) (T.map g) C.alg).trans
      (heq_wr (by rw [T.map_comp]) (by rw [T.map_comp]) (map₂_wr T α.toCatHom₂ g).symm rfl)
    dsimp only [LaxTwoAlgebraHom.comp]; simp only [Category.assoc, eqToHom_comp_heq_iff]
    have s1 := heq_comp rfl rfl rfl (HEq.refl (T.map f₁ ◁ G.bar))
      ((heq_comp rfl rfl rfl (HEq.refl (F₁.bar ▷ g))
        (bicat_w_assoc A.alg α.toCatHom₂ g).symm).trans
        ((heq_of_eq h2).trans (heq_comp rfl rfl rfl
          (bicat_wr_comp _ B.alg g).symm (HEq.refl (F₂.bar ▷ g)))))
    have s2 := (heq_of_eq (Category.assoc _ _ _).symm).trans (heq_comp rfl rfl rfl
      (heq_of_eq (whisker_exchange (T.map₂ α.toCatHom₂) G.bar)) (HEq.refl (F₂.bar ▷ g)))
    have s3 := (heq_comp_mid (by rw [T.map_comp, Category.assoc] :
          T.map (f₂ ≫ g) ≫ C.alg = T.map f₂ ≫ T.map g ≫ C.alg)
        (by rw [T.map_comp, Category.assoc]) (by rw [T.map_comp, Category.assoc])
        rfl h5.symm (HEq.refl (T.map f₂ ◁ G.bar ≫ F₂.bar ▷ g))).symm
    exact s1.trans (s2.trans ((heq_of_eq (Category.assoc _ _ _)).trans s3))

@[simp] theorem TwoAlgebraTrans.whiskerLeft_toCatHom₂ {M : CatTwoMonad.{v, u}}
    {A B C : TwoAlgebra M} (F : LaxTwoAlgebraHom A B) {G₁ G₂ : LaxTwoAlgebraHom B C}
    (α : G₁ ⟶ G₂) : (TwoAlgebraTrans.whiskerLeft F α).toCatHom₂ = F.toCatHom ◁ α.toCatHom₂ := rfl
@[simp] theorem TwoAlgebraTrans.whiskerRight_toCatHom₂ {M : CatTwoMonad.{v, u}}
    {A B C : TwoAlgebra M} {F₁ F₂ : LaxTwoAlgebraHom A B} (α : F₁ ⟶ F₂)
    (G : LaxTwoAlgebraHom B C) :
    (TwoAlgebraTrans.whiskerRight α G).toCatHom₂ = α.toCatHom₂ ▷ G.toCatHom := rfl

theorem LaxTwoAlgebraHom.id_comp {M : CatTwoMonad.{v, u}} {A B : TwoAlgebra M}
    (F : LaxTwoAlgebraHom A B) : (LaxTwoAlgebraHom.id A).comp F = F := by
  refine LaxTwoAlgebraHom.ext' (Category.id_comp F.toCatHom) ?_
  dsimp only [LaxTwoAlgebraHom.comp]; simp only [eqToHom_comp_heq_iff]
  dsimp only [LaxTwoAlgebraHom.id, StrictTwoAlgebraHom.toLax, StrictTwoAlgebraHom.toPseudo,
    PseudoTwoAlgebraHom.toLax, StrictTwoAlgebraHom.id]
  simp only [eqToIso.hom, eqToHom_whiskerRight, comp_eqToHom_heq_iff]
  exact (heq_wl (M.toStrictPseudofunctor.map_id A.obj) rfl rfl (HEq.refl F.bar)).trans
    (bicat_id_wl F.bar)

theorem LaxTwoAlgebraHom.comp_id {M : CatTwoMonad.{v, u}} {A B : TwoAlgebra M}
    (F : LaxTwoAlgebraHom A B) : F.comp (LaxTwoAlgebraHom.id B) = F := by
  refine LaxTwoAlgebraHom.ext' (Category.comp_id F.toCatHom) ?_
  dsimp only [LaxTwoAlgebraHom.comp]; simp only [eqToHom_comp_heq_iff]
  dsimp only [LaxTwoAlgebraHom.id, StrictTwoAlgebraHom.toLax, StrictTwoAlgebraHom.toPseudo,
    PseudoTwoAlgebraHom.toLax, StrictTwoAlgebraHom.id]
  simp only [eqToIso.hom, whiskerLeft_eqToHom, eqToHom_comp_heq_iff]; exact bicat_wr_id F.bar

theorem LaxTwoAlgebraHom.comp_assoc {M : CatTwoMonad.{v, u}} {A B C D : TwoAlgebra M}
    (F : LaxTwoAlgebraHom A B) (G : LaxTwoAlgebraHom B C) (H : LaxTwoAlgebraHom C D) :
    (F.comp G).comp H = F.comp (G.comp H) := by
  refine LaxTwoAlgebraHom.ext' (Category.assoc F.toCatHom G.toCatHom H.toCatHom) ?_
  let T := M.toStrictPseudofunctor; dsimp only [LaxTwoAlgebraHom.comp]
  simp only [whiskerLeft_comp, whiskerLeft_eqToHom, comp_whiskerRight, eqToHom_whiskerRight,
    Category.assoc, eqToHom_comp_heq_iff, heq_eqToHom_comp_iff]
  exact heq_comp_mid (by simp only [M.toStrictPseudofunctor.map_comp, Category.assoc])
    (by rw [T.map_comp, Category.assoc]) (by rw [T.map_comp, Category.assoc]) rfl
    ((heq_wl (T.map_comp F.toCatHom G.toCatHom) rfl rfl (HEq.refl H.bar)).trans
      (bicat_comp_wl (T.map F.toCatHom) (T.map G.toCatHom) H.bar))
    (heq_comp (by simp only [Category.assoc]) rfl rfl
      (bicat_w_assoc _ _ _) (bicat_wr_comp _ _ _).symm)

/-- Wrapper type carrying the strict 2-category (`Bicategory` + `Bicategory.Strict`) of
2-algebras, lax `M`-morphisms, and `M`-transformations (`directories.tex` l. 1787). -/
@[ext] structure TwoAlgCat (M : CatTwoMonad.{v, u}) where
  of ::
  /-- Underlying `TwoAlgebra M`. -/
  toAlgebra : TwoAlgebra M

instance instBicategoryTwoAlgCat (M : CatTwoMonad.{v, u}) : Bicategory (TwoAlgCat M) where
  Hom A B := LaxTwoAlgebraHom A.toAlgebra B.toAlgebra
  id A := LaxTwoAlgebraHom.id A.toAlgebra; comp F G := F.comp G
  homCategory A B := instCategoryLaxTwoAlgebraHom A.toAlgebra B.toAlgebra
  whiskerLeft F _ _ α := TwoAlgebraTrans.whiskerLeft F α
  whiskerRight α H := TwoAlgebraTrans.whiskerRight α H
  associator F G H := eqToIso (LaxTwoAlgebraHom.comp_assoc F G H)
  leftUnitor F := eqToIso (LaxTwoAlgebraHom.id_comp F)
  rightUnitor F := eqToIso (LaxTwoAlgebraHom.comp_id F)
  whiskerLeft_id f g := TwoAlgebraTrans.ext (Bicategory.whiskerLeft_id f.toCatHom g.toCatHom)
  whiskerLeft_comp _ _ _ := by intros; exact TwoAlgebraTrans.ext (Bicategory.whiskerLeft_comp _ _ _)
  id_whiskerLeft η := TwoAlgebraTrans.ext (by
    change (𝟙 _ : _ ⟶ _) ◁ η.toCatHom₂ = _; simp only [TwoAlgebraTrans.comp_toCatHom₂,
      eqToIso.hom, eqToIso.inv, TwoAlgebraTrans.eqToHom_toCatHom₂]
    rw [Bicategory.id_whiskerLeft, Strict.leftUnitor_eqToIso, Strict.leftUnitor_eqToIso]; rfl)
  comp_whiskerLeft _ _ := @fun _ _ η ↦ TwoAlgebraTrans.ext (by
    change (_ ≫ _) ◁ η.toCatHom₂ = _; simp only [TwoAlgebraTrans.comp_toCatHom₂, eqToIso.hom,
      eqToIso.inv, TwoAlgebraTrans.eqToHom_toCatHom₂]
    rw [Bicategory.comp_whiskerLeft, Strict.associator_eqToIso, Strict.associator_eqToIso]; rfl)
  id_whiskerRight f g := TwoAlgebraTrans.ext (Bicategory.id_whiskerRight f.toCatHom g.toCatHom)
  comp_whiskerRight η θ i := TwoAlgebraTrans.ext
    (Bicategory.comp_whiskerRight η.toCatHom₂ θ.toCatHom₂ i.toCatHom)
  whiskerRight_id η := TwoAlgebraTrans.ext (by
    change η.toCatHom₂ ▷ (𝟙 _ : _ ⟶ _) = _; simp only [TwoAlgebraTrans.comp_toCatHom₂,
      eqToIso.hom, eqToIso.inv, TwoAlgebraTrans.eqToHom_toCatHom₂]
    rw [Bicategory.whiskerRight_id, Strict.rightUnitor_eqToIso, Strict.rightUnitor_eqToIso]; rfl)
  whiskerRight_comp η _ _ := TwoAlgebraTrans.ext (by
    change η.toCatHom₂ ▷ (_ ≫ _) = _; simp only [TwoAlgebraTrans.comp_toCatHom₂, eqToIso.hom,
      eqToIso.inv, TwoAlgebraTrans.eqToHom_toCatHom₂]
    rw [Bicategory.whiskerRight_comp, Strict.associator_eqToIso, Strict.associator_eqToIso]; rfl)
  whisker_assoc _ _ _ := by
    intros; refine TwoAlgebraTrans.ext ?_; change (_ ◁ _) ▷ _ = _
    simp only [TwoAlgebraTrans.comp_toCatHom₂, eqToIso.hom, eqToIso.inv,
      TwoAlgebraTrans.eqToHom_toCatHom₂]
    rw [Bicategory.whisker_assoc, Strict.associator_eqToIso, Strict.associator_eqToIso]; rfl
  whisker_exchange η θ := TwoAlgebraTrans.ext (Bicategory.whisker_exchange η.toCatHom₂ θ.toCatHom₂)
  pentagon _ _ _ _ := TwoAlgebraTrans.ext (by
    simp only [TwoAlgebraTrans.comp_toCatHom₂, TwoAlgebraTrans.whiskerLeft_toCatHom₂,
      TwoAlgebraTrans.whiskerRight_toCatHom₂, TwoAlgebraTrans.eqToHom_toCatHom₂, eqToIso.hom,
      whiskerLeft_eqToHom, eqToHom_whiskerRight]
    exact (congrArg (eqToHom _ ≫ ·) (eqToHom_trans _ _)).trans
      ((eqToHom_trans _ _).trans (eqToHom_trans _ _).symm))
  triangle _ _ := TwoAlgebraTrans.ext (by
    simp only [TwoAlgebraTrans.comp_toCatHom₂, TwoAlgebraTrans.whiskerLeft_toCatHom₂,
      TwoAlgebraTrans.whiskerRight_toCatHom₂, TwoAlgebraTrans.eqToHom_toCatHom₂, eqToIso.hom,
      whiskerLeft_eqToHom, eqToHom_whiskerRight]; exact eqToHom_trans _ _)

instance instBicategoryStrictTwoAlgCat (M : CatTwoMonad.{v, u}) :
    Bicategory.Strict (TwoAlgCat M) where
  id_comp {a b} F := LaxTwoAlgebraHom.id_comp (A := a.toAlgebra) (B := b.toAlgebra) F
  comp_id {a b} F := LaxTwoAlgebraHom.comp_id (A := a.toAlgebra) (B := b.toAlgebra) F
  assoc {a b c d} F G H :=
    LaxTwoAlgebraHom.comp_assoc (A := a.toAlgebra) (B := b.toAlgebra) (C := c.toAlgebra)
      (D := d.toAlgebra) F G H

/-! ### Section 5: `StrictMonoidalCategory`, `CatTwoMonad.op2`, and Non-Vacuity -/

open MonoidalCategory in
/-- Diamond-free mixin class witnessing that a `MonoidalCategory` is strict, i.e., `⊗` is strictly
associative and unital with `associator`, `leftUnitor`, and `rightUnitor` given by `eqToIso`. -/
class StrictMonoidalCategory (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] : Prop where
  /-- Tensor product of objects is strictly associative. -/
  tensor_assoc : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z)
  /-- The tensor unit is a strict left identity for `⊗`. -/
  tensor_left_unit : ∀ X : C, 𝟙_ C ⊗ X = X
  /-- The tensor unit is a strict right identity for `⊗`. -/
  tensor_right_unit : ∀ X : C, X ⊗ 𝟙_ C = X
  /-- The associator isomorphism equals `eqToIso (tensor_assoc X Y Z)`. -/
  associator_eqToIso : ∀ X Y Z : C, α_ X Y Z = eqToIso (tensor_assoc X Y Z)
  /-- The left unitor isomorphism equals `eqToIso (tensor_left_unit X)`. -/
  leftUnitor_eqToIso : ∀ X : C, λ_ X = eqToIso (tensor_left_unit X)
  /-- The right unitor isomorphism equals `eqToIso (tensor_right_unit X)`. -/
  rightUnitor_eqToIso : ∀ X : C, ρ_ X = eqToIso (tensor_right_unit X)

section StrictMonoidalLemmas
open MonoidalCategory
theorem StrictMonoidalCategory.associator_hom_eqToHom {C : Type u} [Category.{v} C]
    [MonoidalCategory.{v} C] [StrictMonoidalCategory C] (X Y Z : C) :
    (α_ X Y Z).hom = eqToHom (StrictMonoidalCategory.tensor_assoc X Y Z) :=
  congrArg Iso.hom (StrictMonoidalCategory.associator_eqToIso X Y Z)
theorem StrictMonoidalCategory.associator_inv_eqToHom {C : Type u} [Category.{v} C]
    [MonoidalCategory.{v} C] [StrictMonoidalCategory C] (X Y Z : C) :
    (α_ X Y Z).inv = eqToHom (StrictMonoidalCategory.tensor_assoc X Y Z).symm :=
  congrArg Iso.inv (StrictMonoidalCategory.associator_eqToIso X Y Z)
theorem StrictMonoidalCategory.leftUnitor_hom_eqToHom {C : Type u} [Category.{v} C]
    [MonoidalCategory.{v} C] [StrictMonoidalCategory C] (X : C) :
    (λ_ X).hom = eqToHom (StrictMonoidalCategory.tensor_left_unit X) :=
  congrArg Iso.hom (StrictMonoidalCategory.leftUnitor_eqToIso X)
theorem StrictMonoidalCategory.rightUnitor_hom_eqToHom {C : Type u} [Category.{v} C]
    [MonoidalCategory.{v} C] [StrictMonoidalCategory C] (X : C) :
    (ρ_ X).hom = eqToHom (StrictMonoidalCategory.tensor_right_unit X) :=
  congrArg Iso.hom (StrictMonoidalCategory.rightUnitor_eqToIso X)
end StrictMonoidalLemmas

private lemma cat_ext_id {C D : Cat.{v, u}} {F G : C ⟶ D}
    (hobj : ∀ X, F.toFunctor.obj X = G.toFunctor.obj X)
    (hmap : ∀ {X Y} (f : X ⟶ Y), F.toFunctor.map f ≍ G.toFunctor.map f) : F = G :=
  Cat.ext (CategoryTheory.Functor.ext hobj fun _ _ f ↦ eq_of_heq ((hmap f).trans
    ((heq_eqToHom_comp_iff _ _ _).mpr ((heq_comp_eqToHom_iff _ _ _).mpr HEq.rfl))))

/-- Conjugate a strict 2-functor on `Cat.{v, u}` by `Cat.opFunctor`, sending `C` to `(F Cᵒᵖ)ᵒᵖ`.
Double reversal preserves the direction of both 1-morphisms and 2-morphisms. -/
@[expose] def catOpConj (F : CategoryTheory.StrictPseudofunctor Cat.{v, u} Cat.{v, u}) :
    CategoryTheory.StrictPseudofunctor Cat.{v, u} Cat.{v, u} :=
  CategoryTheory.StrictPseudofunctor.mk''
    { obj := fun C ↦ Cat.of (F.obj (Cat.of Cᵒᵖ))ᵒᵖ
      map := fun K ↦ (F.map K.toFunctor.op.toCatHom).toFunctor.op.toCatHom
      map_id := fun C ↦ by
        change (F.map (𝟙 (Cat.of Cᵒᵖ))).toFunctor.op.toCatHom = 𝟙 (Cat.of (F.obj (Cat.of Cᵒᵖ))ᵒᵖ)
        rw [F.map_id]; rfl
      map_comp := fun K₁ K₂ ↦ by
        change (F.map (K₁.toFunctor.op.toCatHom ≫ K₂.toFunctor.op.toCatHom)).toFunctor.op.toCatHom =
          (F.map K₁.toFunctor.op.toCatHom).toFunctor.op.toCatHom ≫
            (F.map K₂.toFunctor.op.toCatHom).toFunctor.op.toCatHom
        rw [F.map_comp]; rfl
      map₂ := fun α ↦
        (NatTrans.op (F.map₂ (NatTrans.op α.toNatTrans).toCatHom₂).toNatTrans).toCatHom₂
      map₂_id := fun K ↦ Cat.Hom₂.ext (NatTrans.ext (funext fun x ↦ by simp [F.map₂_id]))
      map₂_comp := fun α β ↦ Cat.Hom₂.ext (by
        change NatTrans.op (F.map₂ ((NatTrans.op β.toNatTrans).toCatHom₂ ≫
            (NatTrans.op α.toNatTrans).toCatHom₂)).toNatTrans = _
        rw [F.map₂_comp, Cat.Hom.toNatTrans_comp]; rfl)
      map₂_whisker_left := by
        intro a b c f g g' η; let ηOp := (NatTrans.op η.toNatTrans).toCatHom₂
        have hOpW : (NatTrans.op (f ◁ η).toNatTrans).toCatHom₂ = f.toFunctor.op.toCatHom ◁ ηOp :=
          Cat.Hom₂.ext (NatTrans.ext (funext fun _ ↦ rfl))
        have h2 := F.map₂_whisker_left f.toFunctor.op.toCatHom ηOp
        rw [F.mapComp_eq_eqToIso, F.mapComp_eq_eqToIso] at h2
        refine Cat.Hom₂.ext (NatTrans.ext (funext fun x ↦ ?_))
        have hx := congrArg Quiver.Hom.op (NatTrans.congr_app (congrArg Cat.Hom₂.toNatTrans h2)
          x.unop)
        simp only [Cat.Hom₂.comp_app, eqToIso.hom, eqToIso.inv, Cat.eqToHom_app,
          Cat.whiskerLeft_app, op_comp, eqToHom_op, Category.assoc] at hx
        change ((F.map₂ (NatTrans.op (f ◁ η).toNatTrans).toCatHom₂).toNatTrans.app x.unop).op = _
        rw [hOpW]; simp only [Cat.Hom₂.comp_app, Cat.eqToHom_app, Cat.whiskerLeft_app]; exact hx
      map₂_whisker_right := by
        intro a b c f f' η g; let ηOp := (NatTrans.op η.toNatTrans).toCatHom₂
        have hOpW : (NatTrans.op (η ▷ g).toNatTrans).toCatHom₂ = ηOp ▷ g.toFunctor.op.toCatHom :=
          Cat.Hom₂.ext (NatTrans.ext (funext fun _ ↦ rfl))
        have h2 := F.map₂_whisker_right ηOp g.toFunctor.op.toCatHom
        rw [F.mapComp_eq_eqToIso, F.mapComp_eq_eqToIso] at h2
        refine Cat.Hom₂.ext (NatTrans.ext (funext fun x ↦ ?_))
        have hx := congrArg Quiver.Hom.op (NatTrans.congr_app (congrArg Cat.Hom₂.toNatTrans h2)
          x.unop)
        simp only [Cat.Hom₂.comp_app, eqToIso.hom, eqToIso.inv, Cat.eqToHom_app,
          Cat.whiskerRight_app, op_comp, eqToHom_op, Category.assoc] at hx
        change ((F.map₂ (NatTrans.op (η ▷ g).toNatTrans).toCatHom₂).toNatTrans.app x.unop).op = _
        rw [hOpW]; simp only [Cat.Hom₂.comp_app, Cat.eqToHom_app, Cat.whiskerRight_app]; exact hx }

@[simp] theorem catOpConj_obj (F : CategoryTheory.StrictPseudofunctor Cat.{v, u} Cat.{v, u})
    (C : Cat.{v, u}) : (catOpConj F).obj C = Cat.opFunctor.obj (F.obj (Cat.opFunctor.obj C)) := rfl
@[simp] theorem catOpConj_map (F : CategoryTheory.StrictPseudofunctor Cat.{v, u} Cat.{v, u})
    {C D : Cat.{v, u}} (K : C ⟶ D) :
    (catOpConj F).map K = Cat.opFunctor.map (F.map (Cat.opFunctor.map K)) := rfl

/-- The doubly opposite strict 2-monad `M.op2 C = (M Cᵒᵖ)ᵒᵖ` (`directories.tex` l. 1575). -/
@[expose] def CatTwoMonad.op2 (M : CatTwoMonad.{v, u}) : CatTwoMonad.{v, u} :=
  let opF := Cat.opFunctor.{v, u}; let ι := Cat.opFunctorInvolutive.{v, u}
  let T := M.toStrictPseudofunctor
  let ηApp (C : Cat.{v, u}) : C ⟶ opF.obj (T.obj (opF.obj C)) :=
    ι.inv.app C ≫ opF.map (M.ηApp (opF.obj C))
  let μApp (C : Cat.{v, u}) :
      opF.obj (T.obj (opF.obj (opF.obj (T.obj (opF.obj C))))) ⟶ opF.obj (T.obj (opF.obj C)) :=
    opF.map (T.map (ι.hom.app (T.obj (opF.obj C))) ≫ M.μApp (opF.obj C))
  { toStrictPseudofunctor := catOpConj T
    η := StrictTwoNatTrans.ofNatTrans
      { app := ηApp
        naturality := fun {C D} K ↦ by
          change K ≫ ηApp D = ηApp C ≫ opF.map (T.map (opF.map K))
          have hNat := ι.inv.naturality K; dsimp only [Functor.id_map, Functor.comp_map] at hNat
          dsimp only [ηApp]; rw [← Category.assoc, hNat, Category.assoc, Category.assoc]
          congr 1; rw [← opF.map_comp, ← opF.map_comp, M.η_naturality] }
    μ := StrictTwoNatTrans.ofNatTrans
      { app := μApp
        naturality := fun {C D} K ↦ by
          change opF.map (T.map (opF.map (opF.map (T.map (opF.map K))))) ≫ μApp D =
            μApp C ≫ opF.map (T.map (opF.map K))
          dsimp only [μApp]; rw [← opF.map_comp, ← opF.map_comp]; congr 1
          have hNat := ι.hom.naturality (T.map (opF.map K))
          dsimp only [Functor.comp_map, Functor.id_map] at hNat
          rw [← Category.assoc, ← T.map_comp, hNat, T.map_comp, Category.assoc, M.μ_naturality,
            ← Category.assoc] }
    assoc := fun C ↦ by
      change opF.map (T.map (opF.map (μApp C))) ≫ μApp C =
        μApp (opF.obj (T.obj (opF.obj C))) ≫ μApp C
      dsimp only [μApp]; rw [← opF.map_comp, ← opF.map_comp]; congr 1
      have hNat := ι.hom.naturality (T.map (ι.hom.app (T.obj (opF.obj C))) ≫ M.μApp (opF.obj C))
      dsimp only [Functor.comp_map, Functor.id_map] at hNat
      rw [← Category.assoc, ← T.map_comp, hNat, T.map_comp, T.map_comp, Category.assoc,
        Category.assoc]
      change T.map (ι.hom.app (T.obj (opF.obj (opF.obj (T.obj (opF.obj C)))))) ≫
        T.map (T.map (ι.hom.app (T.obj (opF.obj C)))) ≫
        (M.toStrictPseudofunctor.map (M.μApp (opF.obj C)) ≫ M.μApp (opF.obj C)) = _
      rw [M.μApp_assoc (opF.obj C), ← Category.assoc _ (M.μApp (T.obj (opF.obj C)))]
      have hμNat := M.μ_naturality (ι.hom.app (T.obj (opF.obj C)))
      dsimp only [Functor.id_obj, Functor.comp_obj] at hμNat
      dsimp only [T]
      rw [hμNat, Category.assoc, ← Category.assoc]
    left_unit := fun C ↦ by
      change ηApp (opF.obj (T.obj (opF.obj C))) ≫ μApp C = 𝟙 _
      have hOpInv : ι.inv.app (opF.obj (T.obj (opF.obj C))) ≫
          opF.map (ι.hom.app (T.obj (opF.obj C))) = 𝟙 _ :=
        cat_ext_id (fun _ ↦ rfl) fun _ ↦ HEq.rfl
      dsimp only [ηApp, μApp]
      rw [Category.assoc, ← opF.map_comp, ← Category.assoc, ← M.η_naturality, Category.assoc]
      dsimp only [Functor.id_obj]
      rw [M.left_unit_app (opF.obj C), Category.comp_id]
      exact hOpInv
    right_unit := fun C ↦ by
      change opF.map (T.map (opF.map (ηApp C))) ≫ μApp C = 𝟙 _
      have hOpMapInv : opF.map (ι.inv.app C) ≫ ι.hom.app (opF.obj C) = 𝟙 _ :=
        cat_ext_id (fun _ ↦ rfl) fun _ ↦ HEq.rfl
      have hNat := ι.hom.naturality (M.ηApp (opF.obj C))
      dsimp only [Functor.comp_map, Functor.id_map] at hNat
      have hInner : opF.map (ι.inv.app C ≫ opF.map (M.ηApp (opF.obj C))) ≫
          ι.hom.app (T.obj (opF.obj C)) = M.ηApp (opF.obj C) := by
        rw [opF.map_comp, Category.assoc, hNat, ← Category.assoc, hOpMapInv]
        dsimp only [Functor.id_obj]; rw [Category.id_comp]
      dsimp only [ηApp, μApp]
      rw [← opF.map_comp, ← Category.assoc, ← T.map_comp, hInner,
        M.right_unit_app (opF.obj C), opF.map_id] }

@[simp] theorem CatTwoMonad.op2_obj (M : CatTwoMonad.{v, u}) (C : Cat.{v, u}) :
    M.op2.toStrictPseudofunctor.obj C =
      Cat.opFunctor.obj (M.toStrictPseudofunctor.obj (Cat.opFunctor.obj C)) := rfl
@[simp] theorem CatTwoMonad.op2_map (M : CatTwoMonad.{v, u}) {C D : Cat.{v, u}} (K : C ⟶ D) :
    M.op2.toStrictPseudofunctor.map K =
      Cat.opFunctor.map (M.toStrictPseudofunctor.map (Cat.opFunctor.map K)) := rfl
@[simp] theorem CatTwoMonad.op2_ηApp (M : CatTwoMonad.{v, u}) (C : Cat.{v, u}) :
    M.op2.ηApp C =
      Cat.opFunctorInvolutive.inv.app C ≫ Cat.opFunctor.map (M.ηApp (Cat.opFunctor.obj C)) := rfl
@[simp] theorem CatTwoMonad.op2_μApp (M : CatTwoMonad.{v, u}) (C : Cat.{v, u}) :
    M.op2.μApp C = Cat.opFunctor.map (M.toStrictPseudofunctor.map
      (Cat.opFunctorInvolutive.hom.app (M.toStrictPseudofunctor.obj (Cat.opFunctor.obj C))) ≫
        M.μApp (Cat.opFunctor.obj C)) := rfl

/-- The identity strict 2-monad on `Cat.{v, u}`. -/
@[expose] def idCatTwoMonad : CatTwoMonad.{v, u} where
  toStrictPseudofunctor := CategoryTheory.StrictPseudofunctor.id Cat.{v, u}
  η := StrictTwoNatTrans.ofNatTrans
    { app := fun C ↦ 𝟙 C, naturality := fun {_ _} K ↦ by change K ≫ 𝟙 _ = 𝟙 _ ≫ K; simp }
  μ := StrictTwoNatTrans.ofNatTrans
    { app := fun C ↦ 𝟙 C, naturality := fun {_ _} K ↦ by change K ≫ 𝟙 _ = 𝟙 _ ≫ K; simp }
  assoc C := by change 𝟙 C ≫ 𝟙 C = 𝟙 C ≫ 𝟙 C; rfl
  left_unit C := by change 𝟙 C ≫ 𝟙 C = 𝟙 C; simp
  right_unit C := by change 𝟙 C ≫ 𝟙 C = 𝟙 C; simp

@[simp] theorem idCatTwoMonad_obj (C : Cat.{v, u}) :
    idCatTwoMonad.{v, u}.toStrictPseudofunctor.obj C = C := rfl
@[simp] theorem idCatTwoMonad_map {C D : Cat.{v, u}} (K : C ⟶ D) :
    idCatTwoMonad.{v, u}.toStrictPseudofunctor.map K = K := rfl
@[simp] theorem idCatTwoMonad_η_app (C : Cat.{v, u}) :
    idCatTwoMonad.{v, u}.η.app C = 𝟙 C := rfl
@[simp] theorem idCatTwoMonad_μ_app (C : Cat.{v, u}) :
    idCatTwoMonad.{v, u}.μ.app C = 𝟙 C := rfl

instance instStrictMonoidalCategoryDiscrete (M : Type u) [Monoid M] :
    StrictMonoidalCategory (Discrete M) where
  tensor_assoc X Y Z := congrArg Discrete.mk (mul_assoc X.as Y.as Z.as)
  tensor_left_unit X := congrArg Discrete.mk (one_mul X.as)
  tensor_right_unit X := congrArg Discrete.mk (mul_one X.as)
  associator_eqToIso _ _ _ := Iso.ext (Subsingleton.elim _ _)
  leftUnitor_eqToIso _ := Iso.ext (Subsingleton.elim _ _)
  rightUnitor_eqToIso _ := Iso.ext (Subsingleton.elim _ _)

private structure TwoCellTestCat : Type u where mk ::
private instance instCategoryTwoCellTestCat : Category.{v} TwoCellTestCat.{u} where
  Hom _ _ := ULift.{v} Bool; id _ := ⟨false⟩; comp a b := ⟨xor a.down b.down⟩
  id_comp a := by cases a; simp
  comp_id a := by cases a; simp
  assoc a b c := congrArg ULift.up (Bool.xor_assoc a.down b.down c.down)

/-- Non-vacuity witness for `TwoAlgCat`, `CatTwoMonad.op2`, and `StrictMonoidalCategory`. -/
theorem twoAlgCat_nonvacuous :
    (∃ (A : TwoAlgCat idCatTwoMonad.{v, u}) (F₁ F₂ : A ⟶ A) (α : F₁ ⟶ F₁),
      F₁ ≠ F₂ ∧ α ≠ 𝟙 F₁) ∧
    (∃ (B : TwoAlgCat (idCatTwoMonad.{v, u}).op2) (G₁ G₂ : B ⟶ B) (β : G₁ ⟶ G₁),
      G₁ ≠ G₂ ∧ β ≠ 𝟙 G₁) ∧
    StrictMonoidalCategory (Discrete (Multiplicative ℕ)) := by
  let C : Cat.{v, u} := Cat.of TwoCellTestCat.{u}
  let x₀ : TwoCellTestCat.{u} := TwoCellTestCat.mk; let f₀ : x₀ ⟶ x₀ := ⟨true⟩
  let triv : C ⟶ C := ({ obj := fun x ↦ x, map := fun _ ↦ ⟨false⟩ } :
    TwoCellTestCat.{u} ⥤ TwoCellTestCat.{u}).toCatHom
  let α₂ : (𝟙 C : C ⟶ C) ⟶ (𝟙 C : C ⟶ C) := NatTrans.toCatHom₂
    { app := fun _ ↦ ⟨true⟩, naturality := fun _ _ f ↦ by
        simp only [Functor.id_map]; exact congrArg ULift.up (Bool.xor_comm f.down true) }
  have htriv : (𝟙 C : C ⟶ C) ≠ triv := fun h ↦ Bool.noConfusion
    (by simpa [triv, f₀] using congrArg (fun K : C ⟶ C ↦ (K.toFunctor.map f₀).down) h)
  have hα : α₂ ≠ 𝟙 (𝟙 C) := fun h ↦ Bool.noConfusion
    (by simpa [α₂] using congrArg (fun η : (𝟙 C : C ⟶ C) ⟶ 𝟙 C ↦ (η.toNatTrans.app x₀).down) h)
  let A : TwoAlgebra idCatTwoMonad.{v, u} :=
    ⟨C, 𝟙 C, by change 𝟙 C ≫ 𝟙 C = 𝟙 C ≫ 𝟙 C; rfl, by change 𝟙 C ≫ 𝟙 C = 𝟙 C; simp⟩
  let F₁ : LaxTwoAlgebraHom A A := LaxTwoAlgebraHom.id A
  let F₂ : LaxTwoAlgebraHom A A :=
    (StrictTwoAlgebraHom.mk triv (by change triv ≫ 𝟙 C = 𝟙 C ≫ triv; simp)).toLax
  let α : F₁ ⟶ F₁ :=
    { toCatHom₂ := α₂, comm := Cat.Hom₂.ext (NatTrans.ext (funext fun x ↦ by simp [F₁, A]; rfl)) }
  let B : TwoAlgebra (idCatTwoMonad.{v, u}).op2 :=
    ⟨C, Cat.opFunctorInvolutive.hom.app C,
      cat_ext_id (fun _ ↦ rfl) fun _ ↦ HEq.rfl, cat_ext_id (fun _ ↦ rfl) fun _ ↦ HEq.rfl⟩
  let G₁ : LaxTwoAlgebraHom B B := LaxTwoAlgebraHom.id B
  let G₂ : LaxTwoAlgebraHom B B :=
    (StrictTwoAlgebraHom.mk triv (cat_ext_id (fun _ ↦ rfl) fun _ ↦ HEq.rfl)).toLax
  let β : G₁ ⟶ G₁ :=
    { toCatHom₂ := α₂
      comm := Cat.Hom₂.ext (NatTrans.ext (funext fun x ↦ by simp [G₁, B, α₂]; rfl)) }
  refine ⟨⟨TwoAlgCat.of A, F₁, F₂, α, fun h ↦ htriv (congrArg LaxTwoAlgebraHom.toCatHom h),
      fun h ↦ hα (congrArg TwoAlgebraTrans.toCatHom₂ h)⟩,
    ⟨TwoAlgCat.of B, G₁, G₂, β, fun h ↦ htriv (congrArg LaxTwoAlgebraHom.toCatHom h),
      fun h ↦ hα (congrArg TwoAlgebraTrans.toCatHom₂ h)⟩, inferInstance⟩

end Papers.arxiv_2504_19389
