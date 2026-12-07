module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Noah Lanier, "Anomalous Actions of Groups on Tensor Categories", arXiv:2505.01826v2 (2025),
https://arxiv.org/abs/2505.01826. Original paper copyright (c) 2025 Noah Lanier, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2505_01826.Action

import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Transport Along Group Isomorphisms for Twisted Crossed Products

Given a group isomorphism `e : K₁ ≃* K₂`, a monoidal action `A : MonoidalGroupAction k K₂ C`,
and normalized 3-cocycles `ω₁`, `ω₂` satisfying `ω₁.ω a b c = ω₂.ω (e a) (e b) (e c)`, we
construct the `k`-linear strong monoidal equivalence `crossedProductCongrGroupEquiv` between
`HomogeneousCrossedProduct (A.restrict e.toMonoidHom) ω₁` and `HomogeneousCrossedProduct A ω₂`.

## Main declarations

* `crossedProductCongrGroupFunctor`, `crossedProductCongrGroupInvFunctor`,
  `crossedProductCongrGroupCoreMonoidal`, `crossedProductCongrGroupEquiv`: the `k`-linear strong
  monoidal equivalence `HomogeneousCrossedProduct (A.restrict e.toMonoidHom) ω₁ ≌
  HomogeneousCrossedProduct A ω₂` induced by a group isomorphism `e : K₁ ≃* K₂`.
* `crossedProductRestrictCompEquiv`: the `k`-linear strong monoidal equivalence
  `HomogeneousCrossedProduct (A.restrict (φ.comp ψ)) ω ≌
  HomogeneousCrossedProduct ((A.restrict φ).restrict ψ) ω`.

## Source correspondence

* `Anomalous_Actions_of_Groups_on_Tensor_Categories.tex`
  (`arXiv:2505.01826v2`): Section 4.1 (`K \cong F_m`) and Section 4.2 (`ker(ρ) \cong \Z/n\Z`).

## Formalization Notes

None.
-/

public section

noncomputable section

universe w uK₁ uK₂ u v

namespace Papers.arxiv_2505_01826

open CategoryTheory CategoryTheory.MonoidalCategory

/-! ### Group-Isomorphism Monoidal Equivalence for `HomogeneousCrossedProduct` -/

section CrossedProductEquiv

variable {k : Type w} [CommRing k] {K₁ : Type uK₁} [Group K₁] {K₂ : Type uK₂} [Group K₂]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

private lemma eqToHom_crossed_toFun {K : Type*} [Group K] {A : MonoidalGroupAction k K C}
    {ω : NormalizedThreeCocycle K k} {X Y : HomogeneousCrossedProduct A ω} (p : X = Y)
    (h : X.deg = Y.deg) :
    (eqToHom p).toFun h = eqToHom (congrArg HomogeneousCrossedProduct.obj p) := by
  subst p; rfl

private lemma eqToHom_leftUnitor_hom (A : MonoidalGroupAction k K₂ C) {a b : K₂}
    (V : C) (p : a = b) :
    (λ_ ((A.act a).obj V)).hom ≫ eqToHom (congrArg (fun g ↦ (A.act g).obj V) p) =
      eqToHom (congrArg (fun g ↦ 𝟙_ C ⊗ (A.act g).obj V) p) ≫ (λ_ ((A.act b).obj V)).hom := by
  subst p; simp

/-- Forward functor `HomogeneousCrossedProduct (A.restrict e.toMonoidHom) ω₁ ⥤
HomogeneousCrossedProduct A ω₂` induced by a group isomorphism `e : K₁ ≃* K₂`. -/
@[expose]
def crossedProductCongrGroupFunctor (A : MonoidalGroupAction k K₂ C)
    (e : K₁ ≃* K₂) (ω₁ : NormalizedThreeCocycle K₁ k) (ω₂ : NormalizedThreeCocycle K₂ k) :
    HomogeneousCrossedProduct (A.restrict e.toMonoidHom) ω₁ ⥤ HomogeneousCrossedProduct A ω₂ where
  obj X := ⟨X.obj, e X.deg⟩
  map f := ⟨fun h ↦ f.toFun (e.injective h)⟩
  map_id _ := HomogeneousCrossedProduct.hom_ext fun _ ↦ rfl
  map_comp {X Y Z} f g := HomogeneousCrossedProduct.hom_ext fun h ↦ by
    let X' : HomogeneousCrossedProduct A ω₂ := ⟨X.obj, e X.deg⟩
    let Y' : HomogeneousCrossedProduct A ω₂ := ⟨Y.obj, e Y.deg⟩
    let Z' : HomogeneousCrossedProduct A ω₂ := ⟨Z.obj, e Z.deg⟩
    let f' : X' ⟶ Y' := ⟨fun h' ↦ f.toFun (e.injective h')⟩
    let g' : Y' ⟶ Z' := ⟨fun h' ↦ g.toFun (e.injective h')⟩
    change (f ≫ g).toFun (e.injective h) = (f' ≫ g').toFun h
    by_cases hxy : X.deg = Y.deg
    · exact (HomogeneousCrossedProduct.comp_toFun_eq f g hxy (e.injective h)).trans
        (HomogeneousCrossedProduct.comp_toFun_eq f' g' (congrArg e hxy) h).symm
    · have hne : X'.deg ≠ Y'.deg := fun he ↦ hxy (e.injective he)
      have hf : f = 0 := HomogeneousCrossedProduct.hom_eq_zero_of_deg_ne hxy f
      have hf' : f' = 0 := HomogeneousCrossedProduct.hom_eq_zero_of_deg_ne hne f'
      rw [hf, hf', Limits.zero_comp, Limits.zero_comp]; rfl

@[simp]
theorem crossedProductCongrGroupFunctor_obj (A : MonoidalGroupAction k K₂ C)
    (e : K₁ ≃* K₂) (ω₁ : NormalizedThreeCocycle K₁ k) (ω₂ : NormalizedThreeCocycle K₂ k)
    (X : HomogeneousCrossedProduct (A.restrict e.toMonoidHom) ω₁) :
    (crossedProductCongrGroupFunctor A e ω₁ ω₂).obj X = ⟨X.obj, e X.deg⟩ := rfl

@[simp]
theorem crossedProductCongrGroupFunctor_map_toFun (A : MonoidalGroupAction k K₂ C)
    (e : K₁ ≃* K₂) (ω₁ : NormalizedThreeCocycle K₁ k) (ω₂ : NormalizedThreeCocycle K₂ k)
    {X Y : HomogeneousCrossedProduct (A.restrict e.toMonoidHom) ω₁} (f : X ⟶ Y)
    (h : e X.deg = e Y.deg) :
    ((crossedProductCongrGroupFunctor A e ω₁ ω₂).map f).toFun h = f.toFun (e.injective h) := rfl

/-- Inverse functor `HomogeneousCrossedProduct A ω₂ ⥤
HomogeneousCrossedProduct (A.restrict e.toMonoidHom) ω₁` induced by `e.symm`. -/
@[expose]
def crossedProductCongrGroupInvFunctor (A : MonoidalGroupAction k K₂ C)
    (e : K₁ ≃* K₂) (ω₁ : NormalizedThreeCocycle K₁ k) (ω₂ : NormalizedThreeCocycle K₂ k) :
    HomogeneousCrossedProduct A ω₂ ⥤ HomogeneousCrossedProduct (A.restrict e.toMonoidHom) ω₁ where
  obj X := ⟨X.obj, e.symm X.deg⟩
  map f := ⟨fun h ↦ f.toFun (e.symm.injective h)⟩
  map_id _ := HomogeneousCrossedProduct.hom_ext fun _ ↦ rfl
  map_comp {X Y Z} f g := HomogeneousCrossedProduct.hom_ext fun h ↦ by
    let X' : HomogeneousCrossedProduct (A.restrict e.toMonoidHom) ω₁ := ⟨X.obj, e.symm X.deg⟩
    let Y' : HomogeneousCrossedProduct (A.restrict e.toMonoidHom) ω₁ := ⟨Y.obj, e.symm Y.deg⟩
    let Z' : HomogeneousCrossedProduct (A.restrict e.toMonoidHom) ω₁ := ⟨Z.obj, e.symm Z.deg⟩
    let f' : X' ⟶ Y' := ⟨fun h' ↦ f.toFun (e.symm.injective h')⟩
    let g' : Y' ⟶ Z' := ⟨fun h' ↦ g.toFun (e.symm.injective h')⟩
    change (f ≫ g).toFun (e.symm.injective h) = (f' ≫ g').toFun h
    by_cases hxy : X.deg = Y.deg
    · exact (HomogeneousCrossedProduct.comp_toFun_eq f g hxy (e.symm.injective h)).trans
        (HomogeneousCrossedProduct.comp_toFun_eq f' g' (congrArg e.symm hxy) h).symm
    · have hne : X'.deg ≠ Y'.deg := fun he ↦ hxy (e.symm.injective he)
      have hf : f = 0 := HomogeneousCrossedProduct.hom_eq_zero_of_deg_ne hxy f
      have hf' : f' = 0 := HomogeneousCrossedProduct.hom_eq_zero_of_deg_ne hne f'
      rw [hf, hf', Limits.zero_comp, Limits.zero_comp]; rfl

@[simp]
theorem crossedProductCongrGroupInvFunctor_obj (A : MonoidalGroupAction k K₂ C)
    (e : K₁ ≃* K₂) (ω₁ : NormalizedThreeCocycle K₁ k) (ω₂ : NormalizedThreeCocycle K₂ k)
    (X : HomogeneousCrossedProduct A ω₂) :
    (crossedProductCongrGroupInvFunctor A e ω₁ ω₂).obj X = ⟨X.obj, e.symm X.deg⟩ := rfl

@[simp]
theorem crossedProductCongrGroupInvFunctor_map_toFun (A : MonoidalGroupAction k K₂ C)
    (e : K₁ ≃* K₂) (ω₁ : NormalizedThreeCocycle K₁ k) (ω₂ : NormalizedThreeCocycle K₂ k)
    {X Y : HomogeneousCrossedProduct A ω₂} (f : X ⟶ Y) (h : e.symm X.deg = e.symm Y.deg) :
    ((crossedProductCongrGroupInvFunctor A e ω₁ ω₂).map f).toFun h =
      f.toFun (e.symm.injective h) := rfl

/-- Additivity of `crossedProductCongrGroupFunctor`. -/
scoped instance instAdditiveCrossedProductCongrGroupFunctor (A : MonoidalGroupAction k K₂ C)
    (e : K₁ ≃* K₂) (ω₁ : NormalizedThreeCocycle K₁ k) (ω₂ : NormalizedThreeCocycle K₂ k) :
    (crossedProductCongrGroupFunctor A e ω₁ ω₂).Additive where
  map_add := HomogeneousCrossedProduct.hom_ext fun _ ↦ rfl

/-- `k`-linearity of `crossedProductCongrGroupFunctor`. -/
scoped instance instLinearCrossedProductCongrGroupFunctor (A : MonoidalGroupAction k K₂ C)
    (e : K₁ ≃* K₂) (ω₁ : NormalizedThreeCocycle K₁ k) (ω₂ : NormalizedThreeCocycle K₂ k) :
    (crossedProductCongrGroupFunctor A e ω₁ ω₂).Linear k where
  map_smul _ _ := HomogeneousCrossedProduct.hom_ext fun _ ↦ rfl

/-- Additivity of `crossedProductCongrGroupInvFunctor`. -/
scoped instance instAdditiveCrossedProductCongrGroupInvFunctor (A : MonoidalGroupAction k K₂ C)
    (e : K₁ ≃* K₂) (ω₁ : NormalizedThreeCocycle K₁ k) (ω₂ : NormalizedThreeCocycle K₂ k) :
    (crossedProductCongrGroupInvFunctor A e ω₁ ω₂).Additive where
  map_add := HomogeneousCrossedProduct.hom_ext fun _ ↦ rfl

/-- `k`-linearity of `crossedProductCongrGroupInvFunctor`. -/
scoped instance instLinearCrossedProductCongrGroupInvFunctor (A : MonoidalGroupAction k K₂ C)
    (e : K₁ ≃* K₂) (ω₁ : NormalizedThreeCocycle K₁ k) (ω₂ : NormalizedThreeCocycle K₂ k) :
    (crossedProductCongrGroupInvFunctor A e ω₁ ω₂).Linear k where
  map_smul _ _ := HomogeneousCrossedProduct.hom_ext fun _ ↦ rfl

/-- Strict equality `crossedProductCongrGroupFunctor ⋙ crossedProductCongrGroupInvFunctor = 𝟭`. -/
theorem crossedProductCongrGroup_comp_inv (A : MonoidalGroupAction k K₂ C)
    (e : K₁ ≃* K₂) (ω₁ : NormalizedThreeCocycle K₁ k) (ω₂ : NormalizedThreeCocycle K₂ k) :
    crossedProductCongrGroupFunctor A e ω₁ ω₂ ⋙ crossedProductCongrGroupInvFunctor A e ω₁ ω₂ =
      𝟭 (HomogeneousCrossedProduct (A.restrict e.toMonoidHom) ω₁) := by
  refine CategoryTheory.Functor.ext
    (fun X ↦ HomogeneousCrossedProduct.ext rfl (e.symm_apply_apply _))
    (fun X Y f ↦ HomogeneousCrossedProduct.hom_ext fun h ↦ ?_)
  have h1 : ((crossedProductCongrGroupFunctor A e ω₁ ω₂ ⋙
      crossedProductCongrGroupInvFunctor A e ω₁ ω₂).obj X).deg = X.deg :=
    e.symm_apply_apply X.deg
  have h2 : X.deg = Y.deg := e.injective (e.symm.injective h)
  refine Eq.trans ?_ (HomogeneousCrossedProduct.comp_toFun_eq _ _ h1 h).symm
  refine Eq.trans ?_ (congrArg (· ≫ _) (eqToHom_crossed_toFun _ _).symm)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (HomogeneousCrossedProduct.comp_toFun_eq _ _ h2 _).symm)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (eqToHom_crossed_toFun _ _).symm))
  change f.toFun h2 = 𝟙 X.obj ≫ f.toFun h2 ≫ 𝟙 Y.obj
  rw [Category.comp_id, Category.id_comp]

/-- Strict equality `crossedProductCongrGroupInvFunctor ⋙ crossedProductCongrGroupFunctor = 𝟭`. -/
theorem crossedProductCongrGroup_inv_comp (A : MonoidalGroupAction k K₂ C)
    (e : K₁ ≃* K₂) (ω₁ : NormalizedThreeCocycle K₁ k) (ω₂ : NormalizedThreeCocycle K₂ k) :
    crossedProductCongrGroupInvFunctor A e ω₁ ω₂ ⋙ crossedProductCongrGroupFunctor A e ω₁ ω₂ =
      𝟭 (HomogeneousCrossedProduct A ω₂) := by
  refine CategoryTheory.Functor.ext
    (fun X ↦ HomogeneousCrossedProduct.ext rfl (e.apply_symm_apply _))
    (fun X Y f ↦ HomogeneousCrossedProduct.hom_ext fun h ↦ ?_)
  have h1 : ((crossedProductCongrGroupInvFunctor A e ω₁ ω₂ ⋙
      crossedProductCongrGroupFunctor A e ω₁ ω₂).obj X).deg = X.deg :=
    e.apply_symm_apply X.deg
  have h2 : X.deg = Y.deg := e.symm.injective (e.injective h)
  refine Eq.trans ?_ (HomogeneousCrossedProduct.comp_toFun_eq _ _ h1 h).symm
  refine Eq.trans ?_ (congrArg (· ≫ _) (eqToHom_crossed_toFun _ _).symm)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (HomogeneousCrossedProduct.comp_toFun_eq _ _ h2 _).symm)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (eqToHom_crossed_toFun _ _).symm))
  change f.toFun h2 = 𝟙 X.obj ≫ f.toFun h2 ≫ 𝟙 Y.obj
  rw [Category.comp_id, Category.id_comp]

private lemma restrict_mulIso_inv_app_eq (A : MonoidalGroupAction k K₂ C) (e : K₁ ≃* K₂)
    (x y : K₁) (Z : C) :
    ((A.restrict e.toMonoidHom).mulIso x y).inv.app Z =
      eqToHom (congrArg (fun g ↦ (A.act g).obj Z) (map_mul e x y)) ≫
        (A.mulIso (e x) (e y)).inv.app Z := rfl

private lemma restrict_oneIso_hom_app_eq (A : MonoidalGroupAction k K₂ C) (e : K₁ ≃* K₂) (Z : C) :
    (A.restrict e.toMonoidHom).oneIso.hom.app Z =
      eqToHom (congrArg (fun g ↦ (A.act g).obj Z) (map_one e)) ≫ A.oneIso.hom.app Z := rfl

/-- Strong monoidal structure on `crossedProductCongrGroupFunctor`. -/
def crossedProductCongrGroupCoreMonoidal (A : MonoidalGroupAction k K₂ C)
    (e : K₁ ≃* K₂) (ω₁ : NormalizedThreeCocycle K₁ k) (ω₂ : NormalizedThreeCocycle K₂ k)
    (hω : ∀ a b c : K₁, ω₁.ω a b c = ω₂.ω (e a) (e b) (e c)) :
    (crossedProductCongrGroupFunctor A e ω₁ ω₂).CoreMonoidal where
  εIso :=
    { hom := ⟨fun _ ↦ 𝟙 (𝟙_ C)⟩
      inv := ⟨fun _ ↦ 𝟙 (𝟙_ C)⟩
      hom_inv_id := HomogeneousCrossedProduct.hom_ext fun h ↦
        (HomogeneousCrossedProduct.comp_toFun_eq _ _ (map_one e).symm h).trans (Category.id_comp _)
      inv_hom_id := HomogeneousCrossedProduct.hom_ext fun h ↦
        (HomogeneousCrossedProduct.comp_toFun_eq _ _ (map_one e) h).trans (Category.id_comp _) }
  μIso X Y :=
    { hom := ⟨fun _ ↦ 𝟙 (X.obj ⊗ (A.act (e X.deg)).obj Y.obj)⟩
      inv := ⟨fun _ ↦ 𝟙 (X.obj ⊗ (A.act (e X.deg)).obj Y.obj)⟩
      hom_inv_id := HomogeneousCrossedProduct.hom_ext fun h ↦
        (HomogeneousCrossedProduct.comp_toFun_eq _ _ (map_mul e X.deg Y.deg).symm h).trans
          (Category.id_comp _)
      inv_hom_id := HomogeneousCrossedProduct.hom_ext fun h ↦
        (HomogeneousCrossedProduct.comp_toFun_eq _ _ (map_mul e X.deg Y.deg) h).trans
          (Category.id_comp _) }
  μIso_hom_natural_left {X₁ X₂} f Y := HomogeneousCrossedProduct.hom_ext fun h ↦ by
    have hdeg : X₁.deg = X₂.deg := by
      have h' : e X₁.deg * e Y.deg = e (X₂.deg * Y.deg) := h
      rw [← map_mul e] at h'
      exact mul_right_cancel (e.injective h')
    rcases X₁ with ⟨V₁, d₁⟩; rcases X₂ with ⟨V₂, d₂⟩
    dsimp only [HomogeneousCrossedProduct.mk_obj, HomogeneousCrossedProduct.mk_deg] at hdeg ⊢
    subst hdeg
    let F := crossedProductCongrGroupFunctor A e ω₁ ω₂
    have h1 : (F.obj ⟨V₁, d₁⟩ ⊗ F.obj Y).deg = (F.obj ⟨V₂, d₁⟩ ⊗ F.obj Y).deg := rfl
    have h2 : (F.obj ⟨V₁, d₁⟩ ⊗ F.obj Y).deg = (F.obj (⟨V₁, d₁⟩ ⊗ Y)).deg :=
      (map_mul e d₁ Y.deg).symm
    let μ₁ : F.obj ⟨V₁, d₁⟩ ⊗ F.obj Y ⟶ F.obj (⟨V₁, d₁⟩ ⊗ Y) :=
      ⟨fun _ ↦ 𝟙 (V₁ ⊗ (A.act (e d₁)).obj Y.obj)⟩
    let μ₂ : F.obj ⟨V₂, d₁⟩ ⊗ F.obj Y ⟶ F.obj (⟨V₂, d₁⟩ ⊗ Y) :=
      ⟨fun _ ↦ 𝟙 (V₂ ⊗ (A.act (e d₁)).obj Y.obj)⟩
    change (F.map f ▷ F.obj Y ≫ μ₂).toFun h = (μ₁ ≫ F.map (f ▷ Y)).toFun h
    rw [HomogeneousCrossedProduct.comp_toFun_eq (F.map f ▷ F.obj Y) μ₂ h1 h,
      HomogeneousCrossedProduct.comp_toFun_eq μ₁ (F.map (f ▷ Y)) h2 h,
      HomogeneousCrossedProduct.whiskerRight_toFun]
    dsimp only [F, μ₁, μ₂, crossedProductCongrGroupFunctor, HomogeneousCrossedProduct.mk_obj,
      HomogeneousCrossedProduct.mk_deg]
    rw [HomogeneousCrossedProduct.whiskerRight_toFun]
    dsimp only [HomogeneousCrossedProduct.mk_obj, HomogeneousCrossedProduct.mk_deg,
      MonoidalGroupAction.restrict_act, MulEquiv.coe_toMonoidHom]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  μIso_hom_natural_right {Y₁ Y₂} X g := HomogeneousCrossedProduct.hom_ext fun h ↦ by
    have hdeg : Y₁.deg = Y₂.deg := by
      have h' : e X.deg * e Y₁.deg = e (X.deg * Y₂.deg) := h
      rw [← map_mul e] at h'
      exact mul_left_cancel (e.injective h')
    rcases Y₁ with ⟨W₁, d₁⟩; rcases Y₂ with ⟨W₂, d₂⟩
    dsimp only [HomogeneousCrossedProduct.mk_obj, HomogeneousCrossedProduct.mk_deg] at hdeg ⊢
    subst hdeg
    let F := crossedProductCongrGroupFunctor A e ω₁ ω₂
    have h1 : (F.obj X ⊗ F.obj ⟨W₁, d₁⟩).deg = (F.obj X ⊗ F.obj ⟨W₂, d₁⟩).deg := rfl
    have h2 : (F.obj X ⊗ F.obj ⟨W₁, d₁⟩).deg = (F.obj (X ⊗ ⟨W₁, d₁⟩)).deg :=
      (map_mul e X.deg d₁).symm
    let μ₁ : F.obj X ⊗ F.obj ⟨W₁, d₁⟩ ⟶ F.obj (X ⊗ ⟨W₁, d₁⟩) :=
      ⟨fun _ ↦ 𝟙 (X.obj ⊗ (A.act (e X.deg)).obj W₁)⟩
    let μ₂ : F.obj X ⊗ F.obj ⟨W₂, d₁⟩ ⟶ F.obj (X ⊗ ⟨W₂, d₁⟩) :=
      ⟨fun _ ↦ 𝟙 (X.obj ⊗ (A.act (e X.deg)).obj W₂)⟩
    change (F.obj X ◁ F.map g ≫ μ₂).toFun h = (μ₁ ≫ F.map (X ◁ g)).toFun h
    rw [HomogeneousCrossedProduct.comp_toFun_eq (F.obj X ◁ F.map g) μ₂ h1 h,
      HomogeneousCrossedProduct.comp_toFun_eq μ₁ (F.map (X ◁ g)) h2 h,
      HomogeneousCrossedProduct.whiskerLeft_toFun]
    dsimp only [F, μ₁, μ₂, crossedProductCongrGroupFunctor, HomogeneousCrossedProduct.mk_obj,
      HomogeneousCrossedProduct.mk_deg]
    rw [HomogeneousCrossedProduct.whiskerLeft_toFun]
    dsimp only [HomogeneousCrossedProduct.mk_obj, HomogeneousCrossedProduct.mk_deg,
      MonoidalGroupAction.restrict_act, MulEquiv.coe_toMonoidHom]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  associativity X Y Z := HomogeneousCrossedProduct.hom_ext fun h ↦ by
    let F := crossedProductCongrGroupFunctor A e ω₁ ω₂
    have h1 : ((F.obj X ⊗ F.obj Y) ⊗ F.obj Z).deg = (F.obj (X ⊗ Y) ⊗ F.obj Z).deg :=
      congrArg (· * e Z.deg) (map_mul e X.deg Y.deg).symm
    have h2 : (F.obj (X ⊗ Y) ⊗ F.obj Z).deg = (F.obj ((X ⊗ Y) ⊗ Z)).deg :=
      (map_mul e (X.deg * Y.deg) Z.deg).symm
    have h3 : ((F.obj X ⊗ F.obj Y) ⊗ F.obj Z).deg = (F.obj X ⊗ (F.obj Y ⊗ F.obj Z)).deg :=
      mul_assoc (e X.deg) (e Y.deg) (e Z.deg)
    have h4 : (F.obj X ⊗ (F.obj Y ⊗ F.obj Z)).deg = (F.obj X ⊗ F.obj (Y ⊗ Z)).deg :=
      congrArg (e X.deg * ·) (map_mul e Y.deg Z.deg).symm
    let μXY : F.obj X ⊗ F.obj Y ⟶ F.obj (X ⊗ Y) := ⟨fun _ ↦ 𝟙 _⟩
    let μYZ : F.obj Y ⊗ F.obj Z ⟶ F.obj (Y ⊗ Z) := ⟨fun _ ↦ 𝟙 _⟩
    let μXY_Z : F.obj (X ⊗ Y) ⊗ F.obj Z ⟶ F.obj ((X ⊗ Y) ⊗ Z) := ⟨fun _ ↦ 𝟙 _⟩
    let μX_YZ : F.obj X ⊗ F.obj (Y ⊗ Z) ⟶ F.obj (X ⊗ (Y ⊗ Z)) := ⟨fun _ ↦ 𝟙 _⟩
    have hLHS :
        (((μXY ▷ F.obj Z) ≫ μXY_Z ≫ F.map (α_ X Y Z).hom).toFun h) =
          (X.obj ⊗ (A.act (e X.deg)).obj Y.obj) ◁
              eqToHom (congrArg (fun g ↦ (A.act g).obj Z.obj) (map_mul e X.deg Y.deg).symm) ≫
            ((((ω₂.ω (e X.deg) (e Y.deg) (e Z.deg))⁻¹ : kˣ) : k) •
              ((α_ X.obj ((A.act (e X.deg)).obj Y.obj)
                  ((A.act (e (X.deg * Y.deg))).obj Z.obj)).hom ≫
                X.obj ◁ ((A.act (e X.deg)).obj Y.obj ◁
                  (eqToHom (congrArg (fun g ↦ (A.act g).obj Z.obj) (map_mul e X.deg Y.deg)) ≫
                    (A.mulIso (e X.deg) (e Y.deg)).inv.app Z.obj)) ≫
                X.obj ◁ Functor.LaxMonoidal.μ (A.act (e X.deg)) Y.obj
                  ((A.act (e Y.deg)).obj Z.obj))) := by
      have hc1 :=
        HomogeneousCrossedProduct.comp_toFun_eq (μXY ▷ F.obj Z) (μXY_Z ≫ F.map (α_ X Y Z).hom) h1 h
      have hc2 := HomogeneousCrossedProduct.whiskerRight_toFun μXY (F.obj Z) h1
      have hc3 :=
        HomogeneousCrossedProduct.comp_toFun_eq μXY_Z (F.map (α_ X Y Z).hom) h2 (h1.symm.trans h)
      have hc4 := crossedProductCongrGroupFunctor_map_toFun A e ω₁ ω₂ (α_ X Y Z).hom
        (congrArg e (mul_assoc X.deg Y.deg Z.deg))
      have hc5 := HomogeneousCrossedProduct.associator_hom_toFun X Y Z (mul_assoc X.deg Y.deg Z.deg)
      have hwhisk :
          ((𝟙 ((X.obj ⊗ (A.act (e X.deg)).obj Y.obj) : C) ▷
              ((A.act (e X.deg * e Y.deg)).obj Z.obj : C)) ≫
            (X.obj ⊗ (A.act (e X.deg)).obj Y.obj) ◁
              eqToHom (congrArg (fun g ↦ (A.act g).obj Z.obj) (map_mul e X.deg Y.deg).symm)) =
          (X.obj ⊗ (A.act (e X.deg)).obj Y.obj) ◁
            eqToHom (congrArg (fun g ↦ (A.act g).obj Z.obj) (map_mul e X.deg Y.deg).symm) := by
        rw [MonoidalCategory.id_whiskerRight, Category.id_comp]
      refine hc1.trans ?_
      rw [hc2, hc3, hc4, hc5, hω X.deg Y.deg Z.deg, restrict_mulIso_inv_app_eq]
      exact (congrArg₂ (· ≫ ·) hwhisk (Category.id_comp _))
    have hRHS :
        (((α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ (F.obj X ◁ μYZ) ≫ μX_YZ).toFun h) =
          ((((ω₂.ω (e X.deg) (e Y.deg) (e Z.deg))⁻¹ : kˣ) : k) •
            ((α_ X.obj ((A.act (e X.deg)).obj Y.obj) ((A.act (e X.deg * e Y.deg)).obj Z.obj)).hom ≫
              X.obj ◁ ((A.act (e X.deg)).obj Y.obj ◁
                (A.mulIso (e X.deg) (e Y.deg)).inv.app Z.obj) ≫
              X.obj ◁ Functor.LaxMonoidal.μ (A.act (e X.deg)) Y.obj
                ((A.act (e Y.deg)).obj Z.obj))) := by
      have hc1 := HomogeneousCrossedProduct.comp_toFun_eq (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom
        ((F.obj X ◁ μYZ) ≫ μX_YZ) h3 h
      have hc2 := HomogeneousCrossedProduct.comp_toFun_eq (F.obj X ◁ μYZ) μX_YZ h4 (h3.symm.trans h)
      have hc3 := HomogeneousCrossedProduct.whiskerLeft_toFun (F.obj X) μYZ h4
      have hc4 := HomogeneousCrossedProduct.associator_hom_toFun (F.obj X) (F.obj Y) (F.obj Z) h3
      have hwhisk :
          ((F.obj X).obj ◁ (A.act (F.obj X).deg).map (μYZ.toFun (map_mul e Y.deg Z.deg).symm)) ≫
            μX_YZ.toFun (h4.symm.trans (h3.symm.trans h)) =
          𝟙 (X.obj ⊗ (A.act (e X.deg)).obj (Y.obj ⊗ (A.act (e Y.deg)).obj Z.obj)) := by
        change (X.obj ◁ (A.act (e X.deg)).map (𝟙 (Y.obj ⊗ (A.act (e Y.deg)).obj Z.obj))) ≫
            𝟙 (X.obj ⊗ (A.act (e X.deg)).obj (Y.obj ⊗ (A.act (e Y.deg)).obj Z.obj)) = _
        rw [CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]
      refine hc1.trans ?_
      rw [hc2, hc3, hc4]
      exact (congrArg (_ ≫ ·) hwhisk).trans (Category.comp_id _)
    refine hLHS.trans (Eq.trans ?_ hRHS.symm)
    rw [Linear.comp_smul]
    congr 1
    have hnat := associator_naturality_right X.obj ((A.act (e X.deg)).obj Y.obj)
      (eqToHom (congrArg (fun g ↦ (A.act g).obj Z.obj) (map_mul e X.deg Y.deg).symm))
    rw [← Category.assoc ((X.obj ⊗ (A.act (e X.deg)).obj Y.obj) ◁ _), hnat, Category.assoc]
    congr 1
    have hcancel :
        X.obj ◁ ((A.act (e X.deg)).obj Y.obj ◁
            eqToHom (congrArg (fun g ↦ (A.act g).obj Z.obj) (map_mul e X.deg Y.deg).symm)) ≫
          X.obj ◁ ((A.act (e X.deg)).obj Y.obj ◁
            (eqToHom (congrArg (fun g ↦ (A.act g).obj Z.obj) (map_mul e X.deg Y.deg)) ≫
              (A.mulIso (e X.deg) (e Y.deg)).inv.app Z.obj)) =
          X.obj ◁ ((A.act (e X.deg)).obj Y.obj ◁
            (A.mulIso (e X.deg) (e Y.deg)).inv.app Z.obj) := by
      rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc, hcancel]
  left_unitality X := HomogeneousCrossedProduct.hom_ext fun h ↦ by
    let F := crossedProductCongrGroupFunctor A e ω₁ ω₂
    have h1 : (𝟙_ (HomogeneousCrossedProduct A ω₂) ⊗ F.obj X).deg =
        (F.obj (𝟙_ _) ⊗ F.obj X).deg := congrArg (· * e X.deg) (map_one e).symm
    have h2 : (F.obj (𝟙_ _) ⊗ F.obj X).deg = (F.obj (𝟙_ _ ⊗ X)).deg :=
      (map_mul e 1 X.deg).symm
    let εh : 𝟙_ (HomogeneousCrossedProduct A ω₂) ⟶ F.obj (𝟙_ _) := ⟨fun _ ↦ 𝟙 _⟩
    let μ1X : F.obj (𝟙_ _) ⊗ F.obj X ⟶ F.obj (𝟙_ _ ⊗ X) := ⟨fun _ ↦ 𝟙 _⟩
    have hLHS : ((λ_ (F.obj X)).hom).toFun h =
        (λ_ ((A.act 1).obj X.obj)).hom ≫ A.oneIso.hom.app X.obj :=
      HomogeneousCrossedProduct.leftUnitor_hom_toFun (F.obj X) h
    have hRHS : (((εh ▷ F.obj X) ≫ μ1X ≫ F.map (λ_ X).hom).toFun h) =
        (𝟙_ C ◁ eqToHom (congrArg (fun g ↦ (A.act g).obj X.obj) (map_one e).symm)) ≫
          (λ_ ((A.act (e 1)).obj X.obj)).hom ≫
          eqToHom (congrArg (fun g ↦ (A.act g).obj X.obj) (map_one e)) ≫
          A.oneIso.hom.app X.obj := by
      have hc1 :=
        HomogeneousCrossedProduct.comp_toFun_eq (εh ▷ F.obj X) (μ1X ≫ F.map (λ_ X).hom) h1 h
      have hc2 := HomogeneousCrossedProduct.whiskerRight_toFun εh (F.obj X) h1
      have hc3 :=
        HomogeneousCrossedProduct.comp_toFun_eq μ1X (F.map (λ_ X).hom) h2 (h1.symm.trans h)
      have hc4 := crossedProductCongrGroupFunctor_map_toFun A e ω₁ ω₂ (λ_ X).hom
        (congrArg e (one_mul _))
      have hc5 := HomogeneousCrossedProduct.leftUnitor_hom_toFun X (one_mul X.deg)
      have hc45 : (F.map (λ_ X).hom).toFun (h2.symm.trans (h1.symm.trans h)) =
          (λ_ ((A.act (e 1)).obj X.obj)).hom ≫
            (eqToHom (congrArg (fun g ↦ (A.act g).obj X.obj) (map_one e)) ≫
              A.oneIso.hom.app X.obj) := by
        rw [hc4, hc5, restrict_oneIso_hom_app_eq]; rfl
      have hwhisk :
          ((εh.toFun (map_one e).symm ▷
              (A.act (𝟙_ (HomogeneousCrossedProduct A ω₂)).deg).obj (F.obj X).obj) ≫
            (F.obj (𝟙_ _)).obj ◁
              eqToHom (congrArg (fun g ↦ (A.act g).obj (F.obj X).obj) (map_one e).symm)) ≫
            μ1X.toFun h2 =
          𝟙_ C ◁ eqToHom (congrArg (fun g ↦ (A.act g).obj X.obj) (map_one e).symm) := by
        change ((𝟙 (𝟙_ C) ▷ ((A.act 1).obj X.obj : C)) ≫
            𝟙_ C ◁ eqToHom (congrArg (fun g ↦ (A.act g).obj X.obj) (map_one e).symm)) ≫
            𝟙 (𝟙_ C ⊗ (A.act (e 1)).obj X.obj) = _
        rw [MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]
      refine hc1.trans ?_
      rw [hc2, hc3, hc45]
      exact Eq.trans (Category.assoc _ (μ1X.toFun h2) _).symm (congrArg (· ≫ _) hwhisk)
    refine hLHS.trans (Eq.trans ?_ hRHS.symm)
    have hnat := leftUnitor_naturality (eqToHom (congrArg (fun g ↦ (A.act g).obj X.obj)
      (map_one e).symm))
    change (λ_ ((A.act 1).obj X.obj)).hom ≫ A.oneIso.hom.app X.obj =
      (𝟙_ C ◁ eqToHom (congrArg (fun g ↦ (A.act g).obj X.obj) (map_one e).symm)) ≫
        (λ_ ((A.act (e 1)).obj X.obj)).hom ≫
        eqToHom (congrArg (fun g ↦ (A.act g).obj X.obj) (map_one e)) ≫
        A.oneIso.hom.app X.obj
    rw [← Category.assoc _ (λ_ _).hom, hnat, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  right_unitality X := HomogeneousCrossedProduct.hom_ext fun h ↦ by
    let F := crossedProductCongrGroupFunctor A e ω₁ ω₂
    have h1 : (F.obj X ⊗ 𝟙_ (HomogeneousCrossedProduct A ω₂)).deg =
        (F.obj X ⊗ F.obj (𝟙_ _)).deg := congrArg (e X.deg * ·) (map_one e).symm
    have h2 : (F.obj X ⊗ F.obj (𝟙_ _)).deg = (F.obj (X ⊗ 𝟙_ _)).deg :=
      (map_mul e X.deg 1).symm
    let εh : 𝟙_ (HomogeneousCrossedProduct A ω₂) ⟶ F.obj (𝟙_ _) := ⟨fun _ ↦ 𝟙 _⟩
    let μX1 : F.obj X ⊗ F.obj (𝟙_ _) ⟶ F.obj (X ⊗ 𝟙_ _) := ⟨fun _ ↦ 𝟙 _⟩
    have hLHS : ((ρ_ (F.obj X)).hom).toFun h =
        (X.obj ◁ Functor.OplaxMonoidal.η (A.act (e X.deg))) ≫ (ρ_ X.obj).hom :=
      HomogeneousCrossedProduct.rightUnitor_hom_toFun (F.obj X) h
    have hRHS : (((F.obj X ◁ εh) ≫ μX1 ≫ F.map (ρ_ X).hom).toFun h) =
        (X.obj ◁ Functor.OplaxMonoidal.η (A.act (e X.deg))) ≫ (ρ_ X.obj).hom := by
      have hc1 :=
        HomogeneousCrossedProduct.comp_toFun_eq (F.obj X ◁ εh) (μX1 ≫ F.map (ρ_ X).hom) h1 h
      have hc2 := HomogeneousCrossedProduct.whiskerLeft_toFun (F.obj X) εh h1
      have hc3 :=
        HomogeneousCrossedProduct.comp_toFun_eq μX1 (F.map (ρ_ X).hom) h2 (h1.symm.trans h)
      have hc4 := crossedProductCongrGroupFunctor_map_toFun A e ω₁ ω₂ (ρ_ X).hom
        (congrArg e (mul_one _))
      have hc5 := HomogeneousCrossedProduct.rightUnitor_hom_toFun X (mul_one X.deg)
      have hc45 : (F.map (ρ_ X).hom).toFun (h2.symm.trans (h1.symm.trans h)) =
          (X.obj ◁ Functor.OplaxMonoidal.η (A.act (e X.deg))) ≫ (ρ_ X.obj).hom := by
        rw [hc4, hc5]; rfl
      have hwhisk :
          ((F.obj X).obj ◁ (A.act (F.obj X).deg).map (εh.toFun (map_one e).symm)) ≫
            μX1.toFun h2 =
          𝟙 (X.obj ⊗ (A.act (e X.deg)).obj (𝟙_ C)) := by
        change (X.obj ◁ (A.act (e X.deg)).map (𝟙 (𝟙_ C))) ≫
            𝟙 (X.obj ⊗ (A.act (e X.deg)).obj (𝟙_ C)) = _
        rw [CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]
      refine hc1.trans ?_
      rw [hc2, hc3, hc45]
      exact Eq.trans (Category.assoc _ (μX1.toFun h2) _).symm
        ((congrArg (· ≫ _) hwhisk).trans (Category.id_comp _))
    exact hLHS.trans hRHS.symm

private lemma functor_unitIso_comp_of_eq {C₁ C₂ : Type*} [Category C₁] [Category C₂]
    (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₁) (h1 : F ⋙ G = 𝟭 C₁) (h2 : G ⋙ F = 𝟭 C₂) (X : C₁) :
    F.map ((eqToIso h1).symm.hom.app X) ≫ (eqToIso h2).hom.app (F.obj X) = 𝟙 (F.obj X) := by
  have he1 : ∀ (H : C₁ ⥤ C₁) (h : H = 𝟭 C₁),
      (eqToIso h).symm.hom.app X = eqToHom (congrFun (congrArg Functor.obj h.symm) X) := by
    rintro _ rfl; rfl
  have he2 : ∀ (H : C₂ ⥤ C₂) (h : H = 𝟭 C₂),
      (eqToIso h).hom.app (F.obj X) = eqToHom (congrFun (congrArg Functor.obj h) (F.obj X)) := by
    rintro _ rfl; rfl
  rw [he1 _ h1, he2 _ h2]
  have hcancel : ∀ {A B : C₁} (p : A = B) (q : F.obj B = F.obj A),
      F.map (eqToHom p) ≫ eqToHom q = 𝟙 (F.obj A) := by
    rintro A _ rfl q; simp
  exact hcancel _ _

/-- Equivalence of categories `HomogeneousCrossedProduct (A.restrict e.toMonoidHom) ω₁ ≌
HomogeneousCrossedProduct A ω₂` induced by `e : K₁ ≃* K₂`. -/
def crossedProductCongrGroupEquiv (A : MonoidalGroupAction k K₂ C)
    (e : K₁ ≃* K₂) (ω₁ : NormalizedThreeCocycle K₁ k) (ω₂ : NormalizedThreeCocycle K₂ k) :
    HomogeneousCrossedProduct (A.restrict e.toMonoidHom) ω₁ ≌ HomogeneousCrossedProduct A ω₂ where
  functor := crossedProductCongrGroupFunctor A e ω₁ ω₂
  inverse := crossedProductCongrGroupInvFunctor A e ω₁ ω₂
  unitIso := (eqToIso (crossedProductCongrGroup_comp_inv A e ω₁ ω₂)).symm
  counitIso := eqToIso (crossedProductCongrGroup_inv_comp A e ω₁ ω₂)
  functor_unitIso_comp X :=
    functor_unitIso_comp_of_eq (crossedProductCongrGroupFunctor A e ω₁ ω₂)
      (crossedProductCongrGroupInvFunctor A e ω₁ ω₂)
      (crossedProductCongrGroup_comp_inv A e ω₁ ω₂)
      (crossedProductCongrGroup_inv_comp A e ω₁ ω₂) X

end CrossedProductEquiv

section CrossedProductRestrictComp

variable {k : Type w} [CommRing k] {K₁ : Type uK₁} [Group K₁] {K₂ : Type uK₂} [Group K₂]
  {G : Type*} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Forward identity functor from `HomogeneousCrossedProduct (A.restrict (φ.comp ψ)) ω` to
`HomogeneousCrossedProduct ((A.restrict φ).restrict ψ) ω`. -/
@[expose]
def crossedProductRestrictCompFunctor (A : MonoidalGroupAction k G C)
    (φ : K₂ →* G) (ψ : K₁ →* K₂) (ω : NormalizedThreeCocycle K₁ k) :
    HomogeneousCrossedProduct (A.restrict (φ.comp ψ)) ω ⥤
      HomogeneousCrossedProduct ((A.restrict φ).restrict ψ) ω where
  obj X := ⟨X.obj, X.deg⟩
  map f := ⟨fun h ↦ f.toFun h⟩
  map_id _ := HomogeneousCrossedProduct.hom_ext fun _ ↦ rfl
  map_comp {X Y Z} f g := HomogeneousCrossedProduct.hom_ext fun h ↦ by
    let X' : HomogeneousCrossedProduct ((A.restrict φ).restrict ψ) ω := ⟨X.obj, X.deg⟩
    let Y' : HomogeneousCrossedProduct ((A.restrict φ).restrict ψ) ω := ⟨Y.obj, Y.deg⟩
    let Z' : HomogeneousCrossedProduct ((A.restrict φ).restrict ψ) ω := ⟨Z.obj, Z.deg⟩
    let f' : X' ⟶ Y' := ⟨fun h' ↦ f.toFun h'⟩
    let g' : Y' ⟶ Z' := ⟨fun h' ↦ g.toFun h'⟩
    change (f ≫ g).toFun h = (f' ≫ g').toFun h
    by_cases hxy : X.deg = Y.deg
    · exact (HomogeneousCrossedProduct.comp_toFun_eq f g hxy h).trans
        (HomogeneousCrossedProduct.comp_toFun_eq f' g' hxy h).symm
    · have hxy' : X'.deg ≠ Y'.deg := hxy
      have hf : f = 0 := HomogeneousCrossedProduct.hom_eq_zero_of_deg_ne hxy f
      have hf' : f' = 0 := HomogeneousCrossedProduct.hom_eq_zero_of_deg_ne hxy' f'
      rw [hf, hf', Limits.zero_comp, Limits.zero_comp]; rfl

/-- Inverse identity functor from `HomogeneousCrossedProduct ((A.restrict φ).restrict ψ) ω` to
`HomogeneousCrossedProduct (A.restrict (φ.comp ψ)) ω`. -/
@[expose]
def crossedProductRestrictCompInvFunctor (A : MonoidalGroupAction k G C)
    (φ : K₂ →* G) (ψ : K₁ →* K₂) (ω : NormalizedThreeCocycle K₁ k) :
    HomogeneousCrossedProduct ((A.restrict φ).restrict ψ) ω ⥤
      HomogeneousCrossedProduct (A.restrict (φ.comp ψ)) ω where
  obj X := ⟨X.obj, X.deg⟩
  map f := ⟨fun h ↦ f.toFun h⟩
  map_id _ := HomogeneousCrossedProduct.hom_ext fun _ ↦ rfl
  map_comp {X Y Z} f g := HomogeneousCrossedProduct.hom_ext fun h ↦ by
    let X' : HomogeneousCrossedProduct (A.restrict (φ.comp ψ)) ω := ⟨X.obj, X.deg⟩
    let Y' : HomogeneousCrossedProduct (A.restrict (φ.comp ψ)) ω := ⟨Y.obj, Y.deg⟩
    let Z' : HomogeneousCrossedProduct (A.restrict (φ.comp ψ)) ω := ⟨Z.obj, Z.deg⟩
    let f' : X' ⟶ Y' := ⟨fun h' ↦ f.toFun h'⟩
    let g' : Y' ⟶ Z' := ⟨fun h' ↦ g.toFun h'⟩
    change (f ≫ g).toFun h = (f' ≫ g').toFun h
    by_cases hxy : X.deg = Y.deg
    · exact (HomogeneousCrossedProduct.comp_toFun_eq f g hxy h).trans
        (HomogeneousCrossedProduct.comp_toFun_eq f' g' hxy h).symm
    · have hxy' : X'.deg ≠ Y'.deg := hxy
      have hf : f = 0 := HomogeneousCrossedProduct.hom_eq_zero_of_deg_ne hxy f
      have hf' : f' = 0 := HomogeneousCrossedProduct.hom_eq_zero_of_deg_ne hxy' f'
      rw [hf, hf', Limits.zero_comp, Limits.zero_comp]; rfl

/-- Additivity of `crossedProductRestrictCompFunctor`. -/
scoped instance instAdditiveCrossedProductRestrictCompFunctor (A : MonoidalGroupAction k G C)
    (φ : K₂ →* G) (ψ : K₁ →* K₂) (ω : NormalizedThreeCocycle K₁ k) :
    (crossedProductRestrictCompFunctor A φ ψ ω).Additive where
  map_add := HomogeneousCrossedProduct.hom_ext fun _ ↦ rfl

/-- `k`-linearity of `crossedProductRestrictCompFunctor`. -/
scoped instance instLinearCrossedProductRestrictCompFunctor (A : MonoidalGroupAction k G C)
    (φ : K₂ →* G) (ψ : K₁ →* K₂) (ω : NormalizedThreeCocycle K₁ k) :
    (crossedProductRestrictCompFunctor A φ ψ ω).Linear k where
  map_smul _ _ := HomogeneousCrossedProduct.hom_ext fun _ ↦ rfl

/-- Additivity of `crossedProductRestrictCompInvFunctor`. -/
scoped instance instAdditiveCrossedProductRestrictCompInvFunctor (A : MonoidalGroupAction k G C)
    (φ : K₂ →* G) (ψ : K₁ →* K₂) (ω : NormalizedThreeCocycle K₁ k) :
    (crossedProductRestrictCompInvFunctor A φ ψ ω).Additive where
  map_add := HomogeneousCrossedProduct.hom_ext fun _ ↦ rfl

/-- `k`-linearity of `crossedProductRestrictCompInvFunctor`. -/
scoped instance instLinearCrossedProductRestrictCompInvFunctor (A : MonoidalGroupAction k G C)
    (φ : K₂ →* G) (ψ : K₁ →* K₂) (ω : NormalizedThreeCocycle K₁ k) :
    (crossedProductRestrictCompInvFunctor A φ ψ ω).Linear k where
  map_smul _ _ := HomogeneousCrossedProduct.hom_ext fun _ ↦ rfl

private lemma restrict_comp_associator_hom (A : MonoidalGroupAction k G C)
    (φ : K₂ →* G) (ψ : K₁ →* K₂) (ω : NormalizedThreeCocycle K₁ k)
    (X Y Z : HomogeneousCrossedProduct (A.restrict (φ.comp ψ)) ω) :
    (α_ X Y Z).hom.toFun (mul_assoc X.deg Y.deg Z.deg) =
      (α_ ((crossedProductRestrictCompFunctor A φ ψ ω).obj X)
        ((crossedProductRestrictCompFunctor A φ ψ ω).obj Y)
        ((crossedProductRestrictCompFunctor A φ ψ ω).obj Z)).hom.toFun
        (mul_assoc X.deg Y.deg Z.deg) := by
  let F := crossedProductRestrictCompFunctor A φ ψ ω
  have h1 := HomogeneousCrossedProduct.associator_hom_toFun X Y Z (mul_assoc X.deg Y.deg Z.deg)
  have h2 := HomogeneousCrossedProduct.associator_hom_toFun (F.obj X) (F.obj Y) (F.obj Z)
    (mul_assoc X.deg Y.deg Z.deg)
  refine h1.trans (Eq.trans ?_ h2.symm)
  dsimp only [F, crossedProductRestrictCompFunctor, HomogeneousCrossedProduct.mk_obj,
    HomogeneousCrossedProduct.mk_deg, MonoidalGroupAction.restrict_act,
    MonoidalGroupAction.restrict_mulIso_inv_app, MonoidHom.comp_apply]
  have heq :
      eqToHom (congrArg (fun g ↦ (A.act g).obj Z.obj) ((φ.comp ψ).map_mul X.deg Y.deg)) =
        eqToHom (congrArg (fun g ↦ (A.act g).obj Z.obj) (congrArg φ (ψ.map_mul X.deg Y.deg))) ≫
          eqToHom (congrArg (fun g ↦ (A.act g).obj Z.obj) (φ.map_mul (ψ X.deg) (ψ Y.deg))) :=
    (eqToHom_trans _ _).symm
  rw [heq, Category.assoc]; rfl

private lemma restrict_comp_leftUnitor_hom (A : MonoidalGroupAction k G C)
    (φ : K₂ →* G) (ψ : K₁ →* K₂) (ω : NormalizedThreeCocycle K₁ k)
    (X : HomogeneousCrossedProduct (A.restrict (φ.comp ψ)) ω) :
    (λ_ ((crossedProductRestrictCompFunctor A φ ψ ω).obj X)).hom.toFun (one_mul X.deg) =
      (λ_ X).hom.toFun (one_mul X.deg) := by
  let F := crossedProductRestrictCompFunctor A φ ψ ω
  have h1 := HomogeneousCrossedProduct.leftUnitor_hom_toFun (F.obj X) (one_mul X.deg)
  have h2 := HomogeneousCrossedProduct.leftUnitor_hom_toFun X (one_mul X.deg)
  refine h1.trans (Eq.trans ?_ h2.symm)
  dsimp only [F, crossedProductRestrictCompFunctor, HomogeneousCrossedProduct.mk_obj,
    HomogeneousCrossedProduct.mk_deg, MonoidalGroupAction.restrict_act,
    MonoidalGroupAction.restrict_oneIso_hom_app, MonoidHom.comp_apply]
  have heq :
      eqToHom (congrArg (fun g ↦ (A.act g).obj X.obj) (congrArg φ ψ.map_one)) ≫
          eqToHom (congrArg (fun g ↦ (A.act g).obj X.obj) φ.map_one) =
        eqToHom (congrArg (fun g ↦ (A.act g).obj X.obj) ((φ.comp ψ).map_one)) :=
    eqToHom_trans _ _
  slice_lhs 2 3 => rw [heq]

private lemma restrict_comp_rightUnitor_hom (A : MonoidalGroupAction k G C)
    (φ : K₂ →* G) (ψ : K₁ →* K₂) (ω : NormalizedThreeCocycle K₁ k)
    (X : HomogeneousCrossedProduct (A.restrict (φ.comp ψ)) ω) :
    (ρ_ ((crossedProductRestrictCompFunctor A φ ψ ω).obj X)).hom.toFun (mul_one X.deg) =
      (ρ_ X).hom.toFun (mul_one X.deg) := by
  refine (HomogeneousCrossedProduct.rightUnitor_hom_toFun
    ((crossedProductRestrictCompFunctor A φ ψ ω).obj X) (mul_one X.deg)).trans
    (Eq.trans ?_ (HomogeneousCrossedProduct.rightUnitor_hom_toFun X (mul_one X.deg)).symm)
  rfl

/-- Strong monoidal structure on `crossedProductRestrictCompFunctor`. -/
def crossedProductRestrictCompCoreMonoidal (A : MonoidalGroupAction k G C)
    (φ : K₂ →* G) (ψ : K₁ →* K₂) (ω : NormalizedThreeCocycle K₁ k) :
    (crossedProductRestrictCompFunctor A φ ψ ω).CoreMonoidal where
  εIso :=
    { hom := ⟨fun _ ↦ 𝟙 (𝟙_ C)⟩
      inv := ⟨fun _ ↦ 𝟙 (𝟙_ C)⟩
      hom_inv_id := HomogeneousCrossedProduct.hom_ext fun _ ↦
        (HomogeneousCrossedProduct.comp_toFun_eq _ _ rfl rfl).trans (Category.id_comp _)
      inv_hom_id := HomogeneousCrossedProduct.hom_ext fun _ ↦
        (HomogeneousCrossedProduct.comp_toFun_eq _ _ rfl rfl).trans (Category.id_comp _) }
  μIso X Y :=
    { hom := ⟨fun _ ↦ 𝟙 (X.obj ⊗ (A.act (φ (ψ X.deg))).obj Y.obj)⟩
      inv := ⟨fun _ ↦ 𝟙 (X.obj ⊗ (A.act (φ (ψ X.deg))).obj Y.obj)⟩
      hom_inv_id := HomogeneousCrossedProduct.hom_ext fun _ ↦
        (HomogeneousCrossedProduct.comp_toFun_eq _ _ rfl rfl).trans (Category.id_comp _)
      inv_hom_id := HomogeneousCrossedProduct.hom_ext fun _ ↦
        (HomogeneousCrossedProduct.comp_toFun_eq _ _ rfl rfl).trans (Category.id_comp _) }
  μIso_hom_natural_left {X₁ X₂} f Y := HomogeneousCrossedProduct.hom_ext fun h ↦ by
    have hdeg : X₁.deg = X₂.deg := mul_right_cancel h
    rcases X₁ with ⟨V₁, d₁⟩; rcases X₂ with ⟨V₂, d₂⟩
    dsimp only [HomogeneousCrossedProduct.mk_obj, HomogeneousCrossedProduct.mk_deg] at hdeg ⊢
    subst hdeg
    let F := crossedProductRestrictCompFunctor A φ ψ ω
    have h1 : (F.obj ⟨V₁, d₁⟩ ⊗ F.obj Y).deg = (F.obj ⟨V₂, d₁⟩ ⊗ F.obj Y).deg := rfl
    have h2 : (F.obj ⟨V₁, d₁⟩ ⊗ F.obj Y).deg = (F.obj (⟨V₁, d₁⟩ ⊗ Y)).deg := rfl
    let μ₁ : F.obj ⟨V₁, d₁⟩ ⊗ F.obj Y ⟶ F.obj (⟨V₁, d₁⟩ ⊗ Y) :=
      ⟨fun _ ↦ 𝟙 (V₁ ⊗ (A.act (φ (ψ d₁))).obj Y.obj)⟩
    let μ₂ : F.obj ⟨V₂, d₁⟩ ⊗ F.obj Y ⟶ F.obj (⟨V₂, d₁⟩ ⊗ Y) :=
      ⟨fun _ ↦ 𝟙 (V₂ ⊗ (A.act (φ (ψ d₁))).obj Y.obj)⟩
    change (F.map f ▷ F.obj Y ≫ μ₂).toFun h = (μ₁ ≫ F.map (f ▷ Y)).toFun h
    have hc1 := HomogeneousCrossedProduct.comp_toFun_eq (F.map f ▷ F.obj Y) μ₂ h1 h
    have hc2 := HomogeneousCrossedProduct.whiskerRight_toFun (F.map f) (F.obj Y) h1
    have hc3 := HomogeneousCrossedProduct.comp_toFun_eq μ₁ (F.map (f ▷ Y)) h2 h
    have hc4 := HomogeneousCrossedProduct.whiskerRight_toFun f Y (rfl : (⟨V₁, d₁⟩ ⊗ Y).deg = _)
    rw [hc1, hc2, hc3]
    have hwhisk :
        ((F.map f).toFun (rfl : (F.obj ⟨V₁, d₁⟩).deg = (F.obj ⟨V₂, d₁⟩).deg) ▷
            (((A.restrict φ).restrict ψ).act (F.obj ⟨V₁, d₁⟩).deg).obj (F.obj Y).obj ≫
          (F.obj ⟨V₂, d₁⟩).obj ◁ eqToHom (congrArg (fun g ↦
            (((A.restrict φ).restrict ψ).act g).obj (F.obj Y).obj) rfl)) ≫ μ₂.toFun h =
          f.toFun rfl ▷ (A.act (φ (ψ d₁))).obj Y.obj := by
      change (f.toFun rfl ▷ (A.act (φ (ψ d₁))).obj Y.obj ≫ V₂ ◁ 𝟙 _) ≫ 𝟙 _ = _
      rw [MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.comp_id]
    have hrhs :
        μ₁.toFun h2 ≫ (F.map (f ▷ Y)).toFun (h2.symm.trans h) =
          f.toFun rfl ▷ (A.act (φ (ψ d₁))).obj Y.obj := by
      change 𝟙 _ ≫ (f ▷ Y).toFun rfl = _
      rw [Category.id_comp, hc4]
      change (f.toFun rfl ▷ (A.act (φ (ψ d₁))).obj Y.obj) ≫ V₂ ◁ 𝟙 _ = _
      rw [MonoidalCategory.whiskerLeft_id, Category.comp_id]
    exact hwhisk.trans hrhs.symm
  μIso_hom_natural_right {Y₁ Y₂} X g := HomogeneousCrossedProduct.hom_ext fun h ↦ by
    have hdeg : Y₁.deg = Y₂.deg := mul_left_cancel h
    rcases Y₁ with ⟨W₁, d₁⟩; rcases Y₂ with ⟨W₂, d₂⟩
    dsimp only [HomogeneousCrossedProduct.mk_obj, HomogeneousCrossedProduct.mk_deg] at hdeg ⊢
    subst hdeg
    let F := crossedProductRestrictCompFunctor A φ ψ ω
    have h1 : (F.obj X ⊗ F.obj ⟨W₁, d₁⟩).deg = (F.obj X ⊗ F.obj ⟨W₂, d₁⟩).deg := rfl
    have h2 : (F.obj X ⊗ F.obj ⟨W₁, d₁⟩).deg = (F.obj (X ⊗ ⟨W₁, d₁⟩)).deg := rfl
    let μ₁ : F.obj X ⊗ F.obj ⟨W₁, d₁⟩ ⟶ F.obj (X ⊗ ⟨W₁, d₁⟩) :=
      ⟨fun _ ↦ 𝟙 (X.obj ⊗ (A.act (φ (ψ X.deg))).obj W₁)⟩
    let μ₂ : F.obj X ⊗ F.obj ⟨W₂, d₁⟩ ⟶ F.obj (X ⊗ ⟨W₂, d₁⟩) :=
      ⟨fun _ ↦ 𝟙 (X.obj ⊗ (A.act (φ (ψ X.deg))).obj W₂)⟩
    change (F.obj X ◁ F.map g ≫ μ₂).toFun h = (μ₁ ≫ F.map (X ◁ g)).toFun h
    have hc1 := HomogeneousCrossedProduct.comp_toFun_eq (F.obj X ◁ F.map g) μ₂ h1 h
    have hc2 := HomogeneousCrossedProduct.whiskerLeft_toFun (F.obj X) (F.map g) h1
    have hc3 := HomogeneousCrossedProduct.comp_toFun_eq μ₁ (F.map (X ◁ g)) h2 h
    have hc4 := HomogeneousCrossedProduct.whiskerLeft_toFun X g (rfl : (X ⊗ ⟨W₁, d₁⟩).deg = _)
    rw [hc1, hc2, hc3]
    change (X.obj ◁ (A.act (φ (ψ X.deg))).map (g.toFun rfl)) ≫ 𝟙 _ = 𝟙 _ ≫ (X ◁ g).toFun rfl
    rw [hc4]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  associativity X Y Z := HomogeneousCrossedProduct.hom_ext fun h ↦ by
    let F := crossedProductRestrictCompFunctor A φ ψ ω
    have h1 : ((F.obj X ⊗ F.obj Y) ⊗ F.obj Z).deg = (F.obj (X ⊗ Y) ⊗ F.obj Z).deg := rfl
    have h2 : (F.obj (X ⊗ Y) ⊗ F.obj Z).deg = (F.obj ((X ⊗ Y) ⊗ Z)).deg := rfl
    have h3 : ((F.obj X ⊗ F.obj Y) ⊗ F.obj Z).deg = (F.obj X ⊗ (F.obj Y ⊗ F.obj Z)).deg := h
    have h4 : (F.obj X ⊗ (F.obj Y ⊗ F.obj Z)).deg = (F.obj X ⊗ F.obj (Y ⊗ Z)).deg := rfl
    let μXY : F.obj X ⊗ F.obj Y ⟶ F.obj (X ⊗ Y) := ⟨fun _ ↦ 𝟙 _⟩
    let μYZ : F.obj Y ⊗ F.obj Z ⟶ F.obj (Y ⊗ Z) := ⟨fun _ ↦ 𝟙 _⟩
    let μXY_Z : F.obj (X ⊗ Y) ⊗ F.obj Z ⟶ F.obj ((X ⊗ Y) ⊗ Z) := ⟨fun _ ↦ 𝟙 _⟩
    let μX_YZ : F.obj X ⊗ F.obj (Y ⊗ Z) ⟶ F.obj (X ⊗ (Y ⊗ Z)) := ⟨fun _ ↦ 𝟙 _⟩
    have hc1 :=
      HomogeneousCrossedProduct.comp_toFun_eq (μXY ▷ F.obj Z) (μXY_Z ≫ F.map (α_ X Y Z).hom) h1 h
    have hc2 := HomogeneousCrossedProduct.whiskerRight_toFun μXY (F.obj Z) h1
    have hc3 := HomogeneousCrossedProduct.comp_toFun_eq μXY_Z (F.map (α_ X Y Z).hom) h2 h
    have hr1 := HomogeneousCrossedProduct.comp_toFun_eq (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom
      ((F.obj X ◁ μYZ) ≫ μX_YZ) h3 h
    have hr2 := HomogeneousCrossedProduct.comp_toFun_eq (F.obj X ◁ μYZ) μX_YZ h4 (h3.symm.trans h)
    have hr3 := HomogeneousCrossedProduct.whiskerLeft_toFun (F.obj X) μYZ h4
    have hL :
        (((μXY ▷ F.obj Z) ≫ μXY_Z ≫ F.map (α_ X Y Z).hom).toFun h) =
          (α_ X Y Z).hom.toFun (mul_assoc X.deg Y.deg Z.deg) := by
      refine hc1.trans ?_
      rw [hc2, hc3, ← Category.assoc]
      change ((𝟙 _ ▷ _ ≫ _ ◁ 𝟙 _) ≫ 𝟙 _) ≫ (α_ X Y Z).hom.toFun (mul_assoc X.deg Y.deg Z.deg) = _
      rw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.comp_id,
        Category.comp_id, Category.id_comp]
    have hR :
        (((α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ (F.obj X ◁ μYZ) ≫ μX_YZ).toFun h) =
          (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom.toFun (mul_assoc X.deg Y.deg Z.deg) := by
      refine hr1.trans ?_
      rw [hr2, hr3]
      change (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom.toFun h3 ≫
          ((F.obj X).obj ◁ (((A.restrict φ).restrict ψ).act (F.obj X).deg).map (𝟙 _) ≫ 𝟙 _) = _
      rw [CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]
      exact Category.comp_id _
    exact hL.trans ((restrict_comp_associator_hom A φ ψ ω X Y Z).trans hR.symm)
  left_unitality X := HomogeneousCrossedProduct.hom_ext fun h ↦ by
    let F := crossedProductRestrictCompFunctor A φ ψ ω
    have h1 : (𝟙_ (HomogeneousCrossedProduct ((A.restrict φ).restrict ψ) ω) ⊗ F.obj X).deg =
        (F.obj (𝟙_ _) ⊗ F.obj X).deg := rfl
    have h2 : (F.obj (𝟙_ _) ⊗ F.obj X).deg = (F.obj (𝟙_ _ ⊗ X)).deg := rfl
    let εh : 𝟙_ _ ⟶ F.obj (𝟙_ _) := ⟨fun _ ↦ 𝟙 _⟩
    let μ1X : F.obj (𝟙_ _) ⊗ F.obj X ⟶ F.obj (𝟙_ _ ⊗ X) := ⟨fun _ ↦ 𝟙 _⟩
    have hc1 := HomogeneousCrossedProduct.comp_toFun_eq (εh ▷ F.obj X) (μ1X ≫ F.map (λ_ X).hom) h1 h
    have hc2 := HomogeneousCrossedProduct.whiskerRight_toFun εh (F.obj X) h1
    have hc3 := HomogeneousCrossedProduct.comp_toFun_eq μ1X (F.map (λ_ X).hom) h2 h
    have hRHS :
        (((εh ▷ F.obj X) ≫ μ1X ≫ F.map (λ_ X).hom).toFun h) = (λ_ X).hom.toFun (one_mul X.deg) := by
      refine hc1.trans ?_
      rw [hc2, hc3, ← Category.assoc]
      change ((𝟙 _ ▷ _ ≫ _ ◁ 𝟙 _) ≫ 𝟙 _) ≫
          (F.map (λ_ X).hom).toFun (h2.symm.trans (h1.symm.trans h)) = _
      rw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.comp_id,
        Category.comp_id]
      exact (Category.id_comp _).trans rfl
    have hLHS :
        (λ_ (F.obj X)).hom.toFun h = (λ_ (F.obj X)).hom.toFun (one_mul X.deg) := rfl
    exact hLHS.trans ((restrict_comp_leftUnitor_hom A φ ψ ω X).trans hRHS.symm)
  right_unitality X := HomogeneousCrossedProduct.hom_ext fun h ↦ by
    let F := crossedProductRestrictCompFunctor A φ ψ ω
    have h1 : (F.obj X ⊗ 𝟙_ (HomogeneousCrossedProduct ((A.restrict φ).restrict ψ) ω)).deg =
        (F.obj X ⊗ F.obj (𝟙_ _)).deg := rfl
    have h2 : (F.obj X ⊗ F.obj (𝟙_ _)).deg = (F.obj (X ⊗ 𝟙_ _)).deg := rfl
    let εh : 𝟙_ _ ⟶ F.obj (𝟙_ _) := ⟨fun _ ↦ 𝟙 _⟩
    let μX1 : F.obj X ⊗ F.obj (𝟙_ _) ⟶ F.obj (X ⊗ 𝟙_ _) := ⟨fun _ ↦ 𝟙 _⟩
    have hc1 := HomogeneousCrossedProduct.comp_toFun_eq (F.obj X ◁ εh) (μX1 ≫ F.map (ρ_ X).hom) h1 h
    have hc2 := HomogeneousCrossedProduct.whiskerLeft_toFun (F.obj X) εh h1
    have hc3 := HomogeneousCrossedProduct.comp_toFun_eq μX1 (F.map (ρ_ X).hom) h2 h
    have hRHS :
        (((F.obj X ◁ εh) ≫ μX1 ≫ F.map (ρ_ X).hom).toFun h) =
          (ρ_ X).hom.toFun (mul_one X.deg) := by
      refine hc1.trans ?_
      rw [hc2, hc3, ← Category.assoc]
      change ((F.obj X).obj ◁ (((A.restrict φ).restrict ψ).act (F.obj X).deg).map (𝟙 _) ≫ 𝟙 _) ≫
          (F.map (ρ_ X).hom).toFun (h2.symm.trans (h1.symm.trans h)) = _
      rw [CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]
      exact (Category.id_comp _).trans rfl
    have hLHS :
        (ρ_ (F.obj X)).hom.toFun h = (ρ_ (F.obj X)).hom.toFun (mul_one X.deg) := rfl
    exact hLHS.trans ((restrict_comp_rightUnitor_hom A φ ψ ω X).trans hRHS.symm)

/-- Scoped strong monoidal structure on `crossedProductRestrictCompFunctor`. -/
scoped instance instMonoidalCrossedProductRestrictCompFunctor (A : MonoidalGroupAction k G C)
    (φ : K₂ →* G) (ψ : K₁ →* K₂) (ω : NormalizedThreeCocycle K₁ k) :
    (crossedProductRestrictCompFunctor A φ ψ ω).Monoidal :=
  (crossedProductRestrictCompCoreMonoidal A φ ψ ω).toMonoidal

/-- Strict equality
`crossedProductRestrictCompFunctor ⋙ crossedProductRestrictCompInvFunctor = 𝟭`. -/
theorem crossedProductRestrictComp_comp_inv (A : MonoidalGroupAction k G C)
    (φ : K₂ →* G) (ψ : K₁ →* K₂) (ω : NormalizedThreeCocycle K₁ k) :
    crossedProductRestrictCompFunctor A φ ψ ω ⋙
        crossedProductRestrictCompInvFunctor A φ ψ ω =
      𝟭 (HomogeneousCrossedProduct (A.restrict (φ.comp ψ)) ω) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun {X Y} f ↦
    HomogeneousCrossedProduct.hom_ext fun h ↦ by
      have h1 :
          ((crossedProductRestrictCompFunctor A φ ψ ω ⋙
            crossedProductRestrictCompInvFunctor A φ ψ ω).obj X).deg = X.deg := rfl
      refine Eq.trans ?_ (HomogeneousCrossedProduct.comp_toFun_eq _ _ h1 h).symm
      refine Eq.trans ?_ (congrArg (· ≫ _) (eqToHom_crossed_toFun _ _).symm)
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (HomogeneousCrossedProduct.comp_toFun_eq _ _ h _).symm)
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (eqToHom_crossed_toFun _ _).symm))
      change f.toFun h = 𝟙 X.obj ≫ f.toFun h ≫ 𝟙 Y.obj
      rw [Category.comp_id, Category.id_comp]

/-- Strict equality
`crossedProductRestrictCompInvFunctor ⋙ crossedProductRestrictCompFunctor = 𝟭`. -/
theorem crossedProductRestrictComp_inv_comp (A : MonoidalGroupAction k G C)
    (φ : K₂ →* G) (ψ : K₁ →* K₂) (ω : NormalizedThreeCocycle K₁ k) :
    crossedProductRestrictCompInvFunctor A φ ψ ω ⋙
        crossedProductRestrictCompFunctor A φ ψ ω =
      𝟭 (HomogeneousCrossedProduct ((A.restrict φ).restrict ψ) ω) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun {X Y} f ↦
    HomogeneousCrossedProduct.hom_ext fun h ↦ by
      have h1 :
          ((crossedProductRestrictCompInvFunctor A φ ψ ω ⋙
            crossedProductRestrictCompFunctor A φ ψ ω).obj X).deg = X.deg := rfl
      refine Eq.trans ?_ (HomogeneousCrossedProduct.comp_toFun_eq _ _ h1 h).symm
      refine Eq.trans ?_ (congrArg (· ≫ _) (eqToHom_crossed_toFun _ _).symm)
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (HomogeneousCrossedProduct.comp_toFun_eq _ _ h _).symm)
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (eqToHom_crossed_toFun _ _).symm))
      change f.toFun h = 𝟙 X.obj ≫ f.toFun h ≫ 𝟙 Y.obj
      rw [Category.comp_id, Category.id_comp]

/-- Strong monoidal equivalence between `HomogeneousCrossedProduct (A.restrict (φ.comp ψ)) ω` and
`HomogeneousCrossedProduct ((A.restrict φ).restrict ψ) ω`. -/
def crossedProductRestrictCompEquiv (A : MonoidalGroupAction k G C)
    (φ : K₂ →* G) (ψ : K₁ →* K₂) (ω : NormalizedThreeCocycle K₁ k) :
    HomogeneousCrossedProduct (A.restrict (φ.comp ψ)) ω ≌
      HomogeneousCrossedProduct ((A.restrict φ).restrict ψ) ω where
  functor := crossedProductRestrictCompFunctor A φ ψ ω
  inverse := crossedProductRestrictCompInvFunctor A φ ψ ω
  unitIso := (eqToIso (crossedProductRestrictComp_comp_inv A φ ψ ω)).symm
  counitIso := eqToIso (crossedProductRestrictComp_inv_comp A φ ψ ω)
  functor_unitIso_comp X :=
    functor_unitIso_comp_of_eq (crossedProductRestrictCompFunctor A φ ψ ω)
      (crossedProductRestrictCompInvFunctor A φ ψ ω)
      (crossedProductRestrictComp_comp_inv A φ ψ ω)
      (crossedProductRestrictComp_inv_comp A φ ψ ω) X

end CrossedProductRestrictComp

end Papers.arxiv_2505_01826
