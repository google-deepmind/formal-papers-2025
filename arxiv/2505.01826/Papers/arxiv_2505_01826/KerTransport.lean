module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Noah Lanier, "Anomalous Actions of Groups on Tensor Categories", arXiv:2505.01826v2 (2025),
https://arxiv.org/abs/2505.01826. Original paper copyright (c) 2025 Noah Lanier, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2505_01826.Transport

import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Transport of Anomalous Actions Across Monoidal Equivalences and Kernel Isomorphisms

Constructs functorial transport of a `π`-anomalous `Q`-action `AnomalousAction k Q C₁ π` along any
`k`-linear strong monoidal equivalence `E : C₁ ≌ C₂`, together with its specialization across group
isomorphisms `e : ρ.ker ≃* K` for twisted crossed products `HomogeneousCrossedProduct` and
`TwistedCrossedProduct`.

## Main declarations

* `transportAutoequiv`: conjugate a `LinearMonoidalAutoequiv k C₁` along `E : C₁ ≌ C₂` to
  `E.inverse ⋙ F.equiv.functor ⋙ E.functor`.
* `transportPseudonaturalIso`, `transportPseudonatural`: conjugate a `LinearPseudonaturalIso`
  along `E : C₁ ≌ C₂`.
* `transportModification`: conjugate an `InvertibleModification` along `E : C₁ ≌ C₂`.
* `transportIdIso`, `transportCompNatIso`, `transportCompIso`, `composeMonoidalNatIso`,
  `transportedComp`: comparison 2-isomorphisms for identity and composition under transport.

## Source correspondence

* `Anomalous_Actions_of_Groups_on_Tensor_Categories.tex`
  (`arXiv:2505.01826v2`): Section 4.1 (`K \cong F_m`) and Section 4.2 (`ker(ρ) \cong \Z/n\Z`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

universe w uQ uG uK u u₁ u₂ v v₁ v₂

namespace Papers.arxiv_2505_01826

open CategoryTheory CategoryTheory.MonoidalCategory

/-! ### 1. Transporting Linear Monoidal Autoequivalences Across a Monoidal Equivalence -/

section MonoidalEquivTransport

variable {k : Type w} [CommRing k] {Q : Type uQ} [Group Q]
  {C₁ : Type u₁} [Category.{v₁} C₁] [Preadditive C₁] [Linear k C₁]
  [MonoidalCategory C₁] [MonoidalPreadditive C₁] [MonoidalLinear k C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Preadditive C₂] [Linear k C₂]
  [MonoidalCategory C₂] [MonoidalPreadditive C₂] [MonoidalLinear k C₂]
  (E : C₁ ≌ C₂) [E.functor.Additive] [E.functor.Linear k] [E.functor.Monoidal]

/-- Conjugate a `LinearMonoidalAutoequiv k C₁` along `E : C₁ ≌ C₂` via
`E.symm.trans (F.equiv.trans E)`. -/
def transportAutoequiv (F : LinearMonoidalAutoequiv k C₁) : LinearMonoidalAutoequiv k C₂ :=
  let _ : E.inverse.Monoidal := E.inverseMonoidal
  { equiv := E.symm.trans (F.equiv.trans E)
    additive := inferInstanceAs (E.inverse ⋙ F.equiv.functor ⋙ E.functor).Additive
    linear := inferInstanceAs (Functor.Linear k (E.inverse ⋙ F.equiv.functor ⋙ E.functor))
    monoidal := inferInstanceAs (E.inverse ⋙ F.equiv.functor ⋙ E.functor).Monoidal }

omit [MonoidalPreadditive C₁] [MonoidalLinear k C₁] [MonoidalPreadditive C₂]
  [MonoidalLinear k C₂] in
@[simp]
theorem transportAutoequiv_functor (F : LinearMonoidalAutoequiv k C₁) :
    (transportAutoequiv E F).equiv.functor = E.inverse ⋙ F.equiv.functor ⋙ E.functor := rfl

omit [MonoidalPreadditive C₁] [MonoidalLinear k C₁] [MonoidalPreadditive C₂]
  [MonoidalLinear k C₂] in
@[simp]
theorem transportAutoequiv_obj (F : LinearMonoidalAutoequiv k C₁) (X : C₂) :
    (transportAutoequiv E F).equiv.functor.obj X =
      E.functor.obj (F.equiv.functor.obj (E.inverse.obj X)) := rfl

omit [MonoidalPreadditive C₁] [MonoidalLinear k C₁] [MonoidalPreadditive C₂]
  [MonoidalLinear k C₂] in
@[simp]
theorem transportAutoequiv_map (F : LinearMonoidalAutoequiv k C₁) {X Y : C₂} (f : X ⟶ Y) :
    (transportAutoequiv E F).equiv.functor.map f =
      E.functor.map (F.equiv.functor.map (E.inverse.map f)) := rfl

omit [MonoidalPreadditive C₁] [MonoidalLinear k C₁] [MonoidalPreadditive C₂]
  [MonoidalLinear k C₂] in
private theorem transportAutoequiv_ε (F : LinearMonoidalAutoequiv k C₁) :
    let : E.inverse.Monoidal := E.inverseMonoidal
    Functor.LaxMonoidal.ε (transportAutoequiv E F).equiv.functor =
      Functor.LaxMonoidal.ε E.functor ≫
        E.functor.map (Functor.LaxMonoidal.ε F.equiv.functor) ≫
        E.functor.map (F.equiv.functor.map (Functor.LaxMonoidal.ε E.inverse)) := by
  let : E.inverse.Monoidal := E.inverseMonoidal
  change Functor.LaxMonoidal.ε (E.inverse ⋙ F.equiv.functor ⋙ E.functor) = _
  rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε, Category.assoc]
  rfl

omit [MonoidalPreadditive C₁] [MonoidalLinear k C₁] [MonoidalPreadditive C₂]
  [MonoidalLinear k C₂] in
private theorem transportAutoequiv_η (F : LinearMonoidalAutoequiv k C₁) :
    let : E.inverse.Monoidal := E.inverseMonoidal
    Functor.OplaxMonoidal.η (transportAutoequiv E F).equiv.functor =
      E.functor.map (F.equiv.functor.map (Functor.OplaxMonoidal.η E.inverse)) ≫
        E.functor.map (Functor.OplaxMonoidal.η F.equiv.functor) ≫
        Functor.OplaxMonoidal.η E.functor := by
  let : E.inverse.Monoidal := E.inverseMonoidal
  change Functor.OplaxMonoidal.η (E.inverse ⋙ F.equiv.functor ⋙ E.functor) = _
  rw [Functor.OplaxMonoidal.comp_η, Functor.OplaxMonoidal.comp_η]
  rfl

omit [MonoidalPreadditive C₁] [MonoidalLinear k C₁] [MonoidalPreadditive C₂]
  [MonoidalLinear k C₂] in
private theorem transportAutoequiv_μ (F : LinearMonoidalAutoequiv k C₁) (X Y : C₂) :
    let : E.inverse.Monoidal := E.inverseMonoidal
    Functor.LaxMonoidal.μ (transportAutoequiv E F).equiv.functor X Y =
      Functor.LaxMonoidal.μ E.functor (F.equiv.functor.obj (E.inverse.obj X))
          (F.equiv.functor.obj (E.inverse.obj Y)) ≫
        E.functor.map (Functor.LaxMonoidal.μ F.equiv.functor (E.inverse.obj X)
          (E.inverse.obj Y)) ≫
        E.functor.map (F.equiv.functor.map (Functor.LaxMonoidal.μ E.inverse X Y)) := by
  let : E.inverse.Monoidal := E.inverseMonoidal
  change Functor.LaxMonoidal.μ (E.inverse ⋙ F.equiv.functor ⋙ E.functor) X Y = _
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Category.assoc]
  rfl

/-- Helper defining the component isomorphism for `transportPseudonatural`. -/
def transportPseudonaturalIso {F G : LinearMonoidalAutoequiv k C₁}
    (σ : LinearPseudonaturalIso F G) :
    ((transportAutoequiv E F).equiv.functor ⋙ tensorRight (E.functor.obj σ.obj)) ≅
      ((transportAutoequiv E G).equiv.functor ⋙ tensorLeft (E.functor.obj σ.obj)) :=
  NatIso.ofComponents
    (fun X ↦
      Functor.Monoidal.μIso E.functor (F.equiv.functor.obj (E.inverse.obj X)) σ.obj ≪≫
        E.functor.mapIso (σ.iso.app (E.inverse.obj X)) ≪≫
        (Functor.Monoidal.μIso E.functor σ.obj (G.equiv.functor.obj (E.inverse.obj X))).symm)
    (fun {X Y} f ↦ by
      have hσ : F.equiv.functor.map (E.inverse.map f) ▷ σ.obj ≫ σ.iso.hom.app (E.inverse.obj Y) =
          σ.iso.hom.app (E.inverse.obj X) ≫ σ.obj ◁ G.equiv.functor.map (E.inverse.map f) :=
        σ.iso.hom.naturality (E.inverse.map f)
      change (E.functor.map (F.equiv.functor.map (E.inverse.map f)) ▷ E.functor.obj σ.obj) ≫
          Functor.LaxMonoidal.μ E.functor (F.equiv.functor.obj (E.inverse.obj Y)) σ.obj ≫
          E.functor.map (σ.iso.hom.app (E.inverse.obj Y)) ≫
          Functor.OplaxMonoidal.δ E.functor σ.obj (G.equiv.functor.obj (E.inverse.obj Y)) =
        (Functor.LaxMonoidal.μ E.functor (F.equiv.functor.obj (E.inverse.obj X)) σ.obj ≫
          E.functor.map (σ.iso.hom.app (E.inverse.obj X)) ≫
          Functor.OplaxMonoidal.δ E.functor σ.obj (G.equiv.functor.obj (E.inverse.obj X))) ≫
          (E.functor.obj σ.obj ◁ E.functor.map (G.equiv.functor.map (E.inverse.map f)))
      rw [Functor.LaxMonoidal.μ_natural_left_assoc]
      slice_lhs 2 3 => rw [← E.functor.map_comp, hσ, E.functor.map_comp]
      simp only [Category.assoc, Functor.OplaxMonoidal.δ_natural_right])

omit [MonoidalPreadditive C₁] [MonoidalLinear k C₁] [MonoidalPreadditive C₂]
  [MonoidalLinear k C₂] in
private lemma transportPseudonaturalIso_hom_app {F G : LinearMonoidalAutoequiv k C₁}
    (σ : LinearPseudonaturalIso F G) (X : C₂) :
    (transportPseudonaturalIso E σ).hom.app X =
      Functor.LaxMonoidal.μ E.functor (F.equiv.functor.obj (E.inverse.obj X)) σ.obj ≫
        E.functor.map (σ.iso.hom.app (E.inverse.obj X)) ≫
        Functor.OplaxMonoidal.δ E.functor σ.obj (G.equiv.functor.obj (E.inverse.obj X)) :=
  rfl

/-- Transport a 2-morphism `σ : F ⇒ G` along `E : C₁ ≌ C₂`, with representing object
`E.functor.obj σ.obj`. -/
def transportPseudonatural {F G : LinearMonoidalAutoequiv k C₁}
    (σ : LinearPseudonaturalIso F G) :
    LinearPseudonaturalIso (transportAutoequiv E F) (transportAutoequiv E G) where
  obj := E.functor.obj σ.obj
  invObj := E.functor.obj σ.invObj
  leftInv :=
    Functor.Monoidal.μIso E.functor σ.invObj σ.obj ≪≫
      E.functor.mapIso σ.leftInv ≪≫
      (Functor.Monoidal.εIso E.functor).symm
  rightInv :=
    Functor.Monoidal.μIso E.functor σ.obj σ.invObj ≪≫
      E.functor.mapIso σ.rightInv ≪≫
      (Functor.Monoidal.εIso E.functor).symm
  iso := transportPseudonaturalIso E σ
  tensor_compat X Y := by
    let : E.inverse.Monoidal := E.inverseMonoidal
    change
      (Functor.LaxMonoidal.μ (E.inverse ⋙ F.equiv.functor ⋙ E.functor) X Y ▷ E.functor.obj σ.obj) ≫
        (Functor.LaxMonoidal.μ E.functor (F.equiv.functor.obj (E.inverse.obj (X ⊗ Y))) σ.obj ≫
          E.functor.map (σ.iso.hom.app (E.inverse.obj (X ⊗ Y))) ≫
          Functor.OplaxMonoidal.δ E.functor σ.obj
            (G.equiv.functor.obj (E.inverse.obj (X ⊗ Y)))) =
      (α_ (E.functor.obj (F.equiv.functor.obj (E.inverse.obj X)))
          (E.functor.obj (F.equiv.functor.obj (E.inverse.obj Y))) (E.functor.obj σ.obj)).hom ≫
        (E.functor.obj (F.equiv.functor.obj (E.inverse.obj X)) ◁
          (Functor.LaxMonoidal.μ E.functor (F.equiv.functor.obj (E.inverse.obj Y)) σ.obj ≫
            E.functor.map (σ.iso.hom.app (E.inverse.obj Y)) ≫
            Functor.OplaxMonoidal.δ E.functor σ.obj
              (G.equiv.functor.obj (E.inverse.obj Y)))) ≫
        (α_ (E.functor.obj (F.equiv.functor.obj (E.inverse.obj X))) (E.functor.obj σ.obj)
          (E.functor.obj (G.equiv.functor.obj (E.inverse.obj Y)))).inv ≫
        ((Functor.LaxMonoidal.μ E.functor (F.equiv.functor.obj (E.inverse.obj X)) σ.obj ≫
            E.functor.map (σ.iso.hom.app (E.inverse.obj X)) ≫
            Functor.OplaxMonoidal.δ E.functor σ.obj
              (G.equiv.functor.obj (E.inverse.obj X))) ▷
          E.functor.obj (G.equiv.functor.obj (E.inverse.obj Y))) ≫
        (α_ (E.functor.obj σ.obj) (E.functor.obj (G.equiv.functor.obj (E.inverse.obj X)))
          (E.functor.obj (G.equiv.functor.obj (E.inverse.obj Y)))).hom ≫
        (E.functor.obj σ.obj ◁
          Functor.LaxMonoidal.μ (E.inverse ⋙ G.equiv.functor ⋙ E.functor) X Y)
    rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ,
      Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
    dsimp only [Functor.comp_obj, Functor.comp_map]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hμδ :
        (E.functor.map (F.equiv.functor.map (Functor.LaxMonoidal.μ E.inverse X Y)) ▷
            E.functor.obj σ.obj) ≫
          Functor.LaxMonoidal.μ E.functor (F.equiv.functor.obj (E.inverse.obj (X ⊗ Y))) σ.obj ≫
          E.functor.map (σ.iso.hom.app (E.inverse.obj (X ⊗ Y))) ≫
          Functor.OplaxMonoidal.δ E.functor σ.obj
            (G.equiv.functor.obj (E.inverse.obj (X ⊗ Y))) ≫
          (E.functor.obj σ.obj ◁
            E.functor.map (G.equiv.functor.map (Functor.OplaxMonoidal.δ E.inverse X Y))) =
        Functor.LaxMonoidal.μ E.functor
            (F.equiv.functor.obj (E.inverse.obj X ⊗ E.inverse.obj Y)) σ.obj ≫
          E.functor.map (σ.iso.hom.app (E.inverse.obj X ⊗ E.inverse.obj Y)) ≫
          Functor.OplaxMonoidal.δ E.functor σ.obj
            (G.equiv.functor.obj (E.inverse.obj X ⊗ E.inverse.obj Y)) := by
      have hnat : F.equiv.functor.map (Functor.LaxMonoidal.μ E.inverse X Y) ▷ σ.obj ≫
          σ.iso.hom.app (E.inverse.obj (X ⊗ Y)) =
          σ.iso.hom.app (E.inverse.obj X ⊗ E.inverse.obj Y) ≫
            σ.obj ◁ G.equiv.functor.map (Functor.LaxMonoidal.μ E.inverse X Y) :=
        σ.iso.hom.naturality (Functor.LaxMonoidal.μ E.inverse X Y)
      rw [Functor.LaxMonoidal.μ_natural_left_assoc]
      slice_lhs 2 3 => rw [← E.functor.map_comp, hnat, E.functor.map_comp]
      simp only [Category.assoc]
      rw [← Functor.OplaxMonoidal.δ_natural_right_assoc]
      slice_lhs 4 5 =>
        rw [← MonoidalCategory.whiskerLeft_comp, ← E.functor.map_comp, ← G.equiv.functor.map_comp,
          Functor.Monoidal.μ_δ, G.equiv.functor.map_id, E.functor.map_id,
          MonoidalCategory.whiskerLeft_id]
      rw [Category.comp_id]
    rw [← cancel_mono (E.functor.obj σ.obj ◁
      E.functor.map (G.equiv.functor.map (Functor.OplaxMonoidal.δ E.inverse X Y)))]
    simp only [Category.assoc]
    slice_lhs 3 7 => exact hμδ
    slice_lhs 2 3 => rw [Functor.LaxMonoidal.μ_natural_left]
    slice_lhs 3 4 =>
      rw [← E.functor.map_comp, σ.tensor_compat (E.inverse.obj X) (E.inverse.obj Y)]
    simp only [E.functor.map_comp, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.comp_obj, curriedTensor_obj_obj,
      Functor.flip_obj_obj, Category.assoc, Functor.Monoidal.μ_δ_assoc]
    have hμδF :
        Functor.LaxMonoidal.μ E.functor
            (F.equiv.functor.obj (E.inverse.obj X)) (F.equiv.functor.obj (E.inverse.obj Y)) ▷
            E.functor.obj σ.obj ≫
          Functor.OplaxMonoidal.δ E.functor
            (F.equiv.functor.obj (E.inverse.obj X)) (F.equiv.functor.obj (E.inverse.obj Y)) ▷
            E.functor.obj σ.obj = 𝟙 _ := by
      rw [← comp_whiskerRight, Functor.Monoidal.μ_δ, id_whiskerRight]
    have hμδG :
        E.functor.obj σ.obj ◁
            Functor.LaxMonoidal.μ E.functor (G.equiv.functor.obj (E.inverse.obj X))
              (G.equiv.functor.obj (E.inverse.obj Y)) ≫
          E.functor.obj σ.obj ◁
            Functor.OplaxMonoidal.δ E.functor (G.equiv.functor.obj (E.inverse.obj X))
              (G.equiv.functor.obj (E.inverse.obj Y)) = 𝟙 _ := by
      rw [← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.μ_δ,
        MonoidalCategory.whiskerLeft_id]
    rw [reassoc_of% hμδF]
    slice_lhs 12 14 => rw [Functor.Monoidal.μ_δ]
    rw [Category.comp_id]
    slice_rhs 12 14 =>
      rw [← MonoidalCategory.whiskerLeft_comp, ← E.functor.map_comp, ← G.equiv.functor.map_comp,
        Functor.Monoidal.μ_δ, G.equiv.functor.map_id, E.functor.map_id,
        MonoidalCategory.whiskerLeft_id]
    rw [Category.comp_id]
  unit_compat := by
    let : E.inverse.Monoidal := E.inverseMonoidal
    change
      (Functor.LaxMonoidal.ε (E.inverse ⋙ F.equiv.functor ⋙ E.functor) ▷ E.functor.obj σ.obj) ≫
        (Functor.LaxMonoidal.μ E.functor (F.equiv.functor.obj (E.inverse.obj (𝟙_ C₂))) σ.obj ≫
          E.functor.map (σ.iso.hom.app (E.inverse.obj (𝟙_ C₂))) ≫
          Functor.OplaxMonoidal.δ E.functor σ.obj
            (G.equiv.functor.obj (E.inverse.obj (𝟙_ C₂)))) ≫
        (E.functor.obj σ.obj ◁
          Functor.OplaxMonoidal.η (E.inverse ⋙ G.equiv.functor ⋙ E.functor)) =
      (λ_ (E.functor.obj σ.obj)).hom ≫ (ρ_ (E.functor.obj σ.obj)).inv
    rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε,
      Functor.OplaxMonoidal.comp_η, Functor.OplaxMonoidal.comp_η]
    dsimp only [Functor.comp_obj, Functor.comp_map]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hnat :
        E.functor.map (F.equiv.functor.map (Functor.LaxMonoidal.ε E.inverse)) ▷
            E.functor.obj σ.obj ≫
          Functor.LaxMonoidal.μ E.functor (F.equiv.functor.obj (E.inverse.obj (𝟙_ C₂))) σ.obj ≫
          E.functor.map (σ.iso.hom.app (E.inverse.obj (𝟙_ C₂))) ≫
          Functor.OplaxMonoidal.δ E.functor σ.obj
            (G.equiv.functor.obj (E.inverse.obj (𝟙_ C₂))) ≫
          E.functor.obj σ.obj ◁
            E.functor.map (G.equiv.functor.map (Functor.OplaxMonoidal.η E.inverse)) =
        Functor.LaxMonoidal.μ E.functor (F.equiv.functor.obj (𝟙_ C₁)) σ.obj ≫
          E.functor.map (σ.iso.hom.app (𝟙_ C₁)) ≫
          Functor.OplaxMonoidal.δ E.functor σ.obj (G.equiv.functor.obj (𝟙_ C₁)) := by
      have hnatσ : F.equiv.functor.map (Functor.LaxMonoidal.ε E.inverse) ▷ σ.obj ≫
          σ.iso.hom.app (E.inverse.obj (𝟙_ C₂)) =
          σ.iso.hom.app (𝟙_ C₁) ≫
            σ.obj ◁ G.equiv.functor.map (Functor.LaxMonoidal.ε E.inverse) :=
        σ.iso.hom.naturality (Functor.LaxMonoidal.ε E.inverse)
      rw [Functor.LaxMonoidal.μ_natural_left_assoc]
      slice_lhs 2 3 => rw [← E.functor.map_comp, hnatσ, E.functor.map_comp]
      simp only [Category.assoc]
      rw [← Functor.OplaxMonoidal.δ_natural_right_assoc]
      slice_lhs 4 5 =>
        rw [← MonoidalCategory.whiskerLeft_comp, ← E.functor.map_comp, ← G.equiv.functor.map_comp,
          Functor.Monoidal.ε_η, G.equiv.functor.map_id, E.functor.map_id,
          MonoidalCategory.whiskerLeft_id]
      rw [Category.comp_id]
    slice_lhs 3 7 => exact hnat
    slice_lhs 2 3 => rw [Functor.LaxMonoidal.μ_natural_left]
    slice_lhs 5 6 => rw [Functor.OplaxMonoidal.δ_natural_right]
    slice_lhs 3 5 =>
      rw [← E.functor.map_comp, ← E.functor.map_comp, σ.unit_compat]
    rw [E.functor.map_comp, Category.assoc]
    slice_lhs 1 3 => rw [← Functor.LaxMonoidal.left_unitality]
    slice_lhs 2 4 => rw [← Functor.OplaxMonoidal.right_unitality]

omit [MonoidalPreadditive C₁] [MonoidalLinear k C₁] [MonoidalPreadditive C₂]
  [MonoidalLinear k C₂] in
@[simp]
theorem transportPseudonatural_obj {F G : LinearMonoidalAutoequiv k C₁}
    (σ : LinearPseudonaturalIso F G) :
    (transportPseudonatural E σ).obj = E.functor.obj σ.obj := rfl

omit [MonoidalPreadditive C₁] [MonoidalLinear k C₁] [MonoidalPreadditive C₂]
  [MonoidalLinear k C₂] in
@[simp]
theorem transportPseudonatural_iso_hom_app {F G : LinearMonoidalAutoequiv k C₁}
    (σ : LinearPseudonaturalIso F G) (X : C₂) :
    (transportPseudonatural E σ).iso.hom.app X =
      Functor.LaxMonoidal.μ E.functor (F.equiv.functor.obj (E.inverse.obj X)) σ.obj ≫
        E.functor.map (σ.iso.hom.app (E.inverse.obj X)) ≫
        Functor.OplaxMonoidal.δ E.functor σ.obj (G.equiv.functor.obj (E.inverse.obj X)) :=
  rfl

/-- Transport a 3-morphism `Γ : σ ⇛ τ` along `E : C₁ ≌ C₂`. -/
def transportModification {F G : LinearMonoidalAutoequiv k C₁}
    {σ τ : LinearPseudonaturalIso F G} (Γ : InvertibleModification σ τ) :
    InvertibleModification (transportPseudonatural E σ) (transportPseudonatural E τ) where
  hom := E.functor.mapIso Γ.hom
  comm X := by
    change
      (Functor.LaxMonoidal.μ E.functor (F.equiv.functor.obj (E.inverse.obj X)) σ.obj ≫
          E.functor.map (σ.iso.hom.app (E.inverse.obj X)) ≫
          Functor.OplaxMonoidal.δ E.functor σ.obj (G.equiv.functor.obj (E.inverse.obj X))) ≫
        (E.functor.map Γ.hom.hom ▷ E.functor.obj (G.equiv.functor.obj (E.inverse.obj X))) =
      (E.functor.obj (F.equiv.functor.obj (E.inverse.obj X)) ◁ E.functor.map Γ.hom.hom) ≫
        (Functor.LaxMonoidal.μ E.functor (F.equiv.functor.obj (E.inverse.obj X)) τ.obj ≫
          E.functor.map (τ.iso.hom.app (E.inverse.obj X)) ≫
          Functor.OplaxMonoidal.δ E.functor τ.obj (G.equiv.functor.obj (E.inverse.obj X)))
    rw [Category.assoc, Category.assoc]
    slice_lhs 3 4 => rw [Functor.OplaxMonoidal.δ_natural_left]
    slice_lhs 2 3 => rw [← E.functor.map_comp, Γ.comm (E.inverse.obj X), E.functor.map_comp]
    rw [Category.assoc, ← Functor.LaxMonoidal.μ_natural_right_assoc]

omit [MonoidalPreadditive C₁] [MonoidalLinear k C₁] [MonoidalPreadditive C₂]
  [MonoidalLinear k C₂] in
@[simp]
theorem transportModification_hom_hom {F G : LinearMonoidalAutoequiv k C₁}
    {σ τ : LinearPseudonaturalIso F G} (Γ : InvertibleModification σ τ) :
    (transportModification E Γ).hom.hom = E.functor.map Γ.hom.hom := rfl

/-- Canonical monoidal pseudonatural isomorphism comparing
`transportAutoequiv E (.id k C₁)` with `.id k C₂`. -/
def transportIdIso :
    LinearPseudonaturalIso (transportAutoequiv E (LinearMonoidalAutoequiv.id k C₁))
      (LinearMonoidalAutoequiv.id k C₂) :=
  let _ : E.inverse.Monoidal := E.inverseMonoidal
  let e :
      (transportAutoequiv E (LinearMonoidalAutoequiv.id k C₁)).equiv.functor ≅
        (LinearMonoidalAutoequiv.id k C₂).equiv.functor :=
    E.counitIso
  have _ : NatTrans.IsMonoidal e.hom :=
    ⟨by
      change Functor.LaxMonoidal.ε (E.inverse ⋙ 𝟭 C₁ ⋙ E.functor) ≫ E.counitIso.hom.app (𝟙_ C₂) =
        Functor.LaxMonoidal.ε (𝟭 C₂)
      rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.id_ε,
        E.functor.map_id, Category.comp_id, Functor.LaxMonoidal.id_ε, Category.assoc]
      dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map]
      rw [E.functor_map_ε_inverse_comp_counitIso_hom_app, Functor.Monoidal.ε_η],
     fun X Y ↦ by
      change Functor.LaxMonoidal.μ (E.inverse ⋙ 𝟭 C₁ ⋙ E.functor) X Y ≫
          E.counitIso.hom.app (X ⊗ Y) =
        (E.counitIso.hom.app X ⊗ₘ E.counitIso.hom.app Y) ≫ Functor.LaxMonoidal.μ (𝟭 C₂) X Y
      rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.id_μ,
        E.functor.map_id, Category.comp_id, Functor.LaxMonoidal.id_μ, Category.assoc]
      dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map]
      rw [E.functor_map_μ_inverse_comp_counitIso_hom_app_tensor, Functor.Monoidal.μ_δ_assoc,
        Category.comp_id]⟩
  LinearPseudonaturalIso.ofMonoidalNatIso e

omit [MonoidalPreadditive C₁] [MonoidalLinear k C₁] [MonoidalPreadditive C₂]
  [MonoidalLinear k C₂] in
@[simp]
theorem transportIdIso_obj :
    (transportIdIso (k := k) (C₁ := C₁) (C₂ := C₂) E).obj = 𝟙_ C₂ := rfl

omit [MonoidalPreadditive C₁] [MonoidalLinear k C₁] [MonoidalPreadditive C₂]
  [MonoidalLinear k C₂] in
@[simp]
theorem transportIdIso_iso_hom_app (X : C₂) :
    (transportIdIso (k := k) (C₁ := C₁) (C₂ := C₂) E).iso.hom.app X =
      (ρ_ _).hom ≫ E.counitIso.hom.app X ≫ (λ_ X).inv := rfl

/-- Underlying natural isomorphism for `transportCompIso`. -/
def transportCompNatIso (F G : LinearMonoidalAutoequiv k C₁) :
    ((transportAutoequiv E F).comp (transportAutoequiv E G)).equiv.functor ≅
      (transportAutoequiv E (F.comp G)).equiv.functor :=
  NatIso.ofComponents
    (fun X ↦ E.functor.mapIso (F.equiv.functor.mapIso
      (E.unitIso.symm.app (G.equiv.functor.obj (E.inverse.obj X)))))
    (fun {X Y} f ↦ by
      dsimp only [LinearMonoidalAutoequiv.comp_functor_obj,
        LinearMonoidalAutoequiv.comp_functor_map, transportAutoequiv_obj, transportAutoequiv_map,
        Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom]
      have hnat := E.unitIso.inv.naturality (G.equiv.functor.map (E.inverse.map f))
      dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat
      rw [← E.functor.map_comp, ← F.equiv.functor.map_comp, hnat,
        F.equiv.functor.map_comp, E.functor.map_comp])

omit [MonoidalPreadditive C₁] [MonoidalLinear k C₁] [MonoidalPreadditive C₂]
  [MonoidalLinear k C₂] in
lemma isMonoidal_transportCompNatIso (F G : LinearMonoidalAutoequiv k C₁) :
    let : E.inverse.Monoidal := E.inverseMonoidal
    NatTrans.IsMonoidal (transportCompNatIso E F G).hom := by
  let : E.inverse.Monoidal := E.inverseMonoidal
  have hεinv :
      Functor.LaxMonoidal.ε E.inverse ≫ E.inverse.map (Functor.LaxMonoidal.ε E.functor) ≫
        E.unitIso.inv.app (𝟙_ C₁) = 𝟙 (𝟙_ C₁) := by
    rw [← Category.assoc, E.ε_comp_map_ε]
    exact Iso.hom_inv_id_app E.unitIso (𝟙_ C₁)
  have hμinv (X Y : C₁) :
      Functor.LaxMonoidal.μ E.inverse (E.functor.obj X) (E.functor.obj Y) ≫
          E.inverse.map (Functor.LaxMonoidal.μ E.functor X Y) ≫
          E.unitIso.inv.app (X ⊗ Y) =
        E.unitIso.inv.app X ⊗ₘ E.unitIso.inv.app Y := by
    rw [← cancel_epi (E.unitIso.hom.app X ⊗ₘ E.unitIso.hom.app Y), ← Category.assoc]
    have h0 := E.unitIso_hom_app_tensor_comp_inverse_map_δ_functor X Y
    slice_lhs 1 2 => rw [← h0]
    rw [Category.assoc]
    slice_lhs 2 3 => rw [← E.inverse.map_comp, Functor.Monoidal.δ_μ]
    rw [E.inverse.map_id]
    erw [Category.id_comp, Iso.hom_inv_id_app]
    exact Eq.symm (by rw [tensorHom_comp_tensorHom]; simp)
  refine ⟨?_, fun X Y ↦ ?_⟩
  · change Functor.LaxMonoidal.ε ((E.inverse ⋙ G.equiv.functor ⋙ E.functor) ⋙
        (E.inverse ⋙ F.equiv.functor ⋙ E.functor)) ≫
        E.functor.map (F.equiv.functor.map (E.unitIso.inv.app (G.equiv.functor.obj
          (E.inverse.obj (𝟙_ C₂))))) =
      Functor.LaxMonoidal.ε (E.inverse ⋙ (G.equiv.functor ⋙ F.equiv.functor) ⋙ E.functor)
    rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε,
      Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε,
      Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε]
    dsimp only [Functor.comp_obj, Functor.comp_map]
    simp only [Functor.map_comp, Category.assoc]
    have hnat1 := E.unitIso.inv.naturality (G.equiv.functor.map (Functor.LaxMonoidal.ε E.inverse))
    have hnat2 := E.unitIso.inv.naturality (Functor.LaxMonoidal.ε G.equiv.functor)
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat1 hnat2
    slice_lhs 6 7 =>
      rw [← E.functor.map_comp, ← F.equiv.functor.map_comp, hnat1, F.equiv.functor.map_comp,
        E.functor.map_comp]
    slice_lhs 5 6 =>
      rw [← E.functor.map_comp, ← F.equiv.functor.map_comp, hnat2, F.equiv.functor.map_comp,
        E.functor.map_comp]
    have hc :
        E.functor.map (F.equiv.functor.map (Functor.LaxMonoidal.ε E.inverse)) ≫
          E.functor.map (F.equiv.functor.map (E.inverse.map (Functor.LaxMonoidal.ε E.functor))) ≫
          E.functor.map (F.equiv.functor.map (E.unitIso.inv.app (𝟙_ C₁))) =
        𝟙 _ := by
      rw [← E.functor.map_comp, ← E.functor.map_comp, ← F.equiv.functor.map_comp,
        ← F.equiv.functor.map_comp, hεinv, F.equiv.functor.map_id, E.functor.map_id]
    slice_lhs 3 5 => exact hc
    rw [Category.id_comp]
  · change Functor.LaxMonoidal.μ ((E.inverse ⋙ G.equiv.functor ⋙ E.functor) ⋙
        (E.inverse ⋙ F.equiv.functor ⋙ E.functor)) X Y ≫
        E.functor.map (F.equiv.functor.map (E.unitIso.inv.app (G.equiv.functor.obj
          (E.inverse.obj (X ⊗ Y))))) =
      (E.functor.map (F.equiv.functor.map (E.unitIso.inv.app (G.equiv.functor.obj
          (E.inverse.obj X)))) ⊗ₘ
        E.functor.map (F.equiv.functor.map (E.unitIso.inv.app (G.equiv.functor.obj
          (E.inverse.obj Y))))) ≫
        Functor.LaxMonoidal.μ (E.inverse ⋙ (G.equiv.functor ⋙ F.equiv.functor) ⋙ E.functor) X Y
    rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ,
      Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ,
      Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
    dsimp only [Functor.comp_obj, Functor.comp_map]
    simp only [Functor.map_comp, Category.assoc]
    have hnat1 :=
      E.unitIso.inv.naturality (G.equiv.functor.map (Functor.LaxMonoidal.μ E.inverse X Y))
    have hnat2 := E.unitIso.inv.naturality
      (Functor.LaxMonoidal.μ G.equiv.functor (E.inverse.obj X) (E.inverse.obj Y))
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat1 hnat2
    slice_lhs 6 7 =>
      rw [← E.functor.map_comp, ← F.equiv.functor.map_comp, hnat1, F.equiv.functor.map_comp,
        E.functor.map_comp]
    slice_lhs 5 6 =>
      rw [← E.functor.map_comp, ← F.equiv.functor.map_comp, hnat2, F.equiv.functor.map_comp,
        E.functor.map_comp]
    have hcm :
        E.functor.map (F.equiv.functor.map (Functor.LaxMonoidal.μ E.inverse
            (E.functor.obj (G.equiv.functor.obj (E.inverse.obj X)))
            (E.functor.obj (G.equiv.functor.obj (E.inverse.obj Y))))) ≫
          E.functor.map (F.equiv.functor.map (E.inverse.map (Functor.LaxMonoidal.μ E.functor
            (G.equiv.functor.obj (E.inverse.obj X)) (G.equiv.functor.obj (E.inverse.obj Y))))) ≫
          E.functor.map (F.equiv.functor.map (E.unitIso.inv.app
            (G.equiv.functor.obj (E.inverse.obj X) ⊗ G.equiv.functor.obj (E.inverse.obj Y)))) =
        E.functor.map (F.equiv.functor.map (E.unitIso.inv.app
            (G.equiv.functor.obj (E.inverse.obj X)) ⊗ₘ
          E.unitIso.inv.app (G.equiv.functor.obj (E.inverse.obj Y)))) := by
      rw [← E.functor.map_comp, ← E.functor.map_comp, ← F.equiv.functor.map_comp,
        ← F.equiv.functor.map_comp, hμinv]
    slice_lhs 3 5 => exact hcm
    simp only [Category.assoc]
    slice_lhs 2 3 =>
      rw [← E.functor.map_comp, ← Functor.LaxMonoidal.μ_natural, E.functor.map_comp]
    rw [Category.assoc]
    slice_lhs 1 2 => rw [← Functor.LaxMonoidal.μ_natural]
    simp only [Category.assoc]
    rfl

/-- Canonical monoidal pseudonatural isomorphism comparing
`(transportAutoequiv E F).comp (transportAutoequiv E G)` with `transportAutoequiv E (F.comp G)`. -/
def transportCompIso (F G : LinearMonoidalAutoequiv k C₁) :
    LinearPseudonaturalIso ((transportAutoequiv E F).comp (transportAutoequiv E G))
      (transportAutoequiv E (F.comp G)) :=
  let _ : E.inverse.Monoidal := E.inverseMonoidal
  have _ : NatTrans.IsMonoidal (transportCompNatIso E F G).hom :=
    isMonoidal_transportCompNatIso E F G
  LinearPseudonaturalIso.ofMonoidalNatIso (transportCompNatIso E F G)

omit [MonoidalPreadditive C₁] [MonoidalLinear k C₁] [MonoidalPreadditive C₂]
  [MonoidalLinear k C₂] in
@[simp]
theorem transportCompIso_obj (F G : LinearMonoidalAutoequiv k C₁) :
    (transportCompIso E F G).obj = 𝟙_ C₂ := rfl

omit [MonoidalPreadditive C₁] [MonoidalLinear k C₁] [MonoidalPreadditive C₂]
  [MonoidalLinear k C₂] in
@[simp]
theorem transportCompIso_iso_hom_app (F G : LinearMonoidalAutoequiv k C₁) (X : C₂) :
    (transportCompIso E F G).iso.hom.app X =
      (ρ_ _).hom ≫
        E.functor.map (F.equiv.functor.map
          (E.unitIso.inv.app (G.equiv.functor.obj (E.inverse.obj X)))) ≫
        (λ_ _).inv := rfl

/-- Precompose a `LinearPseudonaturalIso G H` with a monoidal natural isomorphism
`m : F.equiv.functor ≅ G.equiv.functor`, preserving the representing object `σ.obj`. -/
def composeMonoidalNatIso {F G H : LinearMonoidalAutoequiv k C₂}
    (m : F.equiv.functor ≅ G.equiv.functor) [NatTrans.IsMonoidal m.hom]
    (σ : LinearPseudonaturalIso G H) : LinearPseudonaturalIso F H where
  obj := σ.obj
  invObj := σ.invObj
  leftInv := σ.leftInv
  rightInv := σ.rightInv
  iso := NatIso.ofComponents
    (fun X ↦ whiskerRightIso (m.app X) σ.obj ≪≫ σ.iso.app X)
    (fun {X Y} f ↦ by
      change (F.equiv.functor.map f ▷ σ.obj) ≫ (m.hom.app Y ▷ σ.obj) ≫ σ.iso.hom.app Y =
        ((m.hom.app X ▷ σ.obj) ≫ σ.iso.hom.app X) ≫ (σ.obj ◁ H.equiv.functor.map f)
      rw [← comp_whiskerRight_assoc, m.hom.naturality f, comp_whiskerRight_assoc,
        Category.assoc]
      congr 1
      exact σ.iso.hom.naturality f)
  tensor_compat X Y := by
    change (Functor.LaxMonoidal.μ F.equiv.functor X Y ▷ σ.obj) ≫
        ((m.hom.app (X ⊗ Y) ▷ σ.obj) ≫ σ.iso.hom.app (X ⊗ Y)) =
      (α_ (F.equiv.functor.obj X) (F.equiv.functor.obj Y) σ.obj).hom ≫
        F.equiv.functor.obj X ◁ ((m.hom.app Y ▷ σ.obj) ≫ σ.iso.hom.app Y) ≫
        (α_ (F.equiv.functor.obj X) σ.obj (H.equiv.functor.obj Y)).inv ≫
        ((m.hom.app X ▷ σ.obj) ≫ σ.iso.hom.app X) ▷ H.equiv.functor.obj Y ≫
        (α_ σ.obj (H.equiv.functor.obj X) (H.equiv.functor.obj Y)).hom ≫
        σ.obj ◁ Functor.LaxMonoidal.μ H.equiv.functor X Y
    rw [← Category.assoc, ← comp_whiskerRight, NatTrans.IsMonoidal.tensor (τ := m.hom),
      comp_whiskerRight, Category.assoc, σ.tensor_compat X Y]
    rw [tensorHom_def', comp_whiskerRight_assoc]
    have h1 : (m.hom.app X ▷ G.equiv.functor.obj Y) ▷ σ.obj ≫
        (α_ (G.equiv.functor.obj X) (G.equiv.functor.obj Y) σ.obj).hom =
        (α_ (F.equiv.functor.obj X) (G.equiv.functor.obj Y) σ.obj).hom ≫
        m.hom.app X ▷ (G.equiv.functor.obj Y ⊗ σ.obj) :=
      associator_naturality_left (m.hom.app X) (G.equiv.functor.obj Y) σ.obj
    have h2 : (F.equiv.functor.obj X ◁ m.hom.app Y) ▷ σ.obj ≫
        (α_ (F.equiv.functor.obj X) (G.equiv.functor.obj Y) σ.obj).hom =
        (α_ (F.equiv.functor.obj X) (F.equiv.functor.obj Y) σ.obj).hom ≫
        F.equiv.functor.obj X ◁ (m.hom.app Y ▷ σ.obj) :=
      associator_naturality_middle (F.equiv.functor.obj X) (m.hom.app Y) σ.obj
    have h3 : m.hom.app X ▷ (G.equiv.functor.obj Y ⊗ σ.obj) ≫
        G.equiv.functor.obj X ◁ σ.iso.hom.app Y =
        F.equiv.functor.obj X ◁ σ.iso.hom.app Y ≫ m.hom.app X ▷ (σ.obj ⊗ H.equiv.functor.obj Y) :=
      (whisker_exchange (m.hom.app X) (σ.iso.hom.app Y)).symm
    have h4 : (α_ (F.equiv.functor.obj X) σ.obj (H.equiv.functor.obj Y)).inv ≫
        (m.hom.app X ▷ σ.obj) ▷ H.equiv.functor.obj Y =
        m.hom.app X ▷ (σ.obj ⊗ H.equiv.functor.obj Y) ≫
        (α_ (G.equiv.functor.obj X) σ.obj (H.equiv.functor.obj Y)).inv :=
      (associator_inv_naturality_left (m.hom.app X) σ.obj (H.equiv.functor.obj Y)).symm
    slice_lhs 2 3 => rw [h1]
    slice_lhs 1 2 => rw [h2]
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    slice_lhs 3 4 => rw [h3]
    slice_lhs 4 5 => rw [← h4]
    simp only [Category.assoc]
  unit_compat := by
    change Functor.LaxMonoidal.ε F.equiv.functor ▷ σ.obj ≫
        ((m.hom.app (𝟙_ C₂) ▷ σ.obj) ≫ σ.iso.hom.app (𝟙_ C₂)) ≫
        σ.obj ◁ Functor.OplaxMonoidal.η H.equiv.functor =
      (λ_ σ.obj).hom ≫ (ρ_ σ.obj).inv
    have hunit :
        (Functor.LaxMonoidal.ε F.equiv.functor ▷ σ.obj) ≫ (m.hom.app (𝟙_ C₂) ▷ σ.obj) =
          Functor.LaxMonoidal.ε G.equiv.functor ▷ σ.obj := by
      rw [← comp_whiskerRight, NatTrans.IsMonoidal.unit (τ := m.hom)]
    slice_lhs 1 2 => exact hunit
    rw [Category.assoc]
    exact σ.unit_compat

omit [MonoidalPreadditive C₁] [MonoidalLinear k C₁] [MonoidalPreadditive C₂]
  [MonoidalLinear k C₂] in
@[simp]
theorem composeMonoidalNatIso_obj {F G H : LinearMonoidalAutoequiv k C₂}
    (m : F.equiv.functor ≅ G.equiv.functor) [NatTrans.IsMonoidal m.hom]
    (σ : LinearPseudonaturalIso G H) :
    (composeMonoidalNatIso m σ).obj = σ.obj := rfl

omit [MonoidalPreadditive C₁] [MonoidalLinear k C₁] [MonoidalPreadditive C₂]
  [MonoidalLinear k C₂] in
@[simp]
theorem composeMonoidalNatIso_iso_hom_app {F G H : LinearMonoidalAutoequiv k C₂}
    (m : F.equiv.functor ≅ G.equiv.functor) [NatTrans.IsMonoidal m.hom]
    (σ : LinearPseudonaturalIso G H) (X : C₂) :
    (composeMonoidalNatIso m σ).iso.hom.app X =
      (m.hom.app X ▷ σ.obj) ≫ σ.iso.hom.app X := rfl

/-- Transported composition 2-cell `(E⁻¹ F E) ∘ (E⁻¹ G E) ⇒ E⁻¹ (F ∘ G) E` with representing
object `E.functor.obj (α.comp q r).obj`. -/
def transportedComp {π : NormalizedFourCocycle Q k} (α : AnomalousAction k Q C₁ π)
    (q r : Q) :
    LinearPseudonaturalIso ((transportAutoequiv E (α.act q)).comp (transportAutoequiv E (α.act r)))
      (transportAutoequiv E (α.act (q * r))) :=
  let _ : E.inverse.Monoidal := E.inverseMonoidal
  have _ : NatTrans.IsMonoidal (transportCompNatIso E (α.act q) (α.act r)).hom :=
    isMonoidal_transportCompNatIso E (α.act q) (α.act r)
  composeMonoidalNatIso (transportCompNatIso E (α.act q) (α.act r))
    (transportPseudonatural E (α.comp q r))

omit [MonoidalPreadditive C₁] [MonoidalLinear k C₁] [MonoidalPreadditive C₂]
  [MonoidalLinear k C₂] in
@[simp]
theorem transportedComp_obj {π : NormalizedFourCocycle Q k} (α : AnomalousAction k Q C₁ π)
    (q r : Q) :
    (transportedComp E α q r).obj = E.functor.obj (α.comp q r).obj := rfl

omit [MonoidalPreadditive C₁] [MonoidalLinear k C₁] [MonoidalPreadditive C₂]
  [MonoidalLinear k C₂] in
@[simp]
theorem transportedComp_iso_hom_app {π : NormalizedFourCocycle Q k} (α : AnomalousAction k Q C₁ π)
    (q r : Q) (X : C₂) :
    (transportedComp E α q r).iso.hom.app X =
      ((transportCompNatIso E (α.act q) (α.act r)).hom.app X ▷
        E.functor.obj (α.comp q r).obj) ≫
        Functor.LaxMonoidal.μ E.functor
          ((α.act q).equiv.functor.obj ((α.act r).equiv.functor.obj (E.inverse.obj X)))
          (α.comp q r).obj ≫
        E.functor.map ((α.comp q r).iso.hom.app (E.inverse.obj X)) ≫
        Functor.OplaxMonoidal.δ E.functor (α.comp q r).obj
          ((α.act (q * r)).equiv.functor.obj (E.inverse.obj X)) :=
  rfl

end MonoidalEquivTransport

end Papers.arxiv_2505_01826
