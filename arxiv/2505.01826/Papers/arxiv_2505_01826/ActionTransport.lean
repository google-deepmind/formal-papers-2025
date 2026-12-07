module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Noah Lanier, "Anomalous Actions of Groups on Tensor Categories", arXiv:2505.01826v2 (2025),
https://arxiv.org/abs/2505.01826. Original paper copyright (c) 2025 Noah Lanier, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2505_01826.KerTransport

import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Transporting `AnomalousAction` Data Across a Linear Monoidal Equivalence

Develops canonical intertwining isomorphisms and `Functor.Monoidal` coherence lemmas used to
transport `AnomalousAction k Q C₁ π` along any `k`-linear strong monoidal equivalence
`E : C₁ ≌ C₂`.

## Main declarations

* `transportActIso`, `transportActCompIso`: canonical naturality isomorphisms intertwining
  `transportAutoequiv E F` with `E.functor`.
* `transportedComp_iso_hom_app_map_obj`: reduction of `(transportedComp E α q r).iso.hom.app` at
  `E.functor.obj W` to `E.functor.map ((α.comp q r).iso.hom.app W)`.
* `transportAutoequiv_act_whiskerLeft_comp`, `transportCompNatIso_pentagon`,
  `transport_whiskerLeft_comp_iso_hom`: monoidal and pentagon coherence lemmas for transported
  compositions and left-whiskerings.
* `monoidal_assoc_inv_whiskerRight`, `monoidal_δ_whiskerLeft_comp_assoc_inv`,
  `monoidal_δ_whiskerRight_comp_assoc_hom`, `monoidal_δ_whiskerRight_whiskerLeft_map`:
  `Functor.Monoidal` associator-sandwich cancellation identities.

## Source correspondence

* `Anomalous_Actions_of_Groups_on_Tensor_Categories.tex`
  (`arXiv:2505.01826v2`): Section 4.1 (`K \cong F_m`) and Section 4.2 (`ker(ρ) \cong \Z/n\Z`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

universe w uQ u₁ u₂ v₁ v₂

namespace Papers.arxiv_2505_01826

open CategoryTheory CategoryTheory.MonoidalCategory

section ActionTransport

variable {k : Type w} [CommRing k] {Q : Type uQ} [Group Q]
  {C₁ : Type u₁} [Category.{v₁} C₁] [Preadditive C₁] [Linear k C₁] [MonoidalCategory C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Preadditive C₂] [Linear k C₂] [MonoidalCategory C₂]
  (E : C₁ ≌ C₂) [E.functor.Additive] [E.functor.Linear k] [E.functor.Monoidal]

/-- Canonical isomorphism `(transportAutoequiv E F).equiv.functor.obj (E.functor.obj Z) ≅
E.functor.obj (F.equiv.functor.obj Z)` induced by `E.unitIso.symm`. -/
def transportActIso (F : LinearMonoidalAutoequiv k C₁) (Z : C₁) :
    (transportAutoequiv E F).equiv.functor.obj (E.functor.obj Z) ≅
      E.functor.obj (F.equiv.functor.obj Z) :=
  E.functor.mapIso (F.equiv.functor.mapIso (E.unitIso.symm.app Z))

@[simp]
theorem transportActIso_hom (F : LinearMonoidalAutoequiv k C₁) (Z : C₁) :
    (transportActIso E F Z).hom = E.functor.map (F.equiv.functor.map (E.unitIso.inv.app Z)) :=
  rfl

@[simp]
theorem transportActIso_inv (F : LinearMonoidalAutoequiv k C₁) (Z : C₁) :
    (transportActIso E F Z).inv = E.functor.map (F.equiv.functor.map (E.unitIso.hom.app Z)) :=
  rfl

/-- Naturality of `transportActIso` along `E.functor.map f`. -/
theorem transportActIso_hom_naturality (F : LinearMonoidalAutoequiv k C₁) {Z₁ Z₂ : C₁}
    (f : Z₁ ⟶ Z₂) :
    (transportAutoequiv E F).equiv.functor.map (E.functor.map f) ≫ (transportActIso E F Z₂).hom =
      (transportActIso E F Z₁).hom ≫ E.functor.map (F.equiv.functor.map f) := by
  have hnat := E.unitIso.inv.naturality f
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat
  change E.functor.map (F.equiv.functor.map (E.inverse.map (E.functor.map f))) ≫
      E.functor.map (F.equiv.functor.map (E.unitIso.inv.app Z₂)) =
    E.functor.map (F.equiv.functor.map (E.unitIso.inv.app Z₁)) ≫
      E.functor.map (F.equiv.functor.map f)
  rw [← E.functor.map_comp, ← E.functor.map_comp, ← F.equiv.functor.map_comp,
    ← F.equiv.functor.map_comp, hnat]

/-- Inverse naturality of `transportActIso` along `E.functor.map f`. -/
theorem transportActIso_inv_naturality (F : LinearMonoidalAutoequiv k C₁) {Z₁ Z₂ : C₁}
    (f : Z₁ ⟶ Z₂) :
    (transportActIso E F Z₁).inv ≫ (transportAutoequiv E F).equiv.functor.map (E.functor.map f) =
      E.functor.map (F.equiv.functor.map f) ≫ (transportActIso E F Z₂).inv := by
  have hnat := E.unitIso.hom.naturality f
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat
  change E.functor.map (F.equiv.functor.map (E.unitIso.hom.app Z₁)) ≫
      E.functor.map (F.equiv.functor.map (E.inverse.map (E.functor.map f))) =
    E.functor.map (F.equiv.functor.map f) ≫
      E.functor.map (F.equiv.functor.map (E.unitIso.hom.app Z₂))
  rw [← E.functor.map_comp, ← E.functor.map_comp, ← F.equiv.functor.map_comp,
    ← F.equiv.functor.map_comp, hnat]

/-- Canonical isomorphism `(transportAutoequiv E F) ((transportAutoequiv E G) (E Z)) ≅
E (F (G Z))`. -/
def transportActCompIso (F G : LinearMonoidalAutoequiv k C₁) (Z : C₁) :
    (transportAutoequiv E F).equiv.functor.obj
        ((transportAutoequiv E G).equiv.functor.obj (E.functor.obj Z)) ≅
      E.functor.obj (F.equiv.functor.obj (G.equiv.functor.obj Z)) :=
  (transportAutoequiv E F).equiv.functor.mapIso (transportActIso E G Z) ≪≫
    transportActIso E F (G.equiv.functor.obj Z)

/-- Factor `(transportActCompIso E F G Z).hom` through `(transportCompNatIso E F G).hom`. -/
theorem transportActCompIso_hom_eq (F G : LinearMonoidalAutoequiv k C₁) (Z : C₁) :
    (transportActCompIso E F G Z).hom =
      (transportCompNatIso E F G).hom.app (E.functor.obj Z) ≫
        E.functor.map (F.equiv.functor.map (G.equiv.functor.map (E.unitIso.inv.app Z))) := by
  have hnat := E.unitIso.inv.naturality (G.equiv.functor.map (E.unitIso.inv.app Z))
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat
  change E.functor.map (F.equiv.functor.map (E.inverse.map (E.functor.map
        (G.equiv.functor.map (E.unitIso.inv.app Z))))) ≫
      E.functor.map (F.equiv.functor.map (E.unitIso.inv.app (G.equiv.functor.obj Z))) =
    E.functor.map (F.equiv.functor.map (E.unitIso.inv.app (G.equiv.functor.obj
        (E.inverse.obj (E.functor.obj Z))))) ≫
      E.functor.map (F.equiv.functor.map (G.equiv.functor.map (E.unitIso.inv.app Z)))
  rw [← E.functor.map_comp, ← E.functor.map_comp, ← F.equiv.functor.map_comp,
    ← F.equiv.functor.map_comp, hnat]

/-- Compatibility of `eqToHom` along an equality of autoequivalences with `transportAutoequiv`. -/
theorem eqToHom_transportAutoequiv {F G : LinearMonoidalAutoequiv k C₁} (h : F = G) (X : C₂) :
    eqToHom (congrArg (fun H ↦ (transportAutoequiv E H).equiv.functor.obj X) h) =
      E.functor.map (eqToHom (congrArg (fun H ↦ H.equiv.functor.obj (E.inverse.obj X)) h)) := by
  subst h; simp only [eqToHom_refl, E.functor.map_id]; rfl

/-- Intertwine the lax monoidal structure maps `μ` of `transportAutoequiv E F` and `F` via
`transportActIso E F`. -/
theorem transportAutoequiv_μ_comp_map_μ (F : LinearMonoidalAutoequiv k C₁) (A B : C₁) :
    let : E.inverse.Monoidal := E.inverseMonoidal
    Functor.LaxMonoidal.μ (transportAutoequiv E F).equiv.functor (E.functor.obj A)
          (E.functor.obj B) ≫
        (transportAutoequiv E F).equiv.functor.map (Functor.LaxMonoidal.μ E.functor A B) =
      ((transportActIso E F A).hom ⊗ₘ (transportActIso E F B).hom) ≫
        Functor.LaxMonoidal.μ E.functor (F.equiv.functor.obj A) (F.equiv.functor.obj B) ≫
        E.functor.map (Functor.LaxMonoidal.μ F.equiv.functor A B) ≫
        (transportActIso E F (A ⊗ B)).inv := by
  dsimp only
  let : E.inverse.Monoidal := E.inverseMonoidal
  have hμinv :
      Functor.LaxMonoidal.μ E.inverse (E.functor.obj A) (E.functor.obj B) ≫
          E.inverse.map (Functor.LaxMonoidal.μ E.functor A B) =
        (E.unitIso.inv.app A ⊗ₘ E.unitIso.inv.app B) ≫ E.unitIso.hom.app (A ⊗ B) := by
    rw [← cancel_epi (E.unitIso.hom.app A ⊗ₘ E.unitIso.hom.app B), ← Category.assoc]
    have h0 := E.unitIso_hom_app_tensor_comp_inverse_map_δ_functor A B
    slice_lhs 1 2 => rw [← h0]
    rw [Category.assoc]
    slice_lhs 2 3 => rw [← E.inverse.map_comp, Functor.Monoidal.δ_μ]
    rw [E.inverse.map_id]
    have hlhs :
        E.unitIso.hom.app (A ⊗ B) ≫ 𝟙 ((E.functor ⋙ E.inverse).obj (A ⊗ B)) =
          E.unitIso.hom.app (A ⊗ B) := Category.comp_id _
    have hcomp :
        (E.unitIso.hom.app A ⊗ₘ E.unitIso.hom.app B) ≫
            (E.unitIso.inv.app A ⊗ₘ E.unitIso.inv.app B) =
          𝟙 ((𝟭 C₁).obj A ⊗ (𝟭 C₁).obj B) :=
      Eq.symm (by rw [tensorHom_comp_tensorHom]; simp)
    have hrhs :
        (E.unitIso.hom.app A ⊗ₘ E.unitIso.hom.app B) ≫
            (E.unitIso.inv.app A ⊗ₘ E.unitIso.inv.app B) ≫ E.unitIso.hom.app (A ⊗ B) =
          E.unitIso.hom.app (A ⊗ B) := by
      rw [← Category.assoc, hcomp]
      exact Category.id_comp _
    exact hlhs.trans hrhs.symm
  have hsub :
      E.functor.map (F.equiv.functor.map (Functor.LaxMonoidal.μ E.inverse (E.functor.obj A)
          (E.functor.obj B))) ≫
        E.functor.map (F.equiv.functor.map (E.inverse.map (Functor.LaxMonoidal.μ E.functor A B))) =
      E.functor.map (F.equiv.functor.map (E.unitIso.inv.app A ⊗ₘ E.unitIso.inv.app B)) ≫
        E.functor.map (F.equiv.functor.map (E.unitIso.hom.app (A ⊗ B))) := by
    rw [← E.functor.map_comp, ← E.functor.map_comp, ← F.equiv.functor.map_comp,
      ← F.equiv.functor.map_comp, hμinv]
  have hnatF :
      Functor.LaxMonoidal.μ F.equiv.functor
          (E.inverse.obj (E.functor.obj A)) (E.inverse.obj (E.functor.obj B)) ≫
          F.equiv.functor.map (E.unitIso.inv.app A ⊗ₘ E.unitIso.inv.app B) =
        (F.equiv.functor.map (E.unitIso.inv.app A) ⊗ₘ
            F.equiv.functor.map (E.unitIso.inv.app B)) ≫
          Functor.LaxMonoidal.μ F.equiv.functor A B := by
    simp [Functor.comp_obj, Functor.id_obj]
  have hnatE :
      Functor.LaxMonoidal.μ E.functor
          (F.equiv.functor.obj (E.inverse.obj (E.functor.obj A)))
          (F.equiv.functor.obj (E.inverse.obj (E.functor.obj B))) ≫
          E.functor.map (F.equiv.functor.map (E.unitIso.inv.app A) ⊗ₘ
            F.equiv.functor.map (E.unitIso.inv.app B)) =
        (E.functor.map (F.equiv.functor.map (E.unitIso.inv.app A)) ⊗ₘ
            E.functor.map (F.equiv.functor.map (E.unitIso.inv.app B))) ≫
          Functor.LaxMonoidal.μ E.functor (F.equiv.functor.obj A) (F.equiv.functor.obj B) := by
    simp [Functor.comp_obj, Functor.id_obj]
  have hnatF' :
      E.functor.map (Functor.LaxMonoidal.μ F.equiv.functor
          (E.inverse.obj (E.functor.obj A)) (E.inverse.obj (E.functor.obj B))) ≫
          E.functor.map (F.equiv.functor.map (E.unitIso.inv.app A ⊗ₘ E.unitIso.inv.app B)) =
        E.functor.map (F.equiv.functor.map (E.unitIso.inv.app A) ⊗ₘ
            F.equiv.functor.map (E.unitIso.inv.app B)) ≫
          E.functor.map (Functor.LaxMonoidal.μ F.equiv.functor A B) := by
    rw [← E.functor.map_comp, ← E.functor.map_comp, hnatF]
  change (Functor.LaxMonoidal.μ (E.inverse ⋙ F.equiv.functor ⋙ E.functor)
      (E.functor.obj A) (E.functor.obj B)) ≫
      E.functor.map (F.equiv.functor.map (E.inverse.map (Functor.LaxMonoidal.μ E.functor A B))) =
    (E.functor.map (F.equiv.functor.map (E.unitIso.inv.app A)) ⊗ₘ
        E.functor.map (F.equiv.functor.map (E.unitIso.inv.app B))) ≫
      Functor.LaxMonoidal.μ E.functor (F.equiv.functor.obj A) (F.equiv.functor.obj B) ≫
      E.functor.map (Functor.LaxMonoidal.μ F.equiv.functor A B) ≫
      E.functor.map (F.equiv.functor.map (E.unitIso.hom.app (A ⊗ B)))
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
  dsimp only [Functor.comp_obj, Functor.comp_map]
  rw [Category.assoc, Category.assoc]
  slice_lhs 3 4 => rw [hsub]
  slice_lhs 2 3 => rw [hnatF']
  rw [← Category.assoc, ← Category.assoc]
  slice_lhs 1 2 => rw [hnatE]
  simp only [Category.assoc]

/-- Intertwine the oplax monoidal structure maps `δ` of `transportAutoequiv E F` and `F` via
`transportActIso E F`. -/
theorem transportAutoequiv_map_δ_comp_δ (F : LinearMonoidalAutoequiv k C₁) (A B : C₁) :
    let : E.inverse.Monoidal := E.inverseMonoidal
    (transportActIso E F (A ⊗ B)).inv ≫
        (transportAutoequiv E F).equiv.functor.map (Functor.OplaxMonoidal.δ E.functor A B) ≫
        Functor.OplaxMonoidal.δ (transportAutoequiv E F).equiv.functor (E.functor.obj A)
          (E.functor.obj B) =
      E.functor.map (Functor.OplaxMonoidal.δ F.equiv.functor A B) ≫
        Functor.OplaxMonoidal.δ E.functor (F.equiv.functor.obj A) (F.equiv.functor.obj B) ≫
        ((transportActIso E F A).inv ⊗ₘ (transportActIso E F B).inv) := by
  dsimp only
  let : E.inverse.Monoidal := E.inverseMonoidal
  have hδinv :
      E.unitIso.hom.app (A ⊗ B) ≫ E.inverse.map (Functor.OplaxMonoidal.δ E.functor A B) ≫
          Functor.OplaxMonoidal.δ E.inverse (E.functor.obj A) (E.functor.obj B) =
        E.unitIso.hom.app A ⊗ₘ E.unitIso.hom.app B := by
    rw [← Category.assoc, E.unitIso_hom_app_tensor_comp_inverse_map_δ_functor A B, Category.assoc,
      Functor.Monoidal.μ_δ]
    change (E.unitIso.hom.app A ⊗ₘ E.unitIso.hom.app B) ≫ 𝟙 _ = _
    exact Category.comp_id _
  have hsub :
      E.functor.map (F.equiv.functor.map (E.unitIso.hom.app (A ⊗ B))) ≫
          E.functor.map (F.equiv.functor.map (E.inverse.map
            (Functor.OplaxMonoidal.δ E.functor A B))) ≫
          E.functor.map (F.equiv.functor.map (Functor.OplaxMonoidal.δ E.inverse (E.functor.obj A)
            (E.functor.obj B))) =
        E.functor.map (F.equiv.functor.map (E.unitIso.hom.app A ⊗ₘ E.unitIso.hom.app B)) := by
    rw [← E.functor.map_comp, ← E.functor.map_comp, ← F.equiv.functor.map_comp,
      ← F.equiv.functor.map_comp, ← Category.assoc, Category.assoc _ _
        (Functor.OplaxMonoidal.δ E.inverse (E.functor.obj A) (E.functor.obj B)), hδinv]
  have hnatF :
      F.equiv.functor.map (E.unitIso.hom.app A ⊗ₘ E.unitIso.hom.app B) ≫
          Functor.OplaxMonoidal.δ F.equiv.functor
            (E.inverse.obj (E.functor.obj A)) (E.inverse.obj (E.functor.obj B)) =
        Functor.OplaxMonoidal.δ F.equiv.functor A B ≫
          (F.equiv.functor.map (E.unitIso.hom.app A) ⊗ₘ
            F.equiv.functor.map (E.unitIso.hom.app B)) := by
    simp [Functor.comp_obj, Functor.id_obj]
  have hnatE :
      E.functor.map (F.equiv.functor.map (E.unitIso.hom.app A) ⊗ₘ
            F.equiv.functor.map (E.unitIso.hom.app B)) ≫
          Functor.OplaxMonoidal.δ E.functor
            (F.equiv.functor.obj (E.inverse.obj (E.functor.obj A)))
            (F.equiv.functor.obj (E.inverse.obj (E.functor.obj B))) =
        Functor.OplaxMonoidal.δ E.functor (F.equiv.functor.obj A) (F.equiv.functor.obj B) ≫
          (E.functor.map (F.equiv.functor.map (E.unitIso.hom.app A)) ⊗ₘ
            E.functor.map (F.equiv.functor.map (E.unitIso.hom.app B))) := by
    simp [Functor.comp_obj, Functor.id_obj]
  have hnatF' :
      E.functor.map (F.equiv.functor.map (E.unitIso.hom.app A ⊗ₘ E.unitIso.hom.app B)) ≫
          E.functor.map (Functor.OplaxMonoidal.δ F.equiv.functor
            (E.inverse.obj (E.functor.obj A)) (E.inverse.obj (E.functor.obj B))) =
        E.functor.map (Functor.OplaxMonoidal.δ F.equiv.functor A B) ≫
          E.functor.map (F.equiv.functor.map (E.unitIso.hom.app A) ⊗ₘ
            F.equiv.functor.map (E.unitIso.hom.app B)) := by
    rw [← E.functor.map_comp, ← E.functor.map_comp, hnatF]
  change E.functor.map (F.equiv.functor.map (E.unitIso.hom.app (A ⊗ B))) ≫
      E.functor.map (F.equiv.functor.map (E.inverse.map (Functor.OplaxMonoidal.δ E.functor A B))) ≫
      Functor.OplaxMonoidal.δ (E.inverse ⋙ F.equiv.functor ⋙ E.functor)
        (E.functor.obj A) (E.functor.obj B) =
    E.functor.map (Functor.OplaxMonoidal.δ F.equiv.functor A B) ≫
      Functor.OplaxMonoidal.δ E.functor (F.equiv.functor.obj A) (F.equiv.functor.obj B) ≫
      (E.functor.map (F.equiv.functor.map (E.unitIso.hom.app A)) ⊗ₘ
        E.functor.map (F.equiv.functor.map (E.unitIso.hom.app B)))
  rw [Functor.OplaxMonoidal.comp_δ, Functor.OplaxMonoidal.comp_δ]
  dsimp only [Functor.comp_obj, Functor.comp_map]
  slice_lhs 1 3 => rw [hsub]
  slice_lhs 1 2 => rw [hnatF']
  rw [Category.assoc, hnatE]

/-- Reduce `(transportedComp E α q r).iso.hom.app (E.functor.obj W)` to
`E.functor.map ((α.comp q r).iso.hom.app W)` intertwined with `transportActIso` and
`transportActCompIso`. -/
theorem transportedComp_iso_hom_app_map_obj {π : NormalizedFourCocycle Q k}
    (α : AnomalousAction k Q C₁ π) (q r : Q) (W : C₁) :
    (transportedComp E α q r).iso.hom.app (E.functor.obj W) ≫
        (E.functor.obj (α.comp q r).obj ◁ (transportActIso E (α.act (q * r)) W).hom) =
      ((transportActCompIso E (α.act q) (α.act r) W).hom ▷ E.functor.obj (α.comp q r).obj) ≫
        Functor.LaxMonoidal.μ E.functor
          ((α.act q).equiv.functor.obj ((α.act r).equiv.functor.obj W)) (α.comp q r).obj ≫
        E.functor.map ((α.comp q r).iso.hom.app W) ≫
        Functor.OplaxMonoidal.δ E.functor (α.comp q r).obj
          ((α.act (q * r)).equiv.functor.obj W) := by
  have hδnat :
      Functor.OplaxMonoidal.δ E.functor (α.comp q r).obj
          ((α.act (q * r)).equiv.functor.obj (E.inverse.obj (E.functor.obj W))) ≫
          (E.functor.obj (α.comp q r).obj ◁
            E.functor.map ((α.act (q * r)).equiv.functor.map (E.unitIso.inv.app W))) =
        E.functor.map ((α.comp q r).obj ◁
            (α.act (q * r)).equiv.functor.map (E.unitIso.inv.app W)) ≫
          Functor.OplaxMonoidal.δ E.functor (α.comp q r).obj
            ((α.act (q * r)).equiv.functor.obj W) := by
    simp [Functor.comp_obj, Functor.id_obj]
  have hnat :
      (α.comp q r).iso.hom.app (E.inverse.obj (E.functor.obj W)) ≫
          ((α.comp q r).obj ◁ (α.act (q * r)).equiv.functor.map (E.unitIso.inv.app W)) =
        (((α.act q).equiv.functor.map ((α.act r).equiv.functor.map (E.unitIso.inv.app W))) ▷
            (α.comp q r).obj) ≫
          (α.comp q r).iso.hom.app W := by
    simpa [Functor.comp_obj, Functor.id_obj] using
      ((α.comp q r).iso.hom.naturality (E.unitIso.inv.app W)).symm
  have hμnat :
      Functor.LaxMonoidal.μ E.functor
          ((α.act q).equiv.functor.obj ((α.act r).equiv.functor.obj
            (E.inverse.obj (E.functor.obj W)))) (α.comp q r).obj ≫
          E.functor.map ((α.act q).equiv.functor.map
            ((α.act r).equiv.functor.map (E.unitIso.inv.app W)) ▷ (α.comp q r).obj) =
        (E.functor.map ((α.act q).equiv.functor.map
            ((α.act r).equiv.functor.map (E.unitIso.inv.app W))) ▷
            E.functor.obj (α.comp q r).obj) ≫
          Functor.LaxMonoidal.μ E.functor
            ((α.act q).equiv.functor.obj ((α.act r).equiv.functor.obj W)) (α.comp q r).obj := by
    simp [Functor.comp_obj, Functor.id_obj]
  have hnat' :
      E.functor.map ((α.comp q r).iso.hom.app (E.inverse.obj (E.functor.obj W))) ≫
          E.functor.map ((α.comp q r).obj ◁
            (α.act (q * r)).equiv.functor.map (E.unitIso.inv.app W)) =
        E.functor.map (((α.act q).equiv.functor.map
            ((α.act r).equiv.functor.map (E.unitIso.inv.app W))) ▷ (α.comp q r).obj) ≫
          E.functor.map ((α.comp q r).iso.hom.app W) :=
    (E.functor.map_comp _ _).symm.trans
      ((congrArg E.functor.map hnat).trans (E.functor.map_comp _ _))
  have hcompW :
      ((transportCompNatIso E (α.act q) (α.act r)).hom.app (E.functor.obj W) ▷
          E.functor.obj (α.comp q r).obj) ≫
          (E.functor.map ((α.act q).equiv.functor.map
            ((α.act r).equiv.functor.map (E.unitIso.inv.app W))) ▷
            E.functor.obj (α.comp q r).obj) =
        (transportActCompIso E (α.act q) (α.act r) W).hom ▷ E.functor.obj (α.comp q r).obj := by
    refine Eq.trans ?_
      (congrArg (· ▷ E.functor.obj (α.comp q r).obj)
        (transportActCompIso_hom_eq E (α.act q) (α.act r) W).symm)
    exact (comp_whiskerRight _ _ _).symm
  have hbase := congrArg
    (· ≫ (E.functor.obj (α.comp q r).obj ◁ (transportActIso E (α.act (q * r)) W).hom))
    (transportedComp_iso_hom_app E α q r (E.functor.obj W))
  have h1 :
      (((transportCompNatIso E (α.act q) (α.act r)).hom.app (E.functor.obj W) ▷
            E.functor.obj (α.comp q r).obj) ≫
          Functor.LaxMonoidal.μ E.functor
            ((α.act q).equiv.functor.obj ((α.act r).equiv.functor.obj
              (E.inverse.obj (E.functor.obj W)))) (α.comp q r).obj ≫
          E.functor.map ((α.comp q r).iso.hom.app (E.inverse.obj (E.functor.obj W))) ≫
          Functor.OplaxMonoidal.δ E.functor (α.comp q r).obj
            ((α.act (q * r)).equiv.functor.obj (E.inverse.obj (E.functor.obj W)))) ≫
        (E.functor.obj (α.comp q r).obj ◁
          E.functor.map ((α.act (q * r)).equiv.functor.map (E.unitIso.inv.app W))) =
      ((transportCompNatIso E (α.act q) (α.act r)).hom.app (E.functor.obj W) ▷
            E.functor.obj (α.comp q r).obj) ≫
          Functor.LaxMonoidal.μ E.functor
            ((α.act q).equiv.functor.obj ((α.act r).equiv.functor.obj
              (E.inverse.obj (E.functor.obj W)))) (α.comp q r).obj ≫
          E.functor.map ((α.comp q r).iso.hom.app (E.inverse.obj (E.functor.obj W))) ≫
          (E.functor.map ((α.comp q r).obj ◁
            (α.act (q * r)).equiv.functor.map (E.unitIso.inv.app W)) ≫
          Functor.OplaxMonoidal.δ E.functor (α.comp q r).obj
            ((α.act (q * r)).equiv.functor.obj W)) := by
    exact (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
      (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
        (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) hδnat
  have h2 :
      ((transportCompNatIso E (α.act q) (α.act r)).hom.app (E.functor.obj W) ▷
            E.functor.obj (α.comp q r).obj) ≫
          Functor.LaxMonoidal.μ E.functor
            ((α.act q).equiv.functor.obj ((α.act r).equiv.functor.obj
              (E.inverse.obj (E.functor.obj W)))) (α.comp q r).obj ≫
          E.functor.map ((α.comp q r).iso.hom.app (E.inverse.obj (E.functor.obj W))) ≫
          E.functor.map ((α.comp q r).obj ◁
            (α.act (q * r)).equiv.functor.map (E.unitIso.inv.app W)) ≫
          Functor.OplaxMonoidal.δ E.functor (α.comp q r).obj
            ((α.act (q * r)).equiv.functor.obj W) =
      ((transportActCompIso E (α.act q) (α.act r) W).hom ▷ E.functor.obj (α.comp q r).obj) ≫
        Functor.LaxMonoidal.μ E.functor
          ((α.act q).equiv.functor.obj ((α.act r).equiv.functor.obj W)) (α.comp q r).obj ≫
        E.functor.map ((α.comp q r).iso.hom.app W) ≫
        Functor.OplaxMonoidal.δ E.functor (α.comp q r).obj
          ((α.act (q * r)).equiv.functor.obj W) := by
    have s3 :
        E.functor.map ((α.comp q r).iso.hom.app (E.inverse.obj (E.functor.obj W))) ≫
            E.functor.map ((α.comp q r).obj ◁
              (α.act (q * r)).equiv.functor.map (E.unitIso.inv.app W)) ≫
            Functor.OplaxMonoidal.δ E.functor (α.comp q r).obj
              ((α.act (q * r)).equiv.functor.obj W) =
          E.functor.map (((α.act q).equiv.functor.map
              ((α.act r).equiv.functor.map (E.unitIso.inv.app W))) ▷ (α.comp q r).obj) ≫
            E.functor.map ((α.comp q r).iso.hom.app W) ≫
            Functor.OplaxMonoidal.δ E.functor (α.comp q r).obj
              ((α.act (q * r)).equiv.functor.obj W) := by
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Functor.OplaxMonoidal.δ E.functor (α.comp q r).obj
          ((α.act (q * r)).equiv.functor.obj W)) hnat').trans (Category.assoc _ _ _))
    have s2 :
        Functor.LaxMonoidal.μ E.functor
            ((α.act q).equiv.functor.obj ((α.act r).equiv.functor.obj
              (E.inverse.obj (E.functor.obj W)))) (α.comp q r).obj ≫
          E.functor.map (((α.act q).equiv.functor.map
              ((α.act r).equiv.functor.map (E.unitIso.inv.app W))) ▷ (α.comp q r).obj) ≫
          E.functor.map ((α.comp q r).iso.hom.app W) ≫
          Functor.OplaxMonoidal.δ E.functor (α.comp q r).obj
            ((α.act (q * r)).equiv.functor.obj W) =
        (E.functor.map ((α.act q).equiv.functor.map
            ((α.act r).equiv.functor.map (E.unitIso.inv.app W))) ▷
            E.functor.obj (α.comp q r).obj) ≫
          Functor.LaxMonoidal.μ E.functor
            ((α.act q).equiv.functor.obj ((α.act r).equiv.functor.obj W)) (α.comp q r).obj ≫
          E.functor.map ((α.comp q r).iso.hom.app W) ≫
          Functor.OplaxMonoidal.δ E.functor (α.comp q r).obj
            ((α.act (q * r)).equiv.functor.obj W) := by
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hμnat).trans (Category.assoc _ _ _))
    have s1 :
        ((transportCompNatIso E (α.act q) (α.act r)).hom.app (E.functor.obj W) ▷
            E.functor.obj (α.comp q r).obj) ≫
          (E.functor.map ((α.act q).equiv.functor.map
              ((α.act r).equiv.functor.map (E.unitIso.inv.app W))) ▷
              E.functor.obj (α.comp q r).obj) ≫
            Functor.LaxMonoidal.μ E.functor
              ((α.act q).equiv.functor.obj ((α.act r).equiv.functor.obj W)) (α.comp q r).obj ≫
            E.functor.map ((α.comp q r).iso.hom.app W) ≫
            Functor.OplaxMonoidal.δ E.functor (α.comp q r).obj
              ((α.act (q * r)).equiv.functor.obj W) =
          ((transportActCompIso E (α.act q) (α.act r) W).hom ▷ E.functor.obj (α.comp q r).obj) ≫
            Functor.LaxMonoidal.μ E.functor
              ((α.act q).equiv.functor.obj ((α.act r).equiv.functor.obj W)) (α.comp q r).obj ≫
            E.functor.map ((α.comp q r).iso.hom.app W) ≫
            Functor.OplaxMonoidal.δ E.functor (α.comp q r).obj
              ((α.act (q * r)).equiv.functor.obj W) := by
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hcompW)
    exact (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) s3).trans s2)).trans s1
  exact hbase.trans ((transportActIso_hom E (α.act (q * r)) W ▸ h1).trans h2)

/-- Intertwine a sandwiched `μ E ≫ E.map f ≫ δ E` across `(transportAutoequiv E F).equiv.functor`
via `transportActIso E F`. -/
theorem transportAutoequiv_act_whiskerLeft_comp
    (F : LinearMonoidalAutoequiv k C₁) {A B A' B' : C₁} (f : A ⊗ B ⟶ A' ⊗ B') :
    let : E.inverse.Monoidal := E.inverseMonoidal
    Functor.LaxMonoidal.μ (transportAutoequiv E F).equiv.functor (E.functor.obj A)
        (E.functor.obj B) ≫
      (transportAutoequiv E F).equiv.functor.map
        (Functor.LaxMonoidal.μ E.functor A B ≫ E.functor.map f ≫
          Functor.OplaxMonoidal.δ E.functor A' B') ≫
      Functor.OplaxMonoidal.δ (transportAutoequiv E F).equiv.functor (E.functor.obj A')
        (E.functor.obj B') =
      ((transportActIso E F A).hom ⊗ₘ (transportActIso E F B).hom) ≫
        Functor.LaxMonoidal.μ E.functor (F.equiv.functor.obj A) (F.equiv.functor.obj B) ≫
        E.functor.map (Functor.LaxMonoidal.μ F.equiv.functor A B ≫ F.equiv.functor.map f ≫
          Functor.OplaxMonoidal.δ F.equiv.functor A' B') ≫
        Functor.OplaxMonoidal.δ E.functor (F.equiv.functor.obj A')
          (F.equiv.functor.obj B') ≫
        ((transportActIso E F A').inv ⊗ₘ (transportActIso E F B').inv) := by
  dsimp only
  let : E.inverse.Monoidal := E.inverseMonoidal
  have hm := transportAutoequiv_μ_comp_map_μ E F A B
  have hd := transportAutoequiv_map_δ_comp_δ E F A' B'
  have hnat1 :
      (transportActIso E F (A ⊗ B)).inv ≫
        (transportAutoequiv E F).equiv.functor.map (E.functor.map f) =
        E.functor.map (F.equiv.functor.map f) ≫ (transportActIso E F (A' ⊗ B')).inv :=
    transportActIso_inv_naturality E F f
  have hmap :
      (transportAutoequiv E F).equiv.functor.map
          (Functor.LaxMonoidal.μ E.functor A B ≫ E.functor.map f ≫
            Functor.OplaxMonoidal.δ E.functor A' B') =
        (transportAutoequiv E F).equiv.functor.map (Functor.LaxMonoidal.μ E.functor A B) ≫
          (transportAutoequiv E F).equiv.functor.map (E.functor.map f) ≫
          (transportAutoequiv E F).equiv.functor.map (Functor.OplaxMonoidal.δ E.functor A' B') := by
    rw [Functor.map_comp, Functor.map_comp]
  have s0 :
      Functor.LaxMonoidal.μ (transportAutoequiv E F).equiv.functor (E.functor.obj A)
            (E.functor.obj B) ≫
          (transportAutoequiv E F).equiv.functor.map
            (Functor.LaxMonoidal.μ E.functor A B ≫ E.functor.map f ≫
              Functor.OplaxMonoidal.δ E.functor A' B') ≫
          Functor.OplaxMonoidal.δ (transportAutoequiv E F).equiv.functor (E.functor.obj A')
            (E.functor.obj B') =
        (Functor.LaxMonoidal.μ (transportAutoequiv E F).equiv.functor (E.functor.obj A)
              (E.functor.obj B) ≫
            (transportAutoequiv E F).equiv.functor.map (Functor.LaxMonoidal.μ E.functor A B)) ≫
          ((transportAutoequiv E F).equiv.functor.map (E.functor.map f) ≫
            (transportAutoequiv E F).equiv.functor.map (Functor.OplaxMonoidal.δ E.functor A' B') ≫
            Functor.OplaxMonoidal.δ (transportAutoequiv E F).equiv.functor (E.functor.obj A')
              (E.functor.obj B')) := by
    rw [hmap, Category.assoc, Category.assoc, Category.assoc]
  have s1 := congrArg
    (· ≫ ((transportAutoequiv E F).equiv.functor.map (E.functor.map f) ≫
      (transportAutoequiv E F).equiv.functor.map (Functor.OplaxMonoidal.δ E.functor A' B') ≫
      Functor.OplaxMonoidal.δ (transportAutoequiv E F).equiv.functor (E.functor.obj A')
        (E.functor.obj B'))) hm
  have s2 :
      (((transportActIso E F A).hom ⊗ₘ (transportActIso E F B).hom) ≫
            Functor.LaxMonoidal.μ E.functor (F.equiv.functor.obj A) (F.equiv.functor.obj B) ≫
            E.functor.map (Functor.LaxMonoidal.μ F.equiv.functor A B) ≫
            (transportActIso E F (A ⊗ B)).inv) ≫
          ((transportAutoequiv E F).equiv.functor.map (E.functor.map f) ≫
            (transportAutoequiv E F).equiv.functor.map (Functor.OplaxMonoidal.δ E.functor A' B') ≫
            Functor.OplaxMonoidal.δ (transportAutoequiv E F).equiv.functor (E.functor.obj A')
              (E.functor.obj B')) =
        ((transportActIso E F A).hom ⊗ₘ (transportActIso E F B).hom) ≫
          Functor.LaxMonoidal.μ E.functor (F.equiv.functor.obj A) (F.equiv.functor.obj B) ≫
          E.functor.map (Functor.LaxMonoidal.μ F.equiv.functor A B) ≫
          (E.functor.map (F.equiv.functor.map f) ≫
            ((transportActIso E F (A' ⊗ B')).inv ≫
              (transportAutoequiv E F).equiv.functor.map (Functor.OplaxMonoidal.δ E.functor A' B') ≫
              Functor.OplaxMonoidal.δ (transportAutoequiv E F).equiv.functor (E.functor.obj A')
                (E.functor.obj B'))) := by
    simp only [Category.assoc]
    slice_lhs 4 5 => exact hnat1
    simp only [Category.assoc]
  have s3 :
      ((transportActIso E F A).hom ⊗ₘ (transportActIso E F B).hom) ≫
          Functor.LaxMonoidal.μ E.functor (F.equiv.functor.obj A) (F.equiv.functor.obj B) ≫
          E.functor.map (Functor.LaxMonoidal.μ F.equiv.functor A B) ≫
          (E.functor.map (F.equiv.functor.map f) ≫
            ((transportActIso E F (A' ⊗ B')).inv ≫
              (transportAutoequiv E F).equiv.functor.map (Functor.OplaxMonoidal.δ E.functor A' B') ≫
              Functor.OplaxMonoidal.δ (transportAutoequiv E F).equiv.functor (E.functor.obj A')
                (E.functor.obj B'))) =
        ((transportActIso E F A).hom ⊗ₘ (transportActIso E F B).hom) ≫
          Functor.LaxMonoidal.μ E.functor (F.equiv.functor.obj A) (F.equiv.functor.obj B) ≫
          E.functor.map (Functor.LaxMonoidal.μ F.equiv.functor A B ≫ F.equiv.functor.map f ≫
            Functor.OplaxMonoidal.δ F.equiv.functor A' B') ≫
          Functor.OplaxMonoidal.δ E.functor (F.equiv.functor.obj A')
            (F.equiv.functor.obj B') ≫
          ((transportActIso E F A').inv ⊗ₘ (transportActIso E F B').inv) := by
    rw [hd]
    simp only [E.functor.map_comp, Category.assoc]
  exact s0.trans (s1.trans (s2.trans s3))

/-- The `transportCompNatIso` components satisfy functorial pentagon coherence. -/
theorem transportCompNatIso_pentagon (F G H : LinearMonoidalAutoequiv k C₁) (X : C₂) :
    (transportAutoequiv E F).equiv.functor.map ((transportCompNatIso E G H).hom.app X) ≫
        (transportCompNatIso E F (G.comp H)).hom.app X =
      (transportCompNatIso E F G).hom.app ((transportAutoequiv E H).equiv.functor.obj X) ≫
        (transportCompNatIso E (F.comp G) H).hom.app X := by
  have hnat := E.unitIso.inv.naturality (G.equiv.functor.map (E.unitIso.inv.app
    (H.equiv.functor.obj (E.inverse.obj X))))
  dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat
  have h1 := E.functor.map_comp
    (F.equiv.functor.map (E.inverse.map (E.functor.map (G.equiv.functor.map
      (E.unitIso.inv.app (H.equiv.functor.obj (E.inverse.obj X)))))))
    (F.equiv.functor.map (E.unitIso.inv.app
      (G.equiv.functor.obj (H.equiv.functor.obj (E.inverse.obj X)))))
  have h2 := congrArg E.functor.map (F.equiv.functor.map_comp
    (E.inverse.map (E.functor.map (G.equiv.functor.map
      (E.unitIso.inv.app (H.equiv.functor.obj (E.inverse.obj X))))))
    (E.unitIso.inv.app
      (G.equiv.functor.obj (H.equiv.functor.obj (E.inverse.obj X)))))
  have h3 := congrArg (fun m ↦ E.functor.map (F.equiv.functor.map m)) hnat
  have h4 := congrArg E.functor.map (F.equiv.functor.map_comp
    (E.unitIso.inv.app (G.equiv.functor.obj (E.inverse.obj (E.functor.obj (H.equiv.functor.obj
      (E.inverse.obj X))))))
    (G.equiv.functor.map (E.unitIso.inv.app (H.equiv.functor.obj (E.inverse.obj X)))))
  have h5 := E.functor.map_comp
    (F.equiv.functor.map (E.unitIso.inv.app (G.equiv.functor.obj (E.inverse.obj (E.functor.obj
      (H.equiv.functor.obj (E.inverse.obj X)))))))
    (F.equiv.functor.map (G.equiv.functor.map (E.unitIso.inv.app
      (H.equiv.functor.obj (E.inverse.obj X)))))
  exact h1.symm.trans ((h2.symm.trans (h3.trans h4)).trans h5)

/-- Reduce the left-whiskered transported composition 2-cell component to `E.functor.map` of
`α.comp r s` plus `transportActIso` and `transportCompNatIso` witnesses. -/
theorem transport_whiskerLeft_comp_iso_hom {π : NormalizedFourCocycle Q k}
    (α : AnomalousAction k Q C₁ π) (q r s : Q) (X : C₂) :
    let : E.inverse.Monoidal := E.inverseMonoidal
    let X₀ := E.inverse.obj X
    let R₀ := (α.act r).equiv.functor.obj ((α.act s).equiv.functor.obj X₀)
    let Crs := (α.comp r s).obj
    let Crs' := (α.act (r * s)).equiv.functor.obj X₀
    Functor.LaxMonoidal.μ (transportAutoequiv E (α.act q)).equiv.functor
        ((transportAutoequiv E (α.act r)).equiv.functor.obj
          ((transportAutoequiv E (α.act s)).equiv.functor.obj X))
        (E.functor.obj Crs) ≫
      (transportAutoequiv E (α.act q)).equiv.functor.map
        ((transportedComp E α r s).iso.hom.app X) ≫
      Functor.OplaxMonoidal.δ (transportAutoequiv E (α.act q)).equiv.functor
        (E.functor.obj Crs) ((transportAutoequiv E (α.act (r * s))).equiv.functor.obj X) =
      ((transportAutoequiv E (α.act q)).equiv.functor.map
          ((transportCompNatIso E (α.act r) (α.act s)).hom.app X) ▷
          (transportAutoequiv E (α.act q)).equiv.functor.obj (E.functor.obj Crs)) ≫
        ((transportActIso E (α.act q) R₀).hom ⊗ₘ (transportActIso E (α.act q) Crs).hom) ≫
        Functor.LaxMonoidal.μ E.functor ((α.act q).equiv.functor.obj R₀)
          ((α.act q).equiv.functor.obj Crs) ≫
        E.functor.map (Functor.LaxMonoidal.μ (α.act q).equiv.functor R₀ Crs ≫
          (α.act q).equiv.functor.map ((α.comp r s).iso.hom.app X₀) ≫
          Functor.OplaxMonoidal.δ (α.act q).equiv.functor Crs Crs') ≫
        Functor.OplaxMonoidal.δ E.functor ((α.act q).equiv.functor.obj Crs)
          ((α.act q).equiv.functor.obj Crs') ≫
        ((transportActIso E (α.act q) Crs).inv ⊗ₘ (transportActIso E (α.act q) Crs').inv) := by
  dsimp only
  let : E.inverse.Monoidal := E.inverseMonoidal
  let X₀ := E.inverse.obj X
  let R₀ := (α.act r).equiv.functor.obj ((α.act s).equiv.functor.obj X₀)
  let Crs := (α.comp r s).obj
  let Crs' := (α.act (r * s)).equiv.functor.obj X₀
  have h0 :
      (transportedComp E α r s).iso.hom.app X =
        ((transportCompNatIso E (α.act r) (α.act s)).hom.app X ▷ E.functor.obj Crs) ≫
          (Functor.LaxMonoidal.μ E.functor R₀ Crs ≫
            E.functor.map ((α.comp r s).iso.hom.app X₀) ≫
            Functor.OplaxMonoidal.δ E.functor Crs Crs') :=
    transportedComp_iso_hom_app E α r s X
  have hnatμ :
      Functor.LaxMonoidal.μ (transportAutoequiv E (α.act q)).equiv.functor
          ((transportAutoequiv E (α.act r)).equiv.functor.obj
            ((transportAutoequiv E (α.act s)).equiv.functor.obj X))
          (E.functor.obj Crs) ≫
        (transportAutoequiv E (α.act q)).equiv.functor.map
          ((transportCompNatIso E (α.act r) (α.act s)).hom.app X ▷ E.functor.obj Crs) =
      ((transportAutoequiv E (α.act q)).equiv.functor.map
          ((transportCompNatIso E (α.act r) (α.act s)).hom.app X) ▷
          (transportAutoequiv E (α.act q)).equiv.functor.obj (E.functor.obj Crs)) ≫
        Functor.LaxMonoidal.μ (transportAutoequiv E (α.act q)).equiv.functor
          (E.functor.obj R₀) (E.functor.obj Crs) :=
    (Functor.LaxMonoidal.μ_natural_left (transportAutoequiv E (α.act q)).equiv.functor
      ((transportCompNatIso E (α.act r) (α.act s)).hom.app X) (E.functor.obj Crs)).symm
  have hcore :=
    transportAutoequiv_act_whiskerLeft_comp E (α.act q) ((α.comp r s).iso.hom.app X₀)
  have hmapcomp :
      (transportAutoequiv E (α.act q)).equiv.functor.map
          (((transportCompNatIso E (α.act r) (α.act s)).hom.app X ▷ E.functor.obj Crs) ≫
            (Functor.LaxMonoidal.μ E.functor R₀ Crs ≫
              E.functor.map ((α.comp r s).iso.hom.app X₀) ≫
              Functor.OplaxMonoidal.δ E.functor Crs Crs')) =
        (transportAutoequiv E (α.act q)).equiv.functor.map
            ((transportCompNatIso E (α.act r) (α.act s)).hom.app X ▷ E.functor.obj Crs) ≫
          (transportAutoequiv E (α.act q)).equiv.functor.map
            (Functor.LaxMonoidal.μ E.functor R₀ Crs ≫
              E.functor.map ((α.comp r s).iso.hom.app X₀) ≫
              Functor.OplaxMonoidal.δ E.functor Crs Crs') :=
    (transportAutoequiv E (α.act q)).equiv.functor.map_comp _ _
  have s0 :
      Functor.LaxMonoidal.μ (transportAutoequiv E (α.act q)).equiv.functor
            ((transportAutoequiv E (α.act r)).equiv.functor.obj
              ((transportAutoequiv E (α.act s)).equiv.functor.obj X))
            (E.functor.obj Crs) ≫
          (transportAutoequiv E (α.act q)).equiv.functor.map
            ((transportedComp E α r s).iso.hom.app X) ≫
          Functor.OplaxMonoidal.δ (transportAutoequiv E (α.act q)).equiv.functor
            (E.functor.obj Crs) ((transportAutoequiv E (α.act (r * s))).equiv.functor.obj X) =
        (Functor.LaxMonoidal.μ (transportAutoequiv E (α.act q)).equiv.functor
              ((transportAutoequiv E (α.act r)).equiv.functor.obj
                ((transportAutoequiv E (α.act s)).equiv.functor.obj X))
              (E.functor.obj Crs) ≫
            (transportAutoequiv E (α.act q)).equiv.functor.map
              ((transportCompNatIso E (α.act r) (α.act s)).hom.app X ▷ E.functor.obj Crs)) ≫
          (transportAutoequiv E (α.act q)).equiv.functor.map
            (Functor.LaxMonoidal.μ E.functor R₀ Crs ≫
              E.functor.map ((α.comp r s).iso.hom.app X₀) ≫
              Functor.OplaxMonoidal.δ E.functor Crs Crs') ≫
          Functor.OplaxMonoidal.δ (transportAutoequiv E (α.act q)).equiv.functor
            (E.functor.obj Crs) ((transportAutoequiv E (α.act (r * s))).equiv.functor.obj X) := by
    have h0' := congrArg (fun f ↦
      Functor.LaxMonoidal.μ (transportAutoequiv E (α.act q)).equiv.functor
            ((transportAutoequiv E (α.act r)).equiv.functor.obj
              ((transportAutoequiv E (α.act s)).equiv.functor.obj X))
            (E.functor.obj Crs) ≫
          f ≫
          Functor.OplaxMonoidal.δ (transportAutoequiv E (α.act q)).equiv.functor
            (E.functor.obj Crs) ((transportAutoequiv E (α.act (r * s))).equiv.functor.obj X))
      ((congrArg (transportAutoequiv E (α.act q)).equiv.functor.map h0).trans hmapcomp)
    exact h0'.trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)) |>
      fun eq ↦ eq.trans (Category.assoc _ _ _).symm
  have s1 := (congrArg (· ≫ ((transportAutoequiv E (α.act q)).equiv.functor.map
      (Functor.LaxMonoidal.μ E.functor R₀ Crs ≫
        E.functor.map ((α.comp r s).iso.hom.app X₀) ≫
        Functor.OplaxMonoidal.δ E.functor Crs Crs') ≫
      Functor.OplaxMonoidal.δ (transportAutoequiv E (α.act q)).equiv.functor
        (E.functor.obj Crs) ((transportAutoequiv E (α.act (r * s))).equiv.functor.obj X)))
      hnatμ).trans
    (Category.assoc _ _ _)
  exact s0.trans (s1.trans (congrArg (_ ≫ ·) hcore))

end ActionTransport

section MonoidalCoherence

variable {C₁ : Type u₁} [Category.{v₁} C₁] [MonoidalCategory C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [MonoidalCategory C₂]
  (F : C₁ ⥤ C₂) [F.Monoidal]

/-- Associator-sandwich identity for a strong monoidal functor `F` pulling `μ F` and `δ F` across
`α.inv`. -/
theorem monoidal_δ_whiskerLeft_comp_assoc_inv (A B D : C₁) :
    (F.obj A ◁ Functor.LaxMonoidal.μ F B D) ≫
      Functor.LaxMonoidal.μ F A (B ⊗ D) ≫
      F.map (α_ A B D).inv ≫
      Functor.OplaxMonoidal.δ F (A ⊗ B) D ≫
      (Functor.OplaxMonoidal.δ F A B ▷ F.obj D) =
      (α_ (F.obj A) (F.obj B) (F.obj D)).inv := by
  have h := Functor.LaxMonoidal.associativity_inv F A B D
  rw [reassoc_of% h, Functor.Monoidal.μ_δ_assoc, ← comp_whiskerRight, Functor.Monoidal.μ_δ,
    id_whiskerRight, Category.comp_id]

/-- Associator-sandwich identity for a strong monoidal functor `F` pulling `μ F` and `δ F` across
`α.hom`. -/
theorem monoidal_δ_whiskerRight_comp_assoc_hom (A B D : C₁) :
    (Functor.LaxMonoidal.μ F A B ▷ F.obj D) ≫
      Functor.LaxMonoidal.μ F (A ⊗ B) D ≫
      F.map (α_ A B D).hom ≫
      Functor.OplaxMonoidal.δ F A (B ⊗ D) ≫
      (F.obj A ◁ Functor.OplaxMonoidal.δ F B D) =
      (α_ (F.obj A) (F.obj B) (F.obj D)).hom := by
  have h := Functor.LaxMonoidal.associativity F A B D
  rw [reassoc_of% h, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerLeft_μ_δ,
    Category.comp_id]

/-- Associator-sandwich identity for a strong monoidal functor `F` canceling `μ F` against `δ F`
when `(α_ A B Z).inv ≫ (f ▷ Z)` is sandwiched between `μ` and `δ`. -/
theorem monoidal_assoc_inv_whiskerRight {A B D Z : C₁} (f : A ⊗ B ⟶ D) :
    (F.obj A ◁ Functor.LaxMonoidal.μ F B Z) ≫
      Functor.LaxMonoidal.μ F A (B ⊗ Z) ≫
      F.map ((α_ A B Z).inv ≫ (f ▷ Z)) ≫
      Functor.OplaxMonoidal.δ F D Z =
      (α_ (F.obj A) (F.obj B) (F.obj Z)).inv ≫
        ((Functor.LaxMonoidal.μ F A B ≫ F.map f) ▷ F.obj Z) := by
  rw [F.map_comp]
  simp only [Category.assoc]
  slice_lhs 1 3 => rw [Functor.LaxMonoidal.associativity_inv]
  slice_lhs 3 5 => rw [← Functor.OplaxMonoidal.δ_natural_left, Functor.Monoidal.μ_δ_assoc]
  rw [← comp_whiskerRight]

/-- Naturality cancellation for `μ F ≫ F.map (f ⊗ₘ g) ≫ δ F`. -/
theorem monoidal_δ_whiskerRight_whiskerLeft_map {A A' B B' : C₁} (f : A ⟶ A') (g : B ⟶ B') :
    Functor.LaxMonoidal.μ F A B ≫ F.map (f ⊗ₘ g) ≫ Functor.OplaxMonoidal.δ F A' B' =
      F.map f ⊗ₘ F.map g := by
  rw [← Functor.LaxMonoidal.μ_natural_assoc, Functor.Monoidal.μ_δ, Category.comp_id]

end MonoidalCoherence

end Papers.arxiv_2505_01826
