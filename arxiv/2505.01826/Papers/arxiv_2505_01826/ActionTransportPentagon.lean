module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Noah Lanier, "Anomalous Actions of Groups on Tensor Categories", arXiv:2505.01826v2 (2025),
https://arxiv.org/abs/2505.01826. Original paper copyright (c) 2025 Noah Lanier, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2505_01826.ActionTransport

import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Transported Associator Modification and Pentagonator Coherence

Constructs `transportAssoc`, proving modification coherence for transporting
`AnomalousAction k Q C₁ π` along any `k`-linear strong monoidal equivalence `E : C₁ ≌ C₂`.

## Main declarations

* `transportAssoc_comm`: modification coherence for `transportAssoc`.
* `transportAssoc`: transported associator modification 3-cell along `E : C₁ ≌ C₂`.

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

section MonoidalCoherenceExtra

variable {C₁ : Type u₁} [Category.{v₁} C₁] [MonoidalCategory C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [MonoidalCategory C₂]
  (F : C₁ ⥤ C₂) [F.Monoidal]

private lemma monoidal_assoc_inv_of_whiskerLeft_δ (A B D : C₁) :
    (F.obj A ◁ Functor.OplaxMonoidal.δ F B D) ≫
      (α_ (F.obj A) (F.obj B) (F.obj D)).inv =
      Functor.LaxMonoidal.μ F A (B ⊗ D) ≫
        F.map (α_ A B D).inv ≫
        Functor.OplaxMonoidal.δ F (A ⊗ B) D ≫
        (Functor.OplaxMonoidal.δ F A B ▷ F.obj D) := by
  rw [← monoidal_δ_whiskerLeft_comp_assoc_inv]
  slice_lhs 1 2 =>
    rw [← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.δ_μ,
      MonoidalCategory.whiskerLeft_id]
  rw [Category.id_comp, Category.assoc, Category.assoc]

private lemma monoidal_δ_whiskerLeft_comp_assoc_inv_cancel_μ (A B D : C₁) :
    (F.obj A ◁ Functor.OplaxMonoidal.δ F B D) ≫
      (α_ (F.obj A) (F.obj B) (F.obj D)).inv ≫
      (Functor.LaxMonoidal.μ F A B ▷ F.obj D) =
      Functor.LaxMonoidal.μ F A (B ⊗ D) ≫
        F.map (α_ A B D).inv ≫
        Functor.OplaxMonoidal.δ F (A ⊗ B) D := by
  rw [← Category.assoc, monoidal_assoc_inv_of_whiskerLeft_δ]
  simp only [Category.assoc]
  slice_lhs 4 5 => rw [← comp_whiskerRight, Functor.Monoidal.δ_μ, id_whiskerRight]
  rw [Category.comp_id]

private lemma monoidal_assoc_hom_of_whiskerRight_δ (A B D : C₁) :
    (Functor.OplaxMonoidal.δ F A B ▷ F.obj D) ≫
      (α_ (F.obj A) (F.obj B) (F.obj D)).hom =
      Functor.LaxMonoidal.μ F (A ⊗ B) D ≫
        F.map (α_ A B D).hom ≫
        Functor.OplaxMonoidal.δ F A (B ⊗ D) ≫
        (F.obj A ◁ Functor.OplaxMonoidal.δ F B D) := by
  rw [← monoidal_δ_whiskerRight_comp_assoc_hom]
  slice_lhs 1 2 => rw [← comp_whiskerRight, Functor.Monoidal.δ_μ, id_whiskerRight]
  rw [Category.id_comp, Category.assoc, Category.assoc]

private lemma monoidal_δ_whiskerRight_comp_assoc_hom_cancel_μ (A B D : C₁) :
    (Functor.OplaxMonoidal.δ F A B ▷ F.obj D) ≫
      (α_ (F.obj A) (F.obj B) (F.obj D)).hom ≫
      (F.obj A ◁ Functor.LaxMonoidal.μ F B D) =
      Functor.LaxMonoidal.μ F (A ⊗ B) D ≫
        F.map (α_ A B D).hom ≫
        Functor.OplaxMonoidal.δ F A (B ⊗ D) := by
  rw [← Category.assoc, monoidal_assoc_hom_of_whiskerRight_δ]
  simp only [Category.assoc]
  slice_lhs 4 5 =>
    rw [← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.δ_μ,
      MonoidalCategory.whiskerLeft_id]
  rw [Category.comp_id]

private lemma monoidal_μ_comp_map_assoc_hom (A B D : C₁) :
    Functor.LaxMonoidal.μ F (A ⊗ B) D ≫ F.map (α_ A B D).hom =
      (Functor.OplaxMonoidal.δ F A B ▷ F.obj D) ≫
        (α_ (F.obj A) (F.obj B) (F.obj D)).hom ≫
        (F.obj A ◁ Functor.LaxMonoidal.μ F B D) ≫
        Functor.LaxMonoidal.μ F A (B ⊗ D) := by
  symm
  slice_lhs 1 3 => rw [monoidal_δ_whiskerRight_comp_assoc_hom_cancel_μ]
  rw [Category.assoc, Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]

private lemma monoidal_μ_comp_map_assoc_inv (A B D : C₁) :
    Functor.LaxMonoidal.μ F A (B ⊗ D) ≫ F.map (α_ A B D).inv =
      (F.obj A ◁ Functor.OplaxMonoidal.δ F B D) ≫
        (α_ (F.obj A) (F.obj B) (F.obj D)).inv ≫
        (Functor.LaxMonoidal.μ F A B ▷ F.obj D) ≫
        Functor.LaxMonoidal.μ F (A ⊗ B) D := by
  symm
  slice_lhs 1 3 => rw [monoidal_δ_whiskerLeft_comp_assoc_inv_cancel_μ]
  rw [Category.assoc, Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]

private lemma monoidal_μ_comp_map_assoc_inv_cancel (A B D : C₁) :
    (F.obj A ◁ Functor.LaxMonoidal.μ F B D) ≫
      Functor.LaxMonoidal.μ F A (B ⊗ D) ≫ F.map (α_ A B D).inv =
      (α_ (F.obj A) (F.obj B) (F.obj D)).inv ≫
        (Functor.LaxMonoidal.μ F A B ▷ F.obj D) ≫
        Functor.LaxMonoidal.μ F (A ⊗ B) D := by
  rw [monoidal_μ_comp_map_assoc_inv]
  slice_lhs 1 3 =>
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.μ_δ,
      MonoidalCategory.whiskerLeft_id]
  rw [Category.id_comp, Category.assoc]

private lemma monoidal_μ_comp_map_assoc_inv_δ (A B D : C₁) :
    Functor.LaxMonoidal.μ F A (B ⊗ D) ≫
      F.map (α_ A B D).inv ≫
      Functor.OplaxMonoidal.δ F (A ⊗ B) D ≫
      (Functor.OplaxMonoidal.δ F A B ▷ F.obj D) =
      (F.obj A ◁ Functor.OplaxMonoidal.δ F B D) ≫
        (α_ (F.obj A) (F.obj B) (F.obj D)).inv := by
  slice_lhs 1 2 => rw [monoidal_μ_comp_map_assoc_inv]
  simp only [Category.assoc]
  slice_lhs 4 5 => rw [Functor.Monoidal.μ_δ]
  rw [Category.id_comp]
  slice_lhs 3 4 => rw [← comp_whiskerRight, Functor.Monoidal.μ_δ, id_whiskerRight]
  rw [Category.comp_id]

end MonoidalCoherenceExtra

section MonoidalDiagramHelpers

variable {C₂ : Type u₂} [Category.{v₂} C₂] [MonoidalCategory C₂]

private lemma tensor_whisker_mid_cancel {A A' B B' C D : C₂}
    (tiA : A' ⟶ A) (tiB : B' ⟶ B) (c : B ⟶ B') (hc : tiB ≫ c = 𝟙 B') (m : B' ⊗ C ⟶ D) :
    ((tiA ⊗ₘ tiB) ▷ C) ≫ (α_ A B C).hom ≫ (A ◁ (c ▷ C)) ≫ (A ◁ m) =
      (α_ A' B' C).hom ≫ (A' ◁ m) ≫ (tiA ▷ D) := by
  rw [tensorHom_def, comp_whiskerRight, Category.assoc]
  slice_lhs 2 3 => rw [associator_naturality_middle]
  slice_lhs 3 4 =>
    rw [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight, hc,
      id_whiskerRight, MonoidalCategory.whiskerLeft_id]
  rw [Category.id_comp]
  slice_lhs 1 2 => rw [associator_naturality_left]
  slice_lhs 2 3 => rw [← whisker_exchange]

private lemma whisker_cancel_assoc_inv {A A' B C D D' : C₂}
    (ti : A' ⟶ A) (th : A ⟶ A') (hth : ti ≫ th = 𝟙 A')
    {X₁ : C₂} (φ₁ : B ⟶ X₁) (δ₁ : X₁ ⟶ C ⊗ D) (e : D ⟶ D') :
    (ti ▷ B) ≫ (A ◁ φ₁) ≫ (A ◁ δ₁) ≫ (α_ A C D).inv ≫ ((A ⊗ C) ◁ e) ≫ ((th ▷ C) ▷ D') =
      (A' ◁ φ₁) ≫ (A' ◁ δ₁) ≫ (α_ A' C D).inv ≫ ((A' ⊗ C) ◁ e) := by
  slice_lhs 1 2 => rw [← whisker_exchange]
  slice_lhs 2 3 => rw [← whisker_exchange]
  slice_lhs 3 4 => rw [associator_inv_naturality_left]
  slice_lhs 4 5 => rw [← whisker_exchange]
  slice_lhs 5 6 =>
    rw [← comp_whiskerRight, ← comp_whiskerRight, hth, id_whiskerRight, id_whiskerRight]
  simp only [Category.comp_id]

private lemma assoc_inv_whisker_front_lhs {A B B' C C' D : C₂}
    (c : A ⟶ B) (tR : B ⟶ B') (tq : C ⟶ C') :
    (α_ A C D).inv ≫ ((c ▷ C) ▷ D) ≫ ((tR ⊗ₘ tq) ▷ D) =
      ((c ⊗ₘ (tq ▷ D)) ≫ (tR ⊗ₘ 𝟙 (C' ⊗ D))) ≫ (α_ B' C' D).inv := by
  rw [tensorHom_def', comp_whiskerRight]
  slice_lhs 1 2 => rw [← associator_inv_naturality_left]
  slice_lhs 2 3 => rw [← associator_inv_naturality_middle]
  slice_lhs 3 4 => rw [← associator_inv_naturality_left]
  slice_lhs 2 3 => rw [whisker_exchange]
  rw [tensorHom_def', tensorHom_def', MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Category.assoc, Category.assoc]
  slice_lhs 1 3 =>
    rw [← Category.assoc, ← comp_whiskerRight, ← whisker_exchange, comp_whiskerRight]
  simp only [Category.assoc]

private lemma assoc_inv_whisker_front_rhs {A B B' C C' D P Q : C₂}
    (c : A ⟶ B) (tR : B ⟶ B') (tq : C ⟶ C') (f : C' ⊗ D ⟶ P ⊗ Q) :
    (A ◁ ((tq ▷ D) ≫ f)) ≫ (α_ A P Q).inv ≫ ((c ▷ P) ▷ Q) ≫ ((tR ▷ P) ▷ Q) =
      ((c ⊗ₘ (tq ▷ D)) ≫ (tR ⊗ₘ 𝟙 (C' ⊗ D))) ≫ (B' ◁ f) ≫ (α_ B' P Q).inv := by
  slice_lhs 2 3 => rw [← associator_inv_naturality_left]
  slice_lhs 3 4 => rw [← associator_inv_naturality_left]
  slice_lhs 1 2 => rw [whisker_exchange]
  slice_lhs 2 3 => rw [whisker_exchange]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  slice_lhs 1 3 =>
    rw [← Category.assoc, ← comp_whiskerRight, ← whisker_exchange, comp_whiskerRight]
  rw [tensorHom_def', tensorHom_def', MonoidalCategory.whiskerLeft_id, Category.id_comp]
  simp only [Category.assoc]

end MonoidalDiagramHelpers

section ActionTransportPentagon

variable {k : Type w} [CommRing k] {Q : Type uQ} [Group Q]
  {C₁ : Type u₁} [Category.{v₁} C₁] [Preadditive C₁] [Linear k C₁]
  [MonoidalCategory C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Preadditive C₂] [Linear k C₂]
  [MonoidalCategory C₂]
  (E : C₁ ≌ C₂) [E.functor.Additive] [E.functor.Linear k] [E.functor.Monoidal]

private lemma transportActIso_inv_comp_transportCompNatIso
    (F G : LinearMonoidalAutoequiv k C₁) (X : C₂) :
    (transportActIso E F (G.equiv.functor.obj (E.inverse.obj X))).inv ≫
        (transportCompNatIso E F G).hom.app X =
      𝟙 (E.functor.obj (F.equiv.functor.obj (G.equiv.functor.obj (E.inverse.obj X)))) := by
  change E.functor.map (F.equiv.functor.map (E.unitIso.hom.app
        (G.equiv.functor.obj (E.inverse.obj X)))) ≫
      E.functor.map (F.equiv.functor.map (E.unitIso.inv.app
        (G.equiv.functor.obj (E.inverse.obj X)))) =
      𝟙 (E.functor.obj (F.equiv.functor.obj (G.equiv.functor.obj (E.inverse.obj X))))
  rw [← E.functor.map_comp, ← F.equiv.functor.map_comp, Iso.hom_inv_id_app]
  erw [F.equiv.functor.map_id, E.functor.map_id]
  rfl

omit [Preadditive C₂] [Linear k C₂] [E.functor.Additive] [E.functor.Linear k] in
private lemma transportAssoc_lhs_core {π : NormalizedFourCocycle Q k}
    (α : AnomalousAction k Q C₁ π) (q r s : Q) (X : C₂)
    (comp_rs : (α.act r).equiv.functor.obj ((α.act s).equiv.functor.obj (E.inverse.obj X)) ⊗
        (α.comp r s).obj ⟶
      (α.comp r s).obj ⊗ (α.act (r * s)).equiv.functor.obj (E.inverse.obj X))
    (comp_qrs : (α.act q).equiv.functor.obj ((α.act (r * s)).equiv.functor.obj (E.inverse.obj X)) ⊗
        (α.comp q (r * s)).obj ⟶
      (α.comp q (r * s)).obj ⊗ (α.act (q * (r * s))).equiv.functor.obj (E.inverse.obj X))
    (f_assoc : (α.act q).equiv.functor.obj (α.comp r s).obj ⊗ (α.comp q (r * s)).obj ⟶
      (α.comp q r).obj ⊗ (α.comp (q * r) s).obj) :
    let X₀ := E.inverse.obj X
    let Fq := (α.act q).equiv.functor
    let Fr := (α.act r).equiv.functor
    let Fs := (α.act s).equiv.functor
    let Frs := (α.act (r * s)).equiv.functor
    let Fq_rs := (α.act (q * (r * s))).equiv.functor
    let Fqr_s := (α.act ((q * r) * s)).equiv.functor
    let R₀ := Fr.obj (Fs.obj X₀)
    let Crs := (α.comp r s).obj
    let Cqrs := (α.comp q (r * s)).obj
    let m₁ := Functor.LaxMonoidal.μ E.functor (Fq.obj Crs) Cqrs
    let d₂ := Functor.OplaxMonoidal.δ E.functor (α.comp q r).obj (α.comp (q * r) s).obj
    let e_mul : Fq_rs.obj X₀ ⟶ Fqr_s.obj X₀ :=
      eqToHom (congrArg (fun g ↦ g.equiv.functor.obj X₀) (congrArg α.act (mul_assoc q r s).symm))
    let lhsC₁ :
        Fq.obj R₀ ⊗ (Fq.obj Crs ⊗ Cqrs) ⟶
          ((α.comp q r).obj ⊗ (α.comp (q * r) s).obj) ⊗ Fqr_s.obj X₀ :=
      (α_ (Fq.obj R₀) (Fq.obj Crs) Cqrs).inv ≫
        ((Functor.LaxMonoidal.μ Fq R₀ Crs ≫ Fq.map comp_rs ≫
          Functor.OplaxMonoidal.δ Fq Crs (Frs.obj X₀)) ▷ Cqrs) ≫
        (α_ (Fq.obj Crs) (Fq.obj (Frs.obj X₀)) Cqrs).hom ≫
        (Fq.obj Crs ◁ comp_qrs) ≫
        (α_ (Fq.obj Crs) Cqrs (Fq_rs.obj X₀)).inv ≫
        ((Fq.obj Crs ⊗ Cqrs) ◁ e_mul) ≫
        (f_assoc ▷ Fqr_s.obj X₀)
    (α_ (E.functor.obj (Fq.obj R₀)) (E.functor.obj (Fq.obj Crs)) (E.functor.obj Cqrs)).inv ≫
        (Functor.LaxMonoidal.μ E.functor (Fq.obj R₀) (Fq.obj Crs) ▷ E.functor.obj Cqrs) ≫
        (E.functor.map (Functor.LaxMonoidal.μ Fq R₀ Crs ≫ Fq.map comp_rs ≫
            Functor.OplaxMonoidal.δ Fq Crs (Frs.obj X₀)) ▷ E.functor.obj Cqrs) ≫
        (Functor.OplaxMonoidal.δ E.functor (Fq.obj Crs) (Fq.obj (Frs.obj X₀)) ▷
          E.functor.obj Cqrs) ≫
        (α_ (E.functor.obj (Fq.obj Crs)) (E.functor.obj (Fq.obj (Frs.obj X₀)))
          (E.functor.obj Cqrs)).hom ≫
        (E.functor.obj (Fq.obj Crs) ◁
          Functor.LaxMonoidal.μ E.functor (Fq.obj (Frs.obj X₀)) Cqrs) ≫
        (E.functor.obj (Fq.obj Crs) ◁ E.functor.map comp_qrs) ≫
        (E.functor.obj (Fq.obj Crs) ◁ Functor.OplaxMonoidal.δ E.functor Cqrs (Fq_rs.obj X₀)) ≫
        (α_ (E.functor.obj (Fq.obj Crs)) (E.functor.obj Cqrs) (E.functor.obj (Fq_rs.obj X₀))).inv ≫
        ((E.functor.obj (Fq.obj Crs) ⊗ E.functor.obj Cqrs) ◁ E.functor.map e_mul) ≫
        (m₁ ▷ E.functor.obj (Fqr_s.obj X₀)) ≫
        (E.functor.map f_assoc ▷ E.functor.obj (Fqr_s.obj X₀)) ≫
        (d₂ ▷ E.functor.obj (Fqr_s.obj X₀)) =
      (E.functor.obj (Fq.obj R₀) ◁ m₁) ≫
        Functor.LaxMonoidal.μ E.functor (Fq.obj R₀) (Fq.obj Crs ⊗ Cqrs) ≫
        E.functor.map lhsC₁ ≫
        Functor.OplaxMonoidal.δ E.functor ((α.comp q r).obj ⊗ (α.comp (q * r) s).obj)
          (Fqr_s.obj X₀) ≫
        (d₂ ▷ E.functor.obj (Fqr_s.obj X₀)) := by
  dsimp only
  let X₀ := E.inverse.obj X
  let Fq := (α.act q).equiv.functor
  let Fr := (α.act r).equiv.functor
  let Fs := (α.act s).equiv.functor
  let Frs := (α.act (r * s)).equiv.functor
  let Fq_rs := (α.act (q * (r * s))).equiv.functor
  let Fqr_s := (α.act ((q * r) * s)).equiv.functor
  let R₀ := Fr.obj (Fs.obj X₀)
  let Crs := (α.comp r s).obj
  let Cqrs := (α.comp q (r * s)).obj
  let e_mul : Fq_rs.obj X₀ ⟶ Fqr_s.obj X₀ :=
    eqToHom (congrArg (fun g ↦ g.equiv.functor.obj X₀) (congrArg α.act (mul_assoc q r s).symm))
  symm
  rw [E.functor.map_comp, E.functor.map_comp, E.functor.map_comp, E.functor.map_comp,
    E.functor.map_comp, E.functor.map_comp]
  simp only [Category.assoc]
  generalize (Functor.LaxMonoidal.μ Fq R₀ Crs ≫ Fq.map comp_rs ≫
    Functor.OplaxMonoidal.δ Fq Crs (Frs.obj X₀)) = map_rs
  slice_lhs 1 3 => rw [monoidal_μ_comp_map_assoc_inv_cancel]
  simp only [Category.assoc]
  have hnatL1 :
      Functor.LaxMonoidal.μ E.functor (Fq.obj R₀ ⊗ Fq.obj Crs) Cqrs ≫
          E.functor.map (map_rs ▷ Cqrs) =
        (E.functor.map map_rs ▷ E.functor.obj Cqrs) ≫
          Functor.LaxMonoidal.μ E.functor (Fq.obj Crs ⊗ Fq.obj (Frs.obj X₀)) Cqrs :=
    (Functor.LaxMonoidal.μ_natural_left E.functor map_rs Cqrs).symm
  slice_lhs 3 4 => rw [hnatL1]
  simp only [Category.assoc]
  slice_lhs 4 5 => rw [monoidal_μ_comp_map_assoc_hom]
  simp only [Category.assoc]
  have hnatR1 :
      Functor.LaxMonoidal.μ E.functor (Fq.obj Crs) (Fq.obj (Frs.obj X₀) ⊗ Cqrs) ≫
          E.functor.map (Fq.obj Crs ◁ comp_qrs) =
        (E.functor.obj (Fq.obj Crs) ◁ E.functor.map comp_qrs) ≫
          Functor.LaxMonoidal.μ E.functor (Fq.obj Crs) (Cqrs ⊗ Fq_rs.obj X₀) :=
    (Functor.LaxMonoidal.μ_natural_right E.functor (Fq.obj Crs) comp_qrs).symm
  slice_lhs 7 8 => rw [hnatR1]
  simp only [Category.assoc]
  slice_lhs 8 9 => rw [monoidal_μ_comp_map_assoc_inv]
  simp only [Category.assoc]
  slice_lhs 11 12 => rw [← Functor.LaxMonoidal.μ_natural_right]
  simp only [Category.assoc]
  slice_lhs 10 11 => rw [← whisker_exchange]
  simp only [Category.assoc]
  slice_lhs 12 13 => rw [← Functor.LaxMonoidal.μ_natural_left]
  simp only [Category.assoc]
  slice_lhs 13 14 => rw [Functor.Monoidal.μ_δ]
  simp only [Category.id_comp]
  rfl

omit [Preadditive C₂] [Linear k C₂] [E.functor.Additive] [E.functor.Linear k] in
private lemma transportAssoc_rhs_core {π : NormalizedFourCocycle Q k}
    (α : AnomalousAction k Q C₁ π) (q r s : Q) (X : C₂)
    (f_assoc : (α.act q).equiv.functor.obj (α.comp r s).obj ⊗ (α.comp q (r * s)).obj ⟶
      (α.comp q r).obj ⊗ (α.comp (q * r) s).obj) :
    let X₀ := E.inverse.obj X
    let Fq := (α.act q).equiv.functor
    let Fr := (α.act r).equiv.functor
    let Fs := (α.act s).equiv.functor
    let Fqr := (α.act (q * r)).equiv.functor
    let Fqr_s := (α.act ((q * r) * s)).equiv.functor
    let R₀ := Fr.obj (Fs.obj X₀)
    let Cqr := (α.comp q r).obj
    let Cqrs' := (α.comp (q * r) s).obj
    let m₁ := Functor.LaxMonoidal.μ E.functor (Fq.obj (α.comp r s).obj) (α.comp q (r * s)).obj
    let d₂ := Functor.OplaxMonoidal.δ E.functor Cqr Cqrs'
    let comp_qr : Fq.obj R₀ ⊗ Cqr ⟶ Cqr ⊗ Fqr.obj (Fs.obj X₀) :=
      (α.comp q r).iso.hom.app (Fs.obj X₀)
    let comp_qrs : Fqr.obj (Fs.obj X₀) ⊗ Cqrs' ⟶ Cqrs' ⊗ Fqr_s.obj X₀ :=
      (α.comp (q * r) s).iso.hom.app X₀
    let rhsC₁ :
        Fq.obj R₀ ⊗ (Fq.obj (α.comp r s).obj ⊗ (α.comp q (r * s)).obj) ⟶
          (Cqr ⊗ Cqrs') ⊗ Fqr_s.obj X₀ :=
      (Fq.obj R₀ ◁ f_assoc) ≫
        (α_ (Fq.obj R₀) Cqr Cqrs').inv ≫
        (comp_qr ▷ Cqrs') ≫
        (α_ Cqr (Fqr.obj (Fs.obj X₀)) Cqrs').hom ≫
        (Cqr ◁ comp_qrs) ≫
        (α_ Cqr Cqrs' (Fqr_s.obj X₀)).inv
    (E.functor.obj (Fq.obj R₀) ◁ m₁) ≫
        (E.functor.obj (Fq.obj R₀) ◁ E.functor.map f_assoc) ≫
        (E.functor.obj (Fq.obj R₀) ◁ d₂) ≫
        (α_ (E.functor.obj (Fq.obj R₀)) (E.functor.obj Cqr) (E.functor.obj Cqrs')).inv ≫
        (Functor.LaxMonoidal.μ E.functor (Fq.obj R₀) Cqr ▷ E.functor.obj Cqrs') ≫
        (E.functor.map comp_qr ▷ E.functor.obj Cqrs') ≫
        (Functor.OplaxMonoidal.δ E.functor Cqr (Fqr.obj (Fs.obj X₀)) ▷ E.functor.obj Cqrs') ≫
        (α_ (E.functor.obj Cqr) (E.functor.obj (Fqr.obj (Fs.obj X₀))) (E.functor.obj Cqrs')).hom ≫
        (E.functor.obj Cqr ◁ Functor.LaxMonoidal.μ E.functor (Fqr.obj (Fs.obj X₀)) Cqrs') ≫
        (E.functor.obj Cqr ◁ E.functor.map comp_qrs) ≫
        (E.functor.obj Cqr ◁ Functor.OplaxMonoidal.δ E.functor Cqrs' (Fqr_s.obj X₀)) ≫
        (α_ (E.functor.obj Cqr) (E.functor.obj Cqrs') (E.functor.obj (Fqr_s.obj X₀))).inv =
      (E.functor.obj (Fq.obj R₀) ◁ m₁) ≫
        Functor.LaxMonoidal.μ E.functor (Fq.obj R₀)
          (Fq.obj (α.comp r s).obj ⊗ (α.comp q (r * s)).obj) ≫
        E.functor.map rhsC₁ ≫
        Functor.OplaxMonoidal.δ E.functor (Cqr ⊗ Cqrs') (Fqr_s.obj X₀) ≫
        (d₂ ▷ E.functor.obj (Fqr_s.obj X₀)) := by
  dsimp only
  let X₀ := E.inverse.obj X
  let Fq := (α.act q).equiv.functor
  let Fr := (α.act r).equiv.functor
  let Fs := (α.act s).equiv.functor
  let Fqr := (α.act (q * r)).equiv.functor
  let Fqr_s := (α.act ((q * r) * s)).equiv.functor
  let R₀ := Fr.obj (Fs.obj X₀)
  let Cqr := (α.comp q r).obj
  let Cqrs' := (α.comp (q * r) s).obj
  let comp_qr : Fq.obj R₀ ⊗ Cqr ⟶ Cqr ⊗ Fqr.obj (Fs.obj X₀) :=
    (α.comp q r).iso.hom.app (Fs.obj X₀)
  let comp_qrs : Fqr.obj (Fs.obj X₀) ⊗ Cqrs' ⟶ Cqrs' ⊗ Fqr_s.obj X₀ :=
    (α.comp (q * r) s).iso.hom.app X₀
  symm
  rw [E.functor.map_comp, E.functor.map_comp, E.functor.map_comp, E.functor.map_comp,
    E.functor.map_comp]
  simp only [Category.assoc]
  slice_lhs 2 3 => rw [← Functor.LaxMonoidal.μ_natural_right]
  simp only [Category.assoc]
  slice_lhs 3 4 => rw [monoidal_μ_comp_map_assoc_inv]
  simp only [Category.assoc]
  have hnatL :
      Functor.LaxMonoidal.μ E.functor (Fq.obj R₀ ⊗ Cqr) Cqrs' ≫
          E.functor.map (comp_qr ▷ Cqrs') =
        (E.functor.map comp_qr ▷ E.functor.obj Cqrs') ≫
          Functor.LaxMonoidal.μ E.functor (Cqr ⊗ Fqr.obj (Fs.obj X₀)) Cqrs' :=
    (Functor.LaxMonoidal.μ_natural_left E.functor comp_qr Cqrs').symm
  slice_lhs 6 7 => rw [hnatL]
  simp only [Category.assoc]
  slice_lhs 7 8 => rw [monoidal_μ_comp_map_assoc_hom]
  simp only [Category.assoc]
  have hnatR :
      Functor.LaxMonoidal.μ E.functor Cqr (Fqr.obj (Fs.obj X₀) ⊗ Cqrs') ≫
          E.functor.map (Cqr ◁ comp_qrs) =
        (E.functor.obj Cqr ◁ E.functor.map comp_qrs) ≫
          Functor.LaxMonoidal.μ E.functor Cqr (Cqrs' ⊗ Fqr_s.obj X₀) :=
    (Functor.LaxMonoidal.μ_natural_right E.functor Cqr comp_qrs).symm
  slice_lhs 10 11 => rw [hnatR]
  simp only [Category.assoc]
  slice_lhs 11 14 => rw [monoidal_μ_comp_map_assoc_inv_δ]

/-- Reduce the `LHS` of `transportAssoc_comm` to `front ≫ E.functor.map lhsC₁ ≫ δ E ≫ (d₂ ▷ _)`.
-/
private lemma transportAssoc_comm_lhs {π : NormalizedFourCocycle Q k}
    (α : AnomalousAction k Q C₁ π) (q r s : Q) (X : C₂)
    (f_assoc : (α.act q).equiv.functor.obj (α.comp r s).obj ⊗ (α.comp q (r * s)).obj ⟶
      (α.comp q r).obj ⊗ (α.comp (q * r) s).obj) :
    let : E.inverse.Monoidal := E.inverseMonoidal
    let X₀ := E.inverse.obj X
    let Fq := (α.act q).equiv.functor
    let Fr := (α.act r).equiv.functor
    let Fs := (α.act s).equiv.functor
    let Frs := (α.act (r * s)).equiv.functor
    let Fq_rs := (α.act (q * (r * s))).equiv.functor
    let Fqr_s := (α.act ((q * r) * s)).equiv.functor
    let Tq := (transportAutoequiv E (α.act q)).equiv.functor
    let R₀ := Fr.obj (Fs.obj X₀)
    let Crs := (α.comp r s).obj
    let Cqrs := (α.comp q (r * s)).obj
    let Cqr := (α.comp q r).obj
    let Cqrs' := (α.comp (q * r) s).obj
    let tq := transportActIso E (α.act q) Crs
    let tR₀ := transportActIso E (α.act q) R₀
    let c₁ := (transportCompNatIso E (α.act r) (α.act s)).hom.app X
    let m₁ := Functor.LaxMonoidal.μ E.functor (Fq.obj Crs) Cqrs
    let d₂ := Functor.OplaxMonoidal.δ E.functor Cqr Cqrs'
    let h : (Tq.obj (E.functor.obj Crs) ⊗ E.functor.obj Cqrs) ⟶
        (E.functor.obj Cqr ⊗ E.functor.obj Cqrs') :=
      (tq.hom ▷ E.functor.obj Cqrs) ≫ m₁ ≫ E.functor.map f_assoc ≫ d₂
    let e_mul : Fq_rs.obj X₀ ⟶ Fqr_s.obj X₀ :=
      eqToHom (congrArg (fun g ↦ g.equiv.functor.obj X₀) (congrArg α.act (mul_assoc q r s).symm))
    let lhsC₁ :
        Fq.obj R₀ ⊗ (Fq.obj Crs ⊗ Cqrs) ⟶ (Cqr ⊗ Cqrs') ⊗ Fqr_s.obj X₀ :=
      (α_ (Fq.obj R₀) (Fq.obj Crs) Cqrs).inv ≫
        ((Functor.LaxMonoidal.μ Fq R₀ Crs ≫ Fq.map ((α.comp r s).iso.hom.app X₀) ≫
          Functor.OplaxMonoidal.δ Fq Crs (Frs.obj X₀)) ▷ Cqrs) ≫
        (α_ (Fq.obj Crs) (Fq.obj (Frs.obj X₀)) Cqrs).hom ≫
        (Fq.obj Crs ◁ (α.comp q (r * s)).iso.hom.app X₀) ≫
        (α_ (Fq.obj Crs) Cqrs (Fq_rs.obj X₀)).inv ≫
        ((Fq.obj Crs ⊗ Cqrs) ◁ e_mul) ≫
        (f_assoc ▷ Fqr_s.obj X₀)
    let front :
        (Tq.obj ((transportAutoequiv E (α.act r)).equiv.functor.obj
              ((transportAutoequiv E (α.act s)).equiv.functor.obj X)) ⊗
            (Tq.obj (E.functor.obj Crs) ⊗ E.functor.obj Cqrs)) ⟶
          E.functor.obj (Fq.obj R₀ ⊗ (Fq.obj Crs ⊗ Cqrs)) :=
      ((Tq.map c₁ ⊗ₘ (tq.hom ▷ E.functor.obj Cqrs)) ≫ (tR₀.hom ⊗ₘ 𝟙 _)) ≫
        (E.functor.obj (Fq.obj R₀) ◁ Functor.LaxMonoidal.μ E.functor (Fq.obj Crs) Cqrs) ≫
        Functor.LaxMonoidal.μ E.functor (Fq.obj R₀) (Fq.obj Crs ⊗ Cqrs)
    (((LinearPseudonaturalIso.vcomp
          (LinearPseudonaturalIso.whiskerLeft (transportAutoequiv E (α.act q))
            (transportedComp E α r s))
          (transportedComp E α q (r * s))).reassocSource.castTarget
        (congrArg (fun g ↦ transportAutoequiv E (α.act g)) (mul_assoc q r s).symm)).iso.hom.app X ≫
      (h ▷ (transportAutoequiv E (α.act ((q * r) * s))).equiv.functor.obj X)) =
    front ≫ E.functor.map lhsC₁ ≫
      Functor.OplaxMonoidal.δ E.functor (Cqr ⊗ Cqrs') (Fqr_s.obj X₀) ≫
      (d₂ ▷ E.functor.obj (Fqr_s.obj X₀)) := by
  dsimp only
  let : E.inverse.Monoidal := E.inverseMonoidal
  let X₀ := E.inverse.obj X
  let Fq := (α.act q).equiv.functor
  let Fr := (α.act r).equiv.functor
  let Fs := (α.act s).equiv.functor
  let Frs := (α.act (r * s)).equiv.functor
  let Fq_rs := (α.act (q * (r * s))).equiv.functor
  let Fqr_s := (α.act ((q * r) * s)).equiv.functor
  let Tq := (transportAutoequiv E (α.act q)).equiv.functor
  let Tr := (transportAutoequiv E (α.act r)).equiv.functor
  let Ts := (transportAutoequiv E (α.act s)).equiv.functor
  let R₀ := Fr.obj (Fs.obj X₀)
  let Crs := (α.comp r s).obj
  let Cqrs := (α.comp q (r * s)).obj
  let tq := transportActIso E (α.act q) Crs
  let tR₀ := transportActIso E (α.act q) R₀
  let tFrs := transportActIso E (α.act q) (Frs.obj X₀)
  let tFrs_inv : E.functor.obj (Fq.obj (Frs.obj X₀)) ⟶ Tq.obj (E.functor.obj (Frs.obj X₀)) :=
    tFrs.inv
  let c₁ : Tr.obj (Ts.obj X) ⟶ E.functor.obj R₀ :=
    (transportCompNatIso E (α.act r) (α.act s)).hom.app X
  let c₂ : Tq.obj (E.functor.obj (Frs.obj X₀)) ⟶ E.functor.obj (Fq.obj (Frs.obj X₀)) :=
    (transportCompNatIso E (α.act q) (α.act (r * s))).hom.app X
  let m₁ := Functor.LaxMonoidal.μ E.functor (Fq.obj Crs) Cqrs
  let d₂ := Functor.OplaxMonoidal.δ E.functor (α.comp q r).obj (α.comp (q * r) s).obj
  let e_mul : Fq_rs.obj X₀ ⟶ Fqr_s.obj X₀ :=
    eqToHom (congrArg (fun g ↦ g.equiv.functor.obj X₀) (congrArg α.act (mul_assoc q r s).symm))
  let comp_rs : R₀ ⊗ Crs ⟶ Crs ⊗ Frs.obj X₀ := (α.comp r s).iso.hom.app X₀
  let comp_qrs : Fq.obj (Frs.obj X₀) ⊗ Cqrs ⟶ Cqrs ⊗ Fq_rs.obj X₀ :=
    (α.comp q (r * s)).iso.hom.app X₀
  let wl : (Tq.obj (Tr.obj (Ts.obj X)) ⊗ Tq.obj (E.functor.obj Crs)) ⊗ E.functor.obj Cqrs ⟶
      (Tq.obj (E.functor.obj Crs) ⊗ Tq.obj (E.functor.obj (Frs.obj X₀))) ⊗ E.functor.obj Cqrs :=
    (Functor.LaxMonoidal.μ Tq (Tr.obj (Ts.obj X)) (E.functor.obj Crs) ≫
      Tq.map ((transportedComp E α r s).iso.hom.app X) ≫
      Functor.OplaxMonoidal.δ Tq (E.functor.obj Crs)
        ((transportAutoequiv E (α.act (r * s))).equiv.functor.obj X)) ▷ E.functor.obj Cqrs
  let compQrs : Tq.obj (E.functor.obj (Frs.obj X₀)) ⊗ E.functor.obj Cqrs ⟶
      E.functor.obj Cqrs ⊗ E.functor.obj (Fq_rs.obj X₀) :=
    (transportedComp E α q (r * s)).iso.hom.app X
  have hwl :
      wl =
        ((Tq.map c₁ ▷ Tq.obj (E.functor.obj Crs)) ≫
            (tR₀.hom ⊗ₘ tq.hom) ≫
            Functor.LaxMonoidal.μ E.functor (Fq.obj R₀) (Fq.obj Crs) ≫
            E.functor.map (Functor.LaxMonoidal.μ Fq R₀ Crs ≫ Fq.map comp_rs ≫
              Functor.OplaxMonoidal.δ Fq Crs (Frs.obj X₀)) ≫
            Functor.OplaxMonoidal.δ E.functor (Fq.obj Crs) (Fq.obj (Frs.obj X₀)) ≫
            (tq.inv ⊗ₘ tFrs_inv)) ▷ E.functor.obj Cqrs :=
    congrArg (· ▷ E.functor.obj Cqrs) (transport_whiskerLeft_comp_iso_hom E α q r s X)
  have hcomp_qrs :
      compQrs =
        (c₂ ▷ E.functor.obj Cqrs) ≫
          Functor.LaxMonoidal.μ E.functor (Fq.obj (Frs.obj X₀)) Cqrs ≫
          E.functor.map comp_qrs ≫
          Functor.OplaxMonoidal.δ E.functor Cqrs (Fq_rs.obj X₀) :=
    transportedComp_iso_hom_app E α q (r * s) X
  dsimp only [LinearPseudonaturalIso.castTarget_iso_hom_app,
    LinearPseudonaturalIso.reassocSource_iso_hom_app, LinearPseudonaturalIso.vcomp_iso_hom_app]
  rw [LinearPseudonaturalIso.whiskerLeft_iso_hom_app]
  rw [eqToHom_transportAutoequiv E (congrArg α.act (mul_assoc q r s).symm) X]
  change ((((α_ (Tq.obj (Tr.obj (Ts.obj X))) (Tq.obj (E.functor.obj Crs))
      (E.functor.obj Cqrs)).inv ≫
    wl ≫
    (α_ (Tq.obj (E.functor.obj Crs)) (Tq.obj (E.functor.obj (Frs.obj X₀)))
      (E.functor.obj Cqrs)).hom ≫
    (Tq.obj (E.functor.obj Crs) ◁ compQrs) ≫
    (α_ (Tq.obj (E.functor.obj Crs)) (E.functor.obj Cqrs)
      (E.functor.obj (Fq_rs.obj X₀))).inv) ≫
    ((Tq.obj (E.functor.obj Crs) ⊗ E.functor.obj Cqrs) ◁ E.functor.map e_mul)) ≫
    (((tq.hom ▷ E.functor.obj Cqrs) ≫ m₁ ≫ E.functor.map f_assoc ≫ d₂) ▷
      E.functor.obj (Fqr_s.obj X₀))) = _
  rw [hwl, hcomp_qrs]
  dsimp only [Tq, Tr, Ts, R₀, Crs, Cqrs, Fq, Fr, Fs, Frs, Fq_rs, Fqr_s, X₀]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  generalize hmap_rs :
    (Functor.LaxMonoidal.μ (α.act q).equiv.functor
        ((α.act r).equiv.functor.obj ((α.act s).equiv.functor.obj (E.inverse.obj X)))
        (α.comp r s).obj ≫
      (α.act q).equiv.functor.map comp_rs ≫
      Functor.OplaxMonoidal.δ (α.act q).equiv.functor (α.comp r s).obj
        ((α.act (r * s)).equiv.functor.obj (E.inverse.obj X))) = map_rs
  slice_lhs 1 3 => rw [assoc_inv_whisker_front_lhs]
  simp only [Category.assoc]
  slice_lhs 7 10 =>
    rw [tensor_whisker_mid_cancel tq.inv tFrs_inv c₂
      (transportActIso_inv_comp_transportCompNatIso E (α.act q) (α.act (r * s)) X)
      (Functor.LaxMonoidal.μ E.functor (Fq.obj (Frs.obj X₀)) Cqrs)]
  simp only [Category.assoc]
  slice_lhs 9 14 =>
    rw [whisker_cancel_assoc_inv tq.inv tq.hom tq.inv_hom_id
      (E.functor.map comp_qrs)
      (Functor.OplaxMonoidal.δ E.functor Cqrs (Fq_rs.obj X₀)) (E.functor.map e_mul)]
  simp only [Category.assoc]
  have hcore := transportAssoc_lhs_core E α q r s X comp_rs comp_qrs f_assoc
  dsimp only at hcore
  rw [hmap_rs] at hcore
  slice_lhs 3 15 => exact hcore
  rw [← hmap_rs]
  repeat rw [comp_whiskerRight]
  repeat rw [Category.assoc]
  rfl

/-- Reduce the `RHS` of `transportAssoc_comm` to the same front prefix composed with
`E.functor.map rhsC₁ ≫ δ E ≫ (d₂ ▷ _)`. -/
private lemma transportAssoc_comm_rhs {π : NormalizedFourCocycle Q k}
    (α : AnomalousAction k Q C₁ π) (q r s : Q) (X : C₂)
    (f_assoc : (α.act q).equiv.functor.obj (α.comp r s).obj ⊗ (α.comp q (r * s)).obj ⟶
      (α.comp q r).obj ⊗ (α.comp (q * r) s).obj) :
    let : E.inverse.Monoidal := E.inverseMonoidal
    let X₀ := E.inverse.obj X
    let Fq := (α.act q).equiv.functor
    let Fr := (α.act r).equiv.functor
    let Fs := (α.act s).equiv.functor
    let Fqr := (α.act (q * r)).equiv.functor
    let Fqr_s := (α.act ((q * r) * s)).equiv.functor
    let Tq := (transportAutoequiv E (α.act q)).equiv.functor
    let R₀ := Fr.obj (Fs.obj X₀)
    let Crs := (α.comp r s).obj
    let Cqrs := (α.comp q (r * s)).obj
    let Cqr := (α.comp q r).obj
    let Cqrs' := (α.comp (q * r) s).obj
    let tq := transportActIso E (α.act q) Crs
    let tR₀ := transportActIso E (α.act q) R₀
    let c₁ := (transportCompNatIso E (α.act r) (α.act s)).hom.app X
    let m₁ := Functor.LaxMonoidal.μ E.functor (Fq.obj Crs) Cqrs
    let d₂ := Functor.OplaxMonoidal.δ E.functor Cqr Cqrs'
    let h : (Tq.obj (E.functor.obj Crs) ⊗ E.functor.obj Cqrs) ⟶
        (E.functor.obj Cqr ⊗ E.functor.obj Cqrs') :=
      (tq.hom ▷ E.functor.obj Cqrs) ≫ m₁ ≫ E.functor.map f_assoc ≫ d₂
    let rhsC₁ :
        Fq.obj R₀ ⊗ (Fq.obj Crs ⊗ Cqrs) ⟶ (Cqr ⊗ Cqrs') ⊗ Fqr_s.obj X₀ :=
      (Fq.obj R₀ ◁ f_assoc) ≫
        (α_ (Fq.obj R₀) Cqr Cqrs').inv ≫
        ((α.comp q r).iso.hom.app (Fs.obj X₀) ▷ Cqrs') ≫
        (α_ Cqr (Fqr.obj (Fs.obj X₀)) Cqrs').hom ≫
        (Cqr ◁ (α.comp (q * r) s).iso.hom.app X₀) ≫
        (α_ Cqr Cqrs' (Fqr_s.obj X₀)).inv
    let front :
        (Tq.obj ((transportAutoequiv E (α.act r)).equiv.functor.obj
              ((transportAutoequiv E (α.act s)).equiv.functor.obj X)) ⊗
            (Tq.obj (E.functor.obj Crs) ⊗ E.functor.obj Cqrs)) ⟶
          E.functor.obj (Fq.obj R₀ ⊗ (Fq.obj Crs ⊗ Cqrs)) :=
      ((Tq.map c₁ ⊗ₘ (tq.hom ▷ E.functor.obj Cqrs)) ≫ (tR₀.hom ⊗ₘ 𝟙 _)) ≫
        (E.functor.obj (Fq.obj R₀) ◁ Functor.LaxMonoidal.μ E.functor (Fq.obj Crs) Cqrs) ≫
        Functor.LaxMonoidal.μ E.functor (Fq.obj R₀) (Fq.obj Crs ⊗ Cqrs)
    ((Tq.obj ((transportAutoequiv E (α.act r)).equiv.functor.obj
            ((transportAutoequiv E (α.act s)).equiv.functor.obj X)) ◁ h) ≫
        (LinearPseudonaturalIso.vcomp
          (LinearPseudonaturalIso.whiskerRight (transportedComp E α q r)
            (transportAutoequiv E (α.act s)))
          (transportedComp E α (q * r) s)).iso.hom.app X) =
    front ≫ E.functor.map rhsC₁ ≫
      Functor.OplaxMonoidal.δ E.functor (Cqr ⊗ Cqrs') (Fqr_s.obj X₀) ≫
      (d₂ ▷ E.functor.obj (Fqr_s.obj X₀)) := by
  dsimp only
  let : E.inverse.Monoidal := E.inverseMonoidal
  let X₀ := E.inverse.obj X
  let Fq := (α.act q).equiv.functor
  let Fr := (α.act r).equiv.functor
  let Fs := (α.act s).equiv.functor
  let Fqr := (α.act (q * r)).equiv.functor
  let Fqr_s := (α.act ((q * r) * s)).equiv.functor
  let Tq := (transportAutoequiv E (α.act q)).equiv.functor
  let Tr := (transportAutoequiv E (α.act r)).equiv.functor
  let Ts := (transportAutoequiv E (α.act s)).equiv.functor
  let R₀ := Fr.obj (Fs.obj X₀)
  let Crs := (α.comp r s).obj
  let Cqrs := (α.comp q (r * s)).obj
  let Cqr := (α.comp q r).obj
  let Cqrs' := (α.comp (q * r) s).obj
  let tq := transportActIso E (α.act q) Crs
  let tR₀ := transportActIso E (α.act q) R₀
  let tqrFs := transportActIso E (α.act (q * r)) (Fs.obj X₀)
  let tqrTs : (transportAutoequiv E (α.act (q * r))).equiv.functor.obj (Ts.obj X) ≅
    E.functor.obj (Fqr.obj (Fs.obj X₀)) := tqrFs
  let c₁ : Tr.obj (Ts.obj X) ⟶ E.functor.obj R₀ :=
    (transportCompNatIso E (α.act r) (α.act s)).hom.app X
  let c₃ : (transportAutoequiv E (α.act (q * r))).equiv.functor.obj (Ts.obj X) ⟶
    E.functor.obj (Fqr.obj (Fs.obj X₀)) :=
    (transportCompNatIso E (α.act (q * r)) (α.act s)).hom.app X
  let m₁ := Functor.LaxMonoidal.μ E.functor (Fq.obj Crs) Cqrs
  let d₂ := Functor.OplaxMonoidal.δ E.functor Cqr Cqrs'
  let comp_qr : Fq.obj R₀ ⊗ Cqr ⟶ Cqr ⊗ Fqr.obj (Fs.obj X₀) :=
    (α.comp q r).iso.hom.app (Fs.obj X₀)
  let comp_qrs : Fqr.obj (Fs.obj X₀) ⊗ Cqrs' ⟶ Cqrs' ⊗ Fqr_s.obj X₀ :=
    (α.comp (q * r) s).iso.hom.app X₀
  have hcomp_qr :
      (transportedComp E α q r).iso.hom.app (Ts.obj X) =
        (((Tq.map c₁ ≫ tR₀.hom) ▷ E.functor.obj Cqr) ≫
          Functor.LaxMonoidal.μ E.functor (Fq.obj R₀) Cqr ≫
          E.functor.map comp_qr ≫
          Functor.OplaxMonoidal.δ E.functor Cqr (Fqr.obj (Fs.obj X₀))) ≫
        (E.functor.obj Cqr ◁ tqrTs.inv) := by
    have h0 :
        (transportedComp E α q r).iso.hom.app (Ts.obj X) ≫
            (E.functor.obj Cqr ◁ tqrTs.hom) =
          (((Tq.map c₁ ≫ tR₀.hom) ▷ E.functor.obj Cqr) ≫
            Functor.LaxMonoidal.μ E.functor (Fq.obj R₀) Cqr ≫
            E.functor.map comp_qr ≫
            Functor.OplaxMonoidal.δ E.functor Cqr (Fqr.obj (Fs.obj X₀))) :=
      transportedComp_iso_hom_app_map_obj E α q r (Fs.obj X₀)
    have hinv := congrArg (· ≫ (E.functor.obj Cqr ◁ tqrTs.inv)) h0
    have hsub : (E.functor.obj Cqr ◁ tqrTs.hom) ≫ (E.functor.obj Cqr ◁ tqrTs.inv) =
        𝟙 (E.functor.obj Cqr ⊗
          (transportAutoequiv E (α.act (q * r))).equiv.functor.obj (Ts.obj X)) := by
      rw [← MonoidalCategory.whiskerLeft_comp, tqrTs.hom_inv_id, MonoidalCategory.whiskerLeft_id]
    have hcancel :
        ((transportedComp E α q r).iso.hom.app (Ts.obj X) ≫
            (E.functor.obj Cqr ◁ tqrTs.hom)) ≫ (E.functor.obj Cqr ◁ tqrTs.inv) =
          (transportedComp E α q r).iso.hom.app (Ts.obj X) :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hsub).trans (Category.comp_id _))
    exact hcancel.symm.trans hinv
  let compQr : Tq.obj (Tr.obj (Ts.obj X)) ⊗ E.functor.obj Cqr ⟶
      E.functor.obj Cqr ⊗ (transportAutoequiv E (α.act (q * r))).equiv.functor.obj (Ts.obj X) :=
    (transportedComp E α q r).iso.hom.app (Ts.obj X)
  let compQrs : (transportAutoequiv E (α.act (q * r))).equiv.functor.obj (Ts.obj X) ⊗
        E.functor.obj Cqrs' ⟶
      E.functor.obj Cqrs' ⊗ E.functor.obj (Fqr_s.obj X₀) :=
    (transportedComp E α (q * r) s).iso.hom.app X
  have hcomp_qr' :
      compQr =
        (((Tq.map c₁ ≫ tR₀.hom) ▷ E.functor.obj Cqr) ≫
          Functor.LaxMonoidal.μ E.functor (Fq.obj R₀) Cqr ≫
          E.functor.map comp_qr ≫
          Functor.OplaxMonoidal.δ E.functor Cqr (Fqr.obj (Fs.obj X₀))) ≫
        (E.functor.obj Cqr ◁ tqrTs.inv) := hcomp_qr
  have hcomp_qrs' :
      compQrs =
        (c₃ ▷ E.functor.obj Cqrs') ≫
          Functor.LaxMonoidal.μ E.functor (Fqr.obj (Fs.obj X₀)) Cqrs' ≫
          E.functor.map comp_qrs ≫
          Functor.OplaxMonoidal.δ E.functor Cqrs' (Fqr_s.obj X₀) :=
    transportedComp_iso_hom_app E α (q * r) s X
  dsimp only [LinearPseudonaturalIso.vcomp_iso_hom_app]
  rw [LinearPseudonaturalIso.whiskerRight_iso_hom_app]
  change (Tq.obj (Tr.obj (Ts.obj X)) ◁
      ((tq.hom ▷ E.functor.obj Cqrs) ≫ m₁ ≫ E.functor.map f_assoc ≫ d₂)) ≫
    ((α_ (Tq.obj (Tr.obj (Ts.obj X))) (E.functor.obj Cqr) (E.functor.obj Cqrs')).inv ≫
      (compQr ▷ E.functor.obj Cqrs') ≫
      (α_ (E.functor.obj Cqr)
        ((transportAutoequiv E (α.act (q * r))).equiv.functor.obj (Ts.obj X))
        (E.functor.obj Cqrs')).hom ≫
      (E.functor.obj Cqr ◁ compQrs) ≫
      (α_ (E.functor.obj Cqr) (E.functor.obj Cqrs') (E.functor.obj (Fqr_s.obj X₀))).inv) = _
  rw [hcomp_qr']
  dsimp only [Tq, Tr, Ts, R₀, Crs, Cqrs, Cqr, Cqrs', Fq, Fr, Fs, Fqr, Fqr_s, X₀]
  simp only [comp_whiskerRight, Category.assoc]
  generalize hmid : (m₁ ≫ E.functor.map f_assoc ≫ d₂) = mid
  slice_lhs 1 4 =>
    rw [assoc_inv_whisker_front_rhs (Tq.map c₁) tR₀.hom tq.hom mid]
  subst hmid
  rw [hcomp_qrs']
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hcancel_mid :
      ((E.functor.obj Cqr ◁ tqrTs.inv) ▷ E.functor.obj Cqrs') ≫
          (α_ (E.functor.obj Cqr) ((transportAutoequiv E (α.act (q * r))).equiv.functor.obj
            (Ts.obj X)) (E.functor.obj Cqrs')).hom ≫
          (E.functor.obj Cqr ◁ (c₃ ▷ E.functor.obj Cqrs')) =
        (α_ (E.functor.obj Cqr) (E.functor.obj (Fqr.obj (Fs.obj X₀)))
          (E.functor.obj Cqrs')).hom := by
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← comp_whiskerRight,
      show tqrTs.inv ≫ c₃ = 𝟙 _ from
        transportActIso_inv_comp_transportCompNatIso E (α.act (q * r)) (α.act s) X,
      id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  slice_lhs 10 12 => rw [hcancel_mid]
  simp only [Category.assoc]
  slice_lhs 3 14 => exact transportAssoc_rhs_core E α q r s X f_assoc
  rfl

/-- Modification coherence for `transportAssoc`. -/
theorem transportAssoc_comm {π : NormalizedFourCocycle Q k}
    (α : AnomalousAction k Q C₁ π) (q r s : Q) (X : C₂) :
    let : E.inverse.Monoidal := E.inverseMonoidal
    let σ :=
      ((LinearPseudonaturalIso.vcomp
          (LinearPseudonaturalIso.whiskerLeft (transportAutoequiv E (α.act q))
            (transportedComp E α r s))
          (transportedComp E α q (r * s))).reassocSource.castTarget
        (congrArg (fun g ↦ transportAutoequiv E (α.act g)) (mul_assoc q r s).symm))
    let τ :=
      LinearPseudonaturalIso.vcomp
        (LinearPseudonaturalIso.whiskerRight (transportedComp E α q r)
          (transportAutoequiv E (α.act s)))
        (transportedComp E α (q * r) s)
    let h :=
      (whiskerRightIso (transportActIso E (α.act q) (α.comp r s).obj)
          (E.functor.obj (α.comp q (r * s)).obj) ≪≫
        Functor.Monoidal.μIso E.functor ((α.act q).equiv.functor.obj (α.comp r s).obj)
          (α.comp q (r * s)).obj ≪≫
        E.functor.mapIso (α.assoc q r s).hom ≪≫
        (Functor.Monoidal.μIso E.functor (α.comp q r).obj (α.comp (q * r) s).obj).symm).hom
    σ.iso.hom.app X ≫ (h ▷ (transportAutoequiv E (α.act ((q * r) * s))).equiv.functor.obj X) =
      ((transportAutoequiv E (α.act q)).equiv.functor.obj
          ((transportAutoequiv E (α.act r)).equiv.functor.obj
            ((transportAutoequiv E (α.act s)).equiv.functor.obj X)) ◁ h) ≫
        τ.iso.hom.app X := by
  dsimp only [Iso.trans_hom, whiskerRightIso_hom, Functor.Monoidal.μIso_hom, Functor.mapIso_hom,
    Iso.symm_hom, Functor.Monoidal.μIso_inv]
  let : E.inverse.Monoidal := E.inverseMonoidal
  let f_assoc : (α.act q).equiv.functor.obj (α.comp r s).obj ⊗ (α.comp q (r * s)).obj ⟶
      (α.comp q r).obj ⊗ (α.comp (q * r) s).obj := (α.assoc q r s).hom.hom
  have hL := transportAssoc_comm_lhs E α q r s X f_assoc
  have hR := transportAssoc_comm_rhs E α q r s X f_assoc
  have hcomm := congrArg E.functor.map ((α.assoc q r s).comm (E.inverse.obj X))
  dsimp only [LinearPseudonaturalIso.castTarget_iso_hom_app,
    LinearPseudonaturalIso.reassocSource_iso_hom_app, LinearPseudonaturalIso.vcomp_iso_hom_app,
    LinearPseudonaturalIso.whiskerLeft_iso_hom_app,
    LinearPseudonaturalIso.whiskerRight_iso_hom_app,
    LinearPseudonaturalIso.vcomp_obj, LinearPseudonaturalIso.whiskerLeft_obj,
    LinearPseudonaturalIso.whiskerRight_obj, transportedComp_obj,
    transportedComp_iso_hom_app, LinearMonoidalAutoequiv.comp_functor_obj,
    transportAutoequiv_obj] at hcomm
  refine hL.trans (Eq.trans ?_ hR.symm)
  congr 2
  simpa [f_assoc, Category.assoc] using hcomm

/-- Transported associator modification 3-cell along `E : C₁ ≌ C₂`. -/
def transportAssoc {π : NormalizedFourCocycle Q k} (α : AnomalousAction k Q C₁ π) (q r s : Q) :
    InvertibleModification
      ((LinearPseudonaturalIso.vcomp
          (LinearPseudonaturalIso.whiskerLeft (transportAutoequiv E (α.act q))
            (transportedComp E α r s))
          (transportedComp E α q (r * s))).reassocSource.castTarget
        (congrArg (fun g ↦ transportAutoequiv E (α.act g)) (mul_assoc q r s).symm))
      (LinearPseudonaturalIso.vcomp
        (LinearPseudonaturalIso.whiskerRight (transportedComp E α q r)
          (transportAutoequiv E (α.act s)))
        (transportedComp E α (q * r) s)) where
  hom :=
    whiskerRightIso (transportActIso E (α.act q) (α.comp r s).obj)
        (E.functor.obj (α.comp q (r * s)).obj) ≪≫
      Functor.Monoidal.μIso E.functor ((α.act q).equiv.functor.obj (α.comp r s).obj)
        (α.comp q (r * s)).obj ≪≫
      E.functor.mapIso (α.assoc q r s).hom ≪≫
      (Functor.Monoidal.μIso E.functor (α.comp q r).obj (α.comp (q * r) s).obj).symm
  comm X := transportAssoc_comm E α q r s X

end ActionTransportPentagon

end Papers.arxiv_2505_01826
