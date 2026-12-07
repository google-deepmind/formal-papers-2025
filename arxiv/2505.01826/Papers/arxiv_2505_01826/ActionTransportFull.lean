module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Noah Lanier, "Anomalous Actions of Groups on Tensor Categories", arXiv:2505.01826v2 (2025),
https://arxiv.org/abs/2505.01826. Original paper copyright (c) 2025 Noah Lanier, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2505_01826.ActionTransportPentagon

import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Full Transport of `AnomalousAction` Across Monoidal Equivalences and Kernel Isomorphisms

Completes the transport of a `π`-anomalous `Q`-action `AnomalousAction k Q C₁ π` along any
`k`-linear strong monoidal equivalence `E : C₁ ≌ C₂` by proving the transported Stasheff
pentagonator equation and assembling `transportAnomalousAction`. Specializes to group isomorphisms
`e : K ≃* ρ.ker` for twisted crossed products (`anomalousActionOfKerEquiv` and
`anomalousActionOfKerEquivTrivial`).

## Main declarations

* `transportUnit`: transported unit coherence 2-cell along `E : C₁ ≌ C₂`.
* `transportPentagonator`: transported Stasheff pentagonator coherence equation along `E : C₁ ≌ C₂`.
* `transportAnomalousAction`: transport of `AnomalousAction k Q C₁ π` to `AnomalousAction k Q C₂ π`
  along a `k`-linear strong monoidal equivalence `E : C₁ ≌ C₂`.
* `anomalousActionOfKerEquiv`: `π`-anomalous `Q`-action on
  `TwistedCrossedProduct (A.restrict (ρ.ker.subtype.comp e.toMonoidHom)) ωK` for any kernel
  isomorphism `e : K ≃* ρ.ker`.
* `anomalousActionOfKerEquivTrivial`: untwisted specialization
  (`NormalizedThreeCocycle.trivial K k`) when `ω` vanishes on `ρ.ker`.

## Source correspondence

* `Anomalous_Actions_of_Groups_on_Tensor_Categories.tex`
  (`arXiv:2505.01826v2`): Section 4.1 (`K \cong F_m`, Corollary 4.1) and Section 4.2
  (`ker(ρ) \cong \Z/n\Z`, Example 4.2 and general construction).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

universe w uQ uG uK u u₁ u₂ v v₁ v₂

namespace Papers.arxiv_2505_01826

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped Papers.arxiv_2505_01826

section PentagonHelpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private lemma pent_lhs_cancel {A A' B B' C₁ C₂ P Q : C}
    (tiA : A' ⟶ A) (thA : A ⟶ A') (hA : tiA ≫ thA = 𝟙 A')
    (tiB : B' ⟶ B) (thB : B ⟶ B') (hB : tiB ≫ thB = 𝟙 B')
    (e : C₁ ⟶ C₂) (mB : B' ⊗ C₂ ⟶ P ⊗ Q) :
    ((tiA ⊗ₘ tiB) ▷ C₁) ≫ ((A ⊗ B) ◁ e) ≫ (α_ A B C₂).hom ≫
        (A ◁ ((thB ▷ C₂) ≫ mB)) ≫ (α_ A P Q).inv ≫ ((thA ▷ P) ▷ Q) =
      ((A' ⊗ B') ◁ e) ≫ (α_ A' B' C₂).hom ≫ (A' ◁ mB) ≫ (α_ A' P Q).inv := by
  have hmid :
      (tiA ⊗ₘ (tiB ▷ C₂)) ≫ (A ◁ ((thB ▷ C₂) ≫ mB)) = (A' ◁ mB) ≫ (tiA ▷ (P ⊗ Q)) := by
    rw [tensorHom_def', Category.assoc]
    slice_lhs 2 3 => rw [← whisker_exchange]
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← Category.assoc (tiB ▷ C₂),
      ← comp_whiskerRight, hB, id_whiskerRight, Category.id_comp]
  have h1 :
      ((tiA ⊗ₘ tiB) ▷ C₁) ≫ ((A ⊗ B) ◁ e) = ((A' ⊗ B') ◁ e) ≫ ((tiA ⊗ₘ tiB) ▷ C₂) :=
    (whisker_exchange (tiA ⊗ₘ tiB) e).symm
  have h2 :
      ((tiA ⊗ₘ tiB) ▷ C₂) ≫ (α_ A B C₂).hom = (α_ A' B' C₂).hom ≫ (tiA ⊗ₘ (tiB ▷ C₂)) := by
    simpa only [tensorHom_id] using associator_naturality tiA tiB (𝟙 C₂)
  have h3 :
      (tiA ▷ (P ⊗ Q)) ≫ (α_ A P Q).inv ≫ ((thA ▷ P) ▷ Q) = (α_ A' P Q).inv := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, ← comp_whiskerRight, hA,
      id_whiskerRight, id_whiskerRight, Category.comp_id]
  calc
    ((tiA ⊗ₘ tiB) ▷ C₁) ≫ ((A ⊗ B) ◁ e) ≫ (α_ A B C₂).hom ≫
        (A ◁ ((thB ▷ C₂) ≫ mB)) ≫ (α_ A P Q).inv ≫ ((thA ▷ P) ▷ Q)
      = ((A' ⊗ B') ◁ e) ≫ (((tiA ⊗ₘ tiB) ▷ C₂) ≫ (α_ A B C₂).hom) ≫
          (A ◁ ((thB ▷ C₂) ≫ mB)) ≫ (α_ A P Q).inv ≫ ((thA ▷ P) ▷ Q) := by
        rw [← Category.assoc ((tiA ⊗ₘ tiB) ▷ C₁), h1]; simp only [Category.assoc]
    _ = ((A' ⊗ B') ◁ e) ≫ (α_ A' B' C₂).hom ≫ ((tiA ⊗ₘ (tiB ▷ C₂)) ≫
          (A ◁ ((thB ▷ C₂) ≫ mB))) ≫ (α_ A P Q).inv ≫ ((thA ▷ P) ▷ Q) := by
        rw [h2]; simp only [Category.assoc]
    _ = ((A' ⊗ B') ◁ e) ≫ (α_ A' B' C₂).hom ≫ (A' ◁ mB) ≫
          ((tiA ▷ (P ⊗ Q)) ≫ (α_ A P Q).inv ≫ ((thA ▷ P) ▷ Q)) := by
        rw [hmid]; simp only [Category.assoc]
    _ = ((A' ⊗ B') ◁ e) ≫ (α_ A' B' C₂).hom ≫ (A' ◁ mB) ≫ (α_ A' P Q).inv := by
        rw [h3]

private lemma pent_rhs_cancel {A A' B B' C₁ P Q D D' R S : C}
    (tA : A ⟶ A') (thB : B ⟶ B') (mB : B' ⊗ C₁ ⟶ P ⊗ Q)
    (g : A' ⊗ P ⟶ P ⊗ D') (tiD : D' ⟶ D) (thD : D ⟶ D') (hD : tiD ≫ thD = 𝟙 D')
    (mD : D' ⊗ Q ⟶ R ⊗ S) :
    (α_ A B C₁).hom ≫ (A ◁ ((thB ▷ C₁) ≫ mB)) ≫ (α_ A P Q).inv ≫
        ((((tA ▷ P) ≫ g) ≫ (P ◁ tiD)) ▷ Q) ≫ (α_ P D Q).hom ≫
        (P ◁ ((thD ▷ Q) ≫ mD)) ≫ (α_ P R S).inv =
      ((tA ⊗ₘ thB) ▷ C₁) ≫ (α_ A' B' C₁).hom ≫ (A' ◁ mB) ≫ (α_ A' P Q).inv ≫
        (g ▷ Q) ≫ (α_ P D' Q).hom ≫ (P ◁ mD) ≫ (α_ P R S).inv := by
  have hDcancel :
      ((P ◁ tiD) ▷ Q) ≫ (α_ P D Q).hom ≫ (P ◁ ((thD ▷ Q) ≫ mD)) =
        (α_ P D' Q).hom ≫ (P ◁ mD) := by
    rw [MonoidalCategory.whiskerLeft_comp, associator_naturality_middle_assoc,
      ← Category.assoc (P ◁ (tiD ▷ Q)), ← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight,
      hD, id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have hfront :
      (α_ A B C₁).hom ≫ (A ◁ ((thB ▷ C₁) ≫ mB)) ≫ (α_ A P Q).inv ≫ ((tA ▷ P) ▷ Q) =
        ((tA ⊗ₘ thB) ▷ C₁) ≫ (α_ A' B' C₁).hom ≫ (A' ◁ mB) ≫ (α_ A' P Q).inv := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    slice_lhs 4 5 => rw [← associator_inv_naturality_left]
    slice_lhs 3 4 => rw [whisker_exchange]
    slice_lhs 2 3 => rw [whisker_exchange]
    slice_lhs 1 2 => rw [← associator_naturality_left]
    slice_lhs 2 3 => rw [← associator_naturality_middle]
    slice_lhs 1 2 => rw [← comp_whiskerRight, ← tensorHom_def]
    simp only [Category.assoc]
  rw [comp_whiskerRight, comp_whiskerRight]
  calc
    (α_ A B C₁).hom ≫ (A ◁ ((thB ▷ C₁) ≫ mB)) ≫ (α_ A P Q).inv ≫
        (((tA ▷ P) ▷ Q ≫ g ▷ Q) ≫ (P ◁ tiD) ▷ Q) ≫ (α_ P D Q).hom ≫
        (P ◁ ((thD ▷ Q) ≫ mD)) ≫ (α_ P R S).inv
      = ((α_ A B C₁).hom ≫ (A ◁ ((thB ▷ C₁) ≫ mB)) ≫ (α_ A P Q).inv ≫ ((tA ▷ P) ▷ Q)) ≫
          (g ▷ Q) ≫ (((P ◁ tiD) ▷ Q) ≫ (α_ P D Q).hom ≫ (P ◁ ((thD ▷ Q) ≫ mD))) ≫
          (α_ P R S).inv := by
        simp only [Category.assoc]
    _ = ((tA ⊗ₘ thB) ▷ C₁) ≫ (α_ A' B' C₁).hom ≫ (A' ◁ mB) ≫ (α_ A' P Q).inv ≫
          (g ▷ Q) ≫ (α_ P D' Q).hom ≫ (P ◁ mD) ≫ (α_ P R S).inv := by
        rw [hfront, hDcancel]; simp only [Category.assoc]

end PentagonHelpers

section MonoidalPush

variable {C₁ : Type u₁} [Category.{v₁} C₁] [MonoidalCategory C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [MonoidalCategory C₂]
  (F : C₁ ⥤ C₂) [F.Monoidal]

private lemma monoidal_μ_map_assoc_hom_cancel (A B D : C₁) :
    (Functor.LaxMonoidal.μ F A B ▷ F.obj D) ≫ Functor.LaxMonoidal.μ F (A ⊗ B) D ≫
        F.map (α_ A B D).hom =
      (α_ (F.obj A) (F.obj B) (F.obj D)).hom ≫
        (F.obj A ◁ Functor.LaxMonoidal.μ F B D) ≫ Functor.LaxMonoidal.μ F A (B ⊗ D) := by
  rw [← Category.assoc, ← Functor.LaxMonoidal.associativity, Category.assoc]

private lemma monoidal_μ_map_assoc_inv_cancel (A B D : C₁) :
    (F.obj A ◁ Functor.LaxMonoidal.μ F B D) ≫ Functor.LaxMonoidal.μ F A (B ⊗ D) ≫
        F.map (α_ A B D).inv =
      (α_ (F.obj A) (F.obj B) (F.obj D)).inv ≫
        (Functor.LaxMonoidal.μ F A B ▷ F.obj D) ≫ Functor.LaxMonoidal.μ F (A ⊗ B) D := by
  rw [← Category.assoc, ← Functor.LaxMonoidal.associativity_inv, Category.assoc]

private lemma monoidal_δ_assoc_inv_μ (A B D : C₁) :
    (F.obj A ◁ Functor.OplaxMonoidal.δ F B D) ≫
        (α_ (F.obj A) (F.obj B) (F.obj D)).inv ≫ (Functor.LaxMonoidal.μ F A B ▷ F.obj D) =
      Functor.LaxMonoidal.μ F A (B ⊗ D) ≫ F.map (α_ A B D).inv ≫
        Functor.OplaxMonoidal.δ F (A ⊗ B) D := by
  have h := Functor.LaxMonoidal.associativity_inv F A B D
  have h1 := congrArg (fun k ↦ (F.obj A ◁ Functor.OplaxMonoidal.δ F B D) ≫ k ≫
    Functor.OplaxMonoidal.δ F (A ⊗ B) D) h
  rw [← Category.assoc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.δ_μ,
    MonoidalCategory.whiskerLeft_id, Category.id_comp] at h1
  rw [Category.assoc, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id] at h1
  exact h1.symm

private lemma monoidal_μ_map_assoc_inv_δ (A B D : C₁) :
    Functor.LaxMonoidal.μ F A (B ⊗ D) ≫ F.map (α_ A B D).inv ≫
        Functor.OplaxMonoidal.δ F (A ⊗ B) D ≫ (Functor.OplaxMonoidal.δ F A B ▷ F.obj D) =
      (F.obj A ◁ Functor.OplaxMonoidal.δ F B D) ≫ (α_ (F.obj A) (F.obj B) (F.obj D)).inv := by
  rw [← Category.assoc _ (Functor.OplaxMonoidal.δ F (A ⊗ B) D), ← Category.assoc,
    ← monoidal_δ_assoc_inv_μ]
  simp only [Category.assoc]
  slice_lhs 3 4 => rw [← comp_whiskerRight, Functor.Monoidal.μ_δ, id_whiskerRight]
  rw [Category.comp_id]

private lemma pent_lhs_core {A B D₁ D₂ P Q R S T U W : C₁}
    (f₁ : A ⊗ B ⟶ P ⊗ Q) (e₁ : D₁ ⟶ D₂) (f₂ : Q ⊗ D₂ ⟶ R ⊗ S)
    (f₃ : P ⊗ R ⟶ T ⊗ U) (e₂ : S ⟶ W) :
    (Functor.LaxMonoidal.μ F A B ▷ F.obj D₁) ≫
        (F.map f₁ ▷ F.obj D₁) ≫
        (Functor.OplaxMonoidal.δ F P Q ▷ F.obj D₁) ≫
        ((F.obj P ⊗ F.obj Q) ◁ F.map e₁) ≫
        (α_ (F.obj P) (F.obj Q) (F.obj D₂)).hom ≫
        (F.obj P ◁ Functor.LaxMonoidal.μ F Q D₂) ≫
        (F.obj P ◁ F.map f₂) ≫
        (F.obj P ◁ Functor.OplaxMonoidal.δ F R S) ≫
        (α_ (F.obj P) (F.obj R) (F.obj S)).inv ≫
        (Functor.LaxMonoidal.μ F P R ▷ F.obj S) ≫
        (F.map f₃ ▷ F.obj S) ≫
        (Functor.OplaxMonoidal.δ F T U ▷ F.obj S) ≫
        ((F.obj T ⊗ F.obj U) ◁ F.map e₂) =
      (Functor.LaxMonoidal.μ F A B ▷ F.obj D₁) ≫
        Functor.LaxMonoidal.μ F (A ⊗ B) D₁ ≫
        F.map ((f₁ ▷ D₁) ≫ ((P ⊗ Q) ◁ e₁) ≫ (α_ P Q D₂).hom ≫ (P ◁ f₂) ≫
          (α_ P R S).inv ≫ (f₃ ▷ S) ≫ ((T ⊗ U) ◁ e₂)) ≫
        Functor.OplaxMonoidal.δ F (T ⊗ U) W ≫
        (Functor.OplaxMonoidal.δ F T U ▷ F.obj W) := by
  symm
  rw [F.map_comp, F.map_comp, F.map_comp, F.map_comp, F.map_comp, F.map_comp]
  simp only [Category.assoc]
  slice_lhs 2 3 => rw [← Functor.LaxMonoidal.μ_natural_left]
  simp only [Category.assoc]
  slice_lhs 3 4 => rw [← Functor.LaxMonoidal.μ_natural_right]
  simp only [Category.assoc]
  have hstep1 :
      (F.obj (P ⊗ Q) ◁ F.map e₁) ≫ Functor.LaxMonoidal.μ F (P ⊗ Q) D₂ =
        (Functor.OplaxMonoidal.δ F P Q ▷ F.obj D₁) ≫ ((F.obj P ⊗ F.obj Q) ◁ F.map e₁) ≫
          (Functor.LaxMonoidal.μ F P Q ▷ F.obj D₂) ≫ Functor.LaxMonoidal.μ F (P ⊗ Q) D₂ := by
    rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, Functor.Monoidal.δ_μ,
      id_whiskerRight, Category.id_comp]
  slice_lhs 3 4 => rw [hstep1]
  simp only [Category.assoc]
  slice_lhs 5 7 => rw [monoidal_μ_map_assoc_hom_cancel]
  simp only [Category.assoc]
  slice_lhs 7 8 => rw [← Functor.LaxMonoidal.μ_natural_right]
  simp only [Category.assoc]
  have hstep2 :
      Functor.LaxMonoidal.μ F P (R ⊗ S) =
        (F.obj P ◁ Functor.OplaxMonoidal.δ F R S) ≫ (F.obj P ◁ Functor.LaxMonoidal.μ F R S) ≫
          Functor.LaxMonoidal.μ F P (R ⊗ S) := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.δ_μ,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  slice_lhs 8 8 => rw [hstep2]
  simp only [Category.assoc]
  slice_lhs 9 11 => rw [monoidal_μ_map_assoc_inv_cancel]
  simp only [Category.assoc]
  slice_lhs 11 12 => rw [← Functor.LaxMonoidal.μ_natural_left]
  simp only [Category.assoc]
  slice_lhs 12 13 => rw [← Functor.LaxMonoidal.μ_natural_right]
  simp only [Category.assoc]
  slice_lhs 13 14 => rw [Functor.Monoidal.μ_δ]
  rw [Category.id_comp]
  slice_lhs 12 13 => rw [whisker_exchange]

private lemma pent_rhs_core {A B D₁ P Q R S T : C₁}
    (f₁ : B ⊗ D₁ ⟶ P ⊗ Q) (g : A ⊗ P ⟶ P ⊗ R) (f₂ : R ⊗ Q ⟶ S ⊗ T) :
    (α_ (F.obj A) (F.obj B) (F.obj D₁)).hom ≫
        (F.obj A ◁ Functor.LaxMonoidal.μ F B D₁) ≫
        (F.obj A ◁ F.map f₁) ≫
        (F.obj A ◁ Functor.OplaxMonoidal.δ F P Q) ≫
        (α_ (F.obj A) (F.obj P) (F.obj Q)).inv ≫
        (Functor.LaxMonoidal.μ F A P ▷ F.obj Q) ≫
        (F.map g ▷ F.obj Q) ≫
        (Functor.OplaxMonoidal.δ F P R ▷ F.obj Q) ≫
        (α_ (F.obj P) (F.obj R) (F.obj Q)).hom ≫
        (F.obj P ◁ Functor.LaxMonoidal.μ F R Q) ≫
        (F.obj P ◁ F.map f₂) ≫
        (F.obj P ◁ Functor.OplaxMonoidal.δ F S T) ≫
        (α_ (F.obj P) (F.obj S) (F.obj T)).inv =
      (Functor.LaxMonoidal.μ F A B ▷ F.obj D₁) ≫
        Functor.LaxMonoidal.μ F (A ⊗ B) D₁ ≫
        F.map ((α_ A B D₁).hom ≫ (A ◁ f₁) ≫ (α_ A P Q).inv ≫ (g ▷ Q) ≫
          (α_ P R Q).hom ≫ (P ◁ f₂) ≫ (α_ P S T).inv) ≫
        Functor.OplaxMonoidal.δ F (P ⊗ S) T ≫
        (Functor.OplaxMonoidal.δ F P S ▷ F.obj T) := by
  symm
  rw [F.map_comp, F.map_comp, F.map_comp, F.map_comp, F.map_comp, F.map_comp]
  simp only [Category.assoc]
  slice_lhs 1 3 => rw [monoidal_μ_map_assoc_hom_cancel]
  simp only [Category.assoc]
  slice_lhs 3 4 => rw [← Functor.LaxMonoidal.μ_natural_right]
  simp only [Category.assoc]
  have hstep1 :
      Functor.LaxMonoidal.μ F A (P ⊗ Q) =
        (F.obj A ◁ Functor.OplaxMonoidal.δ F P Q) ≫ (F.obj A ◁ Functor.LaxMonoidal.μ F P Q) ≫
          Functor.LaxMonoidal.μ F A (P ⊗ Q) := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.δ_μ,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  slice_lhs 4 4 => rw [hstep1]
  simp only [Category.assoc]
  slice_lhs 5 7 => rw [monoidal_μ_map_assoc_inv_cancel]
  simp only [Category.assoc]
  slice_lhs 7 8 => rw [← Functor.LaxMonoidal.μ_natural_left]
  simp only [Category.assoc]
  have hstep2 :
      Functor.LaxMonoidal.μ F (P ⊗ R) Q =
        (Functor.OplaxMonoidal.δ F P R ▷ F.obj Q) ≫ (Functor.LaxMonoidal.μ F P R ▷ F.obj Q) ≫
          Functor.LaxMonoidal.μ F (P ⊗ R) Q := by
    rw [← comp_whiskerRight_assoc, Functor.Monoidal.δ_μ, id_whiskerRight, Category.id_comp]
  slice_lhs 8 8 => rw [hstep2]
  simp only [Category.assoc]
  slice_lhs 9 11 => rw [monoidal_μ_map_assoc_hom_cancel]
  simp only [Category.assoc]
  slice_lhs 11 12 => rw [← Functor.LaxMonoidal.μ_natural_right]
  simp only [Category.assoc]
  slice_lhs 12 15 => rw [monoidal_μ_map_assoc_inv_δ]

omit [MonoidalCategory C₁] [MonoidalCategory C₂] [F.Monoidal] in
private lemma eqToHom_map_obj {Q : Type*} {x y : Q} (f : Q → C₁) (p : x = y) :
    eqToHom (congrArg (fun z ↦ F.obj (f z)) p) = F.map (eqToHom (congrArg f p)) := by
  subst p; simp

end MonoidalPush

section ActionTransportFull

variable {k : Type w} [CommRing k] {Q : Type uQ} [Group Q]
  {C₁ : Type u₁} [Category.{v₁} C₁] [Preadditive C₁] [Linear k C₁] [MonoidalCategory C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Preadditive C₂] [Linear k C₂] [MonoidalCategory C₂]
  (E : C₁ ≌ C₂) [E.functor.Additive] [E.functor.Linear k] [E.functor.Monoidal]

/-- Transported unit coherence 2-cell `transportAutoequiv E (α.act 1) ⇒ id k C₂`. -/
def transportUnit {π : NormalizedFourCocycle Q k} (α : AnomalousAction k Q C₁ π) :
    LinearPseudonaturalIso (transportAutoequiv E (α.act 1)) (LinearMonoidalAutoequiv.id k C₂) :=
  LinearPseudonaturalIso.vcomp (transportPseudonatural E α.unit) (transportIdIso E)

private lemma transportPentagonator_lhs {π : NormalizedFourCocycle Q k}
    (α : AnomalousAction k Q C₁ π) (q r s t : Q) :
    let : E.inverse.Monoidal := E.inverseMonoidal
    let act := fun g ↦ transportAutoequiv E (α.act g)
    let comp := transportedComp E α
    let assoc := transportAssoc E α
    let Fq := (α.act q).equiv.functor
    let Fr := (α.act r).equiv.functor
    let U := fun a b ↦ (α.comp a b).obj
    let front :=
      (((transportActCompIso E (α.act q) (α.act r) (U s t)).hom ⊗ₘ
          (transportActIso E (α.act q) (U r (s * t))).hom) ▷ E.functor.obj (U q (r * (s * t)))) ≫
        (Functor.LaxMonoidal.μ E.functor (Fq.obj (Fr.obj (U s t))) (Fq.obj (U r (s * t))) ▷
          E.functor.obj (U q (r * (s * t)))) ≫
        Functor.LaxMonoidal.μ E.functor (Fq.obj (Fr.obj (U s t)) ⊗ Fq.obj (U r (s * t)))
          (U q (r * (s * t)))
    let lhsC₁ :=
      ((Functor.LaxMonoidal.μ Fq (Fr.obj (U s t)) (U r (s * t)) ≫
          Fq.map (α.assoc r s t).hom.hom ≫
          Functor.OplaxMonoidal.δ Fq (U r s) (U (r * s) t)) ▷ U q (r * (s * t))) ≫
        ((Fq.obj (U r s) ⊗ Fq.obj (U (r * s) t)) ◁
          eqToHom (congrArg (fun x ↦ U q x) (mul_assoc r s t).symm)) ≫
        (α_ (Fq.obj (U r s)) (Fq.obj (U (r * s) t)) (U q ((r * s) * t))).hom ≫
        (Fq.obj (U r s) ◁ (α.assoc q (r * s) t).hom.hom) ≫
        (α_ (Fq.obj (U r s)) (U q (r * s)) (U (q * (r * s)) t)).inv ≫
        ((α.assoc q r s).hom.hom ▷ U (q * (r * s)) t) ≫
        ((U q r ⊗ U (q * r) s) ◁ eqToHom (congrArg (fun x ↦ U x t) (mul_assoc q r s).symm))
    ((Functor.LaxMonoidal.μ (act q).equiv.functor
          ((act r).equiv.functor.obj (comp s t).obj) (comp r (s * t)).obj ≫
        (act q).equiv.functor.map (assoc r s t).hom.hom ≫
        Functor.OplaxMonoidal.δ (act q).equiv.functor
          (comp r s).obj (comp (r * s) t).obj) ▷ (comp q (r * (s * t))).obj) ≫
      (((act q).equiv.functor.obj (comp r s).obj ⊗
          (act q).equiv.functor.obj (comp (r * s) t).obj) ◁
        eqToHom (congrArg (fun x ↦ (comp q x).obj) (mul_assoc r s t).symm)) ≫
      (α_ ((act q).equiv.functor.obj (comp r s).obj)
          ((act q).equiv.functor.obj (comp (r * s) t).obj)
          (comp q ((r * s) * t)).obj).hom ≫
      ((act q).equiv.functor.obj (comp r s).obj ◁ (assoc q (r * s) t).hom.hom) ≫
      (α_ ((act q).equiv.functor.obj (comp r s).obj)
          (comp q (r * s)).obj (comp (q * (r * s)) t).obj).inv ≫
      ((assoc q r s).hom.hom ▷ (comp (q * (r * s)) t).obj) ≫
      (((comp q r).obj ⊗ (comp (q * r) s).obj) ◁
        eqToHom (congrArg (fun x ↦ (comp x t).obj) (mul_assoc q r s).symm)) =
    front ≫ E.functor.map lhsC₁ ≫
      Functor.OplaxMonoidal.δ E.functor (U q r ⊗ U (q * r) s) (U ((q * r) * s) t) ≫
      (Functor.OplaxMonoidal.δ E.functor (U q r) (U (q * r) s) ▷
        E.functor.obj (U ((q * r) * s) t)) := by
  dsimp only [transportedComp_obj]
  let : E.inverse.Monoidal := E.inverseMonoidal
  let Fq := (α.act q).equiv.functor
  let Fr := (α.act r).equiv.functor
  let Tq := (transportAutoequiv E (α.act q)).equiv.functor
  let Tr := (transportAutoequiv E (α.act r)).equiv.functor
  let U := fun a b ↦ (α.comp a b).obj
  let f_rst : Fr.obj (U s t) ⊗ U r (s * t) ⟶ U r s ⊗ U (r * s) t := (α.assoc r s t).hom.hom
  let f_qrst : Fq.obj (U (r * s) t) ⊗ U q ((r * s) * t) ⟶ U q (r * s) ⊗ U (q * (r * s)) t :=
    (α.assoc q (r * s) t).hom.hom
  let f_qrs : Fq.obj (U r s) ⊗ U q (r * s) ⟶ U q r ⊗ U (q * r) s := (α.assoc q r s).hom.hom
  let tqr_st := transportActCompIso E (α.act q) (α.act r) (U s t)
  let tq_rst := transportActIso E (α.act q) (U r (s * t))
  let tq_rs := transportActIso E (α.act q) (U r s)
  let tq_rs_t := transportActIso E (α.act q) (U (r * s) t)
  let tr_st := transportActIso E (α.act r) (U s t)
  have hfirst :
      Functor.LaxMonoidal.μ Tq (Tr.obj (E.functor.obj (U s t))) (E.functor.obj (U r (s * t))) ≫
          Tq.map ((tr_st.hom ▷ E.functor.obj (U r (s * t))) ≫
            (Functor.LaxMonoidal.μ E.functor (Fr.obj (U s t)) (U r (s * t)) ≫
              E.functor.map f_rst ≫
              Functor.OplaxMonoidal.δ E.functor (U r s) (U (r * s) t))) ≫
          Functor.OplaxMonoidal.δ Tq (E.functor.obj (U r s)) (E.functor.obj (U (r * s) t)) =
        (tqr_st.hom ⊗ₘ tq_rst.hom) ≫
          Functor.LaxMonoidal.μ E.functor (Fq.obj (Fr.obj (U s t))) (Fq.obj (U r (s * t))) ≫
          E.functor.map (Functor.LaxMonoidal.μ Fq (Fr.obj (U s t)) (U r (s * t)) ≫
            Fq.map f_rst ≫ Functor.OplaxMonoidal.δ Fq (U r s) (U (r * s) t)) ≫
          Functor.OplaxMonoidal.δ E.functor (Fq.obj (U r s)) (Fq.obj (U (r * s) t)) ≫
          (tq_rs.inv ⊗ₘ tq_rs_t.inv) := by
    have hwl := transportAutoequiv_act_whiskerLeft_comp E (α.act q) f_rst
    rw [Tq.map_comp, ← Category.assoc, ← Category.assoc (Functor.LaxMonoidal.μ Tq _ _),
      ← Functor.LaxMonoidal.μ_natural_left, Category.assoc, Category.assoc, hwl, ← Category.assoc,
      ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    rfl
  rw [eqToHom_map_obj E.functor (fun x ↦ U q x) (mul_assoc r s t).symm,
    eqToHom_map_obj E.functor (fun x ↦ U x t) (mul_assoc q r s).symm]
  have hfirst_w := congrArg (· ▷ E.functor.obj (U q (r * (s * t)))) hfirst
  change ((Functor.LaxMonoidal.μ Tq (Tr.obj (E.functor.obj (U s t)))
      (E.functor.obj (U r (s * t))) ≫
    Tq.map ((tr_st.hom ▷ E.functor.obj (U r (s * t))) ≫
      (Functor.LaxMonoidal.μ E.functor (Fr.obj (U s t)) (U r (s * t)) ≫
        E.functor.map f_rst ≫
        Functor.OplaxMonoidal.δ E.functor (U r s) (U (r * s) t))) ≫
    Functor.OplaxMonoidal.δ Tq (E.functor.obj (U r s)) (E.functor.obj (U (r * s) t))) ▷
      E.functor.obj (U q (r * (s * t)))) ≫
    ((Tq.obj (E.functor.obj (U r s)) ⊗ Tq.obj (E.functor.obj (U (r * s) t))) ◁
      E.functor.map (eqToHom (congrArg (fun x ↦ U q x) (mul_assoc r s t).symm))) ≫
    (α_ (Tq.obj (E.functor.obj (U r s))) (Tq.obj (E.functor.obj (U (r * s) t)))
      (E.functor.obj (U q ((r * s) * t)))).hom ≫
    (Tq.obj (E.functor.obj (U r s)) ◁
      ((tq_rs_t.hom ▷ E.functor.obj (U q ((r * s) * t))) ≫
        (Functor.LaxMonoidal.μ E.functor (Fq.obj (U (r * s) t)) (U q ((r * s) * t)) ≫
          E.functor.map f_qrst ≫
          Functor.OplaxMonoidal.δ E.functor (U q (r * s)) (U (q * (r * s)) t)))) ≫
    (α_ (Tq.obj (E.functor.obj (U r s))) (E.functor.obj (U q (r * s)))
      (E.functor.obj (U (q * (r * s)) t))).inv ≫
    (((tq_rs.hom ▷ E.functor.obj (U q (r * s))) ≫
      (Functor.LaxMonoidal.μ E.functor (Fq.obj (U r s)) (U q (r * s)) ≫
        E.functor.map f_qrs ≫
        Functor.OplaxMonoidal.δ E.functor (U q r) (U (q * r) s))) ▷
      E.functor.obj (U (q * (r * s)) t)) ≫
    ((E.functor.obj (U q r) ⊗ E.functor.obj (U (q * r) s)) ◁
      E.functor.map (eqToHom (congrArg (fun x ↦ U x t) (mul_assoc q r s).symm))) = _
  rw [hfirst_w]
  generalize hmap_rst :
    (Functor.LaxMonoidal.μ Fq (Fr.obj (U s t)) (U r (s * t)) ≫
      Fq.map f_rst ≫ Functor.OplaxMonoidal.δ Fq (U r s) (U (r * s) t)) = map_rst
  generalize hm_qrst :
    (Functor.LaxMonoidal.μ E.functor (Fq.obj (U (r * s) t)) (U q ((r * s) * t)) ≫
      E.functor.map f_qrst ≫
      Functor.OplaxMonoidal.δ E.functor (U q (r * s)) (U (q * (r * s)) t)) = m_qrst
  generalize hm_qrs :
    (Functor.LaxMonoidal.μ E.functor (Fq.obj (U r s)) (U q (r * s)) ≫
      E.functor.map f_qrs ≫
      Functor.OplaxMonoidal.δ E.functor (U q r) (U (q * r) s)) = m_qrs
  simp only [comp_whiskerRight, Category.assoc]
  have hcancel := pent_lhs_cancel tq_rs.inv tq_rs.hom tq_rs.inv_hom_id tq_rs_t.inv tq_rs_t.hom
    tq_rs_t.inv_hom_id (E.functor.map (eqToHom (congrArg (fun x ↦ U q x) (mul_assoc r s t).symm)))
    m_qrst
  calc
    ((tqr_st.hom ⊗ₘ tq_rst.hom) ▷ E.functor.obj (U q (r * (s * t)))) ≫
        (Functor.LaxMonoidal.μ E.functor (Fq.obj (Fr.obj (U s t))) (Fq.obj (U r (s * t))) ▷
          E.functor.obj (U q (r * (s * t)))) ≫
        (E.functor.map map_rst ▷ E.functor.obj (U q (r * (s * t)))) ≫
        (Functor.OplaxMonoidal.δ E.functor (Fq.obj (U r s)) (Fq.obj (U (r * s) t)) ▷
          E.functor.obj (U q (r * (s * t)))) ≫
        ((tq_rs.inv ⊗ₘ tq_rs_t.inv) ▷ E.functor.obj (U q (r * (s * t)))) ≫
        ((Tq.obj (E.functor.obj (U r s)) ⊗ Tq.obj (E.functor.obj (U (r * s) t))) ◁
          E.functor.map (eqToHom (congrArg (fun x ↦ U q x) (mul_assoc r s t).symm))) ≫
        (α_ (Tq.obj (E.functor.obj (U r s))) (Tq.obj (E.functor.obj (U (r * s) t)))
          (E.functor.obj (U q ((r * s) * t)))).hom ≫
        (Tq.obj (E.functor.obj (U r s)) ◁
          ((tq_rs_t.hom ▷ E.functor.obj (U q ((r * s) * t))) ≫ m_qrst)) ≫
        (α_ (Tq.obj (E.functor.obj (U r s))) (E.functor.obj (U q (r * s)))
          (E.functor.obj (U (q * (r * s)) t))).inv ≫
        ((tq_rs.hom ▷ E.functor.obj (U q (r * s))) ▷ E.functor.obj (U (q * (r * s)) t)) ≫
        (m_qrs ▷ E.functor.obj (U (q * (r * s)) t)) ≫
        ((E.functor.obj (U q r) ⊗ E.functor.obj (U (q * r) s)) ◁
          E.functor.map (eqToHom (congrArg (fun x ↦ U x t) (mul_assoc q r s).symm)))
      = ((tqr_st.hom ⊗ₘ tq_rst.hom) ▷ E.functor.obj (U q (r * (s * t)))) ≫
          (Functor.LaxMonoidal.μ E.functor (Fq.obj (Fr.obj (U s t))) (Fq.obj (U r (s * t))) ▷
            E.functor.obj (U q (r * (s * t)))) ≫
          (E.functor.map map_rst ▷ E.functor.obj (U q (r * (s * t)))) ≫
          (Functor.OplaxMonoidal.δ E.functor (Fq.obj (U r s)) (Fq.obj (U (r * s) t)) ▷
            E.functor.obj (U q (r * (s * t)))) ≫
          (((E.functor.obj (Fq.obj (U r s)) ⊗ E.functor.obj (Fq.obj (U (r * s) t))) ◁
            E.functor.map (eqToHom (congrArg (fun x ↦ U q x) (mul_assoc r s t).symm))) ≫
            (α_ (E.functor.obj (Fq.obj (U r s))) (E.functor.obj (Fq.obj (U (r * s) t)))
              (E.functor.obj (U q ((r * s) * t)))).hom ≫
            (E.functor.obj (Fq.obj (U r s)) ◁ m_qrst) ≫
            (α_ (E.functor.obj (Fq.obj (U r s))) (E.functor.obj (U q (r * s)))
              (E.functor.obj (U (q * (r * s)) t))).inv) ≫
          (m_qrs ▷ E.functor.obj (U (q * (r * s)) t)) ≫
          ((E.functor.obj (U q r) ⊗ E.functor.obj (U (q * r) s)) ◁
            E.functor.map (eqToHom (congrArg (fun x ↦ U x t) (mul_assoc q r s).symm))) := by
        rw [← hcancel]; simp only [Category.assoc]; rfl
    _ = _ := by
        subst hm_qrst hm_qrs
        simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
        slice_lhs 2 14 =>
          exact pent_lhs_core E.functor map_rst
            (eqToHom (congrArg (fun x ↦ U q x) (mul_assoc r s t).symm)) f_qrst f_qrs
            (eqToHom (congrArg (fun x ↦ U x t) (mul_assoc q r s).symm))
        rw [← hmap_rst, comp_whiskerRight (Functor.LaxMonoidal.μ Fq _ _)]
        simp only [Category.assoc]
        rfl

private lemma transportPentagonator_rhs {π : NormalizedFourCocycle Q k}
    (α : AnomalousAction k Q C₁ π) (q r s t : Q) :
    let act := fun g ↦ transportAutoequiv E (α.act g)
    let comp := transportedComp E α
    let assoc := transportAssoc E α
    let Fq := (α.act q).equiv.functor
    let Fr := (α.act r).equiv.functor
    let U := fun a b ↦ (α.comp a b).obj
    let front :=
      (((transportActCompIso E (α.act q) (α.act r) (U s t)).hom ⊗ₘ
          (transportActIso E (α.act q) (U r (s * t))).hom) ▷ E.functor.obj (U q (r * (s * t)))) ≫
        (Functor.LaxMonoidal.μ E.functor (Fq.obj (Fr.obj (U s t))) (Fq.obj (U r (s * t))) ▷
          E.functor.obj (U q (r * (s * t)))) ≫
        Functor.LaxMonoidal.μ E.functor (Fq.obj (Fr.obj (U s t)) ⊗ Fq.obj (U r (s * t)))
          (U q (r * (s * t)))
    let rhsC₁ :=
      (α_ (Fq.obj (Fr.obj (U s t))) (Fq.obj (U r (s * t))) (U q (r * (s * t)))).hom ≫
        (Fq.obj (Fr.obj (U s t)) ◁ (α.assoc q r (s * t)).hom.hom) ≫
        (α_ (Fq.obj (Fr.obj (U s t))) (U q r) (U (q * r) (s * t))).inv ≫
        ((α.comp q r).iso.hom.app (U s t) ▷ U (q * r) (s * t)) ≫
        (α_ (U q r) ((α.act (q * r)).equiv.functor.obj (U s t)) (U (q * r) (s * t))).hom ≫
        (U q r ◁ (α.assoc (q * r) s t).hom.hom) ≫
        (α_ (U q r) (U (q * r) s) (U ((q * r) * s) t)).inv
    (α_ ((act q).equiv.functor.obj ((act r).equiv.functor.obj (comp s t).obj))
          ((act q).equiv.functor.obj (comp r (s * t)).obj)
          (comp q (r * (s * t))).obj).hom ≫
      ((act q).equiv.functor.obj ((act r).equiv.functor.obj (comp s t).obj) ◁
        (assoc q r (s * t)).hom.hom) ≫
      (α_ ((act q).equiv.functor.obj ((act r).equiv.functor.obj (comp s t).obj))
          (comp q r).obj (comp (q * r) (s * t)).obj).inv ≫
      ((comp q r).iso.hom.app (comp s t).obj ▷ (comp (q * r) (s * t)).obj) ≫
      (α_ (comp q r).obj ((act (q * r)).equiv.functor.obj (comp s t).obj)
          (comp (q * r) (s * t)).obj).hom ≫
      ((comp q r).obj ◁ (assoc (q * r) s t).hom.hom) ≫
      (α_ (comp q r).obj (comp (q * r) s).obj (comp ((q * r) * s) t).obj).inv =
    front ≫ E.functor.map rhsC₁ ≫
      Functor.OplaxMonoidal.δ E.functor (U q r ⊗ U (q * r) s) (U ((q * r) * s) t) ≫
      (Functor.OplaxMonoidal.δ E.functor (U q r) (U (q * r) s) ▷
        E.functor.obj (U ((q * r) * s) t)) := by
  dsimp only [transportedComp_obj]
  let Fq := (α.act q).equiv.functor
  let Fr := (α.act r).equiv.functor
  let Fqr := (α.act (q * r)).equiv.functor
  let U := fun a b ↦ (α.comp a b).obj
  let f_qr_st : Fq.obj (U r (s * t)) ⊗ U q (r * (s * t)) ⟶ U q r ⊗ U (q * r) (s * t) :=
    (α.assoc q r (s * t)).hom.hom
  let f_qrs_t : Fqr.obj (U s t) ⊗ U (q * r) (s * t) ⟶ U (q * r) s ⊗ U ((q * r) * s) t :=
    (α.assoc (q * r) s t).hom.hom
  let comp_qr : Fq.obj (Fr.obj (U s t)) ⊗ U q r ⟶ U q r ⊗ Fqr.obj (U s t) :=
    (α.comp q r).iso.hom.app (U s t)
  let tqr_st := transportActCompIso E (α.act q) (α.act r) (U s t)
  let tq_rst := transportActIso E (α.act q) (U r (s * t))
  let tqr_st' := transportActIso E (α.act (q * r)) (U s t)
  let cQr : (transportAutoequiv E (α.act q)).equiv.functor.obj
        ((transportAutoequiv E (α.act r)).equiv.functor.obj (E.functor.obj (U s t))) ⊗
        E.functor.obj (U q r) ⟶
      E.functor.obj (U q r) ⊗
        (transportAutoequiv E (α.act (q * r))).equiv.functor.obj (E.functor.obj (U s t)) :=
    (transportedComp E α q r).iso.hom.app (E.functor.obj (U s t))
  have hcQr : cQr =
      ((tqr_st.hom ▷ E.functor.obj (U q r)) ≫
        (Functor.LaxMonoidal.μ E.functor (Fq.obj (Fr.obj (U s t))) (U q r) ≫
          E.functor.map comp_qr ≫
          Functor.OplaxMonoidal.δ E.functor (U q r) (Fqr.obj (U s t)))) ≫
        (E.functor.obj (U q r) ◁ tqr_st'.inv) := by
    have h0 :
        cQr ≫ (E.functor.obj (U q r) ◁ tqr_st'.hom) =
          (tqr_st.hom ▷ E.functor.obj (U q r)) ≫
            Functor.LaxMonoidal.μ E.functor (Fq.obj (Fr.obj (U s t))) (U q r) ≫
            E.functor.map comp_qr ≫
            Functor.OplaxMonoidal.δ E.functor (U q r) (Fqr.obj (U s t)) :=
      transportedComp_iso_hom_app_map_obj E α q r (U s t)
    have h1 := congrArg (· ≫ (E.functor.obj (U q r) ◁ tqr_st'.inv)) h0
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, tqr_st'.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id] at h1
    exact h1
  change
    (α_ ((transportAutoequiv E (α.act q)).equiv.functor.obj
          ((transportAutoequiv E (α.act r)).equiv.functor.obj (E.functor.obj (U s t))))
        ((transportAutoequiv E (α.act q)).equiv.functor.obj (E.functor.obj (U r (s * t))))
        (E.functor.obj (U q (r * (s * t))))).hom ≫
      ((transportAutoequiv E (α.act q)).equiv.functor.obj
          ((transportAutoequiv E (α.act r)).equiv.functor.obj (E.functor.obj (U s t))) ◁
        ((tq_rst.hom ▷ E.functor.obj (U q (r * (s * t)))) ≫
          Functor.LaxMonoidal.μ E.functor (Fq.obj (U r (s * t))) (U q (r * (s * t))) ≫
          E.functor.map f_qr_st ≫
          Functor.OplaxMonoidal.δ E.functor (U q r) (U (q * r) (s * t)))) ≫
      (α_ ((transportAutoequiv E (α.act q)).equiv.functor.obj
          ((transportAutoequiv E (α.act r)).equiv.functor.obj (E.functor.obj (U s t))))
        (E.functor.obj (U q r)) (E.functor.obj (U (q * r) (s * t)))).inv ≫
      (cQr ▷ E.functor.obj (U (q * r) (s * t))) ≫
      (α_ (E.functor.obj (U q r))
        ((transportAutoequiv E (α.act (q * r))).equiv.functor.obj (E.functor.obj (U s t)))
        (E.functor.obj (U (q * r) (s * t)))).hom ≫
      (E.functor.obj (U q r) ◁
        ((tqr_st'.hom ▷ E.functor.obj (U (q * r) (s * t))) ≫
          Functor.LaxMonoidal.μ E.functor (Fqr.obj (U s t)) (U (q * r) (s * t)) ≫
          E.functor.map f_qrs_t ≫
          Functor.OplaxMonoidal.δ E.functor (U (q * r) s) (U ((q * r) * s) t))) ≫
      (α_ (E.functor.obj (U q r)) (E.functor.obj (U (q * r) s))
        (E.functor.obj (U ((q * r) * s) t))).inv = _
  rw [hcQr]
  rw [pent_rhs_cancel tqr_st.hom tq_rst.hom
    (Functor.LaxMonoidal.μ E.functor (Fq.obj (U r (s * t))) (U q (r * (s * t))) ≫
      E.functor.map f_qr_st ≫
      Functor.OplaxMonoidal.δ E.functor (U q r) (U (q * r) (s * t)))
    (Functor.LaxMonoidal.μ E.functor (Fq.obj (Fr.obj (U s t))) (U q r) ≫
      E.functor.map comp_qr ≫
      Functor.OplaxMonoidal.δ E.functor (U q r) (Fqr.obj (U s t)))
    tqr_st'.inv tqr_st'.hom tqr_st'.inv_hom_id
    (Functor.LaxMonoidal.μ E.functor (Fqr.obj (U s t)) (U (q * r) (s * t)) ≫
      E.functor.map f_qrs_t ≫
      Functor.OplaxMonoidal.δ E.functor (U (q * r) s) (U ((q * r) * s) t))]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  slice_lhs 2 14 => exact pent_rhs_core E.functor f_qr_st comp_qr f_qrs_t
  rfl

/-- Transported Stasheff pentagonator coherence equation along `E : C₁ ≌ C₂`. -/
theorem transportPentagonator {π : NormalizedFourCocycle Q k}
    (α : AnomalousAction k Q C₁ π) (q r s t : Q) :
    let act := fun g ↦ transportAutoequiv E (α.act g)
    let comp := transportedComp E α
    let assoc := transportAssoc E α
    ((Functor.LaxMonoidal.μ (act q).equiv.functor
          ((act r).equiv.functor.obj (comp s t).obj) (comp r (s * t)).obj ≫
        (act q).equiv.functor.map (assoc r s t).hom.hom ≫
        Functor.OplaxMonoidal.δ (act q).equiv.functor
          (comp r s).obj (comp (r * s) t).obj) ▷ (comp q (r * (s * t))).obj) ≫
      (((act q).equiv.functor.obj (comp r s).obj ⊗
          (act q).equiv.functor.obj (comp (r * s) t).obj) ◁
        eqToHom (congrArg (fun x ↦ (comp q x).obj) (mul_assoc r s t).symm)) ≫
      (α_ ((act q).equiv.functor.obj (comp r s).obj)
          ((act q).equiv.functor.obj (comp (r * s) t).obj)
          (comp q ((r * s) * t)).obj).hom ≫
      ((act q).equiv.functor.obj (comp r s).obj ◁ (assoc q (r * s) t).hom.hom) ≫
      (α_ ((act q).equiv.functor.obj (comp r s).obj)
          (comp q (r * s)).obj (comp (q * (r * s)) t).obj).inv ≫
      ((assoc q r s).hom.hom ▷ (comp (q * (r * s)) t).obj) ≫
      (((comp q r).obj ⊗ (comp (q * r) s).obj) ◁
        eqToHom (congrArg (fun x ↦ (comp x t).obj) (mul_assoc q r s).symm)) =
    (π.π q r s t : k) •
      ((α_ ((act q).equiv.functor.obj ((act r).equiv.functor.obj (comp s t).obj))
            ((act q).equiv.functor.obj (comp r (s * t)).obj)
            (comp q (r * (s * t))).obj).hom ≫
        ((act q).equiv.functor.obj ((act r).equiv.functor.obj (comp s t).obj) ◁
          (assoc q r (s * t)).hom.hom) ≫
        (α_ ((act q).equiv.functor.obj ((act r).equiv.functor.obj (comp s t).obj))
            (comp q r).obj (comp (q * r) (s * t)).obj).inv ≫
        ((comp q r).iso.hom.app (comp s t).obj ▷ (comp (q * r) (s * t)).obj) ≫
        (α_ (comp q r).obj ((act (q * r)).equiv.functor.obj (comp s t).obj)
            (comp (q * r) (s * t)).obj).hom ≫
        ((comp q r).obj ◁ (assoc (q * r) s t).hom.hom) ≫
        (α_ (comp q r).obj (comp (q * r) s).obj (comp ((q * r) * s) t).obj).inv) := by
  have hL := transportPentagonator_lhs E α q r s t
  have hR := transportPentagonator_rhs E α q r s t
  dsimp only at hL hR ⊢
  rw [hL, hR]
  have hp := congrArg E.functor.map (α.pentagonator q r s t)
  rw [Functor.map_smul] at hp
  rw [hp, Linear.smul_comp, Linear.comp_smul]
  rfl

/-- Transport a `π`-anomalous `Q`-action `AnomalousAction k Q C₁ π` along any `k`-linear strong
monoidal equivalence `E : C₁ ≌ C₂`. -/
def transportAnomalousAction {π : NormalizedFourCocycle Q k}
    (α : AnomalousAction k Q C₁ π) : AnomalousAction k Q C₂ π where
  act q := transportAutoequiv E (α.act q)
  unit := transportUnit E α
  comp q r := transportedComp E α q r
  assoc q r s := transportAssoc E α q r s
  pentagonator q r s t := transportPentagonator E α q r s t

end ActionTransportFull

section KerEquivTransport

variable {k : Type w} [CommRing k] {Q : Type uQ} [Group Q] {G : Type uG} [Group G]
  {K : Type uK} [Group K]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Triangle coherence for a strict equivalence built from inverse functor equalities
`F ⋙ G = 𝟭 C₁` and `G ⋙ F = 𝟭 C₂`. -/
private lemma strictEquiv_unitIso_comp {C₁ C₂ : Type*} [Category C₁] [Category C₂]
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

/-- Given a monoidal `G`-action `A` on `C`, a surjective homomorphism `ρ : G →* Q`, a normalized
3-cochain `ω` trivializing `ρ^* π`, a group isomorphism `e : K ≃* ρ.ker`, and a normalized
3-cocycle `ωK` on `K` agreeing with `ω` via `e`, constructs a `π`-anomalous `Q`-action on
`TwistedCrossedProduct (A.restrict (ρ.ker.subtype.comp e.toMonoidHom)) ωK`. -/
def anomalousActionOfKerEquiv (A : MonoidalGroupAction k G C) (π : NormalizedFourCocycle Q k)
    (ρ : G →* Q) (hρ : Function.Surjective ρ) (ω : NormalizedCochain₃ G kˣ)
    (hω : ∀ x y z w : G, coboundary₃ ω x y z w = π.π (ρ x) (ρ y) (ρ z) (ρ w))
    (e : K ≃* ρ.ker) (ωK : NormalizedThreeCocycle K k)
    (hωK : ∀ a b c : K, ωK.ω a b c = ω (e a).1 (e b).1 (e c).1) :
    AnomalousAction k Q
      (TwistedCrossedProduct (A.restrict (ρ.ker.subtype.comp e.toMonoidHom)) ωK) π :=
  let α₀ := anomalousHomogAction A π ρ hρ ω hω
  let ωKer := ω.restrictKerThreeCocycle ρ π.π π.one_fst π.one_snd π.one_thd π.one_fth hω
  let hωK' : ∀ a b c : K, ωK.ω a b c = ωKer.ω (e a) (e b) (e c) := fun a b c ↦
    (hωK a b c).trans
      (NormalizedCochain₃.restrictKerThreeCocycle_ω ω ρ π.π π.one_fst π.one_snd π.one_thd
        π.one_fth hω (e a) (e b) (e c)).symm
  let E₁ : HomogeneousCrossedProduct ((A.restrict ρ.ker.subtype).restrict e.toMonoidHom) ωK ≌
      HomogeneousCrossedProduct (A.restrict ρ.ker.subtype) ωKer :=
    { functor := crossedProductCongrGroupFunctor (A.restrict ρ.ker.subtype) e ωK ωKer
      inverse := crossedProductCongrGroupInvFunctor (A.restrict ρ.ker.subtype) e ωK ωKer
      unitIso :=
        (eqToIso (crossedProductCongrGroup_comp_inv (A.restrict ρ.ker.subtype) e ωK ωKer)).symm
      counitIso := eqToIso (crossedProductCongrGroup_inv_comp (A.restrict ρ.ker.subtype) e ωK ωKer)
      functor_unitIso_comp := by exact strictEquiv_unitIso_comp _ _ _ _ }
  let _ : E₁.functor.Monoidal :=
    (crossedProductCongrGroupCoreMonoidal (A.restrict ρ.ker.subtype) e ωK ωKer hωK').toMonoidal
  let _ : E₁.symm.functor.Additive :=
    instAdditiveCrossedProductCongrGroupInvFunctor (A.restrict ρ.ker.subtype) e ωK ωKer
  let _ : E₁.symm.functor.Linear k :=
    instLinearCrossedProductCongrGroupInvFunctor (A.restrict ρ.ker.subtype) e ωK ωKer
  let _ : E₁.symm.functor.Monoidal := E₁.inverseMonoidal
  let α₁ := transportAnomalousAction E₁.symm α₀
  let E₂ : HomogeneousCrossedProduct (A.restrict (ρ.ker.subtype.comp e.toMonoidHom)) ωK ≌
      HomogeneousCrossedProduct ((A.restrict ρ.ker.subtype).restrict e.toMonoidHom) ωK :=
    { functor := crossedProductRestrictCompFunctor A ρ.ker.subtype e.toMonoidHom ωK
      inverse := crossedProductRestrictCompInvFunctor A ρ.ker.subtype e.toMonoidHom ωK
      unitIso :=
        (eqToIso (crossedProductRestrictComp_comp_inv A ρ.ker.subtype e.toMonoidHom ωK)).symm
      counitIso := eqToIso (crossedProductRestrictComp_inv_comp A ρ.ker.subtype e.toMonoidHom ωK)
      functor_unitIso_comp := by exact strictEquiv_unitIso_comp _ _ _ _ }
  let _ : E₂.functor.Monoidal :=
    instMonoidalCrossedProductRestrictCompFunctor A ρ.ker.subtype e.toMonoidHom ωK
  let _ : E₂.symm.functor.Additive :=
    instAdditiveCrossedProductRestrictCompInvFunctor A ρ.ker.subtype e.toMonoidHom ωK
  let _ : E₂.symm.functor.Linear k :=
    instLinearCrossedProductRestrictCompInvFunctor A ρ.ker.subtype e.toMonoidHom ωK
  let _ : E₂.symm.functor.Monoidal := E₂.inverseMonoidal
  (transportAnomalousAction E₂.symm α₁).mapMat

/-- Untwisted specialization of `anomalousActionOfKerEquiv`: when `ω` vanishes identically on
`ρ.ker`, constructs a `π`-anomalous `Q`-action on the untwisted crossed product
`TwistedCrossedProduct (A.restrict (ρ.ker.subtype.comp e.toMonoidHom))
(NormalizedThreeCocycle.trivial K k)`. -/
def anomalousActionOfKerEquivTrivial (A : MonoidalGroupAction k G C) (π : NormalizedFourCocycle Q k)
    (ρ : G →* Q) (hρ : Function.Surjective ρ) (ω : NormalizedCochain₃ G kˣ)
    (hω : ∀ x y z w : G, coboundary₃ ω x y z w = π.π (ρ x) (ρ y) (ρ z) (ρ w))
    (hker : ∀ k₁ k₂ k₃ : ρ.ker, ω k₁.1 k₂.1 k₃.1 = 1) (e : K ≃* ρ.ker) :
    AnomalousAction k Q
      (TwistedCrossedProduct (A.restrict (ρ.ker.subtype.comp e.toMonoidHom))
        (NormalizedThreeCocycle.trivial K k)) π :=
  anomalousActionOfKerEquiv A π ρ hρ ω hω e (NormalizedThreeCocycle.trivial K k)
    fun a b c ↦ (hker (e a) (e b) (e c)).symm

end KerEquivTransport

end Papers.arxiv_2505_01826
