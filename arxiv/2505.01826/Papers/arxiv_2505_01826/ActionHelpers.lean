module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Noah Lanier, "Anomalous Actions of Groups on Tensor Categories", arXiv:2505.01826v2 (2025),
https://arxiv.org/abs/2505.01826. Original paper copyright (c) 2025 Noah Lanier, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2505_01826.Pseudonatural

import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Pure-`C` Coherence Lemmas for Associator Modifications and Theorem 1.1

Develops the unscaled associator maps `omegaC` and `omegaInvC`, unit-trivialization calculus for
tensor products of `A.act g`-images of `𝟙_ C`, and the pure-`C` categorical coherence identities
underlying Lemma 3.7 (`lemma37_comm_c`) and the Stasheff pentagonator equation of Theorem 1.1
(`theorem11_pentagonator_c`) for Noah Lanier, "Anomalous Actions of Groups on Tensor Categories"
(`arXiv:2505.01826v2`).

## Main declarations

* `omegaC`, `omegaInvC`: unscaled underlying morphisms in `C` of `anomalousAssocIso`.
* `omegaC_inv_comp`, `omegaInvC_comp`: two-sided inverse cancellation for `omegaC` and `omegaInvC`.
* `lemma37_comm_c`: pure-`C` morphism identity underlying the modification axiom of Lemma 3.7.
* `theorem11_pentagonator_c`: pure-`C` morphism identity underlying the Stasheff pentagonator
  equation of Theorem 1.1.

## Source correspondence

* `Anomalous_Actions_of_Groups_on_Tensor_Categories.tex`
  (`arXiv:2505.01826v2`): Section 3, Definition 3.6, Lemma 3.7, and Theorem 1.1.

## Formalization Notes

See `Papers/arxiv_2505_01826/Errata.lean` for the exact modification scalar `omegaScalar` replacing
`ω (sec q) (sec r) (sec s)` in Definition 3.6 on non-split extensions.
-/

public section

noncomputable section

universe w uQ uG u v

namespace Papers.arxiv_2505_01826

open CategoryTheory CategoryTheory.MonoidalCategory

/-! ### Pure-`C` Unit-Trivialization Calculus for Lemma 3.7 and Theorem 1.1 -/

section Stage3Helpers

variable {k : Type w} [CommRing k] {Q : Type uQ} [Group Q] {G : Type uG} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

private lemma addZero₃ {M : Type*} [AddCommGroup M] {x y : M} (hy : y = 0) (h : x + y = 0) :
    x = 0 := by rwa [hy, add_zero] at h

/-- Unscaled underlying morphism in `C` of `anomalousAssocIso.hom`. -/
@[expose]
def omegaC (A : MonoidalGroupAction k G C) (sec : Q → G) (q r s : Q) :
    (A.act (sec q)).obj (𝟙_ C) ⊗ (A.act (conj (sec q) (sectionFactorSet sec r s))).obj (𝟙_ C) ⟶
      𝟙_ C ⊗ (A.act (sectionFactorSet sec q r)).obj (𝟙_ C) :=
  (Functor.OplaxMonoidal.η (A.act (sec q)) ▷
      (A.act (conj (sec q) (sectionFactorSet sec r s))).obj (𝟙_ C)) ≫
    (λ_ ((A.act (conj (sec q) (sectionFactorSet sec r s))).obj (𝟙_ C))).hom ≫
    Functor.OplaxMonoidal.η (A.act (conj (sec q) (sectionFactorSet sec r s))) ≫
    (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ Functor.LaxMonoidal.ε (A.act (sectionFactorSet sec q r)))

/-- Unscaled underlying morphism in `C` of `anomalousAssocIso.inv`. -/
@[expose]
def omegaInvC (A : MonoidalGroupAction k G C) (sec : Q → G) (q r s : Q) :
    𝟙_ C ⊗ (A.act (sectionFactorSet sec q r)).obj (𝟙_ C) ⟶
      (A.act (sec q)).obj (𝟙_ C) ⊗ (A.act (conj (sec q) (sectionFactorSet sec r s))).obj (𝟙_ C) :=
  (𝟙_ C ◁ Functor.OplaxMonoidal.η (A.act (sectionFactorSet sec q r))) ≫
    (λ_ (𝟙_ C)).hom ≫ Functor.LaxMonoidal.ε (A.act (conj (sec q) (sectionFactorSet sec r s))) ≫
    (λ_ ((A.act (conj (sec q) (sectionFactorSet sec r s))).obj (𝟙_ C))).inv ≫
    (Functor.LaxMonoidal.ε (A.act (sec q)) ▷
      (A.act (conj (sec q) (sectionFactorSet sec r s))).obj (𝟙_ C))

/-- Right inverse cancellation `omegaC ≫ omegaInvC = 𝟙`. -/
theorem omegaC_inv_comp (A : MonoidalGroupAction k G C) (sec : Q → G) (q r s : Q) :
    omegaC A sec q r s ≫ omegaInvC A sec q r s =
      𝟙 ((A.act (sec q)).obj (𝟙_ C) ⊗
        (A.act (conj (sec q) (sectionFactorSet sec r s))).obj (𝟙_ C)) := by
  simp only [omegaC, omegaInvC, Category.assoc]
  slice_lhs 5 6 => rw [Functor.Monoidal.whiskerLeft_ε_η]
  rw [Category.id_comp]
  slice_lhs 4 5 => rw [Iso.inv_hom_id]
  rw [Category.id_comp]
  slice_lhs 3 4 => rw [Functor.Monoidal.η_ε]
  rw [Category.id_comp]
  slice_lhs 2 3 => rw [Iso.hom_inv_id]
  rw [Category.id_comp, ← comp_whiskerRight, Functor.Monoidal.η_ε, id_whiskerRight]

/-- Left inverse cancellation `omegaInvC ≫ omegaC = 𝟙`. -/
theorem omegaInvC_comp (A : MonoidalGroupAction k G C) (sec : Q → G) (q r s : Q) :
    omegaInvC A sec q r s ≫ omegaC A sec q r s =
      𝟙 (𝟙_ C ⊗ (A.act (sectionFactorSet sec q r)).obj (𝟙_ C)) := by
  simp only [omegaC, omegaInvC, Category.assoc]
  slice_lhs 5 6 => rw [← comp_whiskerRight, Functor.Monoidal.ε_η, id_whiskerRight]
  rw [Category.id_comp]
  slice_lhs 4 5 => rw [Iso.inv_hom_id]
  rw [Category.id_comp]
  slice_lhs 3 4 => rw [Functor.Monoidal.ε_η]
  rw [Category.id_comp]
  slice_lhs 2 3 => rw [Iso.hom_inv_id]
  rw [Category.id_comp, Functor.Monoidal.whiskerLeft_η_ε]

/-- Canonical unit trivialization `iso : 𝟙_ C ≅ X` for any object `X` built from `𝟙_ C` by
tensoring and applying `A.act g`. -/
private class UnitTriv (A : MonoidalGroupAction k G C) (X : C) where
  iso : 𝟙_ C ≅ X

private instance instUnitTrivUnit (A : MonoidalGroupAction k G C) : UnitTriv A (𝟙_ C) where
  iso := Iso.refl (𝟙_ C)

private instance instUnitTrivAct (A : MonoidalGroupAction k G C) (g : G) (X : C)
    [u : UnitTriv A X] : UnitTriv A ((A.act g).obj X) where
  iso := Functor.Monoidal.εIso (A.act g) ≪≫ (A.act g).mapIso u.iso

private instance instUnitTrivTensor (A : MonoidalGroupAction k G C) (X Y : C)
    [uX : UnitTriv A X] [uY : UnitTriv A Y] : UnitTriv A (X ⊗ Y) where
  iso := (λ_ (𝟙_ C)).symm ≪≫ tensorIso uX.iso uY.iso

private lemma unitTriv_unit_hom (A : MonoidalGroupAction k G C) :
    (UnitTriv.iso (A := A) (X := 𝟙_ C)).hom = 𝟙 (𝟙_ C) := rfl

private lemma unitTriv_tensor_hom (A : MonoidalGroupAction k G C) (X Y : C)
    [uX : UnitTriv A X] [uY : UnitTriv A Y] :
    (UnitTriv.iso (A := A) (X := X ⊗ Y)).hom =
      (λ_ (𝟙_ C)).inv ≫ (uX.iso.hom ⊗ₘ uY.iso.hom) := rfl

private lemma unitTriv_act_hom (A : MonoidalGroupAction k G C) (g : G) (X : C)
    [uX : UnitTriv A X] :
    (UnitTriv.iso (A := A) (X := (A.act g).obj X)).hom =
      Functor.LaxMonoidal.ε (A.act g) ≫ (A.act g).map uX.iso.hom := rfl

private lemma unitTriv_associator_hom (A : MonoidalGroupAction k G C) (X Y Z : C)
    [uX : UnitTriv A X] [uY : UnitTriv A Y] [uZ : UnitTriv A Z] :
    (UnitTriv.iso (A := A) (X := (X ⊗ Y) ⊗ Z)).hom ≫ (α_ X Y Z).hom =
      (UnitTriv.iso (A := A) (X := X ⊗ (Y ⊗ Z))).hom := by
  simp only [unitTriv_tensor_hom, Category.assoc]
  have hL : (((λ_ (𝟙_ C)).inv ≫ (uX.iso.hom ⊗ₘ uY.iso.hom)) ⊗ₘ uZ.iso.hom) =
      ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C) ≫ ((uX.iso.hom ⊗ₘ uY.iso.hom) ⊗ₘ uZ.iso.hom) := by
    simp only [tensorHom_def', comp_whiskerRight, whisker_exchange_assoc]
  have hR : (uX.iso.hom ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (uY.iso.hom ⊗ₘ uZ.iso.hom))) =
      (𝟙_ C ◁ (λ_ (𝟙_ C)).inv) ≫ (uX.iso.hom ⊗ₘ (uY.iso.hom ⊗ₘ uZ.iso.hom)) := by
    simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc]
  rw [hL, hR, Category.assoc, associator_naturality]
  have hcoh :
      (λ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom =
      (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).inv := by monoidal_coherence
  simp only [← Category.assoc]
  exact congrArg (· ≫ (uX.iso.hom ⊗ₘ (uY.iso.hom ⊗ₘ uZ.iso.hom)))
    (by simpa only [Category.assoc] using hcoh)

private lemma unitTriv_associator_inv (A : MonoidalGroupAction k G C) (X Y Z : C)
    [uX : UnitTriv A X] [uY : UnitTriv A Y] [uZ : UnitTriv A Z] :
    (UnitTriv.iso (A := A) (X := X ⊗ (Y ⊗ Z))).hom ≫ (α_ X Y Z).inv =
      (UnitTriv.iso (A := A) (X := (X ⊗ Y) ⊗ Z)).hom := by
  rw [← unitTriv_associator_hom A X Y Z, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private lemma unitTriv_whiskerLeft (A : MonoidalGroupAction k G C) (X Y Z : C)
    [uX : UnitTriv A X] [uY : UnitTriv A Y] [uZ : UnitTriv A Z]
    (f : Y ⟶ Z) (hf : uY.iso.hom ≫ f = uZ.iso.hom) :
    (UnitTriv.iso (A := A) (X := X ⊗ Y)).hom ≫ (X ◁ f) =
      (UnitTriv.iso (A := A) (X := X ⊗ Z)).hom := by
  simp only [unitTriv_tensor_hom, Category.assoc, tensorHom_def,
    ← MonoidalCategory.whiskerLeft_comp, hf]

private lemma unitTriv_whiskerRight (A : MonoidalGroupAction k G C) (X Y Z : C)
    [uX : UnitTriv A X] [uY : UnitTriv A Y] [uZ : UnitTriv A Z]
    (f : X ⟶ Y) (hf : uX.iso.hom ≫ f = uY.iso.hom) :
    (UnitTriv.iso (A := A) (X := X ⊗ Z)).hom ≫ (f ▷ Z) =
      (UnitTriv.iso (A := A) (X := Y ⊗ Z)).hom := by
  simp only [unitTriv_tensor_hom, Category.assoc, tensorHom_def', ← comp_whiskerRight, hf]

private lemma unitTriv_map (A : MonoidalGroupAction k G C) (g : G) (X Y : C)
    [uX : UnitTriv A X] [uY : UnitTriv A Y]
    (f : X ⟶ Y) (hf : uX.iso.hom ≫ f = uY.iso.hom) :
    (UnitTriv.iso (A := A) (X := (A.act g).obj X)).hom ≫ (A.act g).map f =
      (UnitTriv.iso (A := A) (X := (A.act g).obj Y)).hom := by
  simp only [unitTriv_act_hom, Category.assoc, ← Functor.map_comp, hf]

private lemma unitTriv_eqToHom (A : MonoidalGroupAction k G C) {g₁ g₂ : G} (hg : g₁ = g₂)
    (X : C) [uX : UnitTriv A X] :
    (UnitTriv.iso (A := A) (X := (A.act g₁).obj X)).hom ≫
        eqToHom (congrArg (fun t ↦ (A.act t).obj X) hg) =
      (UnitTriv.iso (A := A) (X := (A.act g₂).obj X)).hom := by
  subst hg; simp

private lemma unitTriv_mulIso_hom (A : MonoidalGroupAction k G C) (a b : G) (X : C)
    [uX : UnitTriv A X] :
    (UnitTriv.iso (A := A) (X := (A.act a).obj ((A.act b).obj X))).hom ≫
        (A.mulIso a b).hom.app X =
      (UnitTriv.iso (A := A) (X := (A.act (a * b)).obj X)).hom := by
  simp only [unitTriv_act_hom, Functor.map_comp, Category.assoc]
  have hnat := (A.mulIso a b).hom.naturality uX.iso.hom
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
  have hu : Functor.LaxMonoidal.ε (A.act a) ≫
      (A.act a).map (Functor.LaxMonoidal.ε (A.act b)) ≫ (A.mulIso a b).hom.app (𝟙_ C) =
      Functor.LaxMonoidal.ε (A.act (a * b)) := by
    simpa [Category.assoc] using NatTrans.IsMonoidal.unit (τ := (A.mulIso a b).hom)
  slice_lhs 3 4 => rw [hnat]
  slice_lhs 1 3 => rw [hu]

private lemma unitTriv_mulIso_inv (A : MonoidalGroupAction k G C) (a b : G) (X : C)
    [uX : UnitTriv A X] :
    (UnitTriv.iso (A := A) (X := (A.act (a * b)).obj X)).hom ≫
        ((A.mulIso a b).inv.app X : (A.act (a * b)).obj X ⟶ (A.act a).obj ((A.act b).obj X)) =
      (UnitTriv.iso (A := A) (X := (A.act a).obj ((A.act b).obj X))).hom := by
  rw [← unitTriv_mulIso_hom A a b X, Category.assoc]
  change _ ≫ ((A.mulIso a b).hom.app X ≫ (A.mulIso a b).inv.app X) = _
  rw [Iso.hom_inv_id_app]; exact Category.comp_id _

private lemma unitTriv_swapActHom (A : MonoidalGroupAction k G C) {a b c d : G}
    (h : a * b = c * d) (X : C) [uX : UnitTriv A X] :
    (UnitTriv.iso (A := A) (X := (A.act a).obj ((A.act b).obj X))).hom ≫ swapActHom A h X =
      (UnitTriv.iso (A := A) (X := (A.act c).obj ((A.act d).obj X))).hom := by
  simp only [swapActHom_def, ← Category.assoc]
  rw [unitTriv_mulIso_hom, unitTriv_eqToHom A h X, unitTriv_mulIso_inv]

private lemma unitTriv_μ (A : MonoidalGroupAction k G C) (g : G) (X Y : C)
    [uX : UnitTriv A X] [uY : UnitTriv A Y] :
    (UnitTriv.iso (A := A) (X := (A.act g).obj X ⊗ (A.act g).obj Y)).hom ≫
        Functor.LaxMonoidal.μ (A.act g) X Y =
      (UnitTriv.iso (A := A) (X := (A.act g).obj (X ⊗ Y))).hom := by
  simp only [unitTriv_tensor_hom, unitTriv_act_hom, Functor.map_comp, Category.assoc]
  rw [← tensorHom_comp_tensorHom_assoc, Functor.LaxMonoidal.μ_natural]
  have hε :
      (λ_ (𝟙_ C)).inv ≫ (Functor.LaxMonoidal.ε (A.act g) ⊗ₘ Functor.LaxMonoidal.ε (A.act g)) ≫
        Functor.LaxMonoidal.μ (A.act g) (𝟙_ C) (𝟙_ C) =
      Functor.LaxMonoidal.ε (A.act g) ≫ (A.act g).map (λ_ (𝟙_ C)).inv := by
    rw [← cancel_mono ((A.act g).map (λ_ (𝟙_ C)).hom)]
    simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
    rw [tensorHom_def', Category.assoc]
    slice_lhs 3 5 => rw [← Functor.LaxMonoidal.left_unitality (A.act g) (𝟙_ C)]
    rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]
  slice_lhs 1 3 => rw [hε]
  simp only [Category.assoc]

private lemma unitTriv_δ (A : MonoidalGroupAction k G C) (g : G) (X Y : C)
    [uX : UnitTriv A X] [uY : UnitTriv A Y] :
    (UnitTriv.iso (A := A) (X := (A.act g).obj (X ⊗ Y))).hom ≫
        Functor.OplaxMonoidal.δ (A.act g) X Y =
      (UnitTriv.iso (A := A) (X := (A.act g).obj X ⊗ (A.act g).obj Y)).hom := by
  rw [← unitTriv_μ A g X Y, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]

private lemma unitTriv_muC (A : MonoidalGroupAction k G C) (g x : G) (U V : C)
    [uU : UnitTriv A U] [uV : UnitTriv A V] :
    (UnitTriv.iso (A := A) (X := (A.act g).obj U ⊗ (A.act (conj g x)).obj ((A.act g).obj V))).hom ≫
        muC A g x U V =
      (UnitTriv.iso (A := A) (X := (A.act g).obj (U ⊗ (A.act x).obj V))).hom := by
  rw [muC_def, ← Category.assoc,
    unitTriv_whiskerLeft A _ _ _ _ (unitTriv_swapActHom A (conj_mul_self g x) V), unitTriv_μ]

private lemma unitTriv_deltaC (A : MonoidalGroupAction k G C) (g x : G) (U V : C)
    [uU : UnitTriv A U] [uV : UnitTriv A V] :
    (UnitTriv.iso (A := A) (X := (A.act g).obj (U ⊗ (A.act x).obj V))).hom ≫
        deltaC A g x U V =
      (UnitTriv.iso (A := A)
        (X := (A.act g).obj U ⊗ (A.act (conj g x)).obj ((A.act g).obj V))).hom := by
  rw [deltaC_def, ← Category.assoc, unitTriv_δ,
    unitTriv_whiskerLeft A _ _ _ _ (unitTriv_swapActHom A (conj_mul_self g x).symm V)]

private lemma unitTriv_assocHomC (A : MonoidalGroupAction k G C) (x y : G) (U V W : C)
    [uU : UnitTriv A U] [uV : UnitTriv A V] [uW : UnitTriv A W] :
    (UnitTriv.iso (A := A) (X := (U ⊗ (A.act x).obj V) ⊗ (A.act (x * y)).obj W)).hom ≫
        assocHomC A x y U V W =
      (UnitTriv.iso (A := A) (X := U ⊗ (A.act x).obj (V ⊗ (A.act y).obj W))).hom := by
  simp only [assocHomC_def, eqToHom_refl, Category.id_comp, ← Category.assoc]
  have hinv := unitTriv_mulIso_inv A x y W
  have hstep1 := unitTriv_whiskerLeft A ((A.act x).obj V) ((A.act (x * y)).obj W)
    ((A.act x).obj ((A.act y).obj W)) _ hinv
  have hstep2 := unitTriv_whiskerLeft A U _ _ _ hstep1
  rw [unitTriv_associator_hom, hstep2,
    unitTriv_whiskerLeft A U _ _ _ (unitTriv_μ A x V ((A.act y).obj W))]

private lemma unitTriv_assocInvC (A : MonoidalGroupAction k G C) (x y : G) (U V W : C)
    [uU : UnitTriv A U] [uV : UnitTriv A V] [uW : UnitTriv A W] :
    (UnitTriv.iso (A := A) (X := U ⊗ (A.act x).obj (V ⊗ (A.act y).obj W))).hom ≫
        assocInvC A x y U V W =
      (UnitTriv.iso (A := A) (X := (U ⊗ (A.act x).obj V) ⊗ (A.act (x * y)).obj W)).hom := by
  simp only [assocInvC_def, eqToHom_refl, Category.id_comp, ← Category.assoc]
  rw [unitTriv_whiskerLeft A U _ _ _ (unitTriv_δ A x V ((A.act y).obj W)),
    unitTriv_whiskerLeft A U _ _ _
      (unitTriv_whiskerLeft A ((A.act x).obj V) _ _ _ (unitTriv_mulIso_hom A x y W)),
    unitTriv_associator_inv]

private lemma unitTriv_omegaC (A : MonoidalGroupAction k G C) (sec : Q → G) (q r s : Q) :
    (UnitTriv.iso (A := A)
        (X := (A.act (sec q)).obj (𝟙_ C) ⊗
          (A.act (conj (sec q) (sectionFactorSet sec r s))).obj (𝟙_ C))).hom ≫
        omegaC A sec q r s =
      (UnitTriv.iso (A := A) (X := 𝟙_ C ⊗ (A.act (sectionFactorSet sec q r)).obj (𝟙_ C))).hom := by
  simp only [unitTriv_tensor_hom, unitTriv_act_hom, unitTriv_unit_hom,
    CategoryTheory.Functor.map_id, Category.comp_id, omegaC, tensorHom_def', Category.assoc]
  slice_lhs 3 4 => rw [← comp_whiskerRight, Functor.Monoidal.ε_η, id_whiskerRight]
  rw [Category.id_comp]
  slice_lhs 2 3 => rw [leftUnitor_naturality]
  slice_lhs 1 2 => rw [Iso.inv_hom_id]
  simp only [Category.id_comp, Category.assoc]
  rw [Functor.Monoidal.ε_η_assoc]
  simp only [id_whiskerRight, Category.comp_id]

private lemma unitTriv_chiC (A : MonoidalGroupAction k G C) (sec : Q → G) (q r : Q)
    (x'' : G) (V : C) [uV : UnitTriv A V] :
    (UnitTriv.iso (A := A)
        (X := (A.act (sec q)).obj ((A.act (sec r)).obj V) ⊗ (A.act x'').obj (𝟙_ C))).hom ≫
        chiC A sec q r x'' V =
      (UnitTriv.iso (A := A)
        (X := 𝟙_ C ⊗
          (A.act (sectionFactorSet sec q r)).obj ((A.act (sec (q * r))).obj V))).hom := by
  simp only [chiC_def, unitTriv_tensor_hom, unitTriv_unit_hom, unitTriv_act_hom,
    CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc]
  rw [tensorHom_def, Category.assoc]
  slice_lhs 3 4 => rw [Functor.Monoidal.whiskerLeft_ε_η]
  rw [Category.id_comp]
  slice_lhs 2 3 => rw [rightUnitor_naturality]
  slice_lhs 1 2 => rw [unitors_inv_equal, Iso.inv_hom_id]
  rw [Category.id_comp]
  have hsw := unitTriv_swapActHom A (sectionFactorSet_mul_sec sec q r).symm V
  simp only [unitTriv_act_hom, Functor.map_comp, Category.assoc] at hsw
  rw [Functor.map_comp, Category.assoc, Category.assoc]
  slice_lhs 1 4 => rw [hsw]
  simp only [tensorHom_def, id_whiskerRight, Category.id_comp, Functor.map_comp, Category.assoc,
    ← leftUnitor_inv_naturality]

/-- Right-unit injection `A₀ ⟶ A₀ ⊗ U` for a unit-generated object `U`. -/
private def rightUnitIn (A : MonoidalGroupAction k G C) (A₀ U : C) [uU : UnitTriv A U] :
    A₀ ⟶ A₀ ⊗ U :=
  (ρ_ A₀).inv ≫ (A₀ ◁ uU.iso.hom)

/-- Left-unit injection `B₀ ⟶ U ⊗ B₀` for a unit-generated object `U`. -/
private def leftUnitIn (A : MonoidalGroupAction k G C) (U B₀ : C) [uU : UnitTriv A U] :
    B₀ ⟶ U ⊗ B₀ :=
  (λ_ B₀).inv ≫ (uU.iso.hom ▷ B₀)

/-- Left-unit extraction `U ⊗ Z₀ ⟶ Z₀` inverse to `leftUnitIn`. -/
private def leftUnitOut (A : MonoidalGroupAction k G C) (U Z₀ : C) [uU : UnitTriv A U] :
    U ⊗ Z₀ ⟶ Z₀ :=
  (uU.iso.inv ▷ Z₀) ≫ (λ_ Z₀).hom

private instance instIsIsoRightUnitIn (A : MonoidalGroupAction k G C) (A₀ U : C)
    [UnitTriv A U] : IsIso (rightUnitIn A A₀ U) := by dsimp only [rightUnitIn]; infer_instance

private instance instIsIsoLeftUnitOut (A : MonoidalGroupAction k G C) (U Z₀ : C)
    [UnitTriv A U] : IsIso (leftUnitOut A U Z₀) := by dsimp only [leftUnitOut]; infer_instance

private lemma leftUnitIn_out (A : MonoidalGroupAction k G C) (U Z₀ : C) [uU : UnitTriv A U] :
    leftUnitIn A U Z₀ ≫ leftUnitOut A U Z₀ = 𝟙 Z₀ := by
  simp only [leftUnitIn, leftUnitOut, Category.assoc]
  slice_lhs 2 3 => rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]
  rw [Category.id_comp, Iso.inv_hom_id]

private lemma rightUnitIn_whiskerRight (A : MonoidalGroupAction k G C) {A₀ A₁ : C} (U : C)
    [uU : UnitTriv A U] (f : A₀ ⟶ A₁) :
    rightUnitIn A A₀ U ≫ (f ▷ U) = f ≫ rightUnitIn A A₁ U := by
  simp only [rightUnitIn, Category.assoc, ← whisker_exchange, rightUnitor_inv_naturality_assoc]

private lemma rightUnitIn_whiskerLeft (A : MonoidalGroupAction k G C) (A₀ U V : C)
    [uU : UnitTriv A U] [uV : UnitTriv A V] (φ : U ⟶ V) (hφ : uU.iso.hom ≫ φ = uV.iso.hom) :
    rightUnitIn A A₀ U ≫ (A₀ ◁ φ) = rightUnitIn A A₀ V := by
  simp only [rightUnitIn, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hφ]

@[reassoc]
private lemma leftUnitIn_whiskerLeft (A : MonoidalGroupAction k G C) (U : C) [uU : UnitTriv A U]
    {B₀ B₁ : C} (f : B₀ ⟶ B₁) :
    leftUnitIn A U B₀ ≫ (U ◁ f) = f ≫ leftUnitIn A U B₁ := by
  simp only [leftUnitIn, Category.assoc, whisker_exchange, leftUnitor_inv_naturality_assoc]

private lemma leftUnitIn_whiskerRight (A : MonoidalGroupAction k G C) (U V B₀ : C)
    [uU : UnitTriv A U] [uV : UnitTriv A V] (φ : U ⟶ V) (hφ : uU.iso.hom ≫ φ = uV.iso.hom) :
    leftUnitIn A U B₀ ≫ (φ ▷ B₀) = leftUnitIn A V B₀ := by
  simp only [leftUnitIn, Category.assoc, ← comp_whiskerRight, hφ]

private lemma rightUnitIn_μ (A : MonoidalGroupAction k G C) (g : G) (W Z : C)
    [uZ : UnitTriv A Z] :
    rightUnitIn A ((A.act g).obj W) ((A.act g).obj Z) ≫ Functor.LaxMonoidal.μ (A.act g) W Z =
      (A.act g).map (rightUnitIn A W Z) := by
  simp only [rightUnitIn, unitTriv_act_hom, MonoidalCategory.whiskerLeft_comp, Functor.map_comp,
    Category.assoc]
  slice_lhs 3 4 => rw [Functor.LaxMonoidal.μ_natural_right]
  have hru : (ρ_ ((A.act g).obj W)).inv ≫
      ((A.act g).obj W ◁ Functor.LaxMonoidal.ε (A.act g)) ≫
      Functor.LaxMonoidal.μ (A.act g) W (𝟙_ C) = (A.act g).map (ρ_ W).inv := by
    rw [← cancel_mono ((A.act g).map (ρ_ W).hom)]
    simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id]
    slice_lhs 2 4 => rw [← Functor.LaxMonoidal.right_unitality (A.act g) W]
    exact Iso.inv_hom_id _
  slice_lhs 1 3 => rw [hru]

private lemma leftUnitIn_μ (A : MonoidalGroupAction k G C) (g : G) (U Z : C)
    [uU : UnitTriv A U] :
    leftUnitIn A ((A.act g).obj U) ((A.act g).obj Z) ≫ Functor.LaxMonoidal.μ (A.act g) U Z =
      (A.act g).map (leftUnitIn A U Z) := by
  simp only [leftUnitIn, unitTriv_act_hom, comp_whiskerRight, Functor.map_comp, Category.assoc]
  slice_lhs 3 4 => rw [Functor.LaxMonoidal.μ_natural_left]
  have hlu : (λ_ ((A.act g).obj Z)).inv ≫
      (Functor.LaxMonoidal.ε (A.act g) ▷ (A.act g).obj Z) ≫
      Functor.LaxMonoidal.μ (A.act g) (𝟙_ C) Z = (A.act g).map (λ_ Z).inv := by
    rw [← cancel_mono ((A.act g).map (λ_ Z).hom)]
    simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id]
    slice_lhs 2 4 => rw [← Functor.LaxMonoidal.left_unitality (A.act g) Z]
    exact Iso.inv_hom_id _
  slice_lhs 1 3 => rw [hlu]

private lemma leftUnitIn_δ (A : MonoidalGroupAction k G C) (g : G) (U Z : C)
    [uU : UnitTriv A U] :
    (A.act g).map (leftUnitIn A U Z) ≫ Functor.OplaxMonoidal.δ (A.act g) U Z =
      leftUnitIn A ((A.act g).obj U) ((A.act g).obj Z) := by
  rw [← leftUnitIn_μ A g U Z, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]

private lemma rightUnitIn_muC (A : MonoidalGroupAction k G C) (g x : G) (W Y : C)
    [uY : UnitTriv A Y] :
    rightUnitIn A ((A.act g).obj W) ((A.act (conj g x)).obj ((A.act g).obj Y)) ≫ muC A g x W Y =
      (A.act g).map (rightUnitIn A W ((A.act x).obj Y)) := by
  rw [muC_def, ← Category.assoc,
    rightUnitIn_whiskerLeft A _ _ _ _ (unitTriv_swapActHom A (conj_mul_self g x) Y),
    rightUnitIn_μ]

private lemma leftUnitIn_deltaC (A : MonoidalGroupAction k G C) (g x : G) (U V : C)
    [uU : UnitTriv A U] :
    (A.act g).map (leftUnitIn A U ((A.act x).obj V)) ≫ deltaC A g x U V =
      swapActHom A (conj_mul_self g x).symm V ≫
        leftUnitIn A ((A.act g).obj U) ((A.act (conj g x)).obj ((A.act g).obj V)) := by
  rw [deltaC_def, ← Category.assoc, leftUnitIn_δ, leftUnitIn_whiskerLeft]

private lemma rightUnitIn_chiC (A : MonoidalGroupAction k G C) (sec : Q → G) (q r : Q)
    (x'' : G) (W : C) :
    rightUnitIn A ((A.act (sec q)).obj ((A.act (sec r)).obj W)) ((A.act x'').obj (𝟙_ C)) ≫
        chiC A sec q r x'' W =
      swapActHom A (sectionFactorSet_mul_sec sec q r).symm W ≫
        leftUnitIn A (𝟙_ C)
          ((A.act (sectionFactorSet sec q r)).obj ((A.act (sec (q * r))).obj W)) := by
  simp only [rightUnitIn, leftUnitIn, chiC_def, unitTriv_act_hom, unitTriv_unit_hom,
    CategoryTheory.Functor.map_id, Category.comp_id, id_whiskerRight, Category.assoc]
  slice_lhs 2 3 => rw [Functor.Monoidal.whiskerLeft_ε_η]
  rw [Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc]

private lemma rightUnitIn_assocInvC (A : MonoidalGroupAction k G C) (g h : G) (A₀ Y₁ Y₂ : C)
    [uY₁ : UnitTriv A Y₁] [uY₂ : UnitTriv A Y₂] :
    rightUnitIn A A₀ ((A.act g).obj (Y₁ ⊗ (A.act h).obj Y₂)) ≫ assocInvC A g h A₀ Y₁ Y₂ =
      rightUnitIn A A₀ ((A.act g).obj Y₁) ≫
        rightUnitIn A (A₀ ⊗ (A.act g).obj Y₁) ((A.act (g * h)).obj Y₂) := by
  simp only [rightUnitIn, assocInvC_def, eqToHom_refl, Category.id_comp, Category.assoc]
  have h1 :
      (UnitTriv.iso (A := A) (X := (A.act g).obj (Y₁ ⊗ (A.act h).obj Y₂))).hom ≫
        Functor.OplaxMonoidal.δ (A.act g) Y₁ ((A.act h).obj Y₂) ≫
        ((A.act g).obj Y₁ ◁ (A.mulIso g h).hom.app Y₂) =
      (UnitTriv.iso (A := A) (X := (A.act g).obj Y₁ ⊗ (A.act (g * h)).obj Y₂)).hom := by
    rw [← Category.assoc, unitTriv_δ,
      unitTriv_whiskerLeft A _ _ _ _ (unitTriv_mulIso_hom A g h Y₂)]
  slice_lhs 2 4 => rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, h1]
  rw [unitTriv_tensor_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc, tensorHom_def,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  slice_lhs 4 5 => rw [associator_inv_naturality_right]
  slice_lhs 3 4 => rw [associator_inv_naturality_middle]
  have hcoh : (ρ_ A₀).inv ≫ A₀ ◁ (λ_ (𝟙_ C)).inv ≫ (α_ A₀ (𝟙_ C) (𝟙_ C)).inv =
      (ρ_ A₀).inv ≫ (ρ_ (A₀ ⊗ 𝟙_ C)).inv := by monoidal_coherence
  slice_lhs 1 3 => rw [hcoh]
  slice_lhs 2 3 => rw [← rightUnitor_inv_naturality]
  simp only [Category.assoc]

private lemma leftUnitIn_rightUnitIn_assocHomC (A : MonoidalGroupAction k G C) (g h : G)
    (U W Y : C) [uU : UnitTriv A U] [uY : UnitTriv A Y] :
    leftUnitIn A U ((A.act g).obj W) ≫
        rightUnitIn A (U ⊗ (A.act g).obj W) ((A.act (g * h)).obj Y) ≫ assocHomC A g h U W Y =
      (A.act g).map (rightUnitIn A W ((A.act h).obj Y)) ≫
        leftUnitIn A U ((A.act g).obj (W ⊗ (A.act h).obj Y)) := by
  simp only [leftUnitIn, rightUnitIn, assocHomC_def, eqToHom_refl, Category.id_comp, Category.assoc]
  have h1 :
      (UnitTriv.iso (A := A) (X := (A.act (g * h)).obj Y)).hom ≫
        ((A.mulIso g h).inv.app Y : (A.act (g * h)).obj Y ⟶ (A.act g).obj ((A.act h).obj Y)) =
      (UnitTriv.iso (A := A) (X := (A.act g).obj ((A.act h).obj Y))).hom :=
    unitTriv_mulIso_inv A g h Y
  slice_lhs 4 5 => rw [associator_naturality_right]
  have h2 :
      (ρ_ (U ⊗ (A.act g).obj W)).inv ≫ (α_ U ((A.act g).obj W) (𝟙_ C)).hom =
        U ◁ (ρ_ ((A.act g).obj W)).inv := by monoidal_coherence
  slice_lhs 3 4 => rw [h2]
  slice_lhs 3 6 =>
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp]
  have h3 :
      (ρ_ ((A.act g).obj W)).inv ≫
        ((A.act g).obj W ◁ (UnitTriv.iso (A := A) (X := (A.act (g * h)).obj Y)).hom) ≫
        ((A.act g).obj W ◁ (A.mulIso g h).inv.app Y) ≫
        Functor.LaxMonoidal.μ (A.act g) W ((A.act h).obj Y) =
      (A.act g).map (rightUnitIn A W ((A.act h).obj Y)) := by
    rw [← Category.assoc ((A.act g).obj W ◁ _), ← MonoidalCategory.whiskerLeft_comp, h1]
    simpa only [rightUnitIn, Category.assoc] using rightUnitIn_μ A g W ((A.act h).obj Y)
  rw [h3]
  have h4 := leftUnitIn_whiskerLeft A U ((A.act g).map (rightUnitIn A W ((A.act h).obj Y)))
  simpa only [leftUnitIn, rightUnitIn, Category.assoc] using h4

private lemma leftUnitIn_assocInvC_step (A : MonoidalGroupAction k G C) (g h : G)
    (U₁ U₂ Z : C) [uU₁ : UnitTriv A U₁] [uU₂ : UnitTriv A U₂] :
    (A.act g).map (leftUnitIn A U₂ ((A.act h).obj Z)) ≫
        leftUnitIn A U₁ ((A.act g).obj (U₂ ⊗ (A.act h).obj Z)) ≫ assocInvC A g h U₁ U₂ Z =
      (A.mulIso g h).hom.app Z ≫ leftUnitIn A (U₁ ⊗ (A.act g).obj U₂) ((A.act (g * h)).obj Z) := by
  rw [← leftUnitIn_whiskerLeft_assoc A U₁]
  simp only [assocInvC_def, eqToHom_refl, Category.id_comp]
  slice_lhs 2 3 => rw [← MonoidalCategory.whiskerLeft_comp, leftUnitIn_δ]
  slice_lhs 2 3 => rw [← MonoidalCategory.whiskerLeft_comp, leftUnitIn_whiskerLeft]
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  slice_lhs 1 2 => rw [leftUnitIn_whiskerLeft]
  slice_lhs 2 3 => rw [leftUnitIn_whiskerLeft]
  rw [Category.assoc]
  refine congrArg ((A.mulIso g h).hom.app Z ≫ ·) ?_
  simp only [leftUnitIn, unitTriv_tensor_hom, comp_whiskerRight, Category.assoc]
  slice_lhs 2 3 => rw [leftUnitor_inv_naturality]
  slice_lhs 3 4 => rw [whisker_exchange]
  slice_lhs 4 5 => rw [associator_inv_naturality_middle]
  slice_lhs 3 4 => rw [associator_inv_naturality_left]
  slice_lhs 1 2 => rw [leftUnitor_inv_naturality]
  rw [tensorHom_def', comp_whiskerRight, Category.assoc]
  have hcoh :
      (λ_ ((A.act (g * h)).obj Z)).inv ≫
        𝟙_ C ◁ (λ_ ((A.act (g * h)).obj Z)).inv ≫
        (α_ (𝟙_ C) (𝟙_ C) ((A.act (g * h)).obj Z)).inv =
      (λ_ ((A.act (g * h)).obj Z)).inv ≫ (λ_ (𝟙_ C)).inv ▷ (A.act (g * h)).obj Z := by
    monoidal_coherence
  slice_lhs 1 3 => rw [hcoh]
  simp only [Category.assoc]
  rw [← comp_whiskerRight, ← whisker_exchange, comp_whiskerRight]

/-- Pure-`C` coherence for Lemma 3.7 (`anomalousAssoc.comm`): the six `swapActHom` arrows collapse
by `mul3Hom` into `A.assoc`. -/
private lemma lemma37_w_coherence (A : MonoidalGroupAction k G C) (sec : Q → G)
    (q r s : Q) (V : C) :
    let sq := sec q; let ss := sec s; let srs := sec (r * s)
    let sqrs := sec (q * (r * s)); let sqrs' := sec ((q * r) * s)
    let γrs := sectionFactorSet sec r s; let γqrs := sectionFactorSet sec q (r * s)
    let γqr := sectionFactorSet sec q r; let γqrs' := sectionFactorSet sec (q * r) s
    (A.act sq).map (swapActHom A (sectionFactorSet_mul_sec sec r s).symm V) ≫
      swapActHom A (conj_mul_self sq γrs).symm ((A.act srs).obj V) ≫
      (A.act (conj sq γrs)).map (swapActHom A (sectionFactorSet_mul_sec sec q (r * s)).symm V) ≫
      (A.mulIso (conj sq γrs) γqrs).hom.app ((A.act sqrs).obj V) ≫
      (A.act (conj sq γrs * γqrs)).map (eqToHom (congrArg (fun t ↦ (A.act t).obj V)
        (congrArg sec (mul_assoc q r s).symm))) ≫
      eqToHom (congrArg (fun t ↦ (A.act t).obj ((A.act sqrs').obj V))
        (factorSet_cocycle sec q r s)) =
    swapActHom A (sectionFactorSet_mul_sec sec q r).symm ((A.act ss).obj V) ≫
      (A.act γqr).map (swapActHom A (sectionFactorSet_mul_sec sec (q * r) s).symm V) ≫
      (A.mulIso γqr γqrs').hom.app ((A.act sqrs').obj V) := by
  intro sq ss srs sqrs sqrs' γrs γqrs γqr γqrs'
  rw [← cancel_mono ((A.mulIso (γqr * γqrs') sqrs').hom.app V)]
  simp only [Category.assoc]
  slice_lhs 6 7 => rw [mulIso_hom_eqToHom_left' A (factorSet_cocycle sec q r s) sqrs' V]
  slice_lhs 5 6 =>
    rw [mulIso_hom_eqToHom_right' A (conj sq γrs * γqrs) (congrArg sec (mul_assoc q r s).symm) V]
  have hmulL : (A.mulIso (conj sq γrs) γqrs).hom.app ((A.act sqrs).obj V) ≫
      (A.mulIso (conj sq γrs * γqrs) sqrs).hom.app V = mul3Hom A (conj sq γrs) γqrs sqrs V := rfl
  slice_lhs 4 5 => rw [hmulL]
  have hmulR : (A.mulIso γqr γqrs').hom.app ((A.act sqrs').obj V) ≫
      (A.mulIso (γqr * γqrs') sqrs').hom.app V = mul3Hom A γqr γqrs' sqrs' V := rfl
  slice_rhs 3 4 => rw [hmulR]
  simp only [Category.assoc]
  rw [swapActHom_right_mul3Hom_assoc, swapActHom_left_mul3Hom_assoc,
    swapActHom_right_mul3Hom_assoc, swapActHom_right_mul3Hom, swapActHom_left_mul3Hom_assoc]
  dsimp only [sq, ss, srs, sqrs, sqrs', γrs, γqrs, γqr, γqrs']
  simp

/-- Pure-`C` morphism identity for Lemma 3.7 (`anomalousAssoc.comm`). -/
theorem lemma37_comm_c (A : MonoidalGroupAction k G C)
    (π : NormalizedFourCocycle Q k) (ρ : G →* Q) (ω : NormalizedCochain₃ G kˣ)
    (hω : ∀ x y z w : G, coboundary₃ ω x y z w = π.π (ρ x) (ρ y) (ρ z) (ρ w))
    (sec : Q → G) (q r s : Q) (x : ρ.ker) (V : C) :
    let sq := sec q; let sr := sec r; let ss := sec s
    let sqr := sec (q * r); let srs := sec (r * s)
    let sqrs := sec (q * (r * s)); let sqrs' := sec ((q * r) * s)
    let γrs := sectionFactorSet sec r s; let γqrs := sectionFactorSet sec q (r * s)
    let γqr := sectionFactorSet sec q r; let γqrs' := sectionFactorSet sec (q * r) s
    let x' := conj ss x.1; let x'' := conj sr x'; let x''' := conj sq x''
    let xrs := conj srs x.1; let xqrs := conj sq xrs; let xqr := conj sqr x'
    let x3 := conj sqrs x.1; let x3' := conj sqrs' x.1
    let γrsq := conj sq γrs
    ((ω x''' γrsq γqrs : k) •
        assocInvC A x''' γrsq ((A.act sq).obj ((A.act sr).obj ((A.act ss).obj V)))
          ((A.act sq).obj (𝟙_ C)) (𝟙_ C)) ≫
      (((((psiScalar (⇑ω) sec q x'' γrs : kˣ) : k) •
            muC A sq x'' ((A.act sr).obj ((A.act ss).obj V)) (𝟙_ C)) ≫
          (A.act sq).map (((chiScalar (⇑ω) sec r s x.1 : kˣ) : k) • chiC A sec r s x'' V) ≫
          ((((psiScalar (⇑ω) sec q γrs xrs)⁻¹ : kˣ) : k) •
            deltaC A sq γrs (𝟙_ C) ((A.act srs).obj V))) ▷ (A.act (x''' * γrsq)).obj (𝟙_ C) ≫
        ((A.act sq).obj (𝟙_ C) ⊗ (A.act γrsq).obj ((A.act sq).obj ((A.act srs).obj V))) ◁
          eqToHom (congrArg (fun t ↦ (A.act t).obj (𝟙_ C))
            (by dsimp only [x''', x'', x', γrsq, γrs, xqrs, xrs]
                rw [← conj_mul_ker, conj_sec_mul_factorSet, conj_mul_ker]))) ≫
      ((((ω γrsq xqrs γqrs)⁻¹ : kˣ) : k) •
        assocHomC A γrsq xqrs ((A.act sq).obj (𝟙_ C)) ((A.act sq).obj ((A.act srs).obj V))
          (𝟙_ C)) ≫
      ((A.act sq).obj (𝟙_ C) ◁ (A.act γrsq).map
        (((chiScalar (⇑ω) sec q (r * s) x.1 : kˣ) : k) • chiC A sec q (r * s) xqrs V)) ≫
      ((ω γrsq γqrs x3 : k) •
        assocInvC A γrsq γqrs ((A.act sq).obj (𝟙_ C)) (𝟙_ C) ((A.act sqrs).obj V)) ≫
      (((A.act sq).obj (𝟙_ C) ⊗ (A.act γrsq).obj (𝟙_ C)) ◁
        (A.act (γrsq * γqrs)).map (eqToHom (congrArg (fun t ↦ (A.act t).obj V)
          (congrArg sec (mul_assoc q r s).symm)))) ≫
      ((((omegaScalar (⇑ω) sec q r s : kˣ) : k) • omegaC A sec q r s) ▷
          (A.act (γrsq * γqrs)).obj ((A.act sqrs').obj V) ≫
        (𝟙_ C ⊗ (A.act γqr).obj (𝟙_ C)) ◁
          eqToHom (congrArg (fun t ↦ (A.act t).obj ((A.act sqrs').obj V))
            (factorSet_cocycle sec q r s))) =
    ((A.act sq).obj ((A.act sr).obj ((A.act ss).obj V)) ◁
        (A.act x''').map (((omegaScalar (⇑ω) sec q r s : kˣ) : k) • omegaC A sec q r s)) ≫
      ((ω x''' γqr γqrs' : k) •
        assocInvC A x''' γqr ((A.act sq).obj ((A.act sr).obj ((A.act ss).obj V))) (𝟙_ C)
          (𝟙_ C)) ≫
      ((((chiScalar (⇑ω) sec q r x' : kˣ) : k) • chiC A sec q r x''' ((A.act ss).obj V)) ▷
          (A.act (x''' * γqr)).obj (𝟙_ C) ≫
        (𝟙_ C ⊗ (A.act γqr).obj ((A.act sqr).obj ((A.act ss).obj V))) ◁
          eqToHom (congrArg (fun t ↦ (A.act t).obj (𝟙_ C))
            (conj_sec_mul_factorSet sec q r x'))) ≫
      ((((ω γqr xqr γqrs')⁻¹ : kˣ) : k) •
        assocHomC A γqr xqr (𝟙_ C) ((A.act sqr).obj ((A.act ss).obj V)) (𝟙_ C)) ≫
      (𝟙_ C ◁ (A.act γqr).map
        (((chiScalar (⇑ω) sec (q * r) s x.1 : kˣ) : k) • chiC A sec (q * r) s xqr V)) ≫
      ((ω γqr γqrs' x3' : k) •
        assocInvC A γqr γqrs' (𝟙_ C) (𝟙_ C) ((A.act sqrs').obj V)) := by
  intro sq sr ss sqr srs sqrs sqrs' γrs γqrs γqr γqrs' x' x'' x''' xrs xqrs xqr x3 x3' γrsq
  simp only [Functor.map_smul, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul]
  refine congrArg₂ (· • ·) ?_ ?_
  · have hm := sub_eq_zero.mpr (congrArg Additive.ofMul (omegaScalar_modification (⇑ω) ρ π.π
      π.one_fst π.one_snd π.one_thd π.one_fth hω sec q r s x).symm)
    have hqrs : sec (q * (r * s)) = sec (q * r * s) := congrArg sec (mul_assoc q r s).symm
    have hx3 : x3 = x3' := by dsimp only [x3, x3', sqrs, sqrs']; rw [hqrs]
    have hx''' : x''' = conj (sec q * sec r * sec s) x.1 := by
      dsimp only [x''', x'', x', sq, sr, ss]; rw [conj_mul_left, conj_mul_left]
    have hx'' : x'' = conj (sec r * sec s) x.1 := by
      dsimp only [x'', x', sr, ss]; rw [conj_mul_left]
    have hxqrs : xqrs = conj (sec q * sec (r * s)) x.1 := by
      dsimp only [xqrs, xrs, sq, srs]; rw [conj_mul_left]
    have hxqr : xqr = conj (sec (q * r) * sec s) x.1 := by
      dsimp only [xqr, x', sqr, ss]; rw [conj_mul_left]
    rw [hx3, hx''', hx'', hxqrs, hxqr]
    simp only [← Units.val_mul]; congr 1
    apply Additive.ofMul.injective; rw [← sub_eq_zero]
    refine addZero₃ hm ?_
    simp only [γrsq, γrs, γqrs, γqr, γqrs', x3', sqrs', x', ss, sq, xrs, srs, ofMul_mul,
      ofMul_inv]
    abel
  · let A₀ := (A.act sq).obj ((A.act sr).obj ((A.act ss).obj V))
    let Z₀ := (A.act (γqr * γqrs')).obj ((A.act sqrs').obj V)
    rw [← cancel_epi (rightUnitIn A A₀
        ((A.act x''').obj ((A.act sq).obj (𝟙_ C) ⊗ (A.act γrsq).obj (𝟙_ C)))),
      ← cancel_mono (leftUnitOut A (𝟙_ C ⊗ (A.act γqr).obj (𝟙_ C)) Z₀)]
    simp only [Category.assoc]
    -- Reduce RHS:
    slice_rhs 1 2 =>
      rw [rightUnitIn_whiskerLeft A A₀ _ _ _
        (unitTriv_map A x''' _ _ _ (unitTriv_omegaC A sec q r s))]
    slice_rhs 1 2 => rw [rightUnitIn_assocInvC A x''' γqr A₀ (𝟙_ C) (𝟙_ C)]
    slice_rhs 2 3 => rw [rightUnitIn_whiskerRight]
    slice_rhs 1 2 => rw [rightUnitIn_chiC]
    slice_rhs 3 4 =>
      rw [rightUnitIn_whiskerLeft A _ _ _ _
        (unitTriv_eqToHom A (conj_sec_mul_factorSet sec q r x') (𝟙_ C))]
    slice_rhs 2 4 => rw [leftUnitIn_rightUnitIn_assocHomC]
    slice_rhs 3 4 => rw [leftUnitIn_whiskerLeft]
    slice_rhs 2 3 => rw [← Functor.map_comp, rightUnitIn_chiC, Functor.map_comp]
    slice_rhs 3 5 => rw [leftUnitIn_assocInvC_step]
    slice_rhs 4 5 => rw [leftUnitIn_out]
    rw [Category.comp_id]
    -- Reduce LHS:
    have hdegL : x''' * γrsq = γrsq * xqrs := by
      dsimp only [x''', x'', x', γrsq, γrs, xqrs, xrs]
      rw [← conj_mul_ker, conj_sec_mul_factorSet, conj_mul_ker]
    rw [← Category.assoc (rightUnitIn A A₀ _),
      rightUnitIn_assocInvC A x''' γrsq A₀ ((A.act sq).obj (𝟙_ C)) (𝟙_ C),
      Category.assoc (rightUnitIn A A₀ _),
      ← Category.assoc (rightUnitIn A (A₀ ⊗ (A.act x''').obj ((A.act sq).obj (𝟙_ C))) _),
      rightUnitIn_whiskerRight, Category.assoc]
    have hmid :
        rightUnitIn A A₀ ((A.act x''').obj ((A.act sq).obj (𝟙_ C))) ≫
          muC A sq x'' ((A.act sr).obj ((A.act ss).obj V)) (𝟙_ C) ≫
          (A.act sq).map (chiC A sec r s x'' V) ≫
          deltaC A sq γrs (𝟙_ C) ((A.act srs).obj V) =
        (A.act sq).map (swapActHom A (sectionFactorSet_mul_sec sec r s).symm V) ≫
          swapActHom A (conj_mul_self sq γrs).symm ((A.act srs).obj V) ≫
          leftUnitIn A ((A.act sq).obj (𝟙_ C))
            ((A.act γrsq).obj ((A.act sq).obj ((A.act srs).obj V))) := by
      rw [← Category.assoc, rightUnitIn_muC, ← Functor.map_comp_assoc, rightUnitIn_chiC,
        Functor.map_comp, Category.assoc]
      exact congrArg (_ ≫ ·) (leftUnitIn_deltaC A sq γrs (𝟙_ C) ((A.act srs).obj V))
    slice_lhs 1 4 => rw [hmid]
    slice_lhs 4 5 =>
      rw [rightUnitIn_whiskerLeft A _ _ _ _ (unitTriv_eqToHom A hdegL (𝟙_ C))]
    slice_lhs 3 5 => rw [leftUnitIn_rightUnitIn_assocHomC]
    slice_lhs 4 5 => rw [leftUnitIn_whiskerLeft]
    slice_lhs 3 4 => rw [← Functor.map_comp, rightUnitIn_chiC, Functor.map_comp]
    slice_lhs 4 6 => rw [leftUnitIn_assocInvC_step]
    slice_lhs 5 6 => rw [leftUnitIn_whiskerLeft]
    slice_lhs 6 7 => rw [leftUnitIn_whiskerRight A _ _ _ _ (unitTriv_omegaC A sec q r s)]
    slice_lhs 6 7 => rw [leftUnitIn_whiskerLeft]
    slice_lhs 7 8 => rw [leftUnitIn_out]
    rw [Category.comp_id]
    simpa only [Category.assoc] using lemma37_w_coherence A sec q r s V

/-- Pure-`C` morphism identity for the Stasheff pentagonator equation of Theorem 1.1. -/
theorem theorem11_pentagonator_c (A : MonoidalGroupAction k G C)
    (π : NormalizedFourCocycle Q k) (ρ : G →* Q) (ω : NormalizedCochain₃ G kˣ)
    (hω : ∀ x y z w : G, coboundary₃ ω x y z w = π.π (ρ x) (ρ y) (ρ z) (ρ w))
    (sec : Q → G) (hsec : ∀ q : Q, ρ (sec q) = q) (q r s t : Q) :
    let sq := sec q; let sr := sec r; let sqr := sec (q * r)
    let γst := sectionFactorSet sec s t; let γrst := sectionFactorSet sec r (s * t)
    let γrs := sectionFactorSet sec r s; let γrst' := sectionFactorSet sec (r * s) t
    let γqrst := sectionFactorSet sec q (r * (s * t))
    let γqrst' := sectionFactorSet sec q ((r * s) * t)
    let γqrs := sectionFactorSet sec q (r * s); let γqrs' := sectionFactorSet sec (q * r) s
    let γqr := sectionFactorSet sec q r
    let γqrst2 := sectionFactorSet sec (q * r) (s * t)
    let γqrst3 := sectionFactorSet sec (q * (r * s)) t
    let γqrst3' := sectionFactorSet sec ((q * r) * s) t
    let γst_r := conj sr γst; let γst_qr := conj sq γst_r; let γrst_q := conj sq γrst
    let γrs_q := conj sq γrs; let γrst'_q := conj sq γrst'
    let γst_qr' := conj sqr γst
    ((((((psiScalar (⇑ω) sec q γst_r γrst : kˣ) : k) •
              muC A sq γst_r ((A.act sr).obj (𝟙_ C)) (𝟙_ C)) ≫
            (A.act sq).map (((omegaScalar (⇑ω) sec r s t : kˣ) : k) • omegaC A sec r s t) ≫
            ((((psiScalar (⇑ω) sec q γrs γrst')⁻¹ : kˣ) : k) •
              deltaC A sq γrs (𝟙_ C) (𝟙_ C))) ▷ (A.act (γst_qr * γrst_q)).obj (𝟙_ C) ≫
          ((A.act sq).obj (𝟙_ C) ⊗ (A.act γrs_q).obj ((A.act sq).obj (𝟙_ C))) ◁
            eqToHom (congrArg (fun g ↦ (A.act g).obj (𝟙_ C))
              (by dsimp only [γst_qr, γst_r, γrst_q, γrs_q, γrst'_q, γst, γrst, γrs, γrst']
                  rw [← conj_mul_ker, factorSet_cocycle, conj_mul_ker]))) ≫
        (((A.act sq).obj (𝟙_ C) ⊗ (A.act γrs_q).obj ((A.act sq).obj (𝟙_ C))) ◁
          (A.act (γrs_q * γrst'_q)).map (𝟙 (𝟙_ C))) ≫
        ((((ω γrs_q γrst'_q γqrst')⁻¹ : kˣ) : k) •
          assocHomC A γrs_q γrst'_q ((A.act sq).obj (𝟙_ C)) ((A.act sq).obj (𝟙_ C)) (𝟙_ C)) ≫
        ((A.act sq).obj (𝟙_ C) ◁
          (A.act γrs_q).map (((omegaScalar (⇑ω) sec q (r * s) t : kˣ) : k) •
            omegaC A sec q (r * s) t)) ≫
        ((ω γrs_q γqrs γqrst3 : k) •
          assocInvC A γrs_q γqrs ((A.act sq).obj (𝟙_ C)) (𝟙_ C) (𝟙_ C)) ≫
        ((((omegaScalar (⇑ω) sec q r s : kˣ) : k) • omegaC A sec q r s) ▷
            (A.act (γrs_q * γqrs)).obj (𝟙_ C) ≫
          (𝟙_ C ⊗ (A.act γqr).obj (𝟙_ C)) ◁
            eqToHom (congrArg (fun g ↦ (A.act g).obj (𝟙_ C)) (factorSet_cocycle sec q r s))) ≫
        ((𝟙_ C ⊗ (A.act γqr).obj (𝟙_ C)) ◁ (A.act (γqr * γqrs')).map (𝟙 (𝟙_ C)))) =
    ((π.π q r s t : k) •
      (((((ω γst_qr γrst_q γqrst)⁻¹ : kˣ) : k) •
          assocHomC A γst_qr γrst_q ((A.act sq).obj ((A.act sr).obj (𝟙_ C)))
            ((A.act sq).obj (𝟙_ C)) (𝟙_ C)) ≫
        ((A.act sq).obj ((A.act sr).obj (𝟙_ C)) ◁
          (A.act γst_qr).map (((omegaScalar (⇑ω) sec q r (s * t) : kˣ) : k) •
            omegaC A sec q r (s * t))) ≫
        ((ω γst_qr γqr γqrst2 : k) •
          assocInvC A γst_qr γqr ((A.act sq).obj ((A.act sr).obj (𝟙_ C))) (𝟙_ C) (𝟙_ C)) ≫
        ((((chiScalar (⇑ω) sec q r γst : kˣ) : k) • chiC A sec q r γst_qr (𝟙_ C)) ▷
            (A.act (γst_qr * γqr)).obj (𝟙_ C) ≫
          (𝟙_ C ⊗ (A.act γqr).obj ((A.act sqr).obj (𝟙_ C))) ◁
            eqToHom (congrArg (fun g ↦ (A.act g).obj (𝟙_ C))
              (conj_sec_mul_factorSet sec q r γst))) ≫
        ((((ω γqr γst_qr' γqrst2)⁻¹ : kˣ) : k) •
          assocHomC A γqr γst_qr' (𝟙_ C) ((A.act sqr).obj (𝟙_ C)) (𝟙_ C)) ≫
        (𝟙_ C ◁ (A.act γqr).map
          (((omegaScalar (⇑ω) sec (q * r) s t : kˣ) : k) • omegaC A sec (q * r) s t)) ≫
        ((ω γqr γqrs' γqrst3' : k) • assocInvC A γqr γqrs' (𝟙_ C) (𝟙_ C) (𝟙_ C)))) := by
  intro sq sr sqr γst γrst γrs γrst' γqrst γqrst' γqrs γqrs' γqr γqrst2 γqrst3 γqrst3'
    γst_r γst_qr γrst_q γrs_q γrst'_q γst_qr'
  simp only [CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id,
    Functor.map_smul, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul]
  refine congrArg₂ (· • ·) ?_ ?_
  · have hp := (omegaScalar_pentagonator (⇑ω) ρ π.π π.one_fst π.one_snd π.one_thd π.one_fth hω
      sec hsec q r s t).symm
    have hqrst : γqrst = sectionFactorSet sec q (r * s * t) := by
      dsimp only [γqrst]; rw [mul_assoc r s t]
    have hqrst' : γqrst' = sectionFactorSet sec q (r * s * t) := rfl
    have hqrst3 : γqrst3 = sectionFactorSet sec (q * r * s) t := by
      dsimp only [γqrst3]; rw [mul_assoc q r s]
    have hqrst3' : γqrst3' = sectionFactorSet sec (q * r * s) t := rfl
    have hst_qr : γst_qr = conj (sec q * sec r) (sectionFactorSet sec s t) := by
      dsimp only [γst_qr, γst_r, sq, sr, γst]; rw [conj_mul_left]
    rw [hqrst, hqrst', hqrst3, hqrst3', hst_qr]
    simp only [← Units.val_mul]; congr 1
    apply Additive.ofMul.injective; rw [← sub_eq_zero]
    refine addZero₃ (sub_eq_zero.mpr (congrArg Additive.ofMul hp)) ?_
    simp only [γst_r, γrst_q, γrs_q, γrst'_q, γst_qr', γst, γrst, γrs, γrst', γqrs, γqrs', γqr,
      γqrst2, sq, sr, sqr, ofMul_mul, ofMul_inv]
    abel
  · rw [← cancel_epi (UnitTriv.iso (A := A)).hom]
    simp only [Category.id_comp, ← Category.assoc]
    have hL1 :
        (UnitTriv.iso (A := A)).hom ≫
          (((muC A sq γst_r ((A.act sr).obj (𝟙_ C)) (𝟙_ C) ≫
            (A.act sq).map (omegaC A sec r s t)) ≫ deltaC A sq γrs (𝟙_ C) (𝟙_ C)) ▷
            (A.act (γst_qr * γrst_q)).obj (𝟙_ C)) =
        (UnitTriv.iso (A := A)).hom :=
      unitTriv_whiskerRight A _ _ _ _ <| by
        rw [← Category.assoc, ← Category.assoc, unitTriv_muC,
          unitTriv_map A sq _ _ _ (unitTriv_omegaC A sec r s t), unitTriv_deltaC]
    have hdeg1 : γst_qr * γrst_q = γrs_q * γrst'_q := by
      dsimp only [γst_qr, γst_r, γrst_q, γrs_q, γrst'_q, γst, γrst, γrs, γrst']
      rw [← conj_mul_ker, factorSet_cocycle, conj_mul_ker]
    rw [hL1,
      unitTriv_whiskerLeft A _ _ _ _ (unitTriv_eqToHom A hdeg1 (𝟙_ C)),
      unitTriv_assocHomC,
      unitTriv_whiskerLeft A _ _ _ _
        (unitTriv_map A γrs_q _ _ _ (unitTriv_omegaC A sec q (r * s) t)),
      unitTriv_assocInvC,
      unitTriv_whiskerRight A _ _ _ _ (unitTriv_omegaC A sec q r s),
      unitTriv_whiskerLeft A _ _ _ _ (unitTriv_eqToHom A (factorSet_cocycle sec q r s) (𝟙_ C)),
      MonoidalCategory.whiskerLeft_id, Category.comp_id,
      unitTriv_assocHomC,
      unitTriv_whiskerLeft A _ _ _ _
        (unitTriv_map A γst_qr _ _ _ (unitTriv_omegaC A sec q r (s * t))),
      unitTriv_assocInvC,
      unitTriv_whiskerRight A _ _ _ _ (unitTriv_chiC A sec q r γst_qr (𝟙_ C)),
      unitTriv_whiskerLeft A _ _ _ _
        (unitTriv_eqToHom A (conj_sec_mul_factorSet sec q r γst) (𝟙_ C)),
      unitTriv_assocHomC,
      unitTriv_whiskerLeft A _ _ _ _
        (unitTriv_map A γqr _ _ _ (unitTriv_omegaC A sec (q * r) s t)),
      unitTriv_assocInvC]

end Stage3Helpers

end Papers.arxiv_2505_01826
