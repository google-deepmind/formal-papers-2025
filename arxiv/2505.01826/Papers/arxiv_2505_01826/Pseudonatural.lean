module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Noah Lanier, "Anomalous Actions of Groups on Tensor Categories", arXiv:2505.01826v2 (2025),
https://arxiv.org/abs/2505.01826. Original paper copyright (c) 2025 Noah Lanier, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2505_01826.Functor

import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Pseudonatural Composition and Unit 2-Cells on Twisted Crossed Products

Formalizes Definition 3.4 and Lemma 3.5 of Noah Lanier, "Anomalous Actions of Groups on Tensor
Categories" (`arXiv:2505.01826v2`). For the monoidal autoequivalences `anomalousAutoequiv` (`q_*`)
on `anomalousHomogCrossedProduct A π ρ ω hω`, we construct the invertible representing objects
`anomalousUnitObj` (`U_{q, r}`), the monoidal pseudonatural composition isomorphisms
`anomalousComp` (`(U_{q, r}, χ̃_{q, r}) : q_* ∘ r_* ⇒ (q * r)_*`) twisted by `chiScalar`, and the
unit coherence 2-cell `anomalousUnit` (`1_* ⇒ Id`) for a unital section `sec 1 = 1`.

## Main declarations

* `anomalousUnitObj`: invertible representing object `U_{q, r} = [𝟙_ C, γ(q, r)]`.
* `anomalousChiIso`: component isomorphism `(q_* (r_* X)) ⊗ U_{q, r} ≅ U_{q, r} ⊗ (q * r)_* X`
  twisted by `chiScalar`.
* `anomalousComp`: bundled `LinearPseudonaturalIso` composition 2-morphism `q_* ∘ r_* ⇒ (q * r)_*`.
* `anomalousOneAppIso`, `anomalousOneNatIso`, `instIsMonoidalAnomalousOneNatIso`, `anomalousUnit`:
  monoidal natural isomorphism `1_* ≅ 𝟭` and unit 2-morphism `1_* ⇒ Id` when `sec 1 = 1`.

## Source correspondence

* `Anomalous_Actions_of_Groups_on_Tensor_Categories.tex`
  (`arXiv:2505.01826v2`): Section 3, Definition 3.4 and Lemma 3.5.

## Formalization Notes

See `Papers/arxiv_2505_01826/Errata.lean` for the unit-normalization and diagram-formula
corrections relating `chiScalar` to the expressions written in Definition 3.4 and Lemma 3.5.
-/

public section

noncomputable section

universe w uQ uG u v

namespace Papers.arxiv_2505_01826

open CategoryTheory CategoryTheory.MonoidalCategory

/-! ### 1. Pure-`C` Pseudonaturality Coherence Helpers -/

section Stage2Helpers

variable {k : Type w} [CommRing k] {Q : Type uQ} [Group Q] {G : Type uG} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

private lemma addZero₂ {M : Type*} [AddCommGroup M] {x y : M} (hy : y = 0) (h : x + y = 0) :
    x = 0 := by rwa [hy, add_zero] at h

/-- Unscaled underlying morphism in `C` of `anomalousChiIso.hom`. -/
@[expose]
def chiC (A : MonoidalGroupAction k G C) (sec : Q → G) (q r : Q) (x'' : G) (V : C) :
    (A.act (sec q)).obj ((A.act (sec r)).obj V) ⊗ (A.act x'').obj (𝟙_ C) ⟶
      𝟙_ C ⊗ (A.act (sectionFactorSet sec q r)).obj ((A.act (sec (q * r))).obj V) :=
  ((A.act (sec q)).obj ((A.act (sec r)).obj V) ◁ Functor.OplaxMonoidal.η (A.act x'')) ≫
    (ρ_ ((A.act (sec q)).obj ((A.act (sec r)).obj V))).hom ≫
    swapActHom A (sectionFactorSet_mul_sec sec q r).symm V ≫
    (λ_ ((A.act (sectionFactorSet sec q r)).obj ((A.act (sec (q * r))).obj V))).inv

/-- Unscaled underlying morphism in `C` of `anomalousChiIso.inv`. -/
@[expose]
def chiInvC (A : MonoidalGroupAction k G C) (sec : Q → G) (q r : Q) (x'' : G) (V : C) :
    𝟙_ C ⊗ (A.act (sectionFactorSet sec q r)).obj ((A.act (sec (q * r))).obj V) ⟶
      (A.act (sec q)).obj ((A.act (sec r)).obj V) ⊗ (A.act x'').obj (𝟙_ C) :=
  (λ_ ((A.act (sectionFactorSet sec q r)).obj ((A.act (sec (q * r))).obj V))).hom ≫
    swapActHom A (sectionFactorSet_mul_sec sec q r) V ≫
    (ρ_ ((A.act (sec q)).obj ((A.act (sec r)).obj V))).inv ≫
    ((A.act (sec q)).obj ((A.act (sec r)).obj V) ◁ Functor.LaxMonoidal.ε (A.act x''))

/-- Definitional expansion of `chiC`. -/
theorem chiC_def (A : MonoidalGroupAction k G C) (sec : Q → G) (q r : Q) (x'' : G) (V : C) :
    chiC A sec q r x'' V =
      ((A.act (sec q)).obj ((A.act (sec r)).obj V) ◁ Functor.OplaxMonoidal.η (A.act x'')) ≫
        (ρ_ ((A.act (sec q)).obj ((A.act (sec r)).obj V))).hom ≫
        swapActHom A (sectionFactorSet_mul_sec sec q r).symm V ≫
        (λ_ ((A.act (sectionFactorSet sec q r)).obj ((A.act (sec (q * r))).obj V))).inv := rfl

/-- Compatibility of `(A.mulIso a b).inv` with oplax unit comparisons `η`. -/
theorem mulIso_inv_η_c (A : MonoidalGroupAction k G C) (a b : G) :
    (A.mulIso a b).inv.app (𝟙_ C) ≫ (A.act a).map (Functor.OplaxMonoidal.η (A.act b)) =
      Functor.OplaxMonoidal.η (A.act (a * b)) ≫ Functor.LaxMonoidal.ε (A.act a) := by
  have hu : Functor.LaxMonoidal.ε (A.act (a * b)) ≫ (A.mulIso a b).inv.app (𝟙_ C) =
      Functor.LaxMonoidal.ε (A.act a) ≫ (A.act a).map (Functor.LaxMonoidal.ε (A.act b)) := by simp
  rw [← cancel_epi (Functor.LaxMonoidal.ε (A.act (a * b))), reassoc_of% hu, ← Functor.map_comp,
    Functor.Monoidal.ε_η, CategoryTheory.Functor.map_id, Category.comp_id,
    Functor.Monoidal.ε_η_assoc]

/-- Right-unit absorption through `assocHomC` when the third object is `𝟙_ C`. -/
theorem lemma35_rhs_head_c (A : MonoidalGroupAction k G C) (x'' y'' : G)
    (A₀ B₀ Z₀ : C) (φ : (A.act x'').obj B₀ ⟶ (A.act x'').obj Z₀) :
    assocHomC A x'' y'' A₀ B₀ (𝟙_ C) ≫
      (A₀ ◁ ((A.act x'').map ((B₀ ◁ Functor.OplaxMonoidal.η (A.act y'')) ≫ (ρ_ B₀).hom) ≫ φ)) =
    ((A₀ ⊗ (A.act x'').obj B₀) ◁ Functor.OplaxMonoidal.η (A.act (x'' * y''))) ≫
      (ρ_ (A₀ ⊗ (A.act x'').obj B₀)).hom ≫ (A₀ ◁ φ) := by
  simp only [assocHomC_def, eqToHom_refl, Category.id_comp, Functor.map_comp,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  slice_lhs 3 4 =>
    rw [← MonoidalCategory.whiskerLeft_comp, ← Functor.LaxMonoidal.μ_natural_right,
      MonoidalCategory.whiskerLeft_comp]
  slice_lhs 2 3 =>
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      mulIso_inv_η_c A x'' y'', MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp]
  slice_lhs 3 5 =>
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← Functor.LaxMonoidal.right_unitality]
  slice_lhs 1 2 => rw [← associator_naturality_right]
  have hcoh :
      (α_ A₀ ((A.act x'').obj B₀) (𝟙_ C)).hom ≫ A₀ ◁ (ρ_ ((A.act x'').obj B₀)).hom =
      (ρ_ (A₀ ⊗ (A.act x'').obj B₀)).hom := by monoidal_coherence
  slice_lhs 2 3 => rw [hcoh]

/-- Middle-unit cancellation through `assocInvC` when the middle object is `𝟙_ C`. -/
theorem lemma35_rhs_mid_c (A : MonoidalGroupAction k G C) {x'' γ x' : G}
    (hdeg : x'' * γ = γ * x') (A₀ A₁ Z₀ : C) (ψ : A₀ ⟶ A₁) :
    (A₀ ◁ (A.act x'').map (λ_ ((A.act γ).obj Z₀)).inv) ≫
      assocInvC A x'' γ A₀ (𝟙_ C) Z₀ ≫
      (((A₀ ◁ Functor.OplaxMonoidal.η (A.act x'')) ≫ (ρ_ A₀).hom ≫ ψ) ▷
        (A.act (x'' * γ)).obj Z₀ ≫
        A₁ ◁ eqToHom (congrArg (fun t ↦ (A.act t).obj Z₀) hdeg)) =
    (A₀ ◁ (A.mulIso x'' γ).hom.app Z₀) ≫
      (ψ ▷ (A.act (x'' * γ)).obj Z₀) ≫
      (A₁ ◁ eqToHom (congrArg (fun t ↦ (A.act t).obj Z₀) hdeg)) := by
  simp only [assocInvC_def, eqToHom_refl, Category.id_comp, comp_whiskerRight, Category.assoc]
  have hδ : (A.act x'').map (λ_ ((A.act γ).obj Z₀)).inv ≫
      Functor.OplaxMonoidal.δ (A.act x'') (𝟙_ C) ((A.act γ).obj Z₀) =
      (λ_ ((A.act x'').obj ((A.act γ).obj Z₀))).inv ≫
        (Functor.LaxMonoidal.ε (A.act x'') ▷ (A.act x'').obj ((A.act γ).obj Z₀)) := by
    rw [Functor.Monoidal.map_leftUnitor_inv, Category.assoc, Category.assoc,
      Functor.Monoidal.μ_δ, Category.comp_id]
  slice_lhs 1 2 => rw [← MonoidalCategory.whiskerLeft_comp, hδ, MonoidalCategory.whiskerLeft_comp]
  slice_lhs 2 3 =>
    rw [← MonoidalCategory.whiskerLeft_comp, ← whisker_exchange, MonoidalCategory.whiskerLeft_comp]
  slice_lhs 1 2 =>
    rw [← MonoidalCategory.whiskerLeft_comp, ← leftUnitor_inv_naturality,
      MonoidalCategory.whiskerLeft_comp]
  slice_lhs 3 4 => rw [associator_inv_naturality_middle]
  slice_lhs 4 5 =>
    rw [← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.ε_η,
      MonoidalCategory.whiskerLeft_id, id_whiskerRight]
  rw [Category.id_comp]
  have hcoh :
      A₀ ◁ (λ_ ((A.act (x'' * γ)).obj Z₀)).inv ≫
        (α_ A₀ (𝟙_ C) ((A.act (x'' * γ)).obj Z₀)).inv ≫
        (ρ_ A₀).hom ▷ (A.act (x'' * γ)).obj Z₀ =
      𝟙 (A₀ ⊗ (A.act (x'' * γ)).obj Z₀) := by monoidal_coherence
  slice_lhs 2 4 => rw [hcoh]
  rw [Category.id_comp]

private lemma lemma35_w_coherence (A : MonoidalGroupAction k G C) (sec : Q → G)
    (q r : Q) (x : G) (V : C) :
    let sq := sec q; let sr := sec r; let sqr := sec (q * r)
    let γ := sectionFactorSet sec q r
    swapActHom A (conj_mul_self sq (conj sr x)) ((A.act sr).obj V) ≫
      (A.act sq).map (swapActHom A (conj_mul_self sr x) V) ≫
      swapActHom A (sectionFactorSet_mul_sec sec q r).symm ((A.act x).obj V) =
    (A.act (conj sq (conj sr x))).map
        (swapActHom A (sectionFactorSet_mul_sec sec q r).symm V) ≫
      (A.mulIso (conj sq (conj sr x)) γ).hom.app ((A.act sqr).obj V) ≫
      eqToHom (congrArg (fun t ↦ (A.act t).obj ((A.act sqr).obj V))
        (conj_sec_mul_factorSet sec q r x)) ≫
      (A.mulIso γ (conj sqr x)).inv.app ((A.act sqr).obj V) ≫
      (A.act γ).map (swapActHom A (conj_mul_self sqr x) V) := by
  intro sq sr sqr γ
  have hsw :
      (A.mulIso (conj sq (conj sr x)) γ).hom.app ((A.act sqr).obj V) ≫
        eqToHom (congrArg (fun t ↦ (A.act t).obj ((A.act sqr).obj V))
          (conj_sec_mul_factorSet sec q r x)) ≫
        (A.mulIso γ (conj sqr x)).inv.app ((A.act sqr).obj V) =
      swapActHom A (conj_sec_mul_factorSet sec q r x) ((A.act sqr).obj V) := rfl
  slice_rhs 2 4 => rw [hsw]
  rw [← cancel_mono (mul3Hom A γ sqr x V)]
  simp only [Category.assoc]
  rw [swapActHom_left_mul3Hom, swapActHom_right_mul3Hom_assoc, swapActHom_left_mul3Hom_assoc,
    swapActHom_right_mul3Hom, swapActHom_left_mul3Hom_assoc, swapActHom_right_mul3Hom_assoc]
  dsimp only [sq, sr, sqr, γ]; simp

private lemma anomalousChi_hom_inv_c (A : MonoidalGroupAction k G C) (sec : Q → G)
    (q r : Q) (x'' : G) (V : C) :
    chiC A sec q r x'' V ≫ chiInvC A sec q r x'' V =
      𝟙 ((A.act (sec q)).obj ((A.act (sec r)).obj V) ⊗ (A.act x'').obj (𝟙_ C)) := by
  simp only [chiC, chiInvC, Category.assoc]
  slice_lhs 4 5 => rw [Iso.inv_hom_id]
  rw [Category.id_comp]
  slice_lhs 3 4 => rw [swapActHom_symm_comp]
  rw [Category.id_comp]
  slice_lhs 2 3 => rw [Iso.hom_inv_id]
  rw [Category.id_comp, Functor.Monoidal.whiskerLeft_η_ε]

private lemma anomalousChi_inv_hom_c (A : MonoidalGroupAction k G C) (sec : Q → G)
    (q r : Q) (x'' : G) (V : C) :
    chiInvC A sec q r x'' V ≫ chiC A sec q r x'' V =
      𝟙 (𝟙_ C ⊗ (A.act (sectionFactorSet sec q r)).obj ((A.act (sec (q * r))).obj V)) := by
  simp only [chiC, chiInvC, Category.assoc]
  slice_lhs 4 5 => rw [Functor.Monoidal.whiskerLeft_ε_η]
  rw [Category.id_comp]
  slice_lhs 3 4 => rw [Iso.inv_hom_id]
  rw [Category.id_comp]
  slice_lhs 2 3 => rw [swapActHom_symm_comp]
  rw [Category.id_comp, Iso.hom_inv_id]

private lemma lemma35_nat_c (A : MonoidalGroupAction k G C) (s : k) (sec : Q → G)
    (q r : Q) (x'' : G) {U V : C} (φ : U ⟶ V) :
    ((A.act (sec q)).map ((A.act (sec r)).map φ) ▷ (A.act x'').obj (𝟙_ C) ≫
        (A.act (sec q)).obj ((A.act (sec r)).obj V) ◁ eqToHom rfl) ≫
      (s • chiC A sec q r x'' V) =
    (s • chiC A sec q r x'' U) ≫
      (𝟙_ C ◁ (A.act (sectionFactorSet sec q r)).map ((A.act (sec (q * r))).map φ)) := by
  simp only [chiC, eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.comp_id,
    Linear.comp_smul, Linear.smul_comp, Category.assoc]
  congr 1; rw [← whisker_exchange_assoc]
  slice_lhs 2 3 => rw [rightUnitor_naturality]
  slice_lhs 3 4 => rw [swapActHom_naturality]
  slice_lhs 4 5 => rw [leftUnitor_inv_naturality]

private lemma lemma35_tensor_c (A : MonoidalGroupAction k G C)
    (π : NormalizedFourCocycle Q k) (ρ : G →* Q) (ω : NormalizedCochain₃ G kˣ)
    (hω : ∀ x y z w : G, coboundary₃ ω x y z w = π.π (ρ x) (ρ y) (ρ z) (ρ w))
    (sec : Q → G) (q r : Q) (x y : ρ.ker) (U V : C) :
    let sq := sec q; let sr := sec r; let sqr := sec (q * r)
    let γ := sectionFactorSet sec q r
    let x' := conj sr x.1; let y' := conj sr y.1
    let x'' := conj sq x'; let y'' := conj sq y'
    let xqr := conj sqr x.1; let yqr := conj sqr y.1
    (((((psiScalar (⇑ω) sec q x' y' : kˣ) : k) •
          muC A sq x' ((A.act sr).obj U) ((A.act sr).obj V)) ≫
        (A.act sq).map
          (((psiScalar (⇑ω) sec r x.1 y.1 : kˣ) : k) • muC A sr x.1 U V)) ▷
        (A.act (x'' * y'')).obj (𝟙_ C) ≫
      (A.act sq).obj ((A.act sr).obj (U ⊗ (A.act x.1).obj V)) ◁
        eqToHom (congrArg (fun t ↦ (A.act t).obj (𝟙_ C))
          (by dsimp only [x'', y'', x', y']; rw [← conj_mul_ker, ← conj_mul_ker]))) ≫
      (((chiScalar (⇑ω) sec q r (x.1 * y.1) : kˣ) : k) •
        chiC A sec q r (conj sq (conj sr (x.1 * y.1))) (U ⊗ (A.act x.1).obj V)) =
    ((((ω x'' y'' γ)⁻¹ : kˣ) : k) •
        assocHomC A x'' y'' ((A.act sq).obj ((A.act sr).obj U))
          ((A.act sq).obj ((A.act sr).obj V)) (𝟙_ C)) ≫
      ((A.act sq).obj ((A.act sr).obj U) ◁ (A.act x'').map
        (((chiScalar (⇑ω) sec q r y.1 : kˣ) : k) • chiC A sec q r y'' V)) ≫
      ((ω x'' γ yqr : k) •
        assocInvC A x'' γ ((A.act sq).obj ((A.act sr).obj U)) (𝟙_ C) ((A.act sqr).obj V)) ≫
      ((((chiScalar (⇑ω) sec q r x.1 : kˣ) : k) • chiC A sec q r x'' U) ▷
          (A.act (x'' * γ)).obj ((A.act sqr).obj V) ≫
        (𝟙_ C ⊗ (A.act γ).obj ((A.act sqr).obj U)) ◁
          eqToHom (congrArg (fun t ↦ (A.act t).obj ((A.act sqr).obj V))
            (conj_sec_mul_factorSet sec q r x.1))) ≫
      ((((ω γ xqr yqr)⁻¹ : kˣ) : k) •
        assocHomC A γ xqr (𝟙_ C) ((A.act sqr).obj U) ((A.act sqr).obj V)) ≫
      (𝟙_ C ◁ (A.act γ).map
        (((psiScalar (⇑ω) sec (q * r) x.1 y.1 : kˣ) : k) • muC A sqr x.1 U V)) := by
  intro sq sr sqr γ x' y' x'' y'' xqr yqr
  simp only [Functor.map_smul, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul]
  refine congrArg₂ (· • ·) ?_ ?_
  · have hc := sub_eq_zero.mpr (congrArg Additive.ofMul
      (chiScalar_pseudonatural (⇑ω) ρ π.π π.one_fst π.one_snd π.one_thd π.one_fth hω sec q r x y))
    simp only [x'', y'', x', y', sq, sr, sqr, γ, xqr, yqr, ← conj_mul_left, ← Units.val_mul]
    congr 1; apply Additive.ofMul.injective; rw [← sub_eq_zero]
    refine addZero₂ hc ?_; simp only [ofMul_mul, ofMul_inv]; abel
  · have heq_η {g₁ g₂ : G} (hg : g₁ = g₂) :
        eqToHom (congrArg (fun t ↦ (A.act t).obj (𝟙_ C)) hg) ≫
          Functor.OplaxMonoidal.η (A.act g₂) = Functor.OplaxMonoidal.η (A.act g₁) := by
      subst hg; simp
    have heq_xy : x'' * y'' = conj sq (conj sr (x.1 * y.1)) := by
      dsimp only [x'', y'', x', y']; rw [← conj_mul_ker, ← conj_mul_ker]
    dsimp only [chiC]; simp only [Category.assoc]
    slice_lhs 2 3 => rw [← MonoidalCategory.whiskerLeft_comp, heq_η heq_xy]
    slice_lhs 1 2 => rw [← whisker_exchange]
    slice_lhs 2 3 => rw [rightUnitor_naturality]
    have hR_head := lemma35_rhs_head_c A x'' y'' ((A.act sq).obj ((A.act sr).obj U))
      ((A.act sq).obj ((A.act sr).obj V)) (𝟙_ C ⊗ (A.act γ).obj ((A.act sqr).obj V))
      ((A.act x'').map (swapActHom A (sectionFactorSet_mul_sec sec q r).symm V ≫
        (λ_ ((A.act γ).obj ((A.act sqr).obj V))).inv))
    rw [← Functor.map_comp, Category.assoc] at hR_head
    dsimp only [sq, sr, sqr, γ] at hR_head ⊢
    rw [reassoc_of% hR_head]
    simp only [Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    congr 1; congr 1
    have hR_mid := lemma35_rhs_mid_c A (conj_sec_mul_factorSet sec q r x.1)
      ((A.act sq).obj ((A.act sr).obj U)) (𝟙_ C ⊗ (A.act γ).obj ((A.act sqr).obj U))
      ((A.act sqr).obj V)
      (swapActHom A (sectionFactorSet_mul_sec sec q r).symm U ≫
        (λ_ ((A.act γ).obj ((A.act sqr).obj U))).inv)
    dsimp only [sq, sr, sqr, γ, x'', x'] at hR_mid ⊢
    rw [reassoc_of% hR_mid]
    simp only [muC_def, assocHomC_def, comp_whiskerRight, eqToHom_refl, Category.id_comp,
      Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hcoh_tail :
        (λ_ ((A.act γ).obj ((A.act sqr).obj U))).inv ▷
            (A.act (x'' * γ)).obj ((A.act sqr).obj V) ≫
          (𝟙_ C ⊗ (A.act γ).obj ((A.act sqr).obj U)) ◁
            eqToHom (congrArg (fun t ↦ (A.act t).obj ((A.act sqr).obj V))
              (conj_sec_mul_factorSet sec q r x.1)) ≫
          (α_ (𝟙_ C) ((A.act γ).obj ((A.act sqr).obj U))
            ((A.act (γ * xqr)).obj ((A.act sqr).obj V))).hom =
        ((A.act γ).obj ((A.act sqr).obj U) ◁
            eqToHom (congrArg (fun t ↦ (A.act t).obj ((A.act sqr).obj V))
              (conj_sec_mul_factorSet sec q r x.1))) ≫
          (λ_ ((A.act γ).obj ((A.act sqr).obj U) ⊗
            (A.act (γ * xqr)).obj ((A.act sqr).obj V))).inv := by
      have hc1 :
          (λ_ ((A.act γ).obj ((A.act sqr).obj U))).inv ▷
              (A.act (γ * xqr)).obj ((A.act sqr).obj V) ≫
            (α_ (𝟙_ C) ((A.act γ).obj ((A.act sqr).obj U))
              ((A.act (γ * xqr)).obj ((A.act sqr).obj V))).hom =
          (λ_ ((A.act γ).obj ((A.act sqr).obj U) ⊗
            (A.act (γ * xqr)).obj ((A.act sqr).obj V))).inv := by monoidal_coherence
      rw [← whisker_exchange_assoc, hc1, leftUnitor_inv_naturality]
    slice_rhs 4 6 => rw [hcoh_tail]
    slice_rhs 5 6 => rw [← leftUnitor_inv_naturality]
    slice_rhs 6 7 => rw [← leftUnitor_inv_naturality]
    slice_rhs 7 8 => rw [← leftUnitor_inv_naturality]
    slice_rhs 8 9 => rw [← leftUnitor_inv_naturality]
    simp only [← Category.assoc]; congr 1; simp only [Category.assoc]
    slice_lhs 2 3 => rw [← Functor.LaxMonoidal.μ_natural_right]
    slice_lhs 3 5 =>
      rw [swapActHom_tensor A (sectionFactorSet_mul_sec sec q r).symm U ((A.act x.1).obj V)]
    slice_rhs 6 7 => rw [← Functor.LaxMonoidal.μ_natural_right]
    simp only [tensorHom_def, Category.assoc]
    simp only [← Category.assoc]; congr 1; congr 1; simp only [Category.assoc]
    have hw := congrArg ((A.act γ).obj ((A.act sqr).obj U) ◁ ·)
      (lemma35_w_coherence A sec q r x.1 V)
    simp only [MonoidalCategory.whiskerLeft_comp] at hw
    dsimp only [sq, sr, sqr, γ, xqr] at hw ⊢
    slice_lhs 2 3 => rw [whisker_exchange]
    slice_lhs 1 2 => rw [whisker_exchange]
    slice_rhs 2 3 => rw [whisker_exchange]
    slice_rhs 1 2 => rw [whisker_exchange]
    simp only [Category.assoc] at hw ⊢
    exact congrArg ((swapActHom A (sectionFactorSet_mul_sec sec q r).symm U ▷ _) ≫ ·) hw

private lemma lemma35_unit_c (A : MonoidalGroupAction k G C)
    (ω : NormalizedCochain₃ G kˣ) (sec : Q → G) (q r : Q) :
    let sq := sec q; let sr := sec r; let γ := sectionFactorSet sec q r
    ((Functor.LaxMonoidal.ε (A.act sq) ≫ (A.act sq).map (Functor.LaxMonoidal.ε (A.act sr))) ▷
        (A.act 1).obj (𝟙_ C) ≫
      (A.act sq).obj ((A.act sr).obj (𝟙_ C)) ◁
        eqToHom (congrArg (fun t ↦ (A.act t).obj (𝟙_ C))
          (by rw [conj_one_right, conj_one_right]))) ≫
      (((chiScalar (⇑ω) sec q r 1 : kˣ) : k) •
        chiC A sec q r (conj sq (conj sr 1)) (𝟙_ C)) ≫
      (𝟙_ C ◁ (A.act γ).map (Functor.OplaxMonoidal.η (A.act (sec (q * r))))) =
    ((λ_ ((A.act 1).obj (𝟙_ C))).hom ≫ (eqToHom rfl ≫ A.oneIso.hom.app (𝟙_ C))) ≫
      ((ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ Functor.LaxMonoidal.ε (A.act γ))) := by
  intro sq sr γ; dsimp only [sq, sr, γ]
  simp only [chiC, chiScalar_one_k, Units.val_one, one_smul, eqToHom_refl,
    Category.id_comp, Category.assoc]
  have heq_η {g₁ g₂ : G} (hg : g₁ = g₂) :
      eqToHom (congrArg (fun t ↦ (A.act t).obj (𝟙_ C)) hg) ≫
        Functor.OplaxMonoidal.η (A.act g₂) = Functor.OplaxMonoidal.η (A.act g₁) := by
    subst hg; simp
  have h0 : (1 : G) = conj (sec q) (conj (sec r) 1) := by rw [conj_one_right, conj_one_right]
  slice_lhs 2 3 => rw [← MonoidalCategory.whiskerLeft_comp, heq_η h0]
  slice_lhs 1 2 => rw [← whisker_exchange]
  slice_lhs 2 3 => rw [rightUnitor_naturality]
  simp only [Category.assoc]
  slice_lhs 3 5 => rw [swapActHom_unit A (sectionFactorSet_mul_sec sec q r).symm]
  slice_lhs 5 6 => rw [← leftUnitor_inv_naturality]
  slice_lhs 4 5 => rw [← Functor.map_comp, Functor.Monoidal.ε_η, CategoryTheory.Functor.map_id]
  rw [Category.id_comp]
  slice_lhs 3 4 => rw [leftUnitor_inv_naturality]
  have hone : A.oneIso.hom.app (𝟙_ C) = Functor.OplaxMonoidal.η (A.act 1) := by
    have hu : Functor.LaxMonoidal.ε (A.act 1) ≫ A.oneIso.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) := by simp
    rw [← cancel_epi (Functor.LaxMonoidal.ε (A.act 1)), hu, Functor.Monoidal.ε_η]
  slice_rhs 1 2 => rw [hone, ← leftUnitor_naturality]
  simp only [Functor.id_obj, Category.assoc, unitors_equal, unitors_inv_equal]

private lemma lemma_one_unit_c (A : MonoidalGroupAction k G C) {g : G} (hg : g = 1) :
    Functor.LaxMonoidal.ε (A.act g) ≫
      (eqToHom (congrArg (fun t ↦ (A.act t).obj (𝟙_ C)) hg) ≫ A.oneIso.hom.app (𝟙_ C)) =
    𝟙 (𝟙_ C) := by subst hg; simp

private lemma lemma_one_tensor_c_aux (A : MonoidalGroupAction k G C) {g : G} (hg : g = 1)
    (x : G) (U V : C) (hconj : conj g x = x) :
    muC A g x U V ≫
      (eqToHom (congrArg (fun t ↦ (A.act t).obj (U ⊗ (A.act x).obj V)) hg) ≫
        A.oneIso.hom.app (U ⊗ (A.act x).obj V)) =
    (eqToHom (congrArg (fun t ↦ (A.act t).obj U) hg) ≫ A.oneIso.hom.app U) ▷
        (A.act (conj g x)).obj ((A.act g).obj V) ≫
      U ◁ eqToHom (congrArg (fun t ↦ (A.act t).obj ((A.act g).obj V)) hconj) ≫
      U ◁ (A.act x).map
        (eqToHom (congrArg (fun t ↦ (A.act t).obj V) hg) ≫ A.oneIso.hom.app V) := by
  subst hg
  simp only [muC_def, eqToHom_refl, Category.id_comp, Category.assoc]
  have hten : Functor.LaxMonoidal.μ (A.act 1) U ((A.act x).obj V) ≫
      A.oneIso.hom.app (U ⊗ (A.act x).obj V) =
      A.oneIso.hom.app U ⊗ₘ A.oneIso.hom.app ((A.act x).obj V) := by simp
  rw [hten, tensorHom_def, ← Category.assoc, whisker_exchange, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
  congr 2
  rw [← cancel_epi (eqToHom (congrArg (fun t ↦ (A.act t).obj ((A.act 1).obj V)) hconj.symm))]
  simp only [swapActHom_def, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (eqToHom _), mulIso_hom_eqToHom_left' A hconj.symm 1 V]
  simp only [Category.assoc, eqToHom_trans_assoc]
  have hsplit :
      eqToHom (congrArg (fun t ↦ (A.act t).obj V) (show x * 1 = 1 * x by rw [mul_one, one_mul])) =
      eqToHom (congrArg (fun t ↦ (A.act t).obj V) (mul_one x)) ≫
        eqToHom (congrArg (fun t ↦ (A.act t).obj V) (one_mul x).symm) := by simp
  slice_lhs 2 2 => rw [hsplit]
  slice_lhs 1 2 => rw [A.right_unit x V]
  slice_lhs 2 3 => rw [A.left_unit_inv x V]
  simp

private lemma conj_sec_one_sub (ρ : G →* Q) {sec : Q → G} (hsec1 : sec 1 = 1) (x : ρ.ker) :
    (⟨conj (sec 1) x.1, conj_mem_ker ρ (sec 1) x.2⟩ : ρ.ker) = x := by
  apply Subtype.ext; dsimp only; rw [hsec1, conj_one_left]

end Stage2Helpers

/-! ### 2. Stage 2: Pseudonatural Isomorphisms `(U_{q, r}, χ̃_{q, r})` and Unit 2-Cell -/

section Stage2Public

variable {k : Type w} [CommRing k] {Q : Type uQ} [Group Q] {G : Type uG} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (A : MonoidalGroupAction k G C) (π : NormalizedFourCocycle Q k)
  (ρ : G →* Q) (ω : NormalizedCochain₃ G kˣ)
  (hω : ∀ x y z w : G, coboundary₃ ω x y z w = π.π (ρ x) (ρ y) (ρ z) (ρ w))
  (sec : Q → G)

local notation "CrossedCat" => anomalousHomogCrossedProduct A π ρ ω hω

/-- The invertible representing object `U_{q, r} = [𝟙_ C, γ(q, r)]` in the twisted crossed product
governing the composition 2-morphism `q_* ∘ r_* ⇒ (q * r)_*`. -/
@[expose]
def anomalousUnitObj (hsec : ∀ q : Q, ρ (sec q) = q) (q r : Q) : CrossedCat :=
  HomogeneousCrossedProduct.ofGroup
    ⟨sectionFactorSet sec q r, sectionFactorSet_mem_ker ρ sec hsec q r⟩

/-- Underlying object in `C` of `anomalousUnitObj`. -/
@[simp]
theorem anomalousUnitObj_obj (hsec : ∀ q : Q, ρ (sec q) = q) (q r : Q) :
    (anomalousUnitObj A π ρ ω hω sec hsec q r).obj = 𝟙_ C := rfl

/-- Underlying group degree in `G` of `anomalousUnitObj`. -/
@[simp]
theorem anomalousUnitObj_deg_coe (hsec : ∀ q : Q, ρ (sec q) = q) (q r : Q) :
    ((anomalousUnitObj A π ρ ω hω sec hsec q r).deg : G) = sectionFactorSet sec q r := rfl

/-- Component isomorphism `(q_* (r_* X)) ⊗ U_{q, r} ≅ U_{q, r} ⊗ (q * r)_* X` twisted by
`chiScalar`. -/
def anomalousChiIso (hsec : ∀ q : Q, ρ (sec q) = q) (q r : Q) (X : CrossedCat) :
    (((anomalousAutoequiv A π ρ ω hω sec q).comp
        (anomalousAutoequiv A π ρ ω hω sec r)).equiv.functor ⋙
      tensorRight (anomalousUnitObj A π ρ ω hω sec hsec q r)).obj X ≅
    ((anomalousAutoequiv A π ρ ω hω sec (q * r)).equiv.functor ⋙
      tensorLeft (anomalousUnitObj A π ρ ω hω sec hsec q r)).obj X where
  hom := ⟨fun _ ↦ ((chiScalar (⇑ω) sec q r X.deg.1 : kˣ) : k) •
    chiC A sec q r (conj (sec q) (conj (sec r) X.deg.1)) X.obj⟩
  inv := ⟨fun _ ↦ (((chiScalar (⇑ω) sec q r X.deg.1)⁻¹ : kˣ) : k) •
    chiInvC A sec q r (conj (sec q) (conj (sec r) X.deg.1)) X.obj⟩
  hom_inv_id := HomogeneousCrossedProduct.hom_ext fun h ↦ by
    have hd :
        ((((anomalousAutoequiv A π ρ ω hω sec q).comp
            (anomalousAutoequiv A π ρ ω hω sec r)).equiv.functor ⋙
          tensorRight (anomalousUnitObj A π ρ ω hω sec hsec q r)).obj X).deg =
        (((anomalousAutoequiv A π ρ ω hω sec (q * r)).equiv.functor ⋙
          tensorLeft (anomalousUnitObj A π ρ ω hω sec hsec q r)).obj X).deg :=
      Subtype.ext (conj_sec_mul_factorSet sec q r X.deg.1)
    refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hd h).trans ?_
    change (((chiScalar (⇑ω) sec q r X.deg.1 : kˣ) : k) •
        chiC A sec q r (conj (sec q) (conj (sec r) X.deg.1)) X.obj) ≫
      ((((chiScalar (⇑ω) sec q r X.deg.1)⁻¹ : kˣ) : k) •
        chiInvC A sec q r (conj (sec q) (conj (sec r) X.deg.1)) X.obj) = 𝟙 _
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_smul]
    exact anomalousChi_hom_inv_c A sec q r _ X.obj
  inv_hom_id := HomogeneousCrossedProduct.hom_ext fun h ↦ by
    have hd :
        (((anomalousAutoequiv A π ρ ω hω sec (q * r)).equiv.functor ⋙
          tensorLeft (anomalousUnitObj A π ρ ω hω sec hsec q r)).obj X).deg =
        ((((anomalousAutoequiv A π ρ ω hω sec q).comp
            (anomalousAutoequiv A π ρ ω hω sec r)).equiv.functor ⋙
          tensorRight (anomalousUnitObj A π ρ ω hω sec hsec q r)).obj X).deg :=
      Subtype.ext (conj_sec_mul_factorSet sec q r X.deg.1).symm
    refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hd h).trans ?_
    change ((((chiScalar (⇑ω) sec q r X.deg.1)⁻¹ : kˣ) : k) •
        chiInvC A sec q r (conj (sec q) (conj (sec r) X.deg.1)) X.obj) ≫
      (((chiScalar (⇑ω) sec q r X.deg.1 : kˣ) : k) •
        chiC A sec q r (conj (sec q) (conj (sec r) X.deg.1)) X.obj) = 𝟙 _
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_smul]
    exact anomalousChi_inv_hom_c A sec q r _ X.obj

/-- Underlying morphism in `C` of `(anomalousChiIso ... q r X).hom`. -/
theorem anomalousChiIso_hom_toFun (hsec : ∀ q : Q, ρ (sec q) = q) (q r : Q) (X : CrossedCat)
    (h : ((((anomalousAutoequiv A π ρ ω hω sec q).comp
          (anomalousAutoequiv A π ρ ω hω sec r)).equiv.functor ⋙
        tensorRight (anomalousUnitObj A π ρ ω hω sec hsec q r)).obj X).deg =
      (((anomalousAutoequiv A π ρ ω hω sec (q * r)).equiv.functor ⋙
        tensorLeft (anomalousUnitObj A π ρ ω hω sec hsec q r)).obj X).deg) :
    (anomalousChiIso A π ρ ω hω sec hsec q r X).hom.toFun h =
      ((chiScalar (⇑ω) sec q r X.deg.1 : kˣ) : k) •
        chiC A sec q r (conj (sec q) (conj (sec r) X.deg.1)) X.obj := by rfl

/-- Underlying morphism in `C` of `(anomalousChiIso ... q r X).inv`. -/
theorem anomalousChiIso_inv_toFun (hsec : ∀ q : Q, ρ (sec q) = q) (q r : Q) (X : CrossedCat)
    (h : (((anomalousAutoequiv A π ρ ω hω sec (q * r)).equiv.functor ⋙
        tensorLeft (anomalousUnitObj A π ρ ω hω sec hsec q r)).obj X).deg =
      ((((anomalousAutoequiv A π ρ ω hω sec q).comp
          (anomalousAutoequiv A π ρ ω hω sec r)).equiv.functor ⋙
        tensorRight (anomalousUnitObj A π ρ ω hω sec hsec q r)).obj X).deg) :
    (anomalousChiIso A π ρ ω hω sec hsec q r X).inv.toFun h =
      (((chiScalar (⇑ω) sec q r X.deg.1)⁻¹ : kˣ) : k) •
        chiInvC A sec q r (conj (sec q) (conj (sec r) X.deg.1)) X.obj := by rfl

private lemma anomalousComp_μ_toFun (q r : Q) (X Y : CrossedCat)
    (h : (((anomalousAutoequiv A π ρ ω hω sec q).comp
          (anomalousAutoequiv A π ρ ω hω sec r)).equiv.functor.obj X ⊗
        ((anomalousAutoequiv A π ρ ω hω sec q).comp
          (anomalousAutoequiv A π ρ ω hω sec r)).equiv.functor.obj Y).deg =
      (((anomalousAutoequiv A π ρ ω hω sec q).comp
          (anomalousAutoequiv A π ρ ω hω sec r)).equiv.functor.obj (X ⊗ Y)).deg) :
    (Functor.LaxMonoidal.μ ((anomalousAutoequiv A π ρ ω hω sec q).comp
      (anomalousAutoequiv A π ρ ω hω sec r)).equiv.functor X Y).toFun h =
      (((psiScalar (⇑ω) sec q (conj (sec r) X.deg.1) (conj (sec r) Y.deg.1) : kˣ) : k) •
          muC A (sec q) (conj (sec r) X.deg.1) ((A.act (sec r)).obj X.obj)
            ((A.act (sec r)).obj Y.obj)) ≫
        (A.act (sec q)).map (((psiScalar (⇑ω) sec r X.deg.1 Y.deg.1 : kˣ) : k) •
          muC A (sec r) X.deg.1 X.obj Y.obj) := by
  let Fq := anomalousAutoequiv A π ρ ω hω sec q
  let Fr := anomalousAutoequiv A π ρ ω hω sec r
  have h1 : (Fq.equiv.functor.obj (Fr.equiv.functor.obj X) ⊗
      Fq.equiv.functor.obj (Fr.equiv.functor.obj Y)).deg =
    (Fq.equiv.functor.obj (Fr.equiv.functor.obj X ⊗ Fr.equiv.functor.obj Y)).deg :=
    (conj_sub_mul ρ (sec q) _ _).symm
  have hμ := LinearMonoidalAutoequiv.comp_μ Fq Fr X Y
  refine ((congrArg (fun m ↦ m.toFun h) hμ).trans
    (HomogeneousCrossedProduct.comp_toFun_eq _ _ h1 h)).trans ?_
  dsimp only [Fq, Fr] at h1 ⊢
  refine congrArg₂ (· ≫ ·) (anomalousAutoequiv_μ_toFun A π ρ ω hω sec q _ _ h1) ?_
  refine (anomalousAutoequiv_map_toFun A π ρ ω hω sec q _ (conj_sub_mul ρ (sec r) X.deg Y.deg).symm
    _).trans ?_
  exact congrArg ((A.act (sec q)).map) (anomalousAutoequiv_μ_toFun A π ρ ω hω sec r X Y _)

private lemma anomalousComp_ε_toFun (q r : Q)
    (h : (𝟙_ CrossedCat).deg =
      (((anomalousAutoequiv A π ρ ω hω sec q).comp
        (anomalousAutoequiv A π ρ ω hω sec r)).equiv.functor.obj (𝟙_ CrossedCat)).deg) :
    (Functor.LaxMonoidal.ε ((anomalousAutoequiv A π ρ ω hω sec q).comp
      (anomalousAutoequiv A π ρ ω hω sec r)).equiv.functor).toFun h =
      Functor.LaxMonoidal.ε (A.act (sec q)) ≫
        (A.act (sec q)).map (Functor.LaxMonoidal.ε (A.act (sec r))) := by
  let Fq := anomalousAutoequiv A π ρ ω hω sec q
  let Fr := anomalousAutoequiv A π ρ ω hω sec r
  have h1 : (𝟙_ CrossedCat).deg = (Fq.equiv.functor.obj (𝟙_ CrossedCat)).deg :=
    (conj_sub_one ρ (sec q)).symm
  have hε := LinearMonoidalAutoequiv.comp_ε Fq Fr
  refine ((congrArg (fun m ↦ m.toFun h) hε).trans
    (HomogeneousCrossedProduct.comp_toFun_eq _ _ h1 h)).trans ?_
  dsimp only [Fq, Fr] at h1 ⊢
  refine congrArg₂ (· ≫ ·) (anomalousAutoequiv_ε_toFun A π ρ ω hω sec q h1) ?_
  refine (anomalousAutoequiv_map_toFun A π ρ ω hω sec q _ (conj_sub_one ρ (sec r)).symm _).trans ?_
  exact congrArg ((A.act (sec q)).map) (anomalousAutoequiv_ε_toFun A π ρ ω hω sec r _)

private lemma anomalousComp_nat (hsec : ∀ q : Q, ρ (sec q) = q) (q r : Q)
    {X Y : CrossedCat} (f : X ⟶ Y) :
    ((((anomalousAutoequiv A π ρ ω hω sec q).comp
        (anomalousAutoequiv A π ρ ω hω sec r)).equiv.functor ⋙
      tensorRight (anomalousUnitObj A π ρ ω hω sec hsec q r)).map f) ≫
        (anomalousChiIso A π ρ ω hω sec hsec q r Y).hom =
      (anomalousChiIso A π ρ ω hω sec hsec q r X).hom ≫
        (((anomalousAutoequiv A π ρ ω hω sec (q * r)).equiv.functor ⋙
          tensorLeft (anomalousUnitObj A π ρ ω hω sec hsec q r)).map f) := by
  let Fqr_comp := ((anomalousAutoequiv A π ρ ω hω sec q).comp
    (anomalousAutoequiv A π ρ ω hω sec r)).equiv.functor
  let Fqr := (anomalousAutoequiv A π ρ ω hω sec (q * r)).equiv.functor
  let Uqr := anomalousUnitObj A π ρ ω hω sec hsec q r
  refine HomogeneousCrossedProduct.hom_ext fun h ↦ ?_
  have hval : conj (sec q) (conj (sec r) X.deg.1) * sectionFactorSet sec q r =
      conj (sec q) (conj (sec r) Y.deg.1) * sectionFactorSet sec q r :=
    (congrArg Subtype.val h).trans (conj_sec_mul_factorSet sec q r Y.deg.1).symm
  have hxy : X.deg = Y.deg :=
    Subtype.ext (conj_injective (sec r) (conj_injective (sec q) (mul_right_cancel hval)))
  rcases X with ⟨U, x⟩; rcases Y with ⟨V, y⟩; dsimp at hxy; subst hxy
  change ((Fqr_comp.map f ▷ Uqr) ≫ (anomalousChiIso A π ρ ω hω sec hsec q r ⟨V, x⟩).hom).toFun
      h = ((anomalousChiIso A π ρ ω hω sec hsec q r ⟨U, x⟩).hom ≫ (Uqr ◁ Fqr.map f)).toFun h
  have h1 :
      (((anomalousAutoequiv A π ρ ω hω sec q).comp
          (anomalousAutoequiv A π ρ ω hω sec r)).equiv.functor.obj ⟨U, x⟩ ⊗
        anomalousUnitObj A π ρ ω hω sec hsec q r).deg =
      (((anomalousAutoequiv A π ρ ω hω sec q).comp
          (anomalousAutoequiv A π ρ ω hω sec r)).equiv.functor.obj ⟨V, x⟩ ⊗
        anomalousUnitObj A π ρ ω hω sec hsec q r).deg := rfl
  have h2 :
      (((anomalousAutoequiv A π ρ ω hω sec q).comp
          (anomalousAutoequiv A π ρ ω hω sec r)).equiv.functor.obj ⟨U, x⟩ ⊗
        anomalousUnitObj A π ρ ω hω sec hsec q r).deg =
      (anomalousUnitObj A π ρ ω hω sec hsec q r ⊗
        (anomalousAutoequiv A π ρ ω hω sec (q * r)).equiv.functor.obj ⟨U, x⟩).deg :=
    Subtype.ext (conj_sec_mul_factorSet sec q r x.1)
  rw [HomogeneousCrossedProduct.comp_toFun_eq _ _ h1 h,
    HomogeneousCrossedProduct.comp_toFun_eq _ _ h2 h,
    HomogeneousCrossedProduct.whiskerRight_toFun, HomogeneousCrossedProduct.whiskerLeft_toFun]
  have hcomp_map : ∀ h', (Fqr_comp.map f).toFun h' =
      (A.act (sec q)).map ((A.act (sec r)).map (f.toFun rfl)) := fun _ ↦ rfl
  have hqr_map : ∀ h', (Fqr.map f).toFun h' = (A.act (sec (q * r))).map (f.toFun rfl) :=
    fun _ ↦ rfl
  rw [hcomp_map, hqr_map, anomalousChiIso_hom_toFun, anomalousChiIso_hom_toFun]
  exact lemma35_nat_c A (chiScalar (⇑ω) sec q r x.1 : kˣ) sec q r
    (conj (sec q) (conj (sec r) x.1)) (f.toFun rfl)

private lemma anomalousComp_tensor_compat (hsec : ∀ q : Q, ρ (sec q) = q) (q r : Q)
    (X Y : CrossedCat) :
    let Fq := anomalousAutoequiv A π ρ ω hω sec q
    let Fr := anomalousAutoequiv A π ρ ω hω sec r
    let Fqr := anomalousAutoequiv A π ρ ω hω sec (q * r)
    let Uqr := anomalousUnitObj A π ρ ω hω sec hsec q r
    (Functor.LaxMonoidal.μ (Fq.comp Fr).equiv.functor X Y ▷ Uqr) ≫
        (anomalousChiIso A π ρ ω hω sec hsec q r (X ⊗ Y)).hom =
      (α_ ((Fq.comp Fr).equiv.functor.obj X) ((Fq.comp Fr).equiv.functor.obj Y) Uqr).hom ≫
        ((Fq.comp Fr).equiv.functor.obj X ◁ (anomalousChiIso A π ρ ω hω sec hsec q r Y).hom) ≫
        (α_ ((Fq.comp Fr).equiv.functor.obj X) Uqr (Fqr.equiv.functor.obj Y)).inv ≫
        ((anomalousChiIso A π ρ ω hω sec hsec q r X).hom ▷ Fqr.equiv.functor.obj Y) ≫
        (α_ Uqr (Fqr.equiv.functor.obj X) (Fqr.equiv.functor.obj Y)).hom ≫
        (Uqr ◁ Functor.LaxMonoidal.μ Fqr.equiv.functor X Y) := by
  rcases X with ⟨U, x⟩; rcases Y with ⟨V, y⟩
  intro Fq Fr Fqr Uqr
  refine HomogeneousCrossedProduct.hom_ext fun h ↦ ?_
  have hL0 : (Fq.equiv.functor.obj (Fr.equiv.functor.obj ⟨U, x⟩) ⊗
      Fq.equiv.functor.obj (Fr.equiv.functor.obj ⟨V, y⟩)).deg =
    (Fq.equiv.functor.obj (Fr.equiv.functor.obj ⟨U, x⟩ ⊗ Fr.equiv.functor.obj ⟨V, y⟩)).deg :=
    (conj_sub_mul ρ (sec q) _ _).symm
  have hL1 : (((Fq.comp Fr).equiv.functor.obj ⟨U, x⟩ ⊗
      (Fq.comp Fr).equiv.functor.obj ⟨V, y⟩) ⊗ Uqr).deg =
    ((Fq.comp Fr).equiv.functor.obj (⟨U, x⟩ ⊗ ⟨V, y⟩) ⊗ Uqr).deg :=
    congrArg (· * Uqr.deg) (hL0.trans (congrArg (fun d ↦ (Fq.equiv.functor.obj ⟨_, d⟩).deg)
      (conj_sub_mul ρ (sec r) x y).symm))
  have hR1 : (((Fq.comp Fr).equiv.functor.obj ⟨U, x⟩ ⊗
      (Fq.comp Fr).equiv.functor.obj ⟨V, y⟩) ⊗ Uqr).deg =
    ((Fq.comp Fr).equiv.functor.obj ⟨U, x⟩ ⊗
      ((Fq.comp Fr).equiv.functor.obj ⟨V, y⟩ ⊗ Uqr)).deg := mul_assoc _ _ _
  have hR2 : ((Fq.comp Fr).equiv.functor.obj ⟨U, x⟩ ⊗
      ((Fq.comp Fr).equiv.functor.obj ⟨V, y⟩ ⊗ Uqr)).deg =
    ((Fq.comp Fr).equiv.functor.obj ⟨U, x⟩ ⊗ (Uqr ⊗ Fqr.equiv.functor.obj ⟨V, y⟩)).deg :=
    congrArg (_ * ·) (Subtype.ext (conj_sec_mul_factorSet sec q r y.1))
  have hR3 : ((Fq.comp Fr).equiv.functor.obj ⟨U, x⟩ ⊗
      (Uqr ⊗ Fqr.equiv.functor.obj ⟨V, y⟩)).deg =
    (((Fq.comp Fr).equiv.functor.obj ⟨U, x⟩ ⊗ Uqr) ⊗ Fqr.equiv.functor.obj ⟨V, y⟩).deg :=
    (mul_assoc _ _ _).symm
  have hR4 : (((Fq.comp Fr).equiv.functor.obj ⟨U, x⟩ ⊗ Uqr) ⊗
      Fqr.equiv.functor.obj ⟨V, y⟩).deg =
    ((Uqr ⊗ Fqr.equiv.functor.obj ⟨U, x⟩) ⊗ Fqr.equiv.functor.obj ⟨V, y⟩).deg :=
    congrArg (· * _) (Subtype.ext (conj_sec_mul_factorSet sec q r x.1))
  have hR5 : ((Uqr ⊗ Fqr.equiv.functor.obj ⟨U, x⟩) ⊗ Fqr.equiv.functor.obj ⟨V, y⟩).deg =
      (Uqr ⊗ (Fqr.equiv.functor.obj ⟨U, x⟩ ⊗ Fqr.equiv.functor.obj ⟨V, y⟩)).deg :=
    mul_assoc _ _ _
  have hLHS :
      ((Functor.LaxMonoidal.μ (Fq.comp Fr).equiv.functor ⟨U, x⟩ ⟨V, y⟩ ▷ Uqr) ≫
        (anomalousChiIso A π ρ ω hω sec hsec q r (⟨U, x⟩ ⊗ ⟨V, y⟩)).hom).toFun h =
      (((((psiScalar (⇑ω) sec q (conj (sec r) x.1) (conj (sec r) y.1) : kˣ) : k) •
            muC A (sec q) (conj (sec r) x.1) ((A.act (sec r)).obj U) ((A.act (sec r)).obj V)) ≫
          (A.act (sec q)).map (((psiScalar (⇑ω) sec r x.1 y.1 : kˣ) : k) •
            muC A (sec r) x.1 U V)) ▷
          (A.act (conj (sec q) (conj (sec r) x.1) * conj (sec q) (conj (sec r) y.1))).obj (𝟙_ C) ≫
        (A.act (sec q)).obj ((A.act (sec r)).obj (U ⊗ (A.act x.1).obj V)) ◁
          eqToHom (congrArg (fun t ↦ (A.act t).obj (𝟙_ C))
            (by rw [← conj_mul_ker, ← conj_mul_ker]))) ≫
        (((chiScalar (⇑ω) sec q r (x.1 * y.1) : kˣ) : k) •
          chiC A sec q r (conj (sec q) (conj (sec r) (x.1 * y.1))) (U ⊗ (A.act x.1).obj V)) := by
    refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hL1 h).trans ?_
    refine congrArg₂ (· ≫ ·) ?_ (anomalousChiIso_hom_toFun A π ρ ω hω sec hsec q r _ _)
    refine (HomogeneousCrossedProduct.whiskerRight_toFun _ _ hL1).trans ?_
    exact congrArg₂ (· ≫ ·)
      (congrArg (· ▷ _) (anomalousComp_μ_toFun A π ρ ω hω sec q r ⟨U, x⟩ ⟨V, y⟩ _)) rfl
  have hRHS :
      ((α_ ((Fq.comp Fr).equiv.functor.obj ⟨U, x⟩)
            ((Fq.comp Fr).equiv.functor.obj ⟨V, y⟩) Uqr).hom ≫
        ((Fq.comp Fr).equiv.functor.obj ⟨U, x⟩ ◁
          (anomalousChiIso A π ρ ω hω sec hsec q r ⟨V, y⟩).hom) ≫
        (α_ ((Fq.comp Fr).equiv.functor.obj ⟨U, x⟩) Uqr (Fqr.equiv.functor.obj ⟨V, y⟩)).inv ≫
        ((anomalousChiIso A π ρ ω hω sec hsec q r ⟨U, x⟩).hom ▷ Fqr.equiv.functor.obj ⟨V, y⟩) ≫
        (α_ Uqr (Fqr.equiv.functor.obj ⟨U, x⟩) (Fqr.equiv.functor.obj ⟨V, y⟩)).hom ≫
        (Uqr ◁ Functor.LaxMonoidal.μ Fqr.equiv.functor ⟨U, x⟩ ⟨V, y⟩)).toFun h =
      ((((ω (conj (sec q) (conj (sec r) x.1)) (conj (sec q) (conj (sec r) y.1))
            (sectionFactorSet sec q r))⁻¹ : kˣ) : k) •
          assocHomC A (conj (sec q) (conj (sec r) x.1)) (conj (sec q) (conj (sec r) y.1))
            ((A.act (sec q)).obj ((A.act (sec r)).obj U))
            ((A.act (sec q)).obj ((A.act (sec r)).obj V)) (𝟙_ C)) ≫
        ((A.act (sec q)).obj ((A.act (sec r)).obj U) ◁
          (A.act (conj (sec q) (conj (sec r) x.1))).map
            (((chiScalar (⇑ω) sec q r y.1 : kˣ) : k) •
              chiC A sec q r (conj (sec q) (conj (sec r) y.1)) V)) ≫
        ((ω (conj (sec q) (conj (sec r) x.1)) (sectionFactorSet sec q r)
            (conj (sec (q * r)) y.1) : k) •
          assocInvC A (conj (sec q) (conj (sec r) x.1)) (sectionFactorSet sec q r)
            ((A.act (sec q)).obj ((A.act (sec r)).obj U)) (𝟙_ C) ((A.act (sec (q * r))).obj V)) ≫
        ((((chiScalar (⇑ω) sec q r x.1 : kˣ) : k) •
            chiC A sec q r (conj (sec q) (conj (sec r) x.1)) U) ▷
            (A.act (conj (sec q) (conj (sec r) x.1) * sectionFactorSet sec q r)).obj
              ((A.act (sec (q * r))).obj V) ≫
          (𝟙_ C ⊗ (A.act (sectionFactorSet sec q r)).obj ((A.act (sec (q * r))).obj U)) ◁
            eqToHom (congrArg (fun t ↦ (A.act t).obj ((A.act (sec (q * r))).obj V))
              (conj_sec_mul_factorSet sec q r x.1))) ≫
        ((((ω (sectionFactorSet sec q r) (conj (sec (q * r)) x.1)
            (conj (sec (q * r)) y.1))⁻¹ : kˣ) : k) •
          assocHomC A (sectionFactorSet sec q r) (conj (sec (q * r)) x.1)
            (𝟙_ C) ((A.act (sec (q * r))).obj U) ((A.act (sec (q * r))).obj V)) ≫
        (𝟙_ C ◁ (A.act (sectionFactorSet sec q r)).map
          (((psiScalar (⇑ω) sec (q * r) x.1 y.1 : kˣ) : k) • muC A (sec (q * r)) x.1 U V)) := by
    refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hR1 h).trans (congrArg₂ (· ≫ ·) ?_ ?_)
    · refine (HomogeneousCrossedProduct.associator_hom_toFun _ _ _ hR1).trans ?_
      rw [NormalizedCochain₃.restrictKerThreeCocycle_ω, assocHomC_def]
      dsimp only [Fq, Fr, Fqr, Uqr, anomalousUnitObj, HomogeneousCrossedProduct.ofGroup_obj,
        HomogeneousCrossedProduct.ofGroup_deg, MonoidalGroupAction.restrict_mulIso_inv_app]
      rfl
    refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hR2 _).trans (congrArg₂ (· ≫ ·) ?_ ?_)
    · exact (HomogeneousCrossedProduct.whiskerLeft_toFun _ _ hR2).trans rfl
    refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hR3 _).trans (congrArg₂ (· ≫ ·) ?_ ?_)
    · refine (HomogeneousCrossedProduct.associator_inv_toFun _ _ _ hR3).trans ?_
      rw [NormalizedCochain₃.restrictKerThreeCocycle_ω, assocInvC_def]
      exact congrArg (fun m ↦
        (ω (conj (sec q) (conj (sec r) x.1)) (sectionFactorSet sec q r)
          (conj (sec (q * r)) y.1) : k) •
          ((A.act (sec q)).obj ((A.act (sec r)).obj U) ◁
            Functor.OplaxMonoidal.δ (A.act (conj (sec q) (conj (sec r) x.1))) (𝟙_ C)
              ((A.act (sectionFactorSet sec q r)).obj ((A.act (sec (q * r))).obj V)) ≫
          (A.act (sec q)).obj ((A.act (sec r)).obj U) ◁
            ((A.act (conj (sec q) (conj (sec r) x.1))).obj (𝟙_ C) ◁ m) ≫
          (α_ ((A.act (sec q)).obj ((A.act (sec r)).obj U))
            ((A.act (conj (sec q) (conj (sec r) x.1))).obj (𝟙_ C))
            ((A.act (conj (sec q) (conj (sec r) x.1) * sectionFactorSet sec q r)).obj
              ((A.act (sec (q * r))).obj V))).inv))
        (let f₀ := (A.mulIso (conj (sec q) (conj (sec r) x.1))
            (sectionFactorSet sec q r)).hom.app ((A.act (sec (q * r))).obj V);
          (MonoidalGroupAction.restrict_mulIso_hom_app A ρ.ker.subtype
            ((Fq.comp Fr).equiv.functor.obj ⟨U, x⟩).deg Uqr.deg
            (Fqr.equiv.functor.obj ⟨V, y⟩).obj).trans
            ((congrArg (f₀ ≫ ·) (eqToHom_refl _ rfl)).trans
              ((Category.comp_id f₀).trans
                ((Category.id_comp f₀).symm.trans
                  (congrArg (· ≫ f₀) (eqToHom_refl _ rfl).symm)))))
    refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hR4 _).trans (congrArg₂ (· ≫ ·) ?_ ?_)
    · exact (HomogeneousCrossedProduct.whiskerRight_toFun _ _ hR4).trans rfl
    refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hR5 _).trans (congrArg₂ (· ≫ ·) ?_ ?_)
    · refine (HomogeneousCrossedProduct.associator_hom_toFun _ _ _ hR5).trans ?_
      rw [NormalizedCochain₃.restrictKerThreeCocycle_ω, assocHomC_def]
      dsimp only [Fq, Fr, Fqr, Uqr, anomalousUnitObj, HomogeneousCrossedProduct.ofGroup_obj,
        HomogeneousCrossedProduct.ofGroup_deg, MonoidalGroupAction.restrict_mulIso_inv_app]
      rfl
    refine (HomogeneousCrossedProduct.whiskerLeft_toFun _ _ _).trans ?_
    dsimp only [Fqr, Uqr, anomalousUnitObj, HomogeneousCrossedProduct.ofGroup_obj,
      HomogeneousCrossedProduct.ofGroup_deg]
    exact congrArg (𝟙_ C ◁ (A.act (sectionFactorSet sec q r)).map ·)
      (anomalousAutoequiv_μ_toFun A π ρ ω hω sec (q * r) ⟨U, x⟩ ⟨V, y⟩ _)
  exact hLHS.trans ((lemma35_tensor_c A π ρ ω hω sec q r x y U V).trans hRHS.symm)

private lemma anomalousComp_unit_compat (hsec : ∀ q : Q, ρ (sec q) = q) (q r : Q) :
    let Fq := anomalousAutoequiv A π ρ ω hω sec q
    let Fr := anomalousAutoequiv A π ρ ω hω sec r
    let Fqr := anomalousAutoequiv A π ρ ω hω sec (q * r)
    let Uqr := anomalousUnitObj A π ρ ω hω sec hsec q r
    (Functor.LaxMonoidal.ε (Fq.comp Fr).equiv.functor ▷ Uqr) ≫
        (anomalousChiIso A π ρ ω hω sec hsec q r (𝟙_ CrossedCat)).hom ≫
        (Uqr ◁ Functor.OplaxMonoidal.η Fqr.equiv.functor) =
      (λ_ Uqr).hom ≫ (ρ_ Uqr).inv := by
  intro Fq Fr Fqr Uqr
  refine HomogeneousCrossedProduct.hom_ext fun h ↦ ?_
  have hL1 : (𝟙_ CrossedCat ⊗ Uqr).deg =
      ((Fq.comp Fr).equiv.functor.obj (𝟙_ CrossedCat) ⊗ Uqr).deg :=
    congrArg (· * Uqr.deg) (Subtype.ext (by
      change (1 : G) = conj (sec q) (conj (sec r) 1)
      rw [conj_one_right, conj_one_right]))
  have hL2 : ((Fq.comp Fr).equiv.functor.obj (𝟙_ CrossedCat) ⊗ Uqr).deg =
      (Uqr ⊗ Fqr.equiv.functor.obj (𝟙_ CrossedCat)).deg :=
    Subtype.ext (conj_sec_mul_factorSet sec q r 1)
  have hR1 : (𝟙_ CrossedCat ⊗ Uqr).deg = Uqr.deg := one_mul Uqr.deg
  have hLHS :
      ((Functor.LaxMonoidal.ε (Fq.comp Fr).equiv.functor ▷ Uqr) ≫
        (anomalousChiIso A π ρ ω hω sec hsec q r (𝟙_ CrossedCat)).hom ≫
        (Uqr ◁ Functor.OplaxMonoidal.η Fqr.equiv.functor)).toFun h =
      ((Functor.LaxMonoidal.ε (A.act (sec q)) ≫
          (A.act (sec q)).map (Functor.LaxMonoidal.ε (A.act (sec r)))) ▷ (A.act 1).obj (𝟙_ C) ≫
        (A.act (sec q)).obj ((A.act (sec r)).obj (𝟙_ C)) ◁
          eqToHom (congrArg (fun t ↦ (A.act t).obj (𝟙_ C))
            (by rw [conj_one_right, conj_one_right]))) ≫
        (((chiScalar (⇑ω) sec q r 1 : kˣ) : k) •
          chiC A sec q r (conj (sec q) (conj (sec r) 1)) (𝟙_ C)) ≫
        (𝟙_ C ◁ (A.act (sectionFactorSet sec q r)).map
          (Functor.OplaxMonoidal.η (A.act (sec (q * r))))) := by
    refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hL1 h).trans (congrArg₂ (· ≫ ·) ?_ ?_)
    · refine (HomogeneousCrossedProduct.whiskerRight_toFun _ _ hL1).trans ?_
      exact congrArg₂ (· ≫ ·) (congrArg (· ▷ _) (anomalousComp_ε_toFun A π ρ ω hω sec q r _)) rfl
    refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hL2 _).trans (congrArg₂ (· ≫ ·) ?_ ?_)
    · exact anomalousChiIso_hom_toFun A π ρ ω hω sec hsec q r (𝟙_ CrossedCat) hL2
    · refine (HomogeneousCrossedProduct.whiskerLeft_toFun _ _ _).trans ?_
      dsimp only [Fqr, Uqr, anomalousUnitObj, HomogeneousCrossedProduct.ofGroup_obj,
        HomogeneousCrossedProduct.ofGroup_deg]
      exact congrArg (𝟙_ C ◁ (A.act (sectionFactorSet sec q r)).map ·)
        (anomalousAutoequiv_η_toFun A π ρ ω hω sec (q * r) _)
  have hRHS :
      ((λ_ Uqr).hom ≫ (ρ_ Uqr).inv).toFun h =
      ((λ_ ((A.act 1).obj (𝟙_ C))).hom ≫ (eqToHom rfl ≫ A.oneIso.hom.app (𝟙_ C))) ≫
        ((ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ Functor.LaxMonoidal.ε (A.act (sectionFactorSet sec q r)))) := by
    refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hR1 h).trans (congrArg₂ (· ≫ ·) ?_ ?_)
    · refine (HomogeneousCrossedProduct.leftUnitor_hom_toFun Uqr hR1).trans ?_
      dsimp only [Uqr, anomalousUnitObj, HomogeneousCrossedProduct.ofGroup_obj,
        HomogeneousCrossedProduct.ofGroup_deg, MonoidalGroupAction.restrict_oneIso_hom_app]
      rfl
    · exact (HomogeneousCrossedProduct.rightUnitor_inv_toFun Uqr _).trans rfl
  exact hLHS.trans ((lemma35_unit_c A ω sec q r).trans hRHS.symm)

private def anomalousCompAux (hsec : ∀ q : Q, ρ (sec q) = q) (q r : Q) :
    LinearPseudonaturalIso
      ((anomalousAutoequiv A π ρ ω hω sec q).comp (anomalousAutoequiv A π ρ ω hω sec r))
      (anomalousAutoequiv A π ρ ω hω sec (q * r)) where
  obj := anomalousUnitObj A π ρ ω hω sec hsec q r
  invObj := HomogeneousCrossedProduct.ofGroup
    ⟨sectionFactorSet sec q r, sectionFactorSet_mem_ker ρ sec hsec q r⟩⁻¹
  leftInv := HomogeneousCrossedProduct.ofGroupInvIsoLeft _
  rightInv := HomogeneousCrossedProduct.ofGroupInvIso _
  iso := NatIso.ofComponents (anomalousChiIso A π ρ ω hω sec hsec q r)
    (fun f ↦ anomalousComp_nat A π ρ ω hω sec hsec q r f)
  tensor_compat := fun X Y ↦ anomalousComp_tensor_compat A π ρ ω hω sec hsec q r X Y
  unit_compat := anomalousComp_unit_compat A π ρ ω hω sec hsec q r

/-- The monoidal pseudonatural isomorphism `(U_{q, r}, χ̃_{q, r}) : q_* ∘ r_* ⇒ (q * r)_*` twisted
by `chiScalar`. -/
@[expose]
def anomalousComp (hsec : ∀ q : Q, ρ (sec q) = q) (q r : Q) :
    LinearPseudonaturalIso
      ((anomalousAutoequiv A π ρ ω hω sec q).comp (anomalousAutoequiv A π ρ ω hω sec r))
      (anomalousAutoequiv A π ρ ω hω sec (q * r)) where
  obj := anomalousUnitObj A π ρ ω hω sec hsec q r
  invObj := HomogeneousCrossedProduct.ofGroup
    ⟨sectionFactorSet sec q r, sectionFactorSet_mem_ker ρ sec hsec q r⟩⁻¹
  leftInv := HomogeneousCrossedProduct.ofGroupInvIsoLeft _
  rightInv := HomogeneousCrossedProduct.ofGroupInvIso _
  iso := NatIso.ofComponents (anomalousChiIso A π ρ ω hω sec hsec q r)
    (by exact fun f ↦ (anomalousCompAux A π ρ ω hω sec hsec q r).iso.hom.naturality f)
  tensor_compat := by exact (anomalousCompAux A π ρ ω hω sec hsec q r).tensor_compat
  unit_compat := by exact (anomalousCompAux A π ρ ω hω sec hsec q r).unit_compat

/-- Representing object of `anomalousComp` is `anomalousUnitObj`. -/
@[simp]
theorem anomalousComp_obj (hsec : ∀ q : Q, ρ (sec q) = q) (q r : Q) :
    (anomalousComp A π ρ ω hω sec hsec q r).obj =
      anomalousUnitObj A π ρ ω hω sec hsec q r := rfl

/-- Underlying morphism in `C` of `(anomalousComp ... q r).iso.hom.app X`. -/
@[simp]
theorem anomalousComp_iso_hom_toFun (hsec : ∀ q : Q, ρ (sec q) = q) (q r : Q) (X : CrossedCat)
    (h : ((((anomalousAutoequiv A π ρ ω hω sec q).comp
          (anomalousAutoequiv A π ρ ω hω sec r)).equiv.functor ⋙
        tensorRight (anomalousComp A π ρ ω hω sec hsec q r).obj).obj X).deg =
      (((anomalousAutoequiv A π ρ ω hω sec (q * r)).equiv.functor ⋙
        tensorLeft (anomalousComp A π ρ ω hω sec hsec q r).obj).obj X).deg) :
    ((anomalousComp A π ρ ω hω sec hsec q r).iso.hom.app X).toFun h =
      ((chiScalar (⇑ω) sec q r X.deg.1 : kˣ) : k) •
        chiC A sec q r (conj (sec q) (conj (sec r) X.deg.1)) X.obj := by rfl

/-- Component isomorphism `(1_*) X ≅ X` when `sec 1 = 1`. -/
def anomalousOneAppIso (hsec1 : sec 1 = 1) (X : CrossedCat) :
    (anomalousAutoequiv A π ρ ω hω sec 1).equiv.functor.obj X ≅
      (LinearMonoidalAutoequiv.id k CrossedCat).equiv.functor.obj X where
  hom := ⟨fun _ ↦ eqToHom (congrArg (fun g ↦ (A.act g).obj X.obj) hsec1) ≫
    A.oneIso.hom.app X.obj⟩
  inv := ⟨fun _ ↦ A.oneIso.inv.app X.obj ≫
    eqToHom (congrArg (fun g ↦ (A.act g).obj X.obj) hsec1.symm)⟩
  hom_inv_id := HomogeneousCrossedProduct.hom_ext fun h ↦ by
    have hd : ((anomalousAutoequiv A π ρ ω hω sec 1).equiv.functor.obj X).deg =
        ((LinearMonoidalAutoequiv.id k CrossedCat).equiv.functor.obj X).deg :=
      conj_sec_one_sub ρ hsec1 X.deg
    refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hd h).trans ?_
    change (eqToHom (congrArg (fun g ↦ (A.act g).obj X.obj) hsec1) ≫ A.oneIso.hom.app X.obj) ≫
      (A.oneIso.inv.app X.obj ≫ eqToHom (congrArg (fun g ↦ (A.act g).obj X.obj) hsec1.symm)) = 𝟙 _
    simp [Category.assoc]
  inv_hom_id := HomogeneousCrossedProduct.hom_ext fun h ↦ by
    have hd : ((LinearMonoidalAutoequiv.id k CrossedCat).equiv.functor.obj X).deg =
        ((anomalousAutoequiv A π ρ ω hω sec 1).equiv.functor.obj X).deg :=
      (conj_sec_one_sub ρ hsec1 X.deg).symm
    refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hd h).trans ?_
    change (A.oneIso.inv.app X.obj ≫ eqToHom (congrArg (fun g ↦ (A.act g).obj X.obj) hsec1.symm)) ≫
      (eqToHom (congrArg (fun g ↦ (A.act g).obj X.obj) hsec1) ≫ A.oneIso.hom.app X.obj) = 𝟙 _
    simp [Category.assoc]

/-- Underlying morphism in `C` of `(anomalousOneAppIso ... hsec1 X).hom`. -/
theorem anomalousOneAppIso_hom_toFun (hsec1 : sec 1 = 1) (X : CrossedCat)
    (h : ((anomalousAutoequiv A π ρ ω hω sec 1).equiv.functor.obj X).deg =
      ((LinearMonoidalAutoequiv.id k CrossedCat).equiv.functor.obj X).deg) :
    (anomalousOneAppIso A π ρ ω hω sec hsec1 X).hom.toFun h =
      eqToHom (congrArg (fun g ↦ (A.act g).obj X.obj) hsec1) ≫ A.oneIso.hom.app X.obj := by rfl

/-- Monoidal natural isomorphism `(1_*) ≅ 𝟭` on the twisted crossed product when `sec 1 = 1`. -/
def anomalousOneNatIso (hsec1 : sec 1 = 1) :
    (anomalousAutoequiv A π ρ ω hω sec 1).equiv.functor ≅
      (LinearMonoidalAutoequiv.id k CrossedCat).equiv.functor :=
  NatIso.ofComponents (anomalousOneAppIso A π ρ ω hω sec hsec1)
    (fun {X Y} f ↦ by
      let F1 := (anomalousAutoequiv A π ρ ω hω sec 1).equiv.functor
      let Fid := (LinearMonoidalAutoequiv.id k CrossedCat).equiv.functor
      refine HomogeneousCrossedProduct.hom_ext fun h ↦ ?_
      have hxy : X.deg = Y.deg := (conj_sec_one_sub ρ hsec1 X.deg).symm.trans h
      have h1 : (F1.obj X).deg = (F1.obj Y).deg := congrArg (fun d ↦ (F1.obj ⟨_, d⟩).deg) hxy
      have h2 : (F1.obj X).deg = (Fid.obj X).deg := conj_sec_one_sub ρ hsec1 X.deg
      rw [HomogeneousCrossedProduct.comp_toFun_eq _ _ h1 h,
        HomogeneousCrossedProduct.comp_toFun_eq _ _ h2 h]
      erw [anomalousOneAppIso_hom_toFun, anomalousOneAppIso_hom_toFun,
        anomalousAutoequiv_map_toFun A π ρ ω hω sec 1 f hxy]
      change (A.act (sec 1)).map (f.toFun hxy) ≫
          (eqToHom (congrArg (fun g ↦ (A.act g).obj Y.obj) hsec1) ≫ A.oneIso.hom.app Y.obj) =
        (eqToHom (congrArg (fun g ↦ (A.act g).obj X.obj) hsec1) ≫ A.oneIso.hom.app X.obj) ≫
          f.toFun hxy
      rw [← Category.assoc, eqToHom_act_map' A hsec1 (f.toFun hxy), Category.assoc, Category.assoc]
      exact congrArg (eqToHom _ ≫ ·) (A.oneIso.hom.naturality (f.toFun hxy)))

/-- `anomalousOneNatIso` is a monoidal natural isomorphism. -/
instance instIsMonoidalAnomalousOneNatIso (hsec1 : sec 1 = 1) :
    NatTrans.IsMonoidal (anomalousOneNatIso A π ρ ω hω sec hsec1).hom where
  unit := by
    let F1 := (anomalousAutoequiv A π ρ ω hω sec 1).equiv.functor
    refine HomogeneousCrossedProduct.hom_ext fun h ↦ ?_
    have h1 : (𝟙_ CrossedCat).deg = (F1.obj (𝟙_ CrossedCat)).deg :=
      (conj_sub_one ρ (sec 1)).symm
    dsimp only [anomalousOneNatIso, NatIso.ofComponents_hom_app]
    rw [HomogeneousCrossedProduct.comp_toFun_eq _ _ h1 h]
    erw [anomalousOneAppIso_hom_toFun, LinearMonoidalAutoequiv.id_ε,
      HomogeneousCrossedProduct.id_toFun, anomalousAutoequiv_ε_toFun]
    exact lemma_one_unit_c A hsec1
  tensor := fun ⟨U, x⟩ ⟨V, y⟩ ↦ by
    let F1 := (anomalousAutoequiv A π ρ ω hω sec 1).equiv.functor
    let Fid := (LinearMonoidalAutoequiv.id k CrossedCat).equiv.functor
    refine HomogeneousCrossedProduct.hom_ext fun h ↦ ?_
    have hL1 : (F1.obj ⟨U, x⟩ ⊗ F1.obj ⟨V, y⟩).deg = (F1.obj (⟨U, x⟩ ⊗ ⟨V, y⟩)).deg :=
      (conj_sub_mul ρ (sec 1) x y).symm
    have hdU : (F1.obj ⟨U, x⟩).deg = (Fid.obj ⟨U, x⟩).deg := conj_sec_one_sub ρ hsec1 x
    have hdV : (F1.obj ⟨V, y⟩).deg = (Fid.obj ⟨V, y⟩).deg := conj_sec_one_sub ρ hsec1 y
    have hR1 : (F1.obj ⟨U, x⟩ ⊗ F1.obj ⟨V, y⟩).deg = (Fid.obj ⟨U, x⟩ ⊗ Fid.obj ⟨V, y⟩).deg :=
      congrArg₂ (· * ·) hdU hdV
    dsimp only [anomalousOneNatIso, NatIso.ofComponents_hom_app]
    rw [HomogeneousCrossedProduct.comp_toFun_eq _ _ hL1 h,
      HomogeneousCrossedProduct.comp_toFun_eq _ _ hR1 h,
      HomogeneousCrossedProduct.tensorHom_toFun_eq _ _ hdU hdV]
    erw [anomalousOneAppIso_hom_toFun, anomalousOneAppIso_hom_toFun, anomalousOneAppIso_hom_toFun,
      LinearMonoidalAutoequiv.id_μ, HomogeneousCrossedProduct.id_toFun, Category.comp_id,
      anomalousAutoequiv_μ_toFun]
    dsimp only [HomogeneousCrossedProduct.mk_deg, HomogeneousCrossedProduct.mk_obj]
    rw [psiScalar_one_q ω sec hsec1, Units.val_one, one_smul]
    exact lemma_one_tensor_c_aux A hsec1 x.1 U V (congrArg Subtype.val hdU)

/-- Unit coherence 2-morphism `1_* ⇒ Id` on the twisted crossed product when `sec 1 = 1`. -/
def anomalousUnit (hsec1 : sec 1 = 1) :
    LinearPseudonaturalIso (anomalousAutoequiv A π ρ ω hω sec 1)
      (LinearMonoidalAutoequiv.id k CrossedCat) :=
  LinearPseudonaturalIso.ofMonoidalNatIso (anomalousOneNatIso A π ρ ω hω sec hsec1)

end Stage2Public

end Papers.arxiv_2505_01826
