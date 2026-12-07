module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Noah Lanier, "Anomalous Actions of Groups on Tensor Categories", arXiv:2505.01826v2 (2025),
https://arxiv.org/abs/2505.01826. Original paper copyright (c) 2025 Noah Lanier, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.CategoryTheory.Monoidal.CrossedProduct
public import PaperLib.CategoryTheory.Monoidal.LinearThreeGroup
public import Papers.arxiv_2505_01826.Cohomology

import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Induced Monoidal Autoequivalences on Twisted Crossed Products

Formalizes Definition 3.2 and Lemma 3.3 of Noah Lanier, "Anomalous Actions of Groups on Tensor
Categories" (`arXiv:2505.01826v2`). Given a group homomorphism `ρ : G →* Q`, a normalized 4-cocycle
`π` on `Q`, a normalized 3-cochain `ω` on `G` trivializing `ρ^* π`, a monoidal `G`-action `A` on a
`k`-linear monoidal category `C`, and a section `sec : Q → G`, we construct for each `q : Q` a
`k`-linear strong monoidal autoequivalence `anomalousAutoequiv` (`q_*`) on the twisted crossed
product category `anomalousHomogCrossedProduct A π ρ ω hω`, with tensorator twisted by `psiScalar`.

## Main declarations

* `anomalousHomogCrossedProduct`: abbreviation for the twisted crossed product category
  `HomogeneousCrossedProduct (A.restrict ρ.ker.subtype) (ω.restrictKerThreeCocycle ...)`.
* `actCrossedFunctor`, `actCrossedEquiv`: the `k`-linear endofunctor and categorical
  autoequivalence induced on a twisted crossed product category by an element `g : G`.
* `anomalousFunctor`, `anomalousEquiv`: the `k`-linear endofunctor and autoequivalence `q_*`
  induced by `sec q`.
* `anomalousEpsIso`, `anomalousMuIso`, `instMonoidalAnomalousFunctor`: strong monoidal structure
  on `anomalousFunctor` with tensorator twisted by `psiScalar`.
* `anomalousAutoequiv`: bundled `LinearMonoidalAutoequiv` 1-cell `q_*`.

## Source correspondence

* `Anomalous_Actions_of_Groups_on_Tensor_Categories.tex`
  (`arXiv:2505.01826v2`): Section 3, Definition 3.2 and Lemma 3.3.

## Formalization Notes

See `Papers/arxiv_2505_01826/Errata.lean` for the unit-normalization of the monoidal constraint
scalar `psiScalar` relative to the unnormalized expression in Definition 3.2.
-/

public section

noncomputable section

universe w uQ uG u v

namespace Papers.arxiv_2505_01826

open CategoryTheory CategoryTheory.MonoidalCategory

/-! ### 1. Group-Theoretic Conjugation and Factor-Set Helpers -/

section GroupHelpers

variable {G : Type uG} [Group G] {Q : Type uQ} [Group Q]

private lemma addZero {M : Type*} [AddCommGroup M] {x y : M} (hy : y = 0) (h : x + y = 0) :
    x = 0 := by rwa [hy, add_zero] at h

/-- Left conjugation `conj g` is injective. -/
theorem conj_injective (g : G) : Function.Injective (conj g) := fun a b h ↦ by
  have h1 : conj g a * g = conj g b * g := congrArg (· * g) h
  rw [conj_mul_self, conj_mul_self] at h1
  exact mul_left_cancel h1

/-- Conjugating `1` yields `1`. -/
theorem conj_one_right (g : G) : conj g 1 = 1 :=
  mul_right_cancel (b := g) (by rw [conj_mul_self, mul_one, one_mul])

/-- Conjugation by `1` is the identity. -/
theorem conj_one_left (a : G) : conj 1 a = a :=
  mul_right_cancel (b := (1 : G)) (by rw [conj_mul_self, mul_one, one_mul])

/-- Conjugation by a product equals iterated conjugation. -/
theorem conj_mul_left (g h a : G) : conj (g * h) a = conj g (conj h a) := by
  simp [conj_def, mul_assoc]

/-- Left inverse cancellation for conjugation. -/
theorem conj_inv_cancel_left (g a : G) : conj g⁻¹ (conj g a) = a := by
  rw [← conj_mul_left, inv_mul_cancel, conj_one_left]

/-- Right inverse cancellation for conjugation. -/
theorem conj_inv_cancel_right (g a : G) : conj g (conj g⁻¹ a) = a := by
  rw [← conj_mul_left, mul_inv_cancel, conj_one_left]

/-- Conjugation on the normal subgroup `ρ.ker` is injective. -/
theorem conj_sub_injective (ρ : G →* Q) (g : G) {x y : ρ.ker}
    (h : (⟨conj g x.1, conj_mem_ker ρ g x.2⟩ : ρ.ker) =
      ⟨conj g y.1, conj_mem_ker ρ g y.2⟩) : x = y :=
  Subtype.ext (conj_injective g (congrArg Subtype.val h))

/-- Conjugation on `ρ.ker` preserves `1`. -/
theorem conj_sub_one (ρ : G →* Q) (g : G) :
    (⟨conj g (1 : ρ.ker).1, conj_mem_ker ρ g (1 : ρ.ker).2⟩ : ρ.ker) = 1 :=
  Subtype.ext (conj_one_right g)

/-- Conjugation on `ρ.ker` preserves multiplication. -/
theorem conj_sub_mul (ρ : G →* Q) (g : G) (x y : ρ.ker) :
    (⟨conj g (x * y).1, conj_mem_ker ρ g (x * y).2⟩ : ρ.ker) =
      ⟨conj g x.1, conj_mem_ker ρ g x.2⟩ * ⟨conj g y.1, conj_mem_ker ρ g y.2⟩ :=
  Subtype.ext (conj_mul_ker g x.1 y.1)

/-- Left inverse cancellation for conjugation on `ρ.ker`. -/
theorem conj_sub_inv_left (ρ : G →* Q) (g : G) (x : ρ.ker) :
    (⟨conj g⁻¹ (conj g x.1), conj_mem_ker ρ g⁻¹ (conj_mem_ker ρ g x.2)⟩ : ρ.ker) = x :=
  Subtype.ext (conj_inv_cancel_left g x.1)

/-- Right inverse cancellation for conjugation on `ρ.ker`. -/
theorem conj_sub_inv_right (ρ : G →* Q) (g : G) (x : ρ.ker) :
    (⟨conj g (conj g⁻¹ x.1), conj_mem_ker ρ g (conj_mem_ker ρ g⁻¹ x.2)⟩ : ρ.ker) = x :=
  Subtype.ext (conj_inv_cancel_right g x.1)

/-- Commutation relation between iterated section conjugation and `sectionFactorSet`. -/
theorem conj_sec_mul_factorSet (sec : Q → G) (q r : Q) (x : G) :
    conj (sec q) (conj (sec r) x) * sectionFactorSet sec q r =
      sectionFactorSet sec q r * conj (sec (q * r)) x := by
  rw [← conj_mul_left, conj_sec_mul_sec, conj_mul_self]

/-- Non-abelian 2-cocycle identity satisfied by `sectionFactorSet sec`. -/
theorem factorSet_cocycle (sec : Q → G) (q r s : Q) :
    conj (sec q) (sectionFactorSet sec r s) * sectionFactorSet sec q (r * s) =
      sectionFactorSet sec q r * sectionFactorSet sec (q * r) s := by
  apply mul_right_cancel (b := sec (q * r * s))
  calc
    (conj (sec q) (sectionFactorSet sec r s) * sectionFactorSet sec q (r * s)) * sec (q * r * s) =
      (conj (sec q) (sectionFactorSet sec r s) * sec q) * sec (r * s) := by
      rw [mul_assoc (conj _ _), mul_assoc q r s, sectionFactorSet_mul_sec, mul_assoc]
    _ = (sec q * sec r) * sec s := by
      rw [conj_mul_self, mul_assoc, sectionFactorSet_mul_sec, mul_assoc]
    _ = _ := by
      rw [← sectionFactorSet_mul_sec sec q r, mul_assoc,
        ← sectionFactorSet_mul_sec sec (q * r) s, ← mul_assoc]

end GroupHelpers

/-! ### 2. Pure-`C` Categorical Action Coherence Helpers -/

section ActionHelpers

variable {k : Type w} [CommRing k] {Q : Type uQ} [Group Q] {G : Type uG} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Naturality of `eqToHom` along an equality of acting group elements. -/
theorem eqToHom_act_map' (A : MonoidalGroupAction k G C) {g₁ g₂ : G} (h : g₁ = g₂)
    {V W : C} (f : V ⟶ W) :
    (A.act g₁).map f ≫ eqToHom (congrArg (fun x ↦ (A.act x).obj W) h) =
      eqToHom (congrArg (fun x ↦ (A.act x).obj V) h) ≫ (A.act g₂).map f := by
  subst h; simp

private def eqActNatIso (A : MonoidalGroupAction k G C) {g₁ g₂ : G} (h : g₁ = g₂) :
    A.act g₁ ≅ A.act g₂ :=
  NatIso.ofComponents (fun V ↦ eqToIso (congrArg (fun x ↦ (A.act x).obj V) h))
    (fun f ↦ eqToHom_act_map' A h f)

private instance instIsMonoidalEqActNatIso (A : MonoidalGroupAction k G C) {g₁ g₂ : G}
    (h : g₁ = g₂) : NatTrans.IsMonoidal (eqActNatIso A h).hom := by
  subst h; exact ⟨by simp [eqActNatIso], fun _ _ ↦ by simp [eqActNatIso]⟩

private def swapActIso (A : MonoidalGroupAction k G C) {a b c d : G} (h : a * b = c * d) :
    (A.act b ⋙ A.act a) ≅ (A.act d ⋙ A.act c) :=
  A.mulIso a b ≪≫ eqActNatIso A h ≪≫ (A.mulIso c d).symm

private instance instIsMonoidalSwapActIso (A : MonoidalGroupAction k G C) {a b c d : G}
    (h : a * b = c * d) : NatTrans.IsMonoidal (swapActIso A h).hom := by
  have : NatTrans.IsMonoidal (A.mulIso c d).symm.hom := by
    change NatTrans.IsMonoidal (A.mulIso c d).inv; infer_instance
  have : NatTrans.IsMonoidal (eqActNatIso A h ≪≫ (A.mulIso c d).symm).hom :=
    NatTrans.IsMonoidal.comp _ _
  exact NatTrans.IsMonoidal.comp _ _

/-- Canonical monoidal isomorphism `(A.act a).obj ((A.act b).obj V) ⟶ (A.act c).obj ((A.act d).obj
V)` witnessed by `a * b = c * d`. -/
@[expose]
def swapActHom (A : MonoidalGroupAction k G C) {a b c d : G} (h : a * b = c * d)
    (V : C) : (A.act a).obj ((A.act b).obj V) ⟶ (A.act c).obj ((A.act d).obj V) :=
  (A.mulIso a b).hom.app V ≫ eqToHom (congrArg (fun x ↦ (A.act x).obj V) h) ≫
    (A.mulIso c d).inv.app V

/-- Definitional expansion of `swapActHom`. -/
theorem swapActHom_def (A : MonoidalGroupAction k G C) {a b c d : G} (h : a * b = c * d)
    (V : C) :
    swapActHom A h V =
      (A.mulIso a b).hom.app V ≫ eqToHom (congrArg (fun x ↦ (A.act x).obj V) h) ≫
        (A.mulIso c d).inv.app V := rfl

private lemma swapActHom_eq_app (A : MonoidalGroupAction k G C) {a b c d : G}
    (h : a * b = c * d) (V : C) : swapActHom A h V = (swapActIso A h).hom.app V := rfl

/-- `swapActHom A h` and `swapActHom A h.symm` are mutually inverse. -/
@[reassoc (attr := simp)]
theorem swapActHom_symm_comp (A : MonoidalGroupAction k G C) {a b c d : G}
    (h : a * b = c * d) (V : C) :
    swapActHom A h V ≫ swapActHom A h.symm V = 𝟙 ((A.act a).obj ((A.act b).obj V)) := by
  simp only [swapActHom, Category.assoc]
  slice_lhs 3 4 => rw [Iso.inv_hom_id_app]
  rw [Category.id_comp]
  slice_lhs 2 3 => rw [eqToHom_trans, eqToHom_refl]
  rw [Category.id_comp, Iso.hom_inv_id_app]; rfl

/-- Naturality of `swapActHom`. -/
@[reassoc]
theorem swapActHom_naturality (A : MonoidalGroupAction k G C) {a b c d : G}
    (h : a * b = c * d) {V W : C} (f : V ⟶ W) :
    (A.act a).map ((A.act b).map f) ≫ swapActHom A h W =
      swapActHom A h V ≫ (A.act c).map ((A.act d).map f) :=
  (swapActIso A h).hom.naturality f

/-- Monoidal tensor compatibility of `swapActHom`. -/
@[reassoc]
theorem swapActHom_tensor (A : MonoidalGroupAction k G C) {a b c d : G}
    (h : a * b = c * d) (X Y : C) :
    Functor.LaxMonoidal.μ (A.act a) ((A.act b).obj X) ((A.act b).obj Y) ≫
        (A.act a).map (Functor.LaxMonoidal.μ (A.act b) X Y) ≫ swapActHom A h (X ⊗ Y) =
      (swapActHom A h X ⊗ₘ swapActHom A h Y) ≫
        Functor.LaxMonoidal.μ (A.act c) ((A.act d).obj X) ((A.act d).obj Y) ≫
        (A.act c).map (Functor.LaxMonoidal.μ (A.act d) X Y) := by
  simpa [swapActHom_eq_app, Category.assoc] using
    NatTrans.IsMonoidal.tensor (τ := (swapActIso A h).hom) X Y

/-- Monoidal unit compatibility of `swapActHom`. -/
@[reassoc]
theorem swapActHom_unit (A : MonoidalGroupAction k G C) {a b c d : G}
    (h : a * b = c * d) :
    Functor.LaxMonoidal.ε (A.act a) ≫ (A.act a).map (Functor.LaxMonoidal.ε (A.act b)) ≫
        swapActHom A h (𝟙_ C) =
      Functor.LaxMonoidal.ε (A.act c) ≫ (A.act c).map (Functor.LaxMonoidal.ε (A.act d)) := by
  simpa [swapActHom_eq_app, Category.assoc] using
    NatTrans.IsMonoidal.unit (τ := (swapActIso A h).hom)

/-- Triple action-multiplication isomorphism
`(A.act a).obj ((A.act b).obj ((A.act c).obj V)) ⟶ (A.act (a * b * c)).obj V`. -/
@[expose]
def mul3Hom (A : MonoidalGroupAction k G C) (a b c : G) (V : C) :
    (A.act a).obj ((A.act b).obj ((A.act c).obj V)) ⟶ (A.act (a * b * c)).obj V :=
  (A.mulIso a b).hom.app ((A.act c).obj V) ≫ (A.mulIso (a * b) c).hom.app V

/-- `mul3Hom` is an isomorphism. -/
instance instIsIsoMul3Hom (A : MonoidalGroupAction k G C) (a b c : G) (V : C) :
    IsIso (mul3Hom A a b c V) := by dsimp [mul3Hom]; infer_instance

/-- Right-associated factorization of `mul3Hom`. -/
theorem mul3Hom_alt (A : MonoidalGroupAction k G C) (a b c : G) (V : C) :
    (A.act a).map ((A.mulIso b c).hom.app V) ≫ (A.mulIso a (b * c)).hom.app V =
      mul3Hom A a b c V ≫ eqToHom (congrArg (fun x ↦ (A.act x).obj V) (mul_assoc a b c)) := by
  rw [← cancel_mono (eqToHom (congrArg (fun x ↦ (A.act x).obj V) (mul_assoc a b c).symm))]
  simpa [mul3Hom, Category.assoc] using A.assoc a b c V

/-- Sliding `eqToHom` on the left argument past `(A.mulIso _ c).hom`. -/
theorem mulIso_hom_eqToHom_left' (A : MonoidalGroupAction k G C)
    {a b : G} (e : a = b) (c : G) (V : C) :
    eqToHom (congrArg (fun x ↦ (A.act x).obj ((A.act c).obj V)) e) ≫ (A.mulIso b c).hom.app V =
      (A.mulIso a c).hom.app V ≫ eqToHom (congrArg (fun x ↦ (A.act (x * c)).obj V) e) := by
  subst e; simp

/-- Sliding `eqToHom` on the right argument past `(A.mulIso a _).hom`. -/
theorem mulIso_hom_eqToHom_right' (A : MonoidalGroupAction k G C)
    (a : G) {b c : G} (e : b = c) (V : C) :
    (A.act a).map (eqToHom (congrArg (fun x ↦ (A.act x).obj V) e)) ≫ (A.mulIso a c).hom.app V =
      (A.mulIso a b).hom.app V ≫ eqToHom (congrArg (fun x ↦ (A.act (a * x)).obj V) e) := by
  subst e; simp

/-- Absorption of a left `swapActHom` into `mul3Hom`. -/
@[reassoc]
theorem swapActHom_left_mul3Hom (A : MonoidalGroupAction k G C) {a b a' b' : G}
    (h : a * b = a' * b') (c : G) (V : C) :
    swapActHom A h ((A.act c).obj V) ≫ mul3Hom A a' b' c V =
      mul3Hom A a b c V ≫ eqToHom (congrArg (fun x ↦ (A.act (x * c)).obj V) h) := by
  simp only [swapActHom, mul3Hom, Category.assoc]
  slice_lhs 3 4 => rw [Iso.inv_hom_id_app]
  rw [Category.id_comp, mulIso_hom_eqToHom_left' A h c V]

/-- Absorption of a right `swapActHom` into `mul3Hom`. -/
@[reassoc]
theorem swapActHom_right_mul3Hom (A : MonoidalGroupAction k G C) (a : G)
    {b c b' c' : G} (h : b * c = b' * c') (V : C) :
    (A.act a).map (swapActHom A h V) ≫ mul3Hom A a b' c' V =
      mul3Hom A a b c V ≫
        eqToHom (congrArg (fun x ↦ (A.act x).obj V) (by rw [mul_assoc, h, ← mul_assoc])) := by
  rw [← cancel_mono (eqToHom (congrArg (fun x ↦ (A.act x).obj V) (mul_assoc a b' c'))),
    Category.assoc, ← mul3Hom_alt A a b' c' V]
  simp only [swapActHom, Functor.map_comp, Category.assoc]
  slice_lhs 3 4 => rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  rw [Category.id_comp]
  slice_lhs 2 3 => rw [mulIso_hom_eqToHom_right' A a h V]
  rw [← Category.assoc, mul3Hom_alt A a b c V]; simp [Category.assoc]

/-- Cancelling `(A.mulIso a b).inv` on the left of `mul3Hom`. -/
@[reassoc]
theorem mulIso_inv_left_mul3Hom (A : MonoidalGroupAction k G C) (a b c : G) (V : C) :
    (A.mulIso a b).inv.app ((A.act c).obj V) ≫ mul3Hom A a b c V =
      (A.mulIso (a * b) c).hom.app V := by simp [mul3Hom]

/-- Cancelling `(A.mulIso b c).inv` on the right of `mul3Hom`. -/
@[reassoc]
theorem mulIso_inv_right_mul3Hom (A : MonoidalGroupAction k G C) (a b c : G) (V : C) :
    (A.act a).map ((A.mulIso b c).inv.app V) ≫ mul3Hom A a b c V =
      (A.mulIso a (b * c)).hom.app V ≫
        eqToHom (congrArg (fun x ↦ (A.act x).obj V) (mul_assoc a b c).symm) := by
  rw [← cancel_mono (eqToHom (congrArg (fun x ↦ (A.act x).obj V) (mul_assoc a b c))),
    Category.assoc, ← mul3Hom_alt A a b c V, ← Category.assoc, ← Functor.map_comp]
  simp

/-- Unscaled underlying morphism in `C` of the tensorator `anomalousMuIso.hom`. -/
@[expose]
def muC (A : MonoidalGroupAction k G C) (g x : G) (U V : C) :
    (A.act g).obj U ⊗ (A.act (conj g x)).obj ((A.act g).obj V) ⟶
      (A.act g).obj (U ⊗ (A.act x).obj V) :=
  ((A.act g).obj U ◁ swapActHom A (conj_mul_self g x) V) ≫
    Functor.LaxMonoidal.μ (A.act g) U ((A.act x).obj V)

/-- Definitional expansion of `muC`. -/
theorem muC_def (A : MonoidalGroupAction k G C) (g x : G) (U V : C) :
    muC A g x U V =
      ((A.act g).obj U ◁ swapActHom A (conj_mul_self g x) V) ≫
        Functor.LaxMonoidal.μ (A.act g) U ((A.act x).obj V) := rfl

/-- Unscaled underlying morphism in `C` of the oplax tensorator `anomalousMuIso.inv`. -/
@[expose]
def deltaC (A : MonoidalGroupAction k G C) (g x : G) (U V : C) :
    (A.act g).obj (U ⊗ (A.act x).obj V) ⟶
      (A.act g).obj U ⊗ (A.act (conj g x)).obj ((A.act g).obj V) :=
  Functor.OplaxMonoidal.δ (A.act g) U ((A.act x).obj V) ≫
    ((A.act g).obj U ◁ swapActHom A (conj_mul_self g x).symm V)

/-- Definitional expansion of `deltaC`. -/
theorem deltaC_def (A : MonoidalGroupAction k G C) (g x : G) (U V : C) :
    deltaC A g x U V =
      Functor.OplaxMonoidal.δ (A.act g) U ((A.act x).obj V) ≫
        ((A.act g).obj U ◁ swapActHom A (conj_mul_self g x).symm V) := rfl

/-- Unscaled underlying morphism in `C` of the crossed-product associator `(α_ _ _ _).hom`. -/
@[expose]
def assocHomC (A : MonoidalGroupAction k G C) (x y : G) (U V W : C) :
    (U ⊗ (A.act x).obj V) ⊗ (A.act (x * y)).obj W ⟶
      U ⊗ (A.act x).obj (V ⊗ (A.act y).obj W) :=
  (α_ U ((A.act x).obj V) ((A.act (x * y)).obj W)).hom ≫
    U ◁ ((A.act x).obj V ◁ (eqToHom rfl ≫ (A.mulIso x y).inv.app W)) ≫
    U ◁ Functor.LaxMonoidal.μ (A.act x) V ((A.act y).obj W)

/-- Definitional expansion of `assocHomC`. -/
theorem assocHomC_def (A : MonoidalGroupAction k G C) (x y : G) (U V W : C) :
    assocHomC A x y U V W =
      (α_ U ((A.act x).obj V) ((A.act (x * y)).obj W)).hom ≫
        U ◁ ((A.act x).obj V ◁ (eqToHom rfl ≫ (A.mulIso x y).inv.app W)) ≫
        U ◁ Functor.LaxMonoidal.μ (A.act x) V ((A.act y).obj W) := rfl

/-- Unscaled underlying morphism in `C` of the crossed-product associator `(α_ _ _ _).inv`. -/
@[expose]
def assocInvC (A : MonoidalGroupAction k G C) (x y : G) (U V W : C) :
    U ⊗ (A.act x).obj (V ⊗ (A.act y).obj W) ⟶
      (U ⊗ (A.act x).obj V) ⊗ (A.act (x * y)).obj W :=
  U ◁ Functor.OplaxMonoidal.δ (A.act x) V ((A.act y).obj W) ≫
    U ◁ ((A.act x).obj V ◁ (eqToHom rfl ≫ (A.mulIso x y).hom.app W)) ≫
    (α_ U ((A.act x).obj V) ((A.act (x * y)).obj W)).inv

/-- Definitional expansion of `assocInvC`. -/
theorem assocInvC_def (A : MonoidalGroupAction k G C) (x y : G) (U V W : C) :
    assocInvC A x y U V W =
      U ◁ Functor.OplaxMonoidal.δ (A.act x) V ((A.act y).obj W) ≫
        U ◁ ((A.act x).obj V ◁ (eqToHom rfl ≫ (A.mulIso x y).hom.app W)) ≫
        (α_ U ((A.act x).obj V) ((A.act (x * y)).obj W)).inv := rfl

private lemma lemma33_w_coherence (A : MonoidalGroupAction k G C) (g x y : G) (W : C) :
    eqToHom (congrArg (fun t ↦ (A.act t).obj ((A.act g).obj W)) (conj_mul_ker g x y).symm) ≫
      swapActHom A (conj_mul_self g (x * y)) W ≫ (A.act g).map ((A.mulIso x y).inv.app W) =
    (A.mulIso (conj g x) (conj g y)).inv.app ((A.act g).obj W) ≫
      (A.act (conj g x)).map (swapActHom A (conj_mul_self g y) W) ≫
      swapActHom A (conj_mul_self g x) ((A.act y).obj W) := by
  rw [← cancel_mono (mul3Hom A g x y W)]
  simp only [Category.assoc]
  rw [mulIso_inv_right_mul3Hom, swapActHom_left_mul3Hom, swapActHom_right_mul3Hom_assoc,
    mulIso_inv_left_mul3Hom_assoc]
  dsimp only [swapActHom]; simp only [Category.assoc]
  slice_lhs 4 5 => rw [Iso.inv_hom_id_app]
  rw [Category.id_comp]
  slice_lhs 1 2 => rw [mulIso_hom_eqToHom_left' A (conj_mul_ker g x y).symm g W]
  simp [Category.assoc]

private lemma anomalousMu_delta_c (A : MonoidalGroupAction k G C) (g x : G) (V W : C) :
    muC A g x V W ≫ deltaC A g x V W =
      𝟙 ((A.act g).obj V ⊗ (A.act (conj g x)).obj ((A.act g).obj W)) := by
  simp only [muC, deltaC, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    ← MonoidalCategory.whiskerLeft_comp, swapActHom_symm_comp, MonoidalCategory.whiskerLeft_id]

private lemma anomalousDelta_mu_c (A : MonoidalGroupAction k G C) (g x : G) (V W : C) :
    deltaC A g x V W ≫ muC A g x V W = 𝟙 ((A.act g).obj (V ⊗ (A.act x).obj W)) := by
  simp only [muC, deltaC, Category.assoc]
  slice_lhs 2 3 =>
    rw [← MonoidalCategory.whiskerLeft_comp, swapActHom_symm_comp,
      MonoidalCategory.whiskerLeft_id]
  rw [Category.id_comp, Functor.Monoidal.δ_μ]

private lemma lemma33_nat_left_c (A : MonoidalGroupAction k G C) (s : k) (g x : G)
    {U V : C} (φ : U ⟶ V) (W : C) :
    ((A.act g).map φ ▷ (A.act (conj g x)).obj ((A.act g).obj W) ≫
        (A.act g).obj V ◁ eqToHom rfl) ≫ (s • muC A g x V W) =
      (s • muC A g x U W) ≫ (A.act g).map (φ ▷ (A.act x).obj W ≫ V ◁ eqToHom rfl) := by
  simp only [muC, eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.comp_id,
    Linear.comp_smul, Linear.smul_comp, Category.assoc]
  congr 1; rw [← whisker_exchange_assoc, Functor.LaxMonoidal.μ_natural_left]

private lemma lemma33_nat_right_c (A : MonoidalGroupAction k G C) (s : k) (g x : G)
    (U : C) {V W : C} (φ : V ⟶ W) :
    ((A.act g).obj U ◁ (A.act (conj g x)).map ((A.act g).map φ)) ≫
        (s • muC A g x U W) =
      (s • muC A g x U V) ≫ (A.act g).map (U ◁ (A.act x).map φ) := by
  simp only [muC, Linear.comp_smul, Linear.smul_comp, Category.assoc]
  congr 1
  rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, swapActHom_naturality,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Functor.LaxMonoidal.μ_natural_right]

private lemma lemma33_assoc_c (A : MonoidalGroupAction k G C)
    (π : NormalizedFourCocycle Q k) (ρ : G →* Q) (ω : NormalizedCochain₃ G kˣ)
    (hω : ∀ x y z w : G, coboundary₃ ω x y z w = π.π (ρ x) (ρ y) (ρ z) (ρ w))
    (sec : Q → G) (q : Q) (x y z : ρ.ker) (U V W : C) :
    let g := sec q
    ((((psiScalar (⇑ω) sec q x.1 y.1 : kˣ) : k) • muC A g x.1 U V) ▷
        (A.act (conj g x.1 * conj g y.1)).obj ((A.act g).obj W) ≫
      (A.act g).obj (U ⊗ (A.act x.1).obj V) ◁
        eqToHom (congrArg (fun t ↦ (A.act t).obj ((A.act g).obj W))
          (conj_mul_ker g x.1 y.1).symm)) ≫
      (((psiScalar (⇑ω) sec q (x.1 * y.1) z.1 : kˣ) : k) •
        muC A g (x.1 * y.1) (U ⊗ (A.act x.1).obj V) W) ≫
      (A.act g).map ((((ω x.1 y.1 z.1)⁻¹ : kˣ) : k) • assocHomC A x.1 y.1 U V W) =
    ((((ω (conj g x.1) (conj g y.1) (conj g z.1))⁻¹ : kˣ) : k) •
        assocHomC A (conj g x.1) (conj g y.1)
          ((A.act g).obj U) ((A.act g).obj V) ((A.act g).obj W)) ≫
      ((A.act g).obj U ◁ (A.act (conj g x.1)).map
        (((psiScalar (⇑ω) sec q y.1 z.1 : kˣ) : k) • muC A g y.1 V W)) ≫
      (((psiScalar (⇑ω) sec q x.1 (y.1 * z.1) : kˣ) : k) •
        muC A g x.1 U (V ⊗ (A.act y.1).obj W)) := by
  intro g
  simp only [muC, assocHomC, eqToHom_refl, Category.id_comp, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Functor.map_smul, Linear.smul_comp, Linear.comp_smul,
    smul_smul]
  refine congrArg₂ (· • ·) ?_ ?_
  · have hm := sub_eq_zero.mpr (congrArg Additive.ofMul (psiScalar_monoidal (⇑ω)
      ρ π.π π.one_fst π.one_snd π.one_thd π.one_fth hω sec q x y z))
    simp only [← Units.val_mul]; congr 1
    apply Additive.ofMul.injective; rw [← sub_eq_zero]
    refine addZero hm ?_
    simp only [g, ofMul_mul, ofMul_inv]; abel
  · simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Functor.map_comp,
      Category.assoc]
    slice_lhs 2 3 => rw [← whisker_exchange]
    slice_lhs 3 4 => rw [← whisker_exchange]
    slice_lhs 4 6 =>
      rw [Functor.LaxMonoidal.associativity (A.act g) U ((A.act x.1).obj V)
        ((A.act (x.1 * y.1)).obj W)]
    slice_lhs 3 4 => rw [associator_naturality_right]
    slice_lhs 2 3 => rw [associator_naturality_right]
    slice_lhs 1 2 => rw [associator_naturality_middle]
    simp only [Category.assoc]; congr 1
    slice_lhs 5 6 => rw [← Functor.LaxMonoidal.μ_natural_right]
    slice_lhs 6 7 => rw [← Functor.LaxMonoidal.μ_natural_right]
    slice_rhs 2 3 =>
      rw [← MonoidalCategory.whiskerLeft_comp, ← Functor.LaxMonoidal.μ_natural_right,
        MonoidalCategory.whiskerLeft_comp]
    have hten := swapActHom_tensor A (conj_mul_self g x.1) V ((A.act y.1).obj W)
    slice_rhs 3 5 =>
      rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, hten,
        tensorHom_def, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
        MonoidalCategory.whiskerLeft_comp]
    simp only [← Category.assoc]; congr 1
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]; congr 1
    slice_rhs 1 2 => rw [whisker_exchange]
    simp only [Category.assoc]; congr 1
    slice_lhs 2 3 => rw [← Functor.LaxMonoidal.μ_natural_right]
    simp only [← Category.assoc]; congr 1; congr 1
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    exact congrArg ((A.act g).obj ((A.act x.1).obj V) ◁ ·) (lemma33_w_coherence A g x.1 y.1 W)

omit [Group Q] in
private lemma lemma33_left_unit_c (A : MonoidalGroupAction k G C)
    (ω : NormalizedCochain₃ G kˣ) (sec : Q → G) (q : Q) (V : C) (x : G) :
    let g := sec q
    (λ_ ((A.act 1).obj ((A.act g).obj V))).hom ≫
        (eqToHom rfl ≫ A.oneIso.hom.app ((A.act g).obj V)) =
      (Functor.LaxMonoidal.ε (A.act g) ▷ (A.act 1).obj ((A.act g).obj V) ≫
        (A.act g).obj (𝟙_ C) ◁
          eqToHom (congrArg (fun t ↦ (A.act t).obj ((A.act g).obj V)) (conj_one_right g).symm)) ≫
        (((psiScalar (⇑ω) sec q 1 x : kˣ) : k) • muC A g 1 (𝟙_ C) V) ≫
        (A.act g).map ((λ_ ((A.act 1).obj V)).hom ≫ (eqToHom rfl ≫ A.oneIso.hom.app V)) := by
  intro g
  simp only [muC, eqToHom_refl, Category.id_comp, psiScalar_one_left,
    Units.val_one, one_smul, Functor.map_comp, Category.assoc]
  have hswap1 :
      eqToHom (congrArg (fun t ↦ (A.act t).obj ((A.act g).obj V)) (conj_one_right g).symm) ≫
        swapActHom A (conj_mul_self g 1) V =
      A.oneIso.hom.app ((A.act g).obj V) ≫ (A.act g).map (A.oneIso.inv.app V) := by
    simp only [swapActHom]
    rw [← Category.assoc (eqToHom _), mulIso_hom_eqToHom_left' A (conj_one_right g).symm g V]
    simp only [Category.assoc]; rw [← A.left_unit g V, ← A.right_unit_inv g V]
    simp [Category.assoc]
  slice_rhs 2 3 =>
    rw [← MonoidalCategory.whiskerLeft_comp, hswap1, MonoidalCategory.whiskerLeft_comp]
  slice_rhs 1 2 => rw [← whisker_exchange]
  slice_rhs 3 4 => rw [Functor.LaxMonoidal.μ_natural_right]
  slice_rhs 4 6 =>
    rw [← Functor.map_comp, ← Functor.map_comp, leftUnitor_naturality_assoc, Iso.inv_hom_id_app]
  dsimp only [Functor.id_obj]
  rw [Category.comp_id]
  slice_rhs 2 4 => rw [← Functor.LaxMonoidal.left_unitality]
  rw [leftUnitor_naturality]

omit [Group Q] in
private lemma lemma33_right_unit_c (A : MonoidalGroupAction k G C)
    (ω : NormalizedCochain₃ G kˣ) (sec : Q → G) (q : Q) (V : C) (x : G) :
    let g := sec q
    ((A.act g).obj V ◁ Functor.OplaxMonoidal.η (A.act (conj g x))) ≫
        (ρ_ ((A.act g).obj V)).hom =
      ((A.act g).obj V ◁ (A.act (conj g x)).map (Functor.LaxMonoidal.ε (A.act g))) ≫
        (((psiScalar (⇑ω) sec q x 1 : kˣ) : k) • muC A g x V (𝟙_ C)) ≫
        (A.act g).map ((V ◁ Functor.OplaxMonoidal.η (A.act x)) ≫ (ρ_ V).hom) := by
  intro g
  simp only [muC, psiScalar_one_right, Units.val_one, one_smul,
    Functor.map_comp, Category.assoc]
  slice_rhs 3 4 => rw [← Functor.LaxMonoidal.μ_natural_right]
  have hunit :
      (A.act (conj g x)).map (Functor.LaxMonoidal.ε (A.act g)) ≫
        swapActHom A (conj_mul_self g x) (𝟙_ C) ≫
        (A.act g).map (Functor.OplaxMonoidal.η (A.act x)) =
      Functor.OplaxMonoidal.η (A.act (conj g x)) ≫ Functor.LaxMonoidal.ε (A.act g) := by
    rw [← cancel_epi (Functor.LaxMonoidal.ε (A.act (conj g x))),
      swapActHom_unit_assoc A (conj_mul_self g x), ← Functor.map_comp,
      Functor.Monoidal.ε_η, CategoryTheory.Functor.map_id, Category.comp_id,
      Functor.Monoidal.ε_η_assoc]
  slice_rhs 1 3 =>
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, hunit,
      MonoidalCategory.whiskerLeft_comp]
  slice_rhs 2 4 => rw [← Functor.LaxMonoidal.right_unitality]

end ActionHelpers

/-! ### 3. Stage 1: Endofunctor `q_*` and Strong Monoidal Autoequivalence -/

section Stage1

variable {k : Type w} [CommRing k] {Q : Type uQ} [Group Q] {G : Type uG} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The twisted crossed product category `C ⋊_{ω|_K} K` attached to a monoidal `G`-action `A`,
a group homomorphism `ρ : G →* Q`, and a normalized 3-cochain `ω` trivializing `ρ^* π`. -/
abbrev anomalousHomogCrossedProduct (A : MonoidalGroupAction k G C) (π : NormalizedFourCocycle Q k)
    (ρ : G →* Q) (ω : NormalizedCochain₃ G kˣ)
    (hω : ∀ x y z w : G, coboundary₃ ω x y z w = π.π (ρ x) (ρ y) (ρ z) (ρ w)) :=
  HomogeneousCrossedProduct (A.restrict ρ.ker.subtype)
    (ω.restrictKerThreeCocycle ρ π.π π.one_fst π.one_snd π.one_thd π.one_fth hω)

/-- The `k`-linear endofunctor `g_*` induced on a twisted crossed product category by `g : G`. -/
@[expose]
def actCrossedFunctor (A : MonoidalGroupAction k G C) {ρ : G →* Q}
    (ωK : NormalizedThreeCocycle ρ.ker k) (g : G) :
    HomogeneousCrossedProduct (A.restrict ρ.ker.subtype) ωK ⥤
      HomogeneousCrossedProduct (A.restrict ρ.ker.subtype) ωK where
  obj X := ⟨(A.act g).obj X.obj, ⟨conj g X.deg.1, conj_mem_ker ρ g X.deg.2⟩⟩
  map {X Y} f := ⟨fun h ↦ (A.act g).map (f.toFun
    (Subtype.ext (mul_left_cancel ((conj_mul_self g X.deg.1).symm.trans
      ((congrArg (fun u : ρ.ker ↦ u.1 * g) h).trans (conj_mul_self g Y.deg.1))))))⟩
  map_id X := HomogeneousCrossedProduct.hom_ext fun _ ↦
    CategoryTheory.Functor.map_id (A.act g) X.obj
  map_comp {X Y Z} f₁ f₂ := by
    apply HomogeneousCrossedProduct.Hom.ext; funext h
    by_cases hxy : X.deg = Y.deg
    · have hxy' :
          (⟨conj g X.deg.1, conj_mem_ker ρ g X.deg.2⟩ : ρ.ker) =
          ⟨conj g Y.deg.1, conj_mem_ker ρ g Y.deg.2⟩ := by rw [hxy]
      rw [HomogeneousCrossedProduct.comp_toFun_eq _ _ hxy' h]; dsimp only
      rw [HomogeneousCrossedProduct.comp_toFun_eq f₁ f₂ hxy (conj_sub_injective ρ g h),
        Functor.map_comp]
    · have hxy' :
          (⟨(A.act g).obj X.obj, ⟨conj g X.deg.1, conj_mem_ker ρ g X.deg.2⟩⟩ :
            HomogeneousCrossedProduct (A.restrict ρ.ker.subtype) ωK).deg ≠
          (⟨(A.act g).obj Y.obj, ⟨conj g Y.deg.1, conj_mem_ker ρ g Y.deg.2⟩⟩ :
            HomogeneousCrossedProduct (A.restrict ρ.ker.subtype) ωK).deg :=
        fun heq ↦ hxy (conj_sub_injective ρ g heq)
      have hf₁ : f₁ = 0 := HomogeneousCrossedProduct.hom_eq_zero_of_deg_ne hxy f₁
      let m₁ :
          (⟨(A.act g).obj X.obj, ⟨conj g X.deg.1, conj_mem_ker ρ g X.deg.2⟩⟩ :
            HomogeneousCrossedProduct (A.restrict ρ.ker.subtype) ωK) ⟶
          ⟨(A.act g).obj Y.obj, ⟨conj g Y.deg.1, conj_mem_ker ρ g Y.deg.2⟩⟩ :=
        ⟨fun h' ↦ (A.act g).map (f₁.toFun (conj_sub_injective ρ g h'))⟩
      have hm₁ : m₁ = 0 := HomogeneousCrossedProduct.hom_eq_zero_of_deg_ne hxy' m₁
      change (A.act g).map ((f₁ ≫ f₂).toFun _) = (m₁ ≫ _).toFun h
      rw [hf₁, hm₁, Limits.zero_comp, Limits.zero_comp, HomogeneousCrossedProduct.zero_toFun,
        Functor.map_zero, HomogeneousCrossedProduct.zero_toFun]

/-- `actCrossedFunctor` is additive. -/
instance instAdditiveActCrossedFunctor (A : MonoidalGroupAction k G C) {ρ : G →* Q}
    (ωK : NormalizedThreeCocycle ρ.ker k) (g : G) : (actCrossedFunctor A ωK g).Additive where
  map_add {_ _} f₁ f₂ := HomogeneousCrossedProduct.hom_ext fun _ ↦ by
    change (A.act g).map ((f₁ + f₂).toFun _) =
      (A.act g).map (f₁.toFun _) + (A.act g).map (f₂.toFun _)
    rw [HomogeneousCrossedProduct.add_toFun, Functor.map_add]

/-- `actCrossedFunctor` is `k`-linear. -/
instance instLinearActCrossedFunctor (A : MonoidalGroupAction k G C) {ρ : G →* Q}
    (ωK : NormalizedThreeCocycle ρ.ker k) (g : G) : (actCrossedFunctor A ωK g).Linear k where
  map_smul {_ _} f r := HomogeneousCrossedProduct.hom_ext fun _ ↦ by
    change (A.act g).map ((r • f).toFun _) = r • (A.act g).map (f.toFun _)
    rw [HomogeneousCrossedProduct.smul_toFun, Functor.map_smul]

/-- The categorical autoequivalence on a twisted crossed product category induced by `g : G`. -/
@[expose]
def actCrossedEquiv (A : MonoidalGroupAction k G C) {ρ : G →* Q}
    (ωK : NormalizedThreeCocycle ρ.ker k) (g : G) :
    HomogeneousCrossedProduct (A.restrict ρ.ker.subtype) ωK ≌
      HomogeneousCrossedProduct (A.restrict ρ.ker.subtype) ωK where
  functor := actCrossedFunctor A ωK g
  inverse := actCrossedFunctor A ωK g⁻¹
  unitIso := NatIso.ofComponents
    (F := 𝟭 (HomogeneousCrossedProduct (A.restrict ρ.ker.subtype) ωK))
    (G := actCrossedFunctor A ωK g ⋙ actCrossedFunctor A ωK g⁻¹)
    (fun X ↦
      { hom := ⟨fun _ ↦ (A.actEquiv g).unitIso.hom.app X.obj⟩
        inv := ⟨fun _ ↦ (A.actEquiv g).unitIso.inv.app X.obj⟩
        hom_inv_id := HomogeneousCrossedProduct.hom_ext fun _ ↦ by
          rw [HomogeneousCrossedProduct.comp_toFun_eq _ _ (conj_sub_inv_left ρ g X.deg).symm,
            HomogeneousCrossedProduct.id_toFun]
          exact (A.actEquiv g).unitIso.hom_inv_id_app X.obj
        inv_hom_id := HomogeneousCrossedProduct.hom_ext fun _ ↦ by
          rw [HomogeneousCrossedProduct.comp_toFun_eq _ _ (conj_sub_inv_left ρ g X.deg),
            HomogeneousCrossedProduct.id_toFun]
          exact (A.actEquiv g).unitIso.inv_hom_id_app X.obj })
    (fun {X Y} f ↦ HomogeneousCrossedProduct.hom_ext fun h ↦ by
      have hxy : X.deg = Y.deg := h.trans (conj_sub_inv_left ρ g Y.deg)
      rw [HomogeneousCrossedProduct.comp_toFun_eq _ _ hxy h,
        HomogeneousCrossedProduct.comp_toFun_eq _ _ (conj_sub_inv_left ρ g X.deg).symm h]
      exact (A.actEquiv g).unitIso.hom.naturality (f.toFun hxy))
  counitIso := NatIso.ofComponents
    (F := actCrossedFunctor A ωK g⁻¹ ⋙ actCrossedFunctor A ωK g)
    (G := 𝟭 (HomogeneousCrossedProduct (A.restrict ρ.ker.subtype) ωK))
    (fun X ↦
      { hom := ⟨fun _ ↦ (A.actEquiv g).counitIso.hom.app X.obj⟩
        inv := ⟨fun _ ↦ (A.actEquiv g).counitIso.inv.app X.obj⟩
        hom_inv_id := HomogeneousCrossedProduct.hom_ext fun _ ↦ by
          rw [HomogeneousCrossedProduct.comp_toFun_eq _ _ (conj_sub_inv_right ρ g X.deg),
            HomogeneousCrossedProduct.id_toFun]
          exact (A.actEquiv g).counitIso.hom_inv_id_app X.obj
        inv_hom_id := HomogeneousCrossedProduct.hom_ext fun _ ↦ by
          rw [HomogeneousCrossedProduct.comp_toFun_eq _ _ (conj_sub_inv_right ρ g X.deg).symm,
            HomogeneousCrossedProduct.id_toFun]
          exact (A.actEquiv g).counitIso.inv_hom_id_app X.obj })
    (fun {X Y} f ↦ HomogeneousCrossedProduct.hom_ext fun h ↦ by
      have hxy : X.deg = Y.deg := (conj_sub_inv_right ρ g X.deg).symm.trans h
      have h1 :
          ((actCrossedFunctor A ωK g⁻¹ ⋙ actCrossedFunctor A ωK g).obj X).deg =
            ((actCrossedFunctor A ωK g⁻¹ ⋙ actCrossedFunctor A ωK g).obj Y).deg := by
        dsimp only [Functor.comp_obj, actCrossedFunctor]
        rw [conj_sub_inv_right, conj_sub_inv_right, hxy]
      rw [HomogeneousCrossedProduct.comp_toFun_eq _ _ h1 h,
        HomogeneousCrossedProduct.comp_toFun_eq _ _ (conj_sub_inv_right ρ g X.deg) h]
      exact (A.actEquiv g).counitIso.hom.naturality (f.toFun hxy))
  functor_unitIso_comp X := HomogeneousCrossedProduct.hom_ext fun h ↦ by
    have h1 :
        ((actCrossedFunctor A ωK g).obj X).deg =
          ((actCrossedFunctor A ωK g).obj
            ((actCrossedFunctor A ωK g⁻¹).obj ((actCrossedFunctor A ωK g).obj X))).deg :=
      Subtype.ext (congrArg (conj g) (conj_inv_cancel_left g X.deg.1).symm)
    rw [HomogeneousCrossedProduct.comp_toFun_eq _ _ h1 h, HomogeneousCrossedProduct.id_toFun]
    exact (A.actEquiv g).functor_unitIso_comp X.obj

section Stage1Public

variable (A : MonoidalGroupAction k G C) (π : NormalizedFourCocycle Q k)
  (ρ : G →* Q) (ω : NormalizedCochain₃ G kˣ)
  (hω : ∀ x y z w : G, coboundary₃ ω x y z w = π.π (ρ x) (ρ y) (ρ z) (ρ w))
  (sec : Q → G)

local notation "CrossedCat" => anomalousHomogCrossedProduct A π ρ ω hω

/-- The `k`-linear endofunctor `q_*` induced on `anomalousHomogCrossedProduct A π ρ ω hω`
by a section `sec : Q → G` at `q : Q`. -/
@[expose]
def anomalousFunctor (q : Q) : CrossedCat ⥤ CrossedCat :=
  actCrossedFunctor A
    (ω.restrictKerThreeCocycle ρ π.π π.one_fst π.one_snd π.one_thd π.one_fth hω) (sec q)

/-- Underlying object in `C` of `(anomalousFunctor ... q).obj X`. -/
@[simp]
theorem anomalousFunctor_obj_obj (q : Q) (X : CrossedCat) :
    ((anomalousFunctor A π ρ ω hω sec q).obj X).obj = (A.act (sec q)).obj X.obj := rfl

/-- Underlying group degree in `G` of `(anomalousFunctor ... q).obj X`. -/
@[simp]
theorem anomalousFunctor_obj_deg_coe (q : Q) (X : CrossedCat) :
    (((anomalousFunctor A π ρ ω hω sec q).obj X).deg : G) = conj (sec q) X.deg.1 := rfl

/-- Underlying morphism in `C` of `(anomalousFunctor ... q).map f` on matching degrees. -/
theorem anomalousFunctor_map_toFun (q : Q) {X Y : CrossedCat} (f : X ⟶ Y) (hxy : X.deg = Y.deg)
    (h : ((anomalousFunctor A π ρ ω hω sec q).obj X).deg =
      ((anomalousFunctor A π ρ ω hω sec q).obj Y).deg) :
    ((anomalousFunctor A π ρ ω hω sec q).map f).toFun h =
      (A.act (sec q)).map (f.toFun hxy) := rfl

/-- `anomalousFunctor` is an additive functor. -/
instance instAdditiveAnomalousFunctor (q : Q) : (anomalousFunctor A π ρ ω hω sec q).Additive :=
  instAdditiveActCrossedFunctor A _ (sec q)

/-- `anomalousFunctor` is a `k`-linear functor. -/
instance instLinearAnomalousFunctor (q : Q) : (anomalousFunctor A π ρ ω hω sec q).Linear k :=
  instLinearActCrossedFunctor A _ (sec q)

/-- The categorical autoequivalence on the twisted crossed product induced by `sec q`, with weak
inverse given by `(sec q)⁻¹`. -/
@[expose]
def anomalousEquiv (q : Q) : CrossedCat ≌ CrossedCat :=
  actCrossedEquiv A
    (ω.restrictKerThreeCocycle ρ π.π π.one_fst π.one_snd π.one_thd π.one_fth hω) (sec q)

/-- The forward functor of `anomalousEquiv` is `anomalousFunctor`. -/
@[simp]
theorem anomalousEquiv_functor (q : Q) :
    (anomalousEquiv A π ρ ω hω sec q).functor = anomalousFunctor A π ρ ω hω sec q := rfl

/-- `anomalousFunctor` is an equivalence of categories. -/
instance instIsEquivalenceAnomalousFunctor (q : Q) :
    (anomalousFunctor A π ρ ω hω sec q).IsEquivalence :=
  (anomalousEquiv A π ρ ω hω sec q).isEquivalence_functor

/-- Unit isomorphism `𝟙_ ≅ q_* (𝟙_)` for the strong monoidal structure on `anomalousFunctor`. -/
def anomalousEpsIso (q : Q) :
    (𝟙_ CrossedCat) ≅ (anomalousFunctor A π ρ ω hω sec q).obj (𝟙_ CrossedCat) where
  hom := ⟨fun _ ↦ Functor.LaxMonoidal.ε (A.act (sec q))⟩
  inv := ⟨fun _ ↦ Functor.OplaxMonoidal.η (A.act (sec q))⟩
  hom_inv_id := HomogeneousCrossedProduct.hom_ext fun h ↦ by
    have hd : (𝟙_ CrossedCat).deg = ((anomalousFunctor A π ρ ω hω sec q).obj (𝟙_ CrossedCat)).deg :=
      (conj_sub_one ρ (sec q)).symm
    exact (HomogeneousCrossedProduct.comp_toFun_eq _ _ hd h).trans (Functor.Monoidal.ε_η (A.act _))
  inv_hom_id := HomogeneousCrossedProduct.hom_ext fun h ↦ by
    have hd : ((anomalousFunctor A π ρ ω hω sec q).obj (𝟙_ CrossedCat)).deg = (𝟙_ CrossedCat).deg :=
      conj_sub_one ρ (sec q)
    exact (HomogeneousCrossedProduct.comp_toFun_eq _ _ hd h).trans (Functor.Monoidal.η_ε (A.act _))

/-- Underlying morphism in `C` of `(anomalousEpsIso ... q).hom`. -/
theorem anomalousEpsIso_hom_toFun (q : Q)
    (h : (𝟙_ CrossedCat).deg = ((anomalousFunctor A π ρ ω hω sec q).obj (𝟙_ CrossedCat)).deg) :
    (anomalousEpsIso A π ρ ω hω sec q).hom.toFun h =
      Functor.LaxMonoidal.ε (A.act (sec q)) := by rfl

/-- Underlying morphism in `C` of `(anomalousEpsIso ... q).inv`. -/
theorem anomalousEpsIso_inv_toFun (q : Q)
    (h : ((anomalousFunctor A π ρ ω hω sec q).obj (𝟙_ CrossedCat)).deg = (𝟙_ CrossedCat).deg) :
    (anomalousEpsIso A π ρ ω hω sec q).inv.toFun h =
      Functor.OplaxMonoidal.η (A.act (sec q)) := by rfl

/-- Tensorator isomorphism `q_* X ⊗ q_* Y ≅ q_* (X ⊗ Y)` twisted by `psiScalar`. -/
def anomalousMuIso (q : Q) (X Y : CrossedCat) :
    (anomalousFunctor A π ρ ω hω sec q).obj X ⊗ (anomalousFunctor A π ρ ω hω sec q).obj Y ≅
      (anomalousFunctor A π ρ ω hω sec q).obj (X ⊗ Y) where
  hom := ⟨fun _ ↦ ((psiScalar (⇑ω) sec q X.deg.1 Y.deg.1 : kˣ) : k) •
    muC A (sec q) X.deg.1 X.obj Y.obj⟩
  inv := ⟨fun _ ↦ (((psiScalar (⇑ω) sec q X.deg.1 Y.deg.1)⁻¹ : kˣ) : k) •
    deltaC A (sec q) X.deg.1 X.obj Y.obj⟩
  hom_inv_id := HomogeneousCrossedProduct.hom_ext fun h ↦ by
    have hd : ((anomalousFunctor A π ρ ω hω sec q).obj X ⊗
        (anomalousFunctor A π ρ ω hω sec q).obj Y).deg =
      ((anomalousFunctor A π ρ ω hω sec q).obj (X ⊗ Y)).deg :=
      (conj_sub_mul ρ (sec q) X.deg Y.deg).symm
    refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hd h).trans ?_
    dsimp only [anomalousFunctor, actCrossedFunctor, Functor.comp_obj,
      HomogeneousCrossedProduct.tensorObj_obj, MonoidalGroupAction.restrict_act,
      Subgroup.coe_subtype]
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_smul]
    exact anomalousMu_delta_c A (sec q) X.deg.1 X.obj Y.obj
  inv_hom_id := HomogeneousCrossedProduct.hom_ext fun h ↦ by
    have hd : ((anomalousFunctor A π ρ ω hω sec q).obj (X ⊗ Y)).deg =
        ((anomalousFunctor A π ρ ω hω sec q).obj X ⊗
          (anomalousFunctor A π ρ ω hω sec q).obj Y).deg :=
      conj_sub_mul ρ (sec q) X.deg Y.deg
    refine (HomogeneousCrossedProduct.comp_toFun_eq _ _ hd h).trans ?_
    dsimp only [anomalousFunctor, actCrossedFunctor, Functor.comp_obj,
      HomogeneousCrossedProduct.tensorObj_obj, MonoidalGroupAction.restrict_act,
      Subgroup.coe_subtype]
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_smul]
    exact anomalousDelta_mu_c A (sec q) X.deg.1 X.obj Y.obj

/-- Underlying morphism in `C` of `(anomalousMuIso ... q X Y).hom`. -/
theorem anomalousMuIso_hom_toFun (q : Q) (X Y : CrossedCat)
    (h : ((anomalousFunctor A π ρ ω hω sec q).obj X ⊗
        (anomalousFunctor A π ρ ω hω sec q).obj Y).deg =
      ((anomalousFunctor A π ρ ω hω sec q).obj (X ⊗ Y)).deg) :
    (anomalousMuIso A π ρ ω hω sec q X Y).hom.toFun h =
      ((psiScalar (⇑ω) sec q X.deg.1 Y.deg.1 : kˣ) : k) •
        muC A (sec q) X.deg.1 X.obj Y.obj := by rfl

/-- Underlying morphism in `C` of `(anomalousMuIso ... q X Y).inv`. -/
theorem anomalousMuIso_inv_toFun (q : Q) (X Y : CrossedCat)
    (h : ((anomalousFunctor A π ρ ω hω sec q).obj (X ⊗ Y)).deg =
      ((anomalousFunctor A π ρ ω hω sec q).obj X ⊗
        (anomalousFunctor A π ρ ω hω sec q).obj Y).deg) :
    (anomalousMuIso A π ρ ω hω sec q X Y).inv.toFun h =
      (((psiScalar (⇑ω) sec q X.deg.1 Y.deg.1)⁻¹ : kˣ) : k) •
        deltaC A (sec q) X.deg.1 X.obj Y.obj := by rfl

/-- Strong monoidal structure on `anomalousFunctor` with tensorator twisted by `psiScalar`. -/
instance instMonoidalAnomalousFunctor (q : Q) : (anomalousFunctor A π ρ ω hω sec q).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := anomalousEpsIso A π ρ ω hω sec q
      μIso := anomalousMuIso A π ρ ω hω sec q
      μIso_hom_natural_left := fun {X Y} f Z ↦ by
        let F := anomalousFunctor A π ρ ω hω sec q
        refine HomogeneousCrossedProduct.hom_ext fun h ↦ ?_
        have hxy : X.deg = Y.deg := mul_right_cancel
          (conj_sub_injective ρ (sec q) ((conj_sub_mul ρ (sec q) X.deg Z.deg).trans h))
        rcases X with ⟨U, x⟩; rcases Y with ⟨V, y⟩; rcases Z with ⟨W, z⟩
        dsimp at hxy; subst hxy
        have h1 : (F.obj ⟨U, x⟩ ⊗ F.obj ⟨W, z⟩).deg = (F.obj ⟨V, x⟩ ⊗ F.obj ⟨W, z⟩).deg := rfl
        have h2 : (F.obj ⟨U, x⟩ ⊗ F.obj ⟨W, z⟩).deg = (F.obj (⟨U, x⟩ ⊗ ⟨W, z⟩)).deg :=
          (conj_sub_mul ρ (sec q) x z).symm
        rw [HomogeneousCrossedProduct.comp_toFun_eq _ _ h1 h,
          HomogeneousCrossedProduct.comp_toFun_eq _ _ h2 h,
          HomogeneousCrossedProduct.whiskerRight_toFun,
          anomalousMuIso_hom_toFun, anomalousMuIso_hom_toFun,
          anomalousFunctor_map_toFun A π ρ ω hω sec q f rfl,
          anomalousFunctor_map_toFun A π ρ ω hω sec q (f ▷ ⟨W, z⟩) rfl,
          HomogeneousCrossedProduct.whiskerRight_toFun]
        exact lemma33_nat_left_c A (psiScalar (⇑ω) sec q x.1 z.1 : kˣ) (sec q) x.1 (f.toFun rfl) W
      μIso_hom_natural_right := fun {Y Z} X f ↦ by
        let F := anomalousFunctor A π ρ ω hω sec q
        refine HomogeneousCrossedProduct.hom_ext fun h ↦ ?_
        have hyz : Y.deg = Z.deg := mul_left_cancel
          (conj_sub_injective ρ (sec q) ((conj_sub_mul ρ (sec q) X.deg Y.deg).trans h))
        rcases X with ⟨U, x⟩; rcases Y with ⟨V, y⟩; rcases Z with ⟨W, z⟩
        dsimp at hyz; subst hyz
        have h1 : (F.obj ⟨U, x⟩ ⊗ F.obj ⟨V, y⟩).deg = (F.obj ⟨U, x⟩ ⊗ F.obj ⟨W, y⟩).deg := rfl
        have h2 : (F.obj ⟨U, x⟩ ⊗ F.obj ⟨V, y⟩).deg = (F.obj (⟨U, x⟩ ⊗ ⟨V, y⟩)).deg :=
          (conj_sub_mul ρ (sec q) x y).symm
        rw [HomogeneousCrossedProduct.comp_toFun_eq _ _ h1 h,
          HomogeneousCrossedProduct.comp_toFun_eq _ _ h2 h,
          HomogeneousCrossedProduct.whiskerLeft_toFun,
          anomalousMuIso_hom_toFun, anomalousMuIso_hom_toFun,
          anomalousFunctor_map_toFun A π ρ ω hω sec q f rfl,
          anomalousFunctor_map_toFun A π ρ ω hω sec q (⟨U, x⟩ ◁ f) rfl,
          HomogeneousCrossedProduct.whiskerLeft_toFun]
        exact lemma33_nat_right_c A (psiScalar (⇑ω) sec q x.1 y.1 : kˣ) (sec q) x.1 U (f.toFun rfl)
      associativity := fun ⟨U, x⟩ ⟨V, y⟩ ⟨W, z⟩ ↦ by
        let F := anomalousFunctor A π ρ ω hω sec q
        refine HomogeneousCrossedProduct.hom_ext fun h ↦ ?_
        have hL1 : ((F.obj ⟨U, x⟩ ⊗ F.obj ⟨V, y⟩) ⊗ F.obj ⟨W, z⟩).deg =
            (F.obj (⟨U, x⟩ ⊗ ⟨V, y⟩) ⊗ F.obj ⟨W, z⟩).deg :=
          congrArg (· * (F.obj ⟨W, z⟩).deg) (conj_sub_mul ρ (sec q) x y).symm
        have hL2 : (F.obj (⟨U, x⟩ ⊗ ⟨V, y⟩) ⊗ F.obj ⟨W, z⟩).deg =
            (F.obj ((⟨U, x⟩ ⊗ ⟨V, y⟩) ⊗ ⟨W, z⟩)).deg :=
          (conj_sub_mul ρ (sec q) (x * y) z).symm
        have hR1 : ((F.obj ⟨U, x⟩ ⊗ F.obj ⟨V, y⟩) ⊗ F.obj ⟨W, z⟩).deg =
            (F.obj ⟨U, x⟩ ⊗ (F.obj ⟨V, y⟩ ⊗ F.obj ⟨W, z⟩)).deg :=
          mul_assoc (F.obj ⟨U, x⟩).deg (F.obj ⟨V, y⟩).deg (F.obj ⟨W, z⟩).deg
        have hR2 : (F.obj ⟨U, x⟩ ⊗ (F.obj ⟨V, y⟩ ⊗ F.obj ⟨W, z⟩)).deg =
            (F.obj ⟨U, x⟩ ⊗ F.obj (⟨V, y⟩ ⊗ ⟨W, z⟩)).deg :=
          congrArg ((F.obj ⟨U, x⟩).deg * ·) (conj_sub_mul ρ (sec q) y z).symm
        rw [HomogeneousCrossedProduct.comp_toFun_eq _ _ hL1 h,
          HomogeneousCrossedProduct.comp_toFun_eq _ _ hL2 _,
          HomogeneousCrossedProduct.comp_toFun_eq _ _ hR1 h,
          HomogeneousCrossedProduct.comp_toFun_eq _ _ hR2 _,
          HomogeneousCrossedProduct.whiskerRight_toFun, HomogeneousCrossedProduct.whiskerLeft_toFun,
          anomalousMuIso_hom_toFun, anomalousMuIso_hom_toFun,
          anomalousMuIso_hom_toFun, anomalousMuIso_hom_toFun,
          anomalousFunctor_map_toFun A π ρ ω hω sec q (α_ ⟨U, x⟩ ⟨V, y⟩ ⟨W, z⟩).hom
            (mul_assoc x y z),
          HomogeneousCrossedProduct.associator_hom_toFun,
          HomogeneousCrossedProduct.associator_hom_toFun,
          NormalizedCochain₃.restrictKerThreeCocycle_ω,
          NormalizedCochain₃.restrictKerThreeCocycle_ω]
        exact lemma33_assoc_c A π ρ ω hω sec q x y z U V W
      left_unitality := fun ⟨V, x⟩ ↦ by
        let F := anomalousFunctor A π ρ ω hω sec q
        refine HomogeneousCrossedProduct.hom_ext fun h ↦ ?_
        have h1 : (𝟙_ CrossedCat ⊗ F.obj ⟨V, x⟩).deg =
            (F.obj (𝟙_ CrossedCat) ⊗ F.obj ⟨V, x⟩).deg :=
          congrArg (· * (F.obj ⟨V, x⟩).deg) (conj_sub_one ρ (sec q)).symm
        have h2 : (F.obj (𝟙_ CrossedCat) ⊗ F.obj ⟨V, x⟩).deg =
            (F.obj (𝟙_ CrossedCat ⊗ ⟨V, x⟩)).deg := (conj_sub_mul ρ (sec q) 1 x).symm
        rw [HomogeneousCrossedProduct.comp_toFun_eq _ _ h1 h,
          HomogeneousCrossedProduct.comp_toFun_eq _ _ h2 _,
          HomogeneousCrossedProduct.whiskerRight_toFun,
          anomalousEpsIso_hom_toFun, anomalousMuIso_hom_toFun,
          anomalousFunctor_map_toFun A π ρ ω hω sec q (λ_ ⟨V, x⟩).hom (one_mul x),
          HomogeneousCrossedProduct.leftUnitor_hom_toFun,
          HomogeneousCrossedProduct.leftUnitor_hom_toFun]
        exact lemma33_left_unit_c A ω sec q V x.1
      right_unitality := fun ⟨V, x⟩ ↦ by
        let F := anomalousFunctor A π ρ ω hω sec q
        refine HomogeneousCrossedProduct.hom_ext fun h ↦ ?_
        have h1 : (F.obj ⟨V, x⟩ ⊗ 𝟙_ CrossedCat).deg =
            (F.obj ⟨V, x⟩ ⊗ F.obj (𝟙_ CrossedCat)).deg :=
          congrArg ((F.obj ⟨V, x⟩).deg * ·) (conj_sub_one ρ (sec q)).symm
        have h2 : (F.obj ⟨V, x⟩ ⊗ F.obj (𝟙_ CrossedCat)).deg =
            (F.obj (⟨V, x⟩ ⊗ 𝟙_ CrossedCat)).deg := (conj_sub_mul ρ (sec q) x 1).symm
        rw [HomogeneousCrossedProduct.comp_toFun_eq _ _ h1 h,
          HomogeneousCrossedProduct.comp_toFun_eq _ _ h2 _,
          HomogeneousCrossedProduct.whiskerLeft_toFun,
          anomalousEpsIso_hom_toFun, anomalousMuIso_hom_toFun,
          anomalousFunctor_map_toFun A π ρ ω hω sec q (ρ_ ⟨V, x⟩).hom (mul_one x),
          HomogeneousCrossedProduct.rightUnitor_hom_toFun,
          HomogeneousCrossedProduct.rightUnitor_hom_toFun]
        exact lemma33_right_unit_c A ω sec q V x.1 }

/-- Underlying morphism in `C` of `Functor.LaxMonoidal.ε (anomalousFunctor ... q)`. -/
@[simp]
theorem anomalousFunctor_ε_toFun (q : Q)
    (h : (𝟙_ CrossedCat).deg = ((anomalousFunctor A π ρ ω hω sec q).obj (𝟙_ CrossedCat)).deg) :
    (Functor.LaxMonoidal.ε (anomalousFunctor A π ρ ω hω sec q)).toFun h =
      Functor.LaxMonoidal.ε (A.act (sec q)) := by rfl

/-- Underlying morphism in `C` of `Functor.OplaxMonoidal.η (anomalousFunctor ... q)`. -/
@[simp]
theorem anomalousFunctor_η_toFun (q : Q)
    (h : ((anomalousFunctor A π ρ ω hω sec q).obj (𝟙_ CrossedCat)).deg = (𝟙_ CrossedCat).deg) :
    (Functor.OplaxMonoidal.η (anomalousFunctor A π ρ ω hω sec q)).toFun h =
      Functor.OplaxMonoidal.η (A.act (sec q)) := by rfl

/-- Underlying morphism in `C` of `Functor.LaxMonoidal.μ (anomalousFunctor ... q) X Y`. -/
@[simp]
theorem anomalousFunctor_μ_toFun (q : Q) (X Y : CrossedCat)
    (h : ((anomalousFunctor A π ρ ω hω sec q).obj X ⊗
        (anomalousFunctor A π ρ ω hω sec q).obj Y).deg =
      ((anomalousFunctor A π ρ ω hω sec q).obj (X ⊗ Y)).deg) :
    (Functor.LaxMonoidal.μ (anomalousFunctor A π ρ ω hω sec q) X Y).toFun h =
      (anomalousMuIso A π ρ ω hω sec q X Y).hom.toFun h := by rfl

/-- Underlying morphism in `C` of `Functor.OplaxMonoidal.δ (anomalousFunctor ... q) X Y`. -/
@[simp]
theorem anomalousFunctor_δ_toFun (q : Q) (X Y : CrossedCat)
    (h : ((anomalousFunctor A π ρ ω hω sec q).obj (X ⊗ Y)).deg =
      ((anomalousFunctor A π ρ ω hω sec q).obj X ⊗
        (anomalousFunctor A π ρ ω hω sec q).obj Y).deg) :
    (Functor.OplaxMonoidal.δ (anomalousFunctor A π ρ ω hω sec q) X Y).toFun h =
      (anomalousMuIso A π ρ ω hω sec q X Y).inv.toFun h := by rfl

/-- Bundled `k`-linear monoidal autoequivalence `q_*` of `anomalousHomogCrossedProduct A π ρ ω hω`
induced by `sec q` at `q : Q`. -/
@[expose]
def anomalousAutoequiv (q : Q) : LinearMonoidalAutoequiv k CrossedCat where
  equiv := anomalousEquiv A π ρ ω hω sec q
  additive := instAdditiveAnomalousFunctor A π ρ ω hω sec q
  linear := instLinearAnomalousFunctor A π ρ ω hω sec q
  monoidal := instMonoidalAnomalousFunctor A π ρ ω hω sec q

/-- The underlying functor of `anomalousAutoequiv` is `anomalousFunctor`. -/
@[simp]
theorem anomalousAutoequiv_functor (q : Q) :
    (anomalousAutoequiv A π ρ ω hω sec q).equiv.functor =
      anomalousFunctor A π ρ ω hω sec q := rfl

/-- Underlying morphism in `C` of `(anomalousAutoequiv ... q).equiv.functor.map f`. -/
theorem anomalousAutoequiv_map_toFun (q : Q) {X Y : CrossedCat} (f : X ⟶ Y) (hxy : X.deg = Y.deg)
    (h : ((anomalousAutoequiv A π ρ ω hω sec q).equiv.functor.obj X).deg =
      ((anomalousAutoequiv A π ρ ω hω sec q).equiv.functor.obj Y).deg) :
    ((anomalousAutoequiv A π ρ ω hω sec q).equiv.functor.map f).toFun h =
      (A.act (sec q)).map (f.toFun hxy) := rfl

/-- Underlying morphism in `C` of `LaxMonoidal.ε` on `anomalousAutoequiv`. -/
theorem anomalousAutoequiv_ε_toFun (q : Q)
    (h : (𝟙_ CrossedCat).deg =
      ((anomalousAutoequiv A π ρ ω hω sec q).equiv.functor.obj (𝟙_ CrossedCat)).deg) :
    (Functor.LaxMonoidal.ε (anomalousAutoequiv A π ρ ω hω sec q).equiv.functor).toFun h =
      Functor.LaxMonoidal.ε (A.act (sec q)) := by rfl

/-- Underlying morphism in `C` of `OplaxMonoidal.η` on `anomalousAutoequiv`. -/
theorem anomalousAutoequiv_η_toFun (q : Q)
    (h : ((anomalousAutoequiv A π ρ ω hω sec q).equiv.functor.obj (𝟙_ CrossedCat)).deg =
      (𝟙_ CrossedCat).deg) :
    (Functor.OplaxMonoidal.η (anomalousAutoequiv A π ρ ω hω sec q).equiv.functor).toFun h =
      Functor.OplaxMonoidal.η (A.act (sec q)) := by rfl

/-- Underlying morphism in `C` of `LaxMonoidal.μ` on `anomalousAutoequiv`. -/
theorem anomalousAutoequiv_μ_toFun (q : Q) (X Y : CrossedCat)
    (h : ((anomalousAutoequiv A π ρ ω hω sec q).equiv.functor.obj X ⊗
        (anomalousAutoequiv A π ρ ω hω sec q).equiv.functor.obj Y).deg =
      ((anomalousAutoequiv A π ρ ω hω sec q).equiv.functor.obj (X ⊗ Y)).deg) :
    (Functor.LaxMonoidal.μ (anomalousAutoequiv A π ρ ω hω sec q).equiv.functor X Y).toFun h =
      ((psiScalar (⇑ω) sec q X.deg.1 Y.deg.1 : kˣ) : k) •
        muC A (sec q) X.deg.1 X.obj Y.obj := by rfl

/-- Underlying morphism in `C` of `OplaxMonoidal.δ` on `anomalousAutoequiv`. -/
theorem anomalousAutoequiv_δ_toFun (q : Q) (X Y : CrossedCat)
    (h : ((anomalousAutoequiv A π ρ ω hω sec q).equiv.functor.obj (X ⊗ Y)).deg =
      ((anomalousAutoequiv A π ρ ω hω sec q).equiv.functor.obj X ⊗
        (anomalousAutoequiv A π ρ ω hω sec q).equiv.functor.obj Y).deg) :
    (Functor.OplaxMonoidal.δ (anomalousAutoequiv A π ρ ω hω sec q).equiv.functor X Y).toFun h =
      (((psiScalar (⇑ω) sec q X.deg.1 Y.deg.1)⁻¹ : kˣ) : k) •
        deltaC A (sec q) X.deg.1 X.obj Y.obj := by rfl

end Stage1Public

end Stage1

end Papers.arxiv_2505_01826
