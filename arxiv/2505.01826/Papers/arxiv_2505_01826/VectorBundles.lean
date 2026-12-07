module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Noah Lanier, "Anomalous Actions of Groups on Tensor Categories", arXiv:2505.01826v2 (2025),
https://arxiv.org/abs/2505.01826. Original paper copyright (c) 2025 Noah Lanier, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.CategoryTheory.Monoidal.CrossedProduct
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import TauCeti.Topology.VectorBundle.FiniteRank.Monoidal
public import TauCeti.Topology.VectorBundle.FiniteRank.Pullback

/-!
# Topological Vector-Bundle Monoidal Group Actions

Formalizes the free-group action on the category of finite-rank topological vector bundles over a
topological space `X` from Noah Lanier, "Anomalous Actions of Groups on Tensor Categories"
(`arXiv:2505.01826v2`).

We work on the canonical symmetric monoidal preadditive category `TauCeti.FiniteRankBundleCore 𝕜 X`
of constant finite-rank topological vector bundles presented by point-indexed coordinate cores over
any nontrivially normed field `𝕜` and any topological space `X`. We equip
`TauCeti.FiniteRankBundleCore 𝕜 X` with scoped `𝕜`-linear and monoidal `𝕜`-linear structures, equip
`TauCeti.FiniteRankBundleCore.pullbackFunctor f` with scoped `𝕜`-linear and strict strong monoidal
structures, and construct:

* `homeomorphMonoidalAction`: the `MonoidalGroupAction 𝕜 G (TauCeti.FiniteRankBundleCore 𝕜 X)`
  induced by a group homomorphism `φ : G →* (X ≃ₜ X)` via `g ↦ pullbackFunctor (φ g)⁻¹`.
* `freeGroupVectorBundleAction`: the specialization to `FreeGroup (Fin n)` via `FreeGroup.lift`
  for a family of homeomorphisms `f : Fin n → (X ≃ₜ X)`.
* `homeomorphMonoidalAction_nonempty_iso_iff` and `freeGroupVectorBundleAction_real_nontrivial`:
  faithfulness on endomorphisms of the trivial line bundle and a non-vacuity witness on `X = ℝ`
  with translation `x ↦ x + 1` and negation `x ↦ -x` showing that the induced `FreeGroup (Fin 2)`
  action is nontrivial and non-abelian even up to natural isomorphism of functors.

## Source correspondence
* `Anomalous_Actions_of_Groups_on_Tensor_Categories.tex`
  (`arXiv:2505.01826v2`): Example 4.1 (`\begin{exmp}` in Section 4.1).

## Formalization Notes
None.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open TauCeti TauCeti.FiniteRankBundleCore

namespace Papers.arxiv_2505_01826

universe u v w uG

/-! ### 1. Scoped `𝕜`-Linear and Monoidal `𝕜`-Linear Structure on `FiniteRankBundleCore` -/

section LinearStructure

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜]
variable {X : Type u} [TopologicalSpace X]
variable {Y : Type w} [TopologicalSpace Y]

/-- Pointwise scalar multiplication of coordinate bundle morphisms by `c : 𝕜`. -/
def smulBundleHom {A D : FiniteRankBundleCore 𝕜 X} (c : 𝕜) (a : A ⟶ D) : A ⟶ D where
  operator i j := c • a.operator i j
  compatible i i' j j' x hi hi' hj hj' v := by
    change D.core.coordChange j j' x (c • a.operator i j ⟨x, hi, hj⟩ v) =
      c • a.operator i' j' ⟨x, hi', hj'⟩ (A.core.coordChange i i' x v)
    rw [map_smul, a.compatible i i' j j' x hi hi' hj hj' v]

@[simp]
theorem operator_smulBundleHom {A D : FiniteRankBundleCore 𝕜 X} (c : 𝕜) (a : A ⟶ D) (i j : X) :
    (smulBundleHom c a).operator i j = c • a.operator i j := by rfl

@[simp]
theorem fiberMap_smulBundleHom {A D : FiniteRankBundleCore 𝕜 X} (c : 𝕜) (a : A ⟶ D) (x : X) :
    (smulBundleHom c a).fiberMap x = c • a.fiberMap x := by
  rw [VectorBundleCore.CoordinateHom.fiberMap_def, VectorBundleCore.CoordinateHom.fiberMap_def,
    operator_smulBundleHom]
  rfl

/-- Scoped `𝕜`-module structure on morphisms of `FiniteRankBundleCore 𝕜 X`. -/
scoped instance instModuleHomFiniteRankBundleCore {A D : FiniteRankBundleCore 𝕜 X} :
    Module 𝕜 (A ⟶ D) where
  smul := smulBundleHom
  one_smul a := hom_ext fun x ↦ by
    change (smulBundleHom (1 : 𝕜) a).fiberMap x = a.fiberMap x
    rw [fiberMap_smulBundleHom, one_smul]
  mul_smul r s a := hom_ext fun x ↦ by
    change (smulBundleHom (r * s) a).fiberMap x = (smulBundleHom r (smulBundleHom s a)).fiberMap x
    rw [fiberMap_smulBundleHom, fiberMap_smulBundleHom, fiberMap_smulBundleHom, mul_smul]
  smul_zero r := hom_ext fun x ↦ by
    change (smulBundleHom r (0 : A ⟶ D)).fiberMap x = (0 : A ⟶ D).fiberMap x
    rw [fiberMap_smulBundleHom, VectorBundleCore.CoordinateHom.fiberMap_zero, smul_zero]
  smul_add r a b := hom_ext fun x ↦ by
    change (smulBundleHom r (a + b)).fiberMap x = (smulBundleHom r a + smulBundleHom r b).fiberMap x
    rw [fiberMap_smulBundleHom, fiberMap_add, fiberMap_add, fiberMap_smulBundleHom,
      fiberMap_smulBundleHom, smul_add]
  add_smul r s a := hom_ext fun x ↦ by
    change (smulBundleHom (r + s) a).fiberMap x = (smulBundleHom r a + smulBundleHom s a).fiberMap x
    rw [fiberMap_smulBundleHom, fiberMap_add, fiberMap_smulBundleHom, fiberMap_smulBundleHom,
      add_smul]
  zero_smul a := hom_ext fun x ↦ by
    change (smulBundleHom (0 : 𝕜) a).fiberMap x = (0 : A ⟶ D).fiberMap x
    rw [fiberMap_smulBundleHom, VectorBundleCore.CoordinateHom.fiberMap_zero, zero_smul]

@[scoped simp]
theorem fiberMap_smul {A D : FiniteRankBundleCore 𝕜 X} (c : 𝕜) (a : A ⟶ D) (x : X) :
    (c • a).fiberMap x = c • a.fiberMap x :=
  fiberMap_smulBundleHom c a x

/-- Scoped `𝕜`-linear category structure on `FiniteRankBundleCore 𝕜 X`. -/
scoped instance instLinearFiniteRankBundleCore : Linear 𝕜 (FiniteRankBundleCore 𝕜 X) where
  homModule _ _ := instModuleHomFiniteRankBundleCore
  smul_comp _ _ _ r a b := hom_ext fun x ↦ by
    rw [fiberMap_comp, fiberMap_smul, fiberMap_smul, fiberMap_comp, ContinuousLinearMap.comp_smul]
  comp_smul _ _ _ a r b := hom_ext fun x ↦ by
    rw [fiberMap_comp, fiberMap_smul, fiberMap_smul, fiberMap_comp, ContinuousLinearMap.smul_comp]

/-- Scoped monoidal `𝕜`-linear structure on `FiniteRankBundleCore 𝕜 X`. -/
scoped instance instMonoidalLinearFiniteRankBundleCore :
    MonoidalLinear 𝕜 (FiniteRankBundleCore 𝕜 X) where
  whiskerLeft_smul A _ _ r a := hom_ext fun x ↦ by
    rw [fiberMap_whiskerLeft, fiberMap_smul, fiberMap_smul, fiberMap_whiskerLeft,
      ContinuousLinearMap.kronecker_smul]
    rfl
  smul_whiskerRight r _ _ a D := hom_ext fun x ↦ by
    rw [fiberMap_whiskerRight, fiberMap_smul, fiberMap_smul, fiberMap_whiskerRight,
      ContinuousLinearMap.smul_kronecker]
    rfl

/-! ### 2. Scoped `𝕜`-Linear and Strict Strong Monoidal Structure on `pullbackFunctor` -/

/-- Pulling back the monoidal unit (the trivial line bundle) gives the monoidal unit strictly. -/
@[scoped simp]
theorem pullback_tensorUnit (f : C(X, Y)) :
    (𝟙_ (FiniteRankBundleCore 𝕜 Y)).pullback f = 𝟙_ (FiniteRankBundleCore 𝕜 X) :=
  pullback_trivial f 1

/-- Pulling back commutes strictly with the monoidal tensor product of finite-rank cores. -/
@[scoped simp]
theorem pullback_tensor (A D : FiniteRankBundleCore 𝕜 Y) (f : C(X, Y)) :
    (A ⊗ D).pullback f = A.pullback f ⊗ D.pullback f := rfl

/-- Scoped `𝕜`-linear functor instance on `pullbackFunctor f`. -/
scoped instance instLinearPullbackFunctor (f : C(X, Y)) :
    (pullbackFunctor (𝕜 := 𝕜) f).Linear 𝕜 where
  map_smul a r := hom_ext fun x ↦ by
    rw [pullbackFunctor_map, fiberMap_pullbackMap, fiberMap_smul, fiberMap_smul,
      pullbackFunctor_map, fiberMap_pullbackMap]

/-- Core strong monoidal structure on `pullbackFunctor f`, with identity unit and tensorator
isomorphisms since pullback strictly preserves `𝟙_` and `⊗`. -/
def pullbackFunctorCoreMonoidal (f : C(X, Y)) :
    (pullbackFunctor (𝕜 := 𝕜) f).CoreMonoidal where
  εIso := eqToIso (pullback_tensorUnit f).symm
  μIso A D := eqToIso (pullback_tensor A D f).symm
  μIso_hom_natural_left a E := by
    let m : _ ⟶ _ := pullbackMap (a ▷ E) f
    change pullbackMap a f ▷ E.pullback f ≫ 𝟙 _ = 𝟙 _ ≫ m
    rw [Category.comp_id, Category.id_comp]
    refine hom_ext fun x ↦ ?_
    have h1 := fiberMap_whiskerRight (pullbackMap a f) (E.pullback f) x
    rw [fiberMap_pullbackMap] at h1
    have h2 := (fiberMap_pullbackMap (a ▷ E) f x).trans (fiberMap_whiskerRight a E (f x))
    exact h1.trans h2.symm
  μIso_hom_natural_right A b := by
    let m : _ ⟶ _ := pullbackMap (A ◁ b) f
    change A.pullback f ◁ pullbackMap b f ≫ 𝟙 _ = 𝟙 _ ≫ m
    rw [Category.comp_id, Category.id_comp]
    refine hom_ext fun x ↦ ?_
    have h1 := fiberMap_whiskerLeft (A.pullback f) (pullbackMap b f) x
    rw [fiberMap_pullbackMap] at h1
    have h2 := (fiberMap_pullbackMap (A ◁ b) f x).trans (fiberMap_whiskerLeft A b (f x))
    exact h1.trans h2.symm
  associativity A D E := by
    let m : (A.pullback f ⊗ D.pullback f) ⊗ E.pullback f ⟶
        A.pullback f ⊗ (D.pullback f ⊗ E.pullback f) := pullbackMap (α_ A D E).hom f
    change (𝟙 (A.pullback f ⊗ D.pullback f) ▷ E.pullback f) ≫ 𝟙 _ ≫ m =
      (α_ (A.pullback f) (D.pullback f) (E.pullback f)).hom ≫
        (A.pullback f ◁ 𝟙 (D.pullback f ⊗ E.pullback f)) ≫ 𝟙 _
    simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
    refine hom_ext fun x ↦ ?_
    have h1 := (fiberMap_pullbackMap (α_ A D E).hom f x).trans (fiberMap_associator_hom A D E (f x))
    have h2 := fiberMap_associator_hom (A.pullback f) (D.pullback f) (E.pullback f) x
    exact h1.trans h2.symm
  left_unitality A := by
    let m : 𝟙_ (FiniteRankBundleCore 𝕜 X) ⊗ A.pullback f ⟶ A.pullback f :=
      pullbackMap (λ_ A).hom f
    change (λ_ (A.pullback f)).hom =
      (𝟙 (𝟙_ (FiniteRankBundleCore 𝕜 X)) ▷ A.pullback f) ≫ 𝟙 _ ≫ m
    simp only [id_whiskerRight, Category.id_comp]
    refine hom_ext fun x ↦ ?_
    have h1 := fiberMap_leftUnitor_hom (A.pullback f) x
    have h2 := (fiberMap_pullbackMap (λ_ A).hom f x).trans (fiberMap_leftUnitor_hom A (f x))
    exact h1.trans h2.symm
  right_unitality A := by
    let m : A.pullback f ⊗ 𝟙_ (FiniteRankBundleCore 𝕜 X) ⟶ A.pullback f :=
      pullbackMap (ρ_ A).hom f
    change (ρ_ (A.pullback f)).hom =
      (A.pullback f ◁ 𝟙 (𝟙_ (FiniteRankBundleCore 𝕜 X))) ≫ 𝟙 _ ≫ m
    simp only [whiskerLeft_id, Category.id_comp]
    refine hom_ext fun x ↦ ?_
    have h1 := fiberMap_rightUnitor_hom (A.pullback f) x
    have h2 := (fiberMap_pullbackMap (ρ_ A).hom f x).trans (fiberMap_rightUnitor_hom A (f x))
    exact h1.trans h2.symm

/-- Scoped strong monoidal functor instance on `pullbackFunctor f`. -/
scoped instance instMonoidalPullbackFunctor (f : C(X, Y)) :
    (pullbackFunctor (𝕜 := 𝕜) f).Monoidal :=
  (pullbackFunctorCoreMonoidal f).toMonoidal

@[scoped simp]
theorem pullbackFunctor_ε (f : C(X, Y)) :
    Functor.LaxMonoidal.ε (pullbackFunctor (𝕜 := 𝕜) f) = eqToHom (pullback_tensorUnit f).symm := by
  rfl

@[scoped simp]
theorem pullbackFunctor_μ (f : C(X, Y)) (A D : FiniteRankBundleCore 𝕜 Y) :
    Functor.LaxMonoidal.μ (pullbackFunctor (𝕜 := 𝕜) f) A D =
      eqToHom (pullback_tensor A D f).symm := by
  rfl

end LinearStructure

/-! ### 3. Monoidal Group Actions Induced by Homeomorphism Actions and Free Groups -/

section GroupActions

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜]
variable {X : Type u} [TopologicalSpace X]
variable {Y : Type w} [TopologicalSpace Y]
variable {G : Type uG} [Group G]

private lemma eqToHom_tensorHom_eqToHom {A₁ A₂ D₁ D₂ : FiniteRankBundleCore 𝕜 X}
    (hA : A₁ = A₂) (hD : D₁ = D₂) :
    eqToHom hA ⊗ₘ eqToHom hD = eqToHom (congrArg₂ (· ⊗ ·) hA hD) := by
  subst hA
  subst hD
  simp

private lemma pullbackMap_eqToHom {A D : FiniteRankBundleCore 𝕜 Y} (h : A = D) (f : C(X, Y)) :
    pullbackMap (eqToHom h) f = eqToHom (congrArg (fun B ↦ B.pullback f) h) := by
  subst h
  exact pullbackMap_id A f

/-- The continuous map of `(φ 1)⁻¹` is the identity continuous map on `X`. -/
theorem homeomorph_inv_coe_one (φ : G →* (X ≃ₜ X)) :
    (((φ 1)⁻¹ : X ≃ₜ X) : C(X, X)) = ContinuousMap.id X := by
  rw [map_one, inv_one]
  rfl

/-- The continuous map of `(φ (g * h))⁻¹` is the composite of `(φ h)⁻¹` and `(φ g)⁻¹`. -/
theorem homeomorph_inv_coe_mul (φ : G →* (X ≃ₜ X)) (g h : G) :
    (((φ (g * h))⁻¹ : X ≃ₜ X) : C(X, X)) =
      (((φ h)⁻¹ : X ≃ₜ X) : C(X, X)).comp (((φ g)⁻¹ : X ≃ₜ X) : C(X, X)) := by
  rw [map_mul, mul_inv_rev]
  rfl

/-- Strict composition equality for pullback functors along a homeomorphism group action. -/
theorem pullbackFunctor_homeomorph_comp (φ : G →* (X ≃ₜ X)) (g h : G) :
    pullbackFunctor (𝕜 := 𝕜) (((φ h)⁻¹ : X ≃ₜ X) : C(X, X)) ⋙
        pullbackFunctor (𝕜 := 𝕜) (((φ g)⁻¹ : X ≃ₜ X) : C(X, X)) =
      pullbackFunctor (𝕜 := 𝕜) (((φ (g * h))⁻¹ : X ≃ₜ X) : C(X, X)) := by
  rw [pullbackFunctor_comp, homeomorph_inv_coe_mul]

/-- Strict identity equality for the pullback functor at `1 : G`. -/
theorem pullbackFunctor_homeomorph_one (φ : G →* (X ≃ₜ X)) :
    pullbackFunctor (𝕜 := 𝕜) (((φ 1)⁻¹ : X ≃ₜ X) : C(X, X)) =
      𝟭 (FiniteRankBundleCore 𝕜 X) := by
  rw [homeomorph_inv_coe_one, pullbackFunctor_id]

/-- The strict composition equality `pullbackFunctor_homeomorph_comp` induces a monoidal natural
isomorphism. -/
theorem isMonoidal_eqToIso_pullbackFunctor_comp (φ : G →* (X ≃ₜ X)) (g h : G) :
    NatTrans.IsMonoidal (eqToIso (pullbackFunctor_homeomorph_comp (𝕜 := 𝕜) φ g h)).hom where
  unit := by
    simp only [Functor.LaxMonoidal.comp_ε, pullbackFunctor_ε, pullbackMap_eqToHom, eqToIso.hom,
      eqToHom_app, eqToHom_trans]
  tensor A D := by
    simp only [Functor.LaxMonoidal.comp_μ, pullbackFunctor_μ, pullbackMap_eqToHom, eqToIso.hom,
      eqToHom_app, eqToHom_tensorHom_eqToHom, eqToHom_trans]

/-- The strict identity equality `pullbackFunctor_homeomorph_one` induces a monoidal natural
isomorphism. -/
theorem isMonoidal_eqToIso_pullbackFunctor_one (φ : G →* (X ≃ₜ X)) :
    NatTrans.IsMonoidal (eqToIso (pullbackFunctor_homeomorph_one (𝕜 := 𝕜) φ)).hom where
  unit := by
    simp only [pullbackFunctor_ε, Functor.LaxMonoidal.id_ε, eqToIso.hom, eqToHom_app,
      eqToHom_trans, eqToHom_refl]
  tensor A D := by
    simp only [pullbackFunctor_μ, Functor.LaxMonoidal.id_μ, Category.comp_id, eqToIso.hom,
      eqToHom_app, eqToHom_tensorHom_eqToHom, eqToHom_trans]

/-- The strict `𝕜`-linear monoidal group action of `G` on `TauCeti.FiniteRankBundleCore 𝕜 X`
induced by a group action `φ : G →* (X ≃ₜ X)` by homeomorphisms via contravariant pullback
`g ↦ pullbackFunctor (φ g)⁻¹`. -/
@[expose]
def homeomorphMonoidalAction (φ : G →* (X ≃ₜ X)) :
    MonoidalGroupAction 𝕜 G (FiniteRankBundleCore 𝕜 X) where
  act g := pullbackFunctor (𝕜 := 𝕜) (((φ g)⁻¹ : X ≃ₜ X) : C(X, X))
  actAdditive _ := inferInstance
  actLinear _ := instLinearPullbackFunctor _
  actMonoidal _ := instMonoidalPullbackFunctor _
  mulIso g h := eqToIso (pullbackFunctor_homeomorph_comp (𝕜 := 𝕜) φ g h)
  mulIsoMonoidal g h := isMonoidal_eqToIso_pullbackFunctor_comp (𝕜 := 𝕜) φ g h
  oneIso := eqToIso (pullbackFunctor_homeomorph_one (𝕜 := 𝕜) φ)
  oneIsoMonoidal := isMonoidal_eqToIso_pullbackFunctor_one (𝕜 := 𝕜) φ
  assoc g h l V := by
    simp only [eqToIso.hom, eqToHom_app, pullbackMap_eqToHom, eqToHom_trans]
  left_unit g V := by
    simp only [eqToIso.hom, eqToHom_app, eqToHom_trans]
  right_unit g V := by
    simp only [eqToIso.hom, eqToHom_app, pullbackMap_eqToHom, eqToHom_trans]

@[simp]
theorem homeomorphMonoidalAction_act (φ : G →* (X ≃ₜ X)) (g : G) :
    (homeomorphMonoidalAction (𝕜 := 𝕜) φ).act g =
      pullbackFunctor (𝕜 := 𝕜) (((φ g)⁻¹ : X ≃ₜ X) : C(X, X)) := rfl

@[simp]
theorem homeomorphMonoidalAction_obj (φ : G →* (X ≃ₜ X)) (g : G)
    (A : FiniteRankBundleCore 𝕜 X) :
    ((homeomorphMonoidalAction (𝕜 := 𝕜) φ).act g).obj A =
      A.pullback (((φ g)⁻¹ : X ≃ₜ X) : C(X, X)) := rfl

@[simp]
theorem homeomorphMonoidalAction_map (φ : G →* (X ≃ₜ X)) (g : G)
    {A D : FiniteRankBundleCore 𝕜 X} (a : A ⟶ D) :
    ((homeomorphMonoidalAction (𝕜 := 𝕜) φ).act g).map a =
      pullbackMap a (((φ g)⁻¹ : X ≃ₜ X) : C(X, X)) := rfl

/-- The monoidal action of the free group `FreeGroup (Fin n)` on `TauCeti.FiniteRankBundleCore 𝕜 X`
induced by sending the `i`-th generator to the homeomorphism `f i : X ≃ₜ X` via
`FreeGroup.lift`. -/
@[expose]
def freeGroupVectorBundleAction {n : ℕ} (f : Fin n → (X ≃ₜ X)) :
    MonoidalGroupAction 𝕜 (FreeGroup (Fin n)) (FiniteRankBundleCore 𝕜 X) :=
  homeomorphMonoidalAction (𝕜 := 𝕜) (FreeGroup.lift f)

theorem freeGroupVectorBundleAction_def {n : ℕ} (f : Fin n → (X ≃ₜ X)) :
    freeGroupVectorBundleAction (𝕜 := 𝕜) f =
      homeomorphMonoidalAction (𝕜 := 𝕜) (FreeGroup.lift f) := rfl

@[simp]
theorem freeGroupVectorBundleAction_act_of {n : ℕ} (f : Fin n → (X ≃ₜ X)) (i : Fin n) :
    (freeGroupVectorBundleAction (𝕜 := 𝕜) f).act (FreeGroup.of i) =
      pullbackFunctor (𝕜 := 𝕜) (((f i)⁻¹ : X ≃ₜ X) : C(X, X)) := by
  simp [freeGroupVectorBundleAction]

@[simp]
theorem freeGroupVectorBundleAction_act_inv_of {n : ℕ} (f : Fin n → (X ≃ₜ X)) (i : Fin n) :
    (freeGroupVectorBundleAction (𝕜 := 𝕜) f).act (FreeGroup.of i)⁻¹ =
      pullbackFunctor (𝕜 := 𝕜) ((f i : X ≃ₜ X) : C(X, X)) := by
  simp [freeGroupVectorBundleAction]

end GroupActions

/-! ### 4. Faithfulness on Scalar Endomorphisms and Non-Vacuity Witness on `ℝ` -/

section NonVacuity

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜]
variable {X : Type u} [TopologicalSpace X]
variable {Y : Type w} [TopologicalSpace Y]

/-- The endomorphism of the trivial line bundle `trivial 𝕜 X 1` acting on the fibre over `x` as
scalar multiplication by `c x` for a continuous function `c : C(X, 𝕜)`. -/
def scalarEndo (c : C(X, 𝕜)) :
    trivial 𝕜 X 1 ⟶ trivial 𝕜 X 1 where
  operator _ _ :=
    ⟨fun x ↦ c x.1 • ContinuousLinearMap.id 𝕜 (Fin 1 → 𝕜),
      (c.continuous.comp continuous_subtype_val).smul continuous_const⟩
  compatible _ _ _ _ _ _ _ _ _ _ := rfl

@[simp]
theorem fiberMap_scalarEndo (c : C(X, 𝕜)) (x : X) :
    (scalarEndo c).fiberMap x = c x • ContinuousLinearMap.id 𝕜 (Fin 1 → 𝕜) := by
  rw [VectorBundleCore.CoordinateHom.fiberMap_def]
  rfl

@[simp]
theorem pullbackMap_scalarEndo (c : C(Y, 𝕜)) (f : C(X, Y)) :
    pullbackMap (scalarEndo c) f = scalarEndo (c.comp f) :=
  hom_ext fun x ↦ by
    change (pullbackMap (scalarEndo c) f).fiberMap x = (scalarEndo (c.comp f)).fiberMap x
    rw [fiberMap_pullbackMap, fiberMap_scalarEndo, fiberMap_scalarEndo, ContinuousMap.comp_apply]

private lemma fiberMap_act_scalarEndo_id {G : Type uG} [Group G] (φ : G →* (𝕜 ≃ₜ 𝕜)) (g : G)
    (x : 𝕜) :
    (((homeomorphMonoidalAction (𝕜 := 𝕜) φ).act g).map
      (scalarEndo (ContinuousMap.id 𝕜))).fiberMap x =
      ((φ g)⁻¹ x) • ContinuousLinearMap.id 𝕜 (Fin 1 → 𝕜) :=
  (fiberMap_pullbackMap (scalarEndo (ContinuousMap.id 𝕜))
      (((φ g)⁻¹ : 𝕜 ≃ₜ 𝕜) : C(𝕜, 𝕜)) x).trans
    (fiberMap_scalarEndo (ContinuousMap.id 𝕜) ((φ g)⁻¹ x))

/-- Two elements of a group acting on `𝕜` by homeomorphisms induce naturally isomorphic monoidal
functors on `FiniteRankBundleCore 𝕜 𝕜` if and only if they act by the same homeomorphism of `𝕜`. -/
theorem homeomorphMonoidalAction_nonempty_iso_iff {G : Type uG} [Group G]
    (φ : G →* (𝕜 ≃ₜ 𝕜)) (g₁ g₂ : G) :
    Nonempty ((homeomorphMonoidalAction (𝕜 := 𝕜) φ).act g₁ ≅
        (homeomorphMonoidalAction (𝕜 := 𝕜) φ).act g₂) ↔
      φ g₁ = φ g₂ := by
  constructor
  · rintro ⟨τ⟩
    have hinv : (φ g₁)⁻¹ = (φ g₂)⁻¹ := by
      ext x
      set f : (Fin 1 → 𝕜) →L[𝕜] (Fin 1 → 𝕜) := (τ.hom.app (trivial 𝕜 𝕜 1)).fiberMap x
      have hnat' : f.comp (((φ g₁)⁻¹ x) • ContinuousLinearMap.id 𝕜 (Fin 1 → 𝕜)) =
          (((φ g₂)⁻¹ x) • ContinuousLinearMap.id 𝕜 (Fin 1 → 𝕜)).comp f := by
        have hnat := congrArg (fun m ↦ m.fiberMap x)
          (τ.hom.naturality (scalarEndo (ContinuousMap.id 𝕜)))
        rw [fiberMap_comp, fiberMap_comp, fiberMap_act_scalarEndo_id,
          fiberMap_act_scalarEndo_id] at hnat
        exact hnat
      have hsmul : ((φ g₁)⁻¹ x) • f = ((φ g₂)⁻¹ x) • f := by
        simpa only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] using hnat'
      have hf : f ≠ 0 := by
        intro hf0
        set g : (Fin 1 → 𝕜) →L[𝕜] (Fin 1 → 𝕜) := (τ.inv.app (trivial 𝕜 𝕜 1)).fiberMap x
        have hcomp : g.comp f = ContinuousLinearMap.id 𝕜 (Fin 1 → 𝕜) := by
          have h := congrArg (fun m ↦ m.fiberMap x) (Iso.hom_inv_id_app τ (trivial 𝕜 𝕜 1))
          rw [fiberMap_comp, fiberMap_id] at h
          exact h
        rw [hf0, ContinuousLinearMap.comp_zero] at hcomp
        have h01 : (0 : 𝕜) = 1 :=
          congrFun (congrArg (fun T : (Fin 1 → 𝕜) →L[𝕜] (Fin 1 → 𝕜) ↦ T (fun _ ↦ 1)) hcomp) 0
        exact zero_ne_one h01
      exact smul_left_injective 𝕜 hf hsmul
    exact inv_injective hinv
  · intro h
    refine ⟨eqToIso ?_⟩
    rw [homeomorphMonoidalAction_act, homeomorphMonoidalAction_act, h]

/-- Evaluation on the coordinate endomorphism `scalarEndo (ContinuousMap.id 𝕜)` separates elements
of `G` with distinct homeomorphism actions on `𝕜`. -/
theorem homeomorphMonoidalAction_map_scalarEndo_eq_iff {G : Type uG} [Group G]
    (φ : G →* (𝕜 ≃ₜ 𝕜)) (g₁ g₂ : G) :
    ((homeomorphMonoidalAction (𝕜 := 𝕜) φ).act g₁).map (scalarEndo (ContinuousMap.id 𝕜)) =
        ((homeomorphMonoidalAction (𝕜 := 𝕜) φ).act g₂).map (scalarEndo (ContinuousMap.id 𝕜)) ↔
      φ g₁ = φ g₂ := by
  constructor
  · intro h
    have hinv : (φ g₁)⁻¹ = (φ g₂)⁻¹ := by
      ext x
      have hsmul : ((φ g₁)⁻¹ x) • ContinuousLinearMap.id 𝕜 (Fin 1 → 𝕜) =
          ((φ g₂)⁻¹ x) • ContinuousLinearMap.id 𝕜 (Fin 1 → 𝕜) :=
        (fiberMap_act_scalarEndo_id φ g₁ x).symm.trans
          ((congrArg (fun m ↦ m.fiberMap x) h).trans (fiberMap_act_scalarEndo_id φ g₂ x))
      have hid : ContinuousLinearMap.id 𝕜 (Fin 1 → 𝕜) ≠ 0 := by
        intro hid0
        have h10 : (1 : 𝕜) = 0 :=
          congrFun (congrArg (fun T : (Fin 1 → 𝕜) →L[𝕜] (Fin 1 → 𝕜) ↦ T (fun _ ↦ 1)) hid0) 0
        exact one_ne_zero h10
      exact smul_left_injective 𝕜 hid hsmul
    exact inv_injective hinv
  · intro h
    rw [homeomorphMonoidalAction_map, homeomorphMonoidalAction_map, h]

/-- Concrete pair of homeomorphisms of `ℝ` (translation `x ↦ x + 1` and negation `x ↦ -x`)
generating a nontrivial, non-abelian `FreeGroup (Fin 2)` action on `Vect(ℝ)`. -/
def realFreeGroupGenerators : Fin 2 → (ℝ ≃ₜ ℝ) :=
  fun i ↦ if i = 0 then Homeomorph.addRight (1 : ℝ) else Homeomorph.neg ℝ

@[simp]
theorem realFreeGroupGenerators_zero :
    realFreeGroupGenerators 0 = Homeomorph.addRight (1 : ℝ) := by
  simp [realFreeGroupGenerators]

@[simp]
theorem realFreeGroupGenerators_one :
    realFreeGroupGenerators 1 = Homeomorph.neg ℝ := by
  simp [realFreeGroupGenerators]

/-- A rank-1 coordinate core on `ℝ` whose preferred chart at `0` has domain `Set.Ioo (-1) 1` and
whose preferred charts at nonzero points have domain `Set.univ`. -/
def shiftedChartBundle : FiniteRankBundleCore ℝ ℝ where
  rank := 1
  core :=
    { baseSet := fun x ↦ if x = 0 then Set.Ioo (-1 : ℝ) 1 else Set.univ
      isOpen_baseSet := fun x ↦ by
        split_ifs
        · exact isOpen_Ioo
        · exact isOpen_univ
      indexAt := id
      mem_baseSet_at := fun x ↦ by
        change x ∈ if x = 0 then Set.Ioo (-1 : ℝ) 1 else Set.univ
        split_ifs with hx
        · subst hx
          exact ⟨neg_lt_zero.mpr zero_lt_one, zero_lt_one⟩
        · exact Set.mem_univ x
      coordChange := fun _ _ _ ↦ ContinuousLinearMap.id ℝ (Fin 1 → ℝ)
      coordChange_self := fun _ _ _ _ ↦ rfl
      continuousOn_coordChange := fun _ _ ↦ continuousOn_const
      coordChange_comp := fun _ _ _ _ _ _ ↦ rfl }
  indexAt_eq := fun _ ↦ rfl

theorem shiftedChartBundle_baseSet (x : ℝ) :
    shiftedChartBundle.core.baseSet x = if x = 0 then Set.Ioo (-1 : ℝ) 1 else Set.univ := by rfl

/-- Non-vacuity witness for `freeGroupVectorBundleAction` on `X = ℝ` with `n = 2`, translation
`x ↦ x + 1`, and negation `x ↦ -x`:
1. neither generator acts trivially (even up to natural isomorphism of functors);
2. the two generators do not commute (even up to natural isomorphism of functors);
3. the translation generator moves the coordinate core `shiftedChartBundle` strictly. -/
theorem freeGroupVectorBundleAction_real_nontrivial :
    let A := freeGroupVectorBundleAction (𝕜 := ℝ) realFreeGroupGenerators
    IsEmpty (A.act (FreeGroup.of 0) ≅ 𝟭 _) ∧
      IsEmpty (A.act (FreeGroup.of 1) ≅ 𝟭 _) ∧
      IsEmpty (A.act (FreeGroup.of 0 * FreeGroup.of 1) ≅
        A.act (FreeGroup.of 1 * FreeGroup.of 0)) ∧
      (A.act (FreeGroup.of 0)).obj shiftedChartBundle ≠ shiftedChartBundle := by
  intro A
  refine ⟨⟨fun τ ↦ ?_⟩, ⟨fun τ ↦ ?_⟩, ⟨fun τ ↦ ?_⟩, ?_⟩
  · have h1 : Nonempty (A.act (FreeGroup.of 0) ≅ A.act 1) := ⟨τ ≪≫ A.oneIso.symm⟩
    have heq := (homeomorphMonoidalAction_nonempty_iso_iff (𝕜 := ℝ)
      (FreeGroup.lift realFreeGroupGenerators) (FreeGroup.of 0) 1).mp h1
    have h0 := congrArg (fun e : ℝ ≃ₜ ℝ ↦ e 0) heq
    simp at h0
  · have h1 : Nonempty (A.act (FreeGroup.of 1) ≅ A.act 1) := ⟨τ ≪≫ A.oneIso.symm⟩
    have heq := (homeomorphMonoidalAction_nonempty_iso_iff (𝕜 := ℝ)
      (FreeGroup.lift realFreeGroupGenerators) (FreeGroup.of 1) 1).mp h1
    have hval := congrArg (fun e : ℝ ≃ₜ ℝ ↦ e 1) heq
    simp at hval
    have h2 : (2 : ℝ) = 0 := by linarith
    exact two_ne_zero h2
  · have heq := (homeomorphMonoidalAction_nonempty_iso_iff (𝕜 := ℝ)
      (FreeGroup.lift realFreeGroupGenerators)
      (FreeGroup.of 0 * FreeGroup.of 1) (FreeGroup.of 1 * FreeGroup.of 0)).mp ⟨τ⟩
    have hval := congrArg (fun e : ℝ ≃ₜ ℝ ↦ e 0) heq
    simp at hval
    have h2 : (2 : ℝ) = 0 := by linarith
    exact two_ne_zero h2
  · intro hobj
    have hbase := congrArg (fun B : FiniteRankBundleCore ℝ ℝ ↦ (1 : ℝ) ∈ B.core.baseSet 0) hobj
    have hlhs : (1 : ℝ) ∈ ((A.act (FreeGroup.of 0)).obj shiftedChartBundle).core.baseSet 0 := by
      let f₀ : C(ℝ, ℝ) := (((Homeomorph.addRight (1 : ℝ))⁻¹ : ℝ ≃ₜ ℝ) : C(ℝ, ℝ))
      have hset : ((A.act (FreeGroup.of 0)).obj shiftedChartBundle).core.baseSet 0 =
          f₀ ⁻¹' shiftedChartBundle.core.baseSet (f₀ 0) := by
        simp [A, f₀, freeGroupVectorBundleAction, homeomorphMonoidalAction]
      rw [hset, Set.mem_preimage, shiftedChartBundle_baseSet]
      have hneg : (f₀ 0 : ℝ) ≠ 0 := by
        simp [f₀, Homeomorph.addRight_symm]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg]
      exact Set.mem_univ _
    have hrhs : (1 : ℝ) ∉ shiftedChartBundle.core.baseSet 0 := by
      rw [shiftedChartBundle_baseSet]
      simp
    exact hrhs (hbase.mp hlhs)

end NonVacuity

end Papers.arxiv_2505_01826
