module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Barbieri, Nicanor
   Carrasco-Vargas, Paola Rivera-Burgos, "The automorphism group of a strongly irreducible
   subshift on a group", arXiv:2501.14463, https://arxiv.org/abs/2501.14463. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14463.StronglyIrreducible
public import PaperLib.Dynamics.SymbolicDynamics.SlidingBlock
public import PaperLib.Dynamics.SymbolicDynamics.Automorphism
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Center

import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Index

/-!
# Automorphism Groups, Right Shifts, and Residual Finiteness

This module formalizes the first part of Section 2.4 (`subsection:automorphism-groups-basic-things`,
lines 444–624) of Barbieri, Carrasco-Vargas, and Rivera-Burgos, *"The automorphism group of a
strongly irreducible subshift on a group"* (`arXiv:2501.14463`), under standard Lean axioms.

## Main declarations

* Subshift endomorphisms and automorphisms: `EndSubshift`, `autSubshiftSubgroup`, `AutSubshift`,
  `autFullShiftMulEquiv`, `MulSubshiftEquiv.autMulEquiv`, `AutSubshift.ofContinuousBijective`,
  `thm_curtis_lyndon_hedlund`, and `countable_autSubshift`.
* Right shifts and central embeddings: `rightShift`, `rightShiftFullAut`, `rightShiftHom`,
  `prop_G_embeds_in_aut_fullShift`, `centralRightShiftAut`, `centerQuotShiftHom`, and
  `prop_center_quotient_embeds_in_center_aut`.
* Residual finiteness: `hasFiniteOrbit`, `stabSubshift`, `thm_residually_finite_aut`, and
  `thm_residually_finite_fullShift_iff`.

## Source correspondence

* `main.tex` (`arXiv:2501.14463v2`, lines 444–624):
  * CHL theorem: `thm_curtis_lyndon_hedlund`,
    `countable_autSubshift`.
  * Right shifts and embeddings: `prop_G_embeds_in_aut_fullShift`,
    `prop_center_quotient_embeds_in_center_aut`.
  * Residual finiteness (lines 612–623): `thm_residually_finite_aut`,
    `thm_residually_finite_fullShift_iff`.

## Formalization Notes

None in lines 444–624 (see `SubshiftRestrictions.lean` and `README.md#formalization-notes` for
Proposition 2.19(2)).
-/

public section

namespace Papers.arxiv_2501_14463

open Function Set SymbolicDynamics.FullShift
open scoped Pointwise

/-! ### 1. Endomorphism monoid, automorphism group, and the CHL theorem -/

section AutAndCHL

variable {A B G : Type*} [TopologicalSpace A] [TopologicalSpace B] [Group G]

/-- The monoid `End(X)` of continuous `G`-equivariant self-maps of a `G`-subshift `X`. -/
structure EndSubshift (X : MulSubshift A G) where
  /-- Underlying map `X → X`. -/
  toFun : X → X
  /-- Continuity of `toFun`. -/
  continuous_toFun : Continuous toFun
  /-- Left-shift equivariance `toFun (g x) = g (toFun x)`. -/
  map_leftShift' : ∀ (g : G) (x : X),
    toFun (restrictLeftShift X g x) = restrictLeftShift X g (toFun x)

attribute [nolint defsWithUnderscore] EndSubshift.toFun

@[nolint defsWithUnderscore]
instance instFunLikeEndSubshift (X : MulSubshift A G) :
    FunLike (EndSubshift X) X X where
  coe := EndSubshift.toFun
  coe_injective f₁ f₂ h := by cases f₁; cases f₂; congr

/-- Extensionality for `EndSubshift X`. -/
@[ext]
theorem EndSubshift.ext {X : MulSubshift A G} {f₁ f₂ : EndSubshift X} (h : ∀ x : X, f₁ x = f₂ x) :
    f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

/-- Left-shift equivariance of `f : EndSubshift X`. -/
@[simp]
theorem EndSubshift.map_restrictLeftShift {X : MulSubshift A G} (f : EndSubshift X)
    (g : G) (x : X) : f (restrictLeftShift X g x) = restrictLeftShift X g (f x) :=
  f.map_leftShift' g x

@[nolint defsWithUnderscore]
instance instMonoidEndSubshift (X : MulSubshift A G) : Monoid (EndSubshift X) where
  one := ⟨id, continuous_id, fun _ _ ↦ rfl⟩
  mul f₁ f₂ := ⟨f₁ ∘ f₂, f₁.continuous_toFun.comp f₂.continuous_toFun, fun g x ↦ by
    change f₁ (f₂ (restrictLeftShift X g x)) = restrictLeftShift X g (f₁ (f₂ x))
    rw [f₂.map_restrictLeftShift, f₁.map_restrictLeftShift]⟩
  one_mul _ := EndSubshift.ext fun _ ↦ rfl
  mul_one _ := EndSubshift.ext fun _ ↦ rfl
  mul_assoc _ _ _ := EndSubshift.ext fun _ ↦ rfl

/-- Evaluation of `1 : EndSubshift X`. -/
@[simp]
theorem EndSubshift.one_apply {X : MulSubshift A G} (x : X) : (1 : EndSubshift X) x = x := rfl

/-- Evaluation of `f₁ * f₂` in `EndSubshift X`. -/
@[simp]
theorem EndSubshift.mul_apply {X : MulSubshift A G} (f₁ f₂ : EndSubshift X) (x : X) :
    (f₁ * f₂) x = f₁ (f₂ x) := (rfl)

/-- `EndSubshift X` elements satisfy `X.IsMorphism X`. -/
theorem EndSubshift.isMorphism {X : MulSubshift A G} (f : EndSubshift X) : X.IsMorphism X f :=
  ⟨f.continuous_toFun, (forall_restrictShift_iff_forall_restrictLeftShift f).mpr f.map_leftShift'⟩

/-- Curtis–Hedlund–Lyndon theorem on full shifts `A^G → B^G`: a map `φ` is continuous and commutes
with the left shift action if and only if `φ(x)(g) = Φ((g⁻¹ x)|_F)` for some `F : Finset G` and
local rule `Φ : (F → A) → B`. -/
theorem thm_curtis_lyndon_hedlund [DiscreteTopology A] [Finite A] [DiscreteTopology B]
    (φ : (G → A) → (G → B)) :
    (Continuous φ ∧ ∀ (g : G) (x : G → A), φ (leftShift g x) = leftShift g (φ x)) ↔
      ∃ (F : Finset G) (Φ : (F → A) → B), ∀ (x : G → A) (g : G),
        φ x g = Φ (res F (leftShift g⁻¹ x)) := by
  have hcomm_iff : (∀ (g : G) (x : G → A), φ (leftShift g x) = leftShift g (φ x)) ↔
      (∀ (g : G) (x : G → A), φ (mulShift g x) = mulShift g (φ x)) :=
    ⟨fun h g x ↦ by simpa [leftShift_def] using h g⁻¹ x,
      fun h g x ↦ by rw [leftShift_def, leftShift_def]; exact h g⁻¹ x⟩
  rw [hcomm_iff, continuous_and_mulShift_comm_iff_exists_mulSlidingBlockCode]
  refine ⟨fun ⟨F, Φ, hφ⟩ ↦ ⟨F, Φ, fun x g ↦ ?_⟩, fun ⟨F, Φ, hφ⟩ ↦ ⟨F, Φ, funext fun x ↦ ?_⟩⟩
  · rw [hφ, mulSlidingBlockCode_apply]
    congr 1; funext f; simp
  · funext g
    rw [hφ x g, mulSlidingBlockCode_apply]
    congr 1; funext f; simp

/-- Subgroup of `X ≃ₜ X` consisting of `G`-equivariant self-homeomorphisms of `X`. -/
@[nolint defsWithUnderscore]
def autSubshiftSubgroup (X : MulSubshift A G) : Subgroup (X ≃ₜ X) where
  carrier := {e | ∀ (g : G) (x : X), e (restrictLeftShift X g x) = restrictLeftShift X g (e x)}
  one_mem' _ _ := rfl
  mul_mem' {e₁ e₂} h₁ h₂ g x := by
    simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    rw [Homeomorph.mul_apply, h₂ g x, h₁ g (e₂ x), Homeomorph.mul_apply]
  inv_mem' {e} he g x := by
    simp only [Set.mem_ofPred_eq] at he ⊢
    apply e.injective
    change e (e.symm (restrictLeftShift X g x)) = e (restrictLeftShift X g (e.symm x))
    rw [e.apply_symm_apply, he g (e.symm x), e.apply_symm_apply]

/-- Automorphism group `Aut(X)` of all continuous `G`-equivariant self-homeomorphisms of `X` under
composition. -/
@[nolint defsWithUnderscore]
abbrev AutSubshift (X : MulSubshift A G) : Type _ := ↥(autSubshiftSubgroup X)

/-- Membership in `autSubshiftSubgroup X`. -/
@[simp]
theorem mem_autSubshiftSubgroup_iff {X : MulSubshift A G} {e : X ≃ₜ X} :
    e ∈ autSubshiftSubgroup X ↔
      ∀ (g : G) (x : X), e (restrictLeftShift X g x) = restrictLeftShift X g (e x) := Iff.rfl

/-- Construct an element of `AutSubshift X` from a homeomorphism `e : X ≃ₜ X` commuting with
`restrictLeftShift X g`. -/
@[nolint defsWithUnderscore]
def AutSubshift.mkOfHomeomorph {X : MulSubshift A G} (e : X ≃ₜ X)
    (he : ∀ (g : G) (x : X), e (restrictLeftShift X g x) = restrictLeftShift X g (e x)) :
    AutSubshift X :=
  ⟨e, he⟩

/-- Coercion of `AutSubshift.mkOfHomeomorph e he` to `X ≃ₜ X`. -/
@[simp]
theorem AutSubshift.coe_mkOfHomeomorph {X : MulSubshift A G} (e : X ≃ₜ X)
    (he : ∀ (g : G) (x : X), e (restrictLeftShift X g x) = restrictLeftShift X g (e x)) :
    (AutSubshift.mkOfHomeomorph e he).1 = e := (rfl)

/-- Pointwise identity action in `AutSubshift X`. -/
@[simp]
theorem AutSubshift.one_apply {X : MulSubshift A G} (x : X) :
    ((1 : AutSubshift X).1) x = x := (rfl)

/-- Composition law in `AutSubshift X`. -/
@[simp]
theorem AutSubshift.mul_apply {X : MulSubshift A G} (e₁ e₂ : AutSubshift X) (x : X) :
    ((e₁ * e₂).1) x = e₁.1 (e₂.1 x) := (rfl)

/-- Inverse law in `AutSubshift X`. -/
@[simp]
theorem AutSubshift.inv_apply {X : MulSubshift A G} (e : AutSubshift X) (x : X) :
    ((e⁻¹).1) x = e.1.symm x := (rfl)

/-- Natural-power iteration in `AutSubshift X`. -/
theorem AutSubshift.pow_apply {X : MulSubshift A G} (e : AutSubshift X) (n : ℕ) (x : X) :
    ((e ^ n).1) x = (e.1)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', AutSubshift.mul_apply, ih, Function.iterate_succ_apply']

/-- Left-shift equivariance of `e : AutSubshift X`. -/
@[simp]
theorem AutSubshift.map_restrictLeftShift {X : MulSubshift A G} (e : AutSubshift X)
    (g : G) (x : X) : e.1 (restrictLeftShift X g x) = restrictLeftShift X g (e.1 x) :=
  e.2 g x

/-- Compatibility of `e : AutSubshift X` with `X.restrictShift`. -/
@[simp]
theorem AutSubshift.map_restrictShift {X : MulSubshift A G} (e : AutSubshift X) (g : G) (x : X) :
    e.1 (X.restrictShift g x) = X.restrictShift g (e.1 x) := by
  simpa [restrictLeftShift_def] using e.2 g⁻¹ x

/-- Extensionality for `AutSubshift X`. -/
@[ext]
theorem AutSubshift.ext {X : MulSubshift A G} {e₁ e₂ : AutSubshift X}
    (h : ∀ x : X, e₁.1 x = e₂.1 x) : e₁ = e₂ :=
  Subtype.ext (Homeomorph.ext h)

/-- Bijection between `AutSubshift X` and `MulSubshiftEquiv X X`. -/
@[nolint defsWithUnderscore]
def AutSubshift.equivMulSubshiftEquiv (X : MulSubshift A G) :
    AutSubshift X ≃ MulSubshiftEquiv X X where
  toFun e := ⟨e.1, fun g x ↦ e.map_restrictShift g x⟩
  invFun e := ⟨e.toHomeomorph, fun g x ↦ by
    rw [restrictLeftShift_def, restrictLeftShift_def]
    exact e.map_restrictShift g⁻¹ x⟩
  left_inv _ := AutSubshift.ext fun _ ↦ rfl
  right_inv _ := MulSubshiftEquiv.ext fun _ ↦ rfl

/-- Canonical group isomorphism between `AutSubshift (⊤ : MulSubshift A G)` and upstream
`MulFullShiftAut A G`. -/
@[nolint defsWithUnderscore]
def autFullShiftMulEquiv :
    AutSubshift (⊤ : MulSubshift A G) ≃* MulFullShiftAut A G where
  toFun e := MulFullShiftAut.ofSubshiftEquiv (AutSubshift.equivMulSubshiftEquiv ⊤ e)
  invFun e := (AutSubshift.equivMulSubshiftEquiv ⊤).symm (MulFullShiftAut.toSubshiftEquiv e)
  left_inv _ := AutSubshift.ext fun _ ↦ Subtype.ext rfl
  right_inv _ := MulFullShiftAut.ext fun _ ↦ rfl
  map_mul' _ _ := MulFullShiftAut.ext fun _ ↦ rfl

/-- Topological conjugacy `MulSubshiftEquiv X Y` induces a group isomorphism
`AutSubshift X ≃* AutSubshift Y`. -/
@[nolint defsWithUnderscore]
def MulSubshiftEquiv.autMulEquiv {X : MulSubshift A G} {Y : MulSubshift B G}
    (c : MulSubshiftEquiv X Y) : AutSubshift X ≃* AutSubshift Y where
  toFun e := ⟨c.toHomeomorph.symm.trans (e.1.trans c.toHomeomorph), fun g y ↦ by
    simp only [Homeomorph.trans_apply, MulSubshiftEquiv.coe_toHomeomorph, restrictLeftShift_def]
    change c (e.1 (c.symm (Y.restrictShift g⁻¹ y))) = Y.restrictShift g⁻¹ (c (e.1 (c.symm y)))
    rw [c.symm.map_restrictShift, e.map_restrictShift, c.map_restrictShift]⟩
  invFun e := ⟨c.toHomeomorph.trans (e.1.trans c.toHomeomorph.symm), fun g x ↦ by
    simp only [Homeomorph.trans_apply, MulSubshiftEquiv.coe_toHomeomorph, restrictLeftShift_def]
    change c.symm (e.1 (c (X.restrictShift g⁻¹ x))) = X.restrictShift g⁻¹ (c.symm (e.1 (c x)))
    rw [c.map_restrictShift, e.map_restrictShift, c.symm.map_restrictShift]⟩
  left_inv e := AutSubshift.ext fun x ↦ by
    change c.symm (c (e.1 (c.symm (c x)))) = e.1 x
    rw [c.symm_apply_apply, c.symm_apply_apply]
  right_inv e := AutSubshift.ext fun y ↦ by
    change c (c.symm (e.1 (c (c.symm y)))) = e.1 y
    rw [c.apply_symm_apply, c.apply_symm_apply]
  map_mul' e₁ e₂ := AutSubshift.ext fun y ↦ by
    change c (e₁.1 (e₂.1 (c.symm y))) = c (e₁.1 (c.symm (c (e₂.1 (c.symm y)))))
    rw [c.symm_apply_apply]

/-- Construct an element of `AutSubshift X` from a continuous `G`-equivariant bijection on `X`
when `A` is compact `T2`. -/
@[nolint defsWithUnderscore]
noncomputable def AutSubshift.ofContinuousBijective [CompactSpace A] [T2Space A]
    {X : MulSubshift A G} (φ : X → X) (hcont : Continuous φ)
    (hequiv : ∀ (g : G) (x : X), φ (restrictLeftShift X g x) = restrictLeftShift X g (φ x))
    (hbij : Bijective φ) : AutSubshift X :=
  let eqv := Equiv.ofBijective φ hbij
  ⟨{ toFun := φ
     invFun := eqv.symm
     left_inv := eqv.left_inv
     right_inv := eqv.right_inv
     continuous_toFun := hcont
     continuous_invFun := by
       rw [continuous_iff_isClosed]
       intro s hs
       have himg : eqv.symm ⁻¹' s = eqv '' s := Set.ext fun y ↦
         ⟨fun hy ↦ ⟨eqv.symm y, hy, eqv.apply_symm_apply y⟩,
           fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (show eqv.symm (eqv x) ∈ s by rwa [eqv.symm_apply_apply])⟩
       rw [himg]
       exact (hs.isCompact.image hcont).isClosed }, hequiv⟩

/-- Evaluation of `AutSubshift.ofContinuousBijective`. -/
@[simp]
theorem AutSubshift.coe_ofContinuousBijective [CompactSpace A] [T2Space A]
    {X : MulSubshift A G} (φ : X → X) (hcont : Continuous φ)
    (hequiv : ∀ (g : G) (x : X), φ (restrictLeftShift X g x) = restrictLeftShift X g (φ x))
    (hbij : Bijective φ) (x : X) :
    (AutSubshift.ofContinuousBijective φ hcont hequiv hbij).1 x = φ x := (rfl)

/-- Over a finite discrete alphabet and a countable group `G`, `AutSubshift X` is countable for
every `G`-subshift `X`. -/
theorem countable_autSubshift [DiscreteTopology A] [Finite A] [Countable G]
    (X : MulSubshift A G) : Countable (AutSubshift X) := by
  classical
  let Code := Σ U : Finset G, admissibleBlocks (X : Set (G → A)) U → A
  have _ : Countable Code := inferInstance
  have hex : ∀ e : AutSubshift X, ∃ c : Code,
      (fun x : X ↦ (e.1 x).1) = X.restrictedSlidingBlockCode c.1 c.2 := by
    intro e
    have hcont : Continuous (fun x : X ↦ (e.1 x).1) := continuous_subtype_val.comp e.1.continuous
    have heq : IsMulShiftEquivariant X (fun x : X ↦ (e.1 x).1) :=
      fun g x ↦ congrArg Subtype.val (e.map_restrictShift g x)
    obtain ⟨U, f₀, hf₀⟩ :=
      (continuous_and_isMulShiftEquivariant_iff_restricted X _).mp ⟨hcont, heq⟩
    exact ⟨⟨U, f₀⟩, hf₀⟩
  refine Function.Injective.countable (f := fun e : AutSubshift X ↦ (hex e).choose) fun e₁ e₂ h ↦ ?_
  dsimp at h
  ext x g
  have h₁ := congrFun (congrFun (hex e₁).choose_spec x) g
  have h₂ := congrFun (congrFun (hex e₂).choose_spec x) g
  rw [h] at h₁
  exact h₁.trans h₂.symm

end AutAndCHL

/-! ### 2. Right shifts and central embeddings -/

section RightShiftPure

variable {A G : Type*} [Group G]

/-- Right shift map `τ_g(x)(h) = x (h * g)` on `G → A`. -/
@[nolint defsWithUnderscore]
def rightShift (g : G) (x : G → A) : G → A := fun h ↦ x (h * g)

/-- Definitional expansion of `rightShift`. -/
theorem rightShift_def (g : G) (x : G → A) : rightShift g x = fun h ↦ x (h * g) := (rfl)

/-- Pointwise evaluation of `rightShift g x`. -/
@[simp]
theorem rightShift_apply (g : G) (x : G → A) (h : G) : rightShift g x h = x (h * g) := (rfl)

/-- `rightShift 1` is the identity. -/
@[simp]
theorem rightShift_one (x : G → A) : rightShift (1 : G) x = x := by
  funext h; simp

/-- Composition law `τ_g (τ_h x) = τ_{g * h} x`. -/
theorem rightShift_mul (g h : G) (x : G → A) :
    rightShift (g * h) x = rightShift g (rightShift h x) := by
  funext t; simp [mul_assoc]

/-- Left and right shifts commute: `τ_g (h x) = h (τ_g x)`. -/
theorem rightShift_leftShift (g h : G) (x : G → A) :
    rightShift g (leftShift h x) = leftShift h (rightShift g x) := by
  funext t; simp [mul_assoc]

end RightShiftPure

section RightShifts

variable {A G : Type*} [TopologicalSpace A] [Group G]

/-- Continuity of `rightShift g`. -/
@[fun_prop]
theorem continuous_rightShift (g : G) : Continuous (rightShift (A := A) g) :=
  continuous_pi fun h ↦ continuous_apply (h * g)

/-- Right shift `τ_g` as an automorphism of the full shift `⊤ : MulSubshift A G`. -/
@[nolint defsWithUnderscore]
def rightShiftFullAut (g : G) : AutSubshift (⊤ : MulSubshift A G) :=
  ⟨{ toFun := fun x ↦ ⟨rightShift g x.1, MulSubshift.mem_top _⟩
     invFun := fun x ↦ ⟨rightShift g⁻¹ x.1, MulSubshift.mem_top _⟩
     left_inv := fun x ↦ Subtype.ext (by
       dsimp
       rw [← rightShift_mul, inv_mul_cancel, rightShift_one])
     right_inv := fun x ↦ Subtype.ext (by
       dsimp
       rw [← rightShift_mul, mul_inv_cancel, rightShift_one])
     continuous_toFun := ((continuous_rightShift g).comp continuous_subtype_val).subtype_mk _
     continuous_invFun := ((continuous_rightShift g⁻¹).comp continuous_subtype_val).subtype_mk _ },
   fun h x ↦ Subtype.ext (by
     dsimp
     rw [coe_restrictLeftShift, coe_restrictLeftShift]
     exact rightShift_leftShift g h x.1)⟩

/-- Evaluation of `rightShiftFullAut g`. -/
@[simp]
theorem coe_rightShiftFullAut (g : G) (x : (⊤ : MulSubshift A G)) :
    ((rightShiftFullAut g).1 x : G → A) = rightShift g x.1 := (rfl)

/-- Group homomorphism `g ↦ τ_g` from `G` into `AutSubshift (⊤ : MulSubshift A G)`. -/
@[nolint defsWithUnderscore]
def rightShiftHom : G →* AutSubshift (⊤ : MulSubshift A G) where
  toFun := rightShiftFullAut
  map_one' := AutSubshift.ext fun _ ↦ Subtype.ext (rightShift_one _)
  map_mul' g h := AutSubshift.ext fun _ ↦ Subtype.ext (rightShift_mul g h _)

/-- Over any alphabet `A` with at least two symbols, `g ↦ τ_g` is an injective group homomorphism
`G →* Aut(A^G)`. -/
theorem prop_G_embeds_in_aut_fullShift [Nontrivial A] :
    Function.Injective (rightShiftHom (A := A) (G := G)) := by
  classical
  obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne A
  intro g₁ g₂ heq
  by_contra hgg
  let x : G → A := fun t ↦ if t = g₁ then a₀ else a₁
  let xTop : (⊤ : MulSubshift A G) := ⟨x, MulSubshift.mem_top x⟩
  have hval : (((rightShiftHom g₁).1 xTop : (⊤ : MulSubshift A G)) : G → A) 1 =
      (((rightShiftHom g₂).1 xTop : (⊤ : MulSubshift A G)) : G → A) 1 := by
    rw [heq]
  simp only [rightShiftHom, MonoidHom.coe_mk, OneHom.coe_mk, coe_rightShiftFullAut,
    rightShift_apply, one_mul, xTop, x, ite_true] at hval
  have hne' : g₂ ≠ g₁ := Ne.symm hgg
  rw [ite_eq_right hne'] at hval
  exact hne hval

/-- When `g mod Fix(X) ∈ Z(G / Fix(X))`, the right shift `τ_g` agrees with `leftShift g⁻¹` on every
`x ∈ X`. -/
theorem rightShift_eq_leftShift_inv_of_mem_center_quotient {X : MulSubshift A G} {g : G}
    (hg : (QuotientGroup.mk' (fixSubgroup X)) g ∈ Subgroup.center (G ⧸ fixSubgroup X))
    {x : G → A} (hx : x ∈ X) : rightShift g x = leftShift g⁻¹ x := by
  funext h
  simp only [rightShift_apply, leftShift_apply, inv_inv]
  have hcomm : ((g * h : G) : G ⧸ fixSubgroup X) = ((h * g : G) : G ⧸ fixSubgroup X) := by
    change (QuotientGroup.mk' (fixSubgroup X)) (g * h) =
      (QuotientGroup.mk' (fixSubgroup X)) (h * g)
    rw [map_mul, map_mul, Subgroup.mem_center_iff.mp hg]
  have hmem : (g * h) * (h * g)⁻¹ ∈ fixSubgroup X := by
    simpa using QuotientGroup.eq.mp (congrArg Inv.inv hcomm)
  have hfix := mem_fixSubgroup_iff.mp hmem x hx
  have heval := congrFun hfix (g * h)
  simpa [mul_inv_rev, mul_assoc] using heval

/-- Automorphism of `X` induced by `g : G` when `g mod Fix(X) ∈ Z(G / Fix(X))`. -/
@[nolint defsWithUnderscore]
def centralRightShiftAut (X : MulSubshift A G) (g : G)
    (hg : (QuotientGroup.mk' (fixSubgroup X)) g ∈ Subgroup.center (G ⧸ fixSubgroup X)) :
    AutSubshift X :=
  ⟨{ toFun := restrictLeftShift X g⁻¹
     invFun := restrictLeftShift X g
     left_inv := fun x ↦ by simp
     right_inv := fun x ↦ by simp
     continuous_toFun := continuous_restrictLeftShift X g⁻¹
     continuous_invFun := continuous_restrictLeftShift X g },
   fun s x ↦ by
     apply Subtype.ext
     change (restrictLeftShift X g⁻¹ (restrictLeftShift X s x) : G → A) =
       (restrictLeftShift X s (restrictLeftShift X g⁻¹ x) : G → A)
     simp only [coe_restrictLeftShift]
     have hsx : leftShift s x.1 ∈ X := mem_mulSubshift_leftShift_iff.mpr x.2
     rw [← rightShift_eq_leftShift_inv_of_mem_center_quotient hg hsx,
       ← rightShift_eq_leftShift_inv_of_mem_center_quotient hg x.2, rightShift_leftShift]⟩

/-- Coercion of `(centralRightShiftAut X g hg).1 x` to `G → A`. -/
@[simp]
theorem coe_centralRightShiftAut (X : MulSubshift A G) (g : G)
    (hg : (QuotientGroup.mk' (fixSubgroup X)) g ∈ Subgroup.center (G ⧸ fixSubgroup X)) (x : X) :
    ((centralRightShiftAut X g hg).1 x : G → A) = leftShift g⁻¹ x.1 := by
  dsimp [centralRightShiftAut]
  rw [coe_restrictLeftShift]

/-- Every `centralRightShiftAut X g hg` belongs to the center `Z(AutSubshift X)` and acts on `X` as
the right shift `τ_g`. -/
theorem centralRightShiftAut_mem_center (X : MulSubshift A G) (g : G)
    (hg : (QuotientGroup.mk' (fixSubgroup X)) g ∈ Subgroup.center (G ⧸ fixSubgroup X)) :
    centralRightShiftAut X g hg ∈ Subgroup.center (AutSubshift X) ∧
      ∀ x : X, ((centralRightShiftAut X g hg).1 x : G → A) = rightShift g x.1 := by
  refine ⟨Subgroup.mem_center_iff.mpr fun φ ↦ AutSubshift.ext fun x ↦ ?_, fun x ↦ ?_⟩
  · change φ.1 (restrictLeftShift X g⁻¹ x) = restrictLeftShift X g⁻¹ (φ.1 x)
    exact φ.map_restrictLeftShift g⁻¹ x
  · rw [coe_centralRightShiftAut]
    exact (rightShift_eq_leftShift_inv_of_mem_center_quotient hg x.2).symm

/-- Canonical homomorphism from `Z(G / Fix(X))` into `Z(Aut(X))` sending `g Fix(X)` to `τ_g`. -/
@[nolint defsWithUnderscore]
noncomputable def centerQuotShiftHom (X : MulSubshift A G) :
    Subgroup.center (G ⧸ fixSubgroup X) →* Subgroup.center (AutSubshift X) where
  toFun z :=
    let g := (QuotientGroup.mk_surjective z.1).choose
    have hgk : (QuotientGroup.mk' (fixSubgroup X)) g = z.1 :=
      (QuotientGroup.mk_surjective z.1).choose_spec
    have hg : (QuotientGroup.mk' (fixSubgroup X)) g ∈ Subgroup.center (G ⧸ fixSubgroup X) :=
      hgk.symm ▸ z.2
    ⟨centralRightShiftAut X g hg, (centralRightShiftAut_mem_center X g hg).1⟩
  map_one' := by
    apply Subtype.ext; apply AutSubshift.ext; intro x; apply Subtype.ext
    let g := (QuotientGroup.mk_surjective (1 : G ⧸ fixSubgroup X)).choose
    have h1 : (QuotientGroup.mk' (fixSubgroup X)) g = 1 :=
      (QuotientGroup.mk_surjective (1 : G ⧸ fixSubgroup X)).choose_spec
    have hmem : g ∈ fixSubgroup X := (QuotientGroup.eq_one_iff g).mp h1
    simp only [Subgroup.coe_one, Homeomorph.one_apply, coe_centralRightShiftAut]
    exact mem_fixSubgroup_iff.mp ((fixSubgroup X).inv_mem hmem) x.1 x.2
  map_mul' z₁ z₂ := by
    apply Subtype.ext; apply AutSubshift.ext; intro x; apply Subtype.ext
    let π := QuotientGroup.mk' (fixSubgroup X)
    let g₁ := (QuotientGroup.mk_surjective z₁.1).choose
    let g₂ := (QuotientGroup.mk_surjective z₂.1).choose
    let g₁₂ := (QuotientGroup.mk_surjective (z₁ * z₂).1).choose
    have hg₁ : π g₁ = z₁.1 := (QuotientGroup.mk_surjective z₁.1).choose_spec
    have hg₂ : π g₂ = z₂.1 := (QuotientGroup.mk_surjective z₂.1).choose_spec
    have hg₁₂ : π g₁₂ = z₁.1 * z₂.1 := (QuotientGroup.mk_surjective (z₁ * z₂).1).choose_spec
    have hq : (g₁₂ : G ⧸ fixSubgroup X) = ((g₂ * g₁ : G) : G ⧸ fixSubgroup X) := by
      change π g₁₂ = π (g₂ * g₁)
      rw [hg₁₂, map_mul, hg₁, hg₂, Subgroup.mem_center_iff.mp z₁.2]
    have hmem : g₁₂⁻¹ * (g₂ * g₁) ∈ fixSubgroup X := QuotientGroup.eq.mp hq
    simp only [Subgroup.coe_mul, Homeomorph.mul_apply, coe_centralRightShiftAut]
    rw [← leftShift_mul, ← mul_inv_rev]
    have hfix := mem_fixSubgroup_iff.mp hmem (leftShift (g₂ * g₁)⁻¹ x.1)
      (mem_mulSubshift_leftShift_iff.mpr x.2)
    rwa [leftShift_mul, leftShift_leftShift_inv] at hfix

/-- `centerQuotShiftHom X` is an injective group homomorphism `Z(G / Fix(X)) →* Z(Aut(X))` whose
image is the subgroup generated by `{τ_g | g Fix(X) ∈ Z(G / Fix(X))}`. -/
theorem prop_center_quotient_embeds_in_center_aut (X : MulSubshift A G) :
    Function.Injective (centerQuotShiftHom X) ∧
      (centerQuotShiftHom X).range.map (Subgroup.center (AutSubshift X)).subtype =
        Subgroup.closure {φ : AutSubshift X | ∃ (g : G)
          (hg : (QuotientGroup.mk' (fixSubgroup X)) g ∈ Subgroup.center (G ⧸ fixSubgroup X)),
          φ = centralRightShiftAut X g hg} := by
  let π := QuotientGroup.mk' (fixSubgroup X)
  refine ⟨fun z₁ z₂ heq ↦ ?_, ?_⟩
  · apply Subtype.ext
    let g₁ := (QuotientGroup.mk_surjective z₁.1).choose
    let g₂ := (QuotientGroup.mk_surjective z₂.1).choose
    have hg₁ : π g₁ = z₁.1 := (QuotientGroup.mk_surjective z₁.1).choose_spec
    have hg₂ : π g₂ = z₂.1 := (QuotientGroup.mk_surjective z₂.1).choose_spec
    have hfun : ∀ x : X, leftShift g₁⁻¹ x.1 = leftShift g₂⁻¹ x.1 := by
      intro x
      have hx : (((centerQuotShiftHom X z₁).1.1 x : X) : G → A) =
          (((centerQuotShiftHom X z₂).1.1 x : X) : G → A) := by
        rw [heq]
      simpa [centerQuotShiftHom, g₁, g₂] using hx
    have hmem : g₂ * g₁⁻¹ ∈ fixSubgroup X := mem_fixSubgroup_iff.mpr fun x hx ↦ by
      have h := congrArg (leftShift g₂) (hfun ⟨x, hx⟩)
      rw [← leftShift_mul, leftShift_leftShift_inv] at h
      exact h
    have hqinv : ((g₂⁻¹ : G) : G ⧸ fixSubgroup X) = ((g₁⁻¹ : G) : G ⧸ fixSubgroup X) :=
      QuotientGroup.eq.mpr (by simpa using hmem)
    have hq : π g₁ = π g₂ := by
      apply inv_injective
      change ((g₁⁻¹ : G) : G ⧸ fixSubgroup X) = ((g₂⁻¹ : G) : G ⧸ fixSubgroup X)
      exact hqinv.symm
    rwa [hg₁, hg₂] at hq
  · apply le_antisymm
    · rintro _ ⟨⟨φ, hφc⟩, ⟨z, hz⟩, rfl⟩
      let g := (QuotientGroup.mk_surjective z.1).choose
      have hgk : π g = z.1 := (QuotientGroup.mk_surjective z.1).choose_spec
      refine Subgroup.subset_closure ⟨g, hgk.symm ▸ z.2, ?_⟩
      exact (congrArg Subtype.val hz).symm
    · rw [Subgroup.closure_le]
      rintro φ ⟨g, hg, rfl⟩
      refine ⟨⟨centralRightShiftAut X g hg, (centralRightShiftAut_mem_center X g hg).1⟩,
        ⟨⟨π g, hg⟩, ?_⟩, rfl⟩
      apply Subtype.ext; apply AutSubshift.ext; intro x; apply Subtype.ext
      let g' := (QuotientGroup.mk_surjective (π g)).choose
      have hq : π g' = π g := (QuotientGroup.mk_surjective (π g)).choose_spec
      have hmem : g'⁻¹ * g ∈ fixSubgroup X := QuotientGroup.eq.mp hq
      have hfix := mem_fixSubgroup_iff.mp hmem (leftShift g⁻¹ x.1)
        (mem_mulSubshift_leftShift_iff.mpr x.2)
      simp only [centerQuotShiftHom, MonoidHom.coe_mk, OneHom.coe_mk, coe_centralRightShiftAut]
      simpa [← leftShift_mul, g'] using hfix

end RightShifts

/-! ### 3. Residual finiteness of `Aut(X)` and `Aut(A^G)` -/

section ResidualFiniteness

variable {A G : Type*} [TopologicalSpace A] [Group G]

/-- A point `x : X` has finite `G`-orbit if `{g x | g ∈ G}` is finite. -/
@[nolint defsWithUnderscore]
def hasFiniteOrbit (X : MulSubshift A G) (x : X) : Prop :=
  (Set.range fun g : G ↦ restrictLeftShift X g x).Finite

/-- Definitional expansion of `hasFiniteOrbit`. -/
theorem hasFiniteOrbit_def (X : MulSubshift A G) (x : X) :
    hasFiniteOrbit X x = (Set.range fun g : G ↦ restrictLeftShift X g x).Finite := (rfl)

/-- Subset `Stab_H(X) = {x : X | ∀ h ∈ H, h x = x}` fixed by a subgroup `H ≤ G`. -/
@[nolint defsWithUnderscore]
def stabSubshift (X : MulSubshift A G) (H : Subgroup G) : Set X :=
  {x : X | ∀ h ∈ H, restrictLeftShift X h x = x}

private theorem finite_stabSubshift [Finite A] (X : MulSubshift A G) (H : Subgroup G)
    [H.FiniteIndex] : (stabSubshift X H).Finite := by
  have _ : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let rep : G ⧸ H → G := fun q ↦ (QuotientGroup.mk_surjective q).choose
  have hrep : ∀ q : G ⧸ H, QuotientGroup.mk (rep q) = q :=
    fun q ↦ (QuotientGroup.mk_surjective q).choose_spec
  let f : stabSubshift X H → ((G ⧸ H) → A) :=
    fun x q ↦ x.1.1 (rep q)⁻¹
  refine Finite.of_injective f fun x₁ x₂ hf ↦ ?_
  apply Subtype.ext; apply Subtype.ext; funext g
  let q : G ⧸ H := QuotientGroup.mk g⁻¹
  have hrel : (rep q)⁻¹ * g⁻¹ ∈ H := QuotientGroup.eq.mp (hrep q)
  have hx₁ : x₁.1.1 g = x₁.1.1 (rep q)⁻¹ := by
    have h := congrArg Subtype.val (x₁.2 ((rep q)⁻¹ * g⁻¹) hrel)
    have hev := congrFun h (rep q)⁻¹
    simpa [mul_inv_rev, mul_assoc] using hev
  have hx₂ : x₂.1.1 g = x₂.1.1 (rep q)⁻¹ := by
    have h := congrArg Subtype.val (x₂.2 ((rep q)⁻¹ * g⁻¹) hrel)
    have hev := congrFun h (rep q)⁻¹
    simpa [mul_inv_rev, mul_assoc] using hev
  exact hx₁.trans ((congrFun hf q).trans hx₂.symm)

private def autRestrictStabHom (X : MulSubshift A G) (H : Subgroup G) :
    AutSubshift X →* Equiv.Perm (stabSubshift X H) where
  toFun φ :=
    { toFun := fun x ↦ ⟨φ.1 x.1, fun h hh ↦ by rw [← φ.map_restrictLeftShift, x.2 h hh]⟩
      invFun := fun x ↦ ⟨φ.1.symm x.1, fun h hh ↦ by
        apply φ.1.injective
        rw [φ.map_restrictLeftShift, φ.1.apply_symm_apply, x.2 h hh]⟩
      left_inv := fun x ↦ Subtype.ext (φ.1.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (φ.1.apply_symm_apply x.1) }
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- If the points with finite `G`-orbit are dense in a subshift `X` over a finite `T2` alphabet,
then `AutSubshift X` is residually finite. -/
theorem thm_residually_finite_aut [T2Space A] [Finite A] {X : MulSubshift A G}
    (hdense : Dense {x : X | hasFiniteOrbit X x}) :
    Group.ResiduallyFinite (AutSubshift X) := by
  classical
  refine Group.residuallyFinite_of_forall_exists_finite_monoidHom fun φ hφ ↦ ?_
  have hne : ∃ x : X, φ.1 x ≠ x := by
    by_contra hall
    push Not at hall
    exact hφ (AutSubshift.ext hall)
  obtain ⟨x₀, hx₀⟩ := hne
  have hopen : IsOpen {x : X | φ.1 x ≠ x} :=
    isOpen_ne_fun φ.1.continuous continuous_id
  obtain ⟨y, hy_open, hy_fin⟩ := hdense.inter_open_nonempty _ hopen ⟨x₀, hx₀⟩
  let H : Subgroup G :=
    { carrier := {g : G | restrictLeftShift X g y = y}
      one_mem' := restrictLeftShift_one X y
      mul_mem' := fun {g₁ g₂} h₁ h₂ ↦ by
        simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
        rw [restrictLeftShift_mul, h₂, h₁]
      inv_mem' := fun {g} hg ↦ by
        simp only [Set.mem_ofPred_eq] at hg ⊢
        have h := congrArg (restrictLeftShift X g⁻¹) hg
        simpa using h.symm }
  have _ : Finite (G ⧸ H) := by
    have _ : Finite (Set.range fun g : G ↦ restrictLeftShift X g y) := hy_fin.to_subtype
    let ψ : G ⧸ H → Set.range (fun g : G ↦ restrictLeftShift X g y) :=
      Quotient.lift (fun g ↦ ⟨restrictLeftShift X g y, g, rfl⟩) fun g₁ g₂ hrel ↦ by
        apply Subtype.ext
        have hmem : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
        have h := congrArg (restrictLeftShift X g₁) hmem
        simpa [← restrictLeftShift_mul] using h.symm
    refine Finite.of_injective ψ ?_
    rintro ⟨g₁⟩ ⟨g₂⟩ hψ
    refine Quotient.sound (QuotientGroup.leftRel_apply.mpr ?_)
    change restrictLeftShift X (g₁⁻¹ * g₂) y = y
    have hv : restrictLeftShift X g₁ y = restrictLeftShift X g₂ y := Subtype.mk.inj hψ
    have h := congrArg (restrictLeftShift X g₁⁻¹) hv
    simpa [← restrictLeftShift_mul] using h.symm
  have _ : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have _ : Finite (stabSubshift X H) := (finite_stabSubshift X H).to_subtype
  refine ⟨Equiv.Perm (stabSubshift X H), inferInstance, inferInstance,
    autRestrictStabHom X H, fun hker ↦ hy_open ?_⟩
  have hy_stab : y ∈ stabSubshift X H := fun h hh ↦ hh
  exact congrArg Subtype.val (Equiv.Perm.ext_iff.mp hker ⟨y, hy_stab⟩)

/-- Over a finite discrete alphabet with at least two symbols, `Aut(A^G)` is residually finite if
and only if `G` is residually finite. -/
theorem thm_residually_finite_fullShift_iff [DiscreteTopology A] [Finite A] [Nontrivial A] :
    Group.ResiduallyFinite (AutSubshift (⊤ : MulSubshift A G)) ↔ Group.ResiduallyFinite G := by
  classical
  constructor
  · intro _
    have hinj := prop_G_embeds_in_aut_fullShift (A := A) (G := G)
    refine Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup.mpr fun g hg ↦ ?_
    apply hinj
    rw [map_one]
    exact Group.eq_one_of_forall_finiteIndexNormalSubgroup (rightShiftHom g) fun K ↦
      hg (K.comap rightShiftHom)
  · intro _
    refine thm_residually_finite_aut (X := (⊤ : MulSubshift A G)) ?_
    rw [dense_iff_inter_open]
    rintro U hU ⟨x, hxU⟩
    obtain ⟨V, hVopen, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨F, u, hu, hpi⟩ := isOpen_pi_iff.mp hVopen x.1 hxU
    let pairs := (F ×ˢ F).filter fun p : G × G ↦ p.1 ≠ p.2
    have hexN : ∀ s : Finset (G × G), s ⊆ pairs →
        ∃ N : FiniteIndexNormalSubgroup G,
          ∀ p ∈ s, (p.1 : G ⧸ N.toSubgroup) ≠ (p.2 : G ⧸ N.toSubgroup) := by
      intro s
      induction s using Finset.induction with
      | empty =>
        intro _
        exact ⟨{ toSubgroup := ⊤ }, by simp⟩
      | @insert p s _ ih =>
        intro hsub
        obtain ⟨N₁, hN₁_sep⟩ :=
          ih (Finset.Subset.trans (Finset.subset_insert p s) hsub)
        have hp_ne : p.1 ≠ p.2 :=
          (Finset.mem_filter.mp (hsub (Finset.mem_insert_self p s))).2
        obtain ⟨N₂, hN₂_sep⟩ :=
          Group.exists_finiteIndexNormalSubgroup_of_residuallyFinite p.1 p.2 hp_ne
        refine ⟨N₁ ⊓ N₂, fun q hq hqeq ↦ ?_⟩
        have hmem : q.1⁻¹ * q.2 ∈ (N₁ ⊓ N₂).toSubgroup := QuotientGroup.eq.mp hqeq
        rcases Finset.mem_insert.mp hq with rfl | hqs
        · exact hN₂_sep (QuotientGroup.eq.mpr hmem.2)
        · exact hN₁_sep q hqs (QuotientGroup.eq.mpr hmem.1)
    obtain ⟨N₀, hN₀_sep⟩ := hexN pairs Finset.Subset.rfl
    let N : Subgroup G := N₀.toSubgroup
    have hinjF : Set.InjOn (QuotientGroup.mk' N) (F : Set G) := by
      intro f₁ hf₁ f₂ hf₂ hq
      by_contra hne
      have hp_mem : (f₁, f₂) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf₁, hf₂⟩, hne⟩
      exact hN₀_sep (f₁, f₂) hp_mem hq
    let π := QuotientGroup.mk' N
    obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
    let qfun : G ⧸ N → A := fun q ↦
      if h : ∃ f ∈ F, π f = q then x.1 h.choose else a₀
    let y : G → A := fun g ↦ qfun (π g)
    have hyF : ∀ f ∈ (F : Set G), y f = x.1 f := by
      intro f hf
      have hex : ∃ f' ∈ F, π f' = π f := ⟨f, hf, rfl⟩
      dsimp [y, qfun]
      rw [dite_eq_left hex]
      exact congrArg x.1 (hinjF hex.choose_spec.1 hf hex.choose_spec.2)
    have hyV : y ∈ V := hpi fun f hf ↦ by
      rw [hyF f hf]
      exact (hu f hf).2
    refine ⟨⟨y, MulSubshift.mem_top y⟩, hyV, ?_⟩
    have _ : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
    have hfactor : ∀ g₁ g₂ : G, π g₁ = π g₂ →
        restrictLeftShift (⊤ : MulSubshift A G) g₁ ⟨y, MulSubshift.mem_top y⟩ =
          restrictLeftShift (⊤ : MulSubshift A G) g₂ ⟨y, MulSubshift.mem_top y⟩ := by
      intro g₁ g₂ hπ
      apply Subtype.ext; funext t
      simp only [coe_restrictLeftShift, leftShift_apply, y]
      congr 1
      rw [map_mul, map_mul, map_inv, map_inv, hπ]
    let orbLift : G ⧸ N → (⊤ : MulSubshift A G) :=
      Quotient.lift (fun g ↦ restrictLeftShift ⊤ g ⟨y, MulSubshift.mem_top y⟩) fun g₁ g₂ hrel ↦
        hfactor g₁ g₂ (Quotient.sound hrel)
    refine (Set.finite_range orbLift).subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨QuotientGroup.mk g, rfl⟩

end ResidualFiniteness

end Papers.arxiv_2501_14463
