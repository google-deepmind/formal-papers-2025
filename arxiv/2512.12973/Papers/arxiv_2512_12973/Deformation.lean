/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Jiang, "Deformations of crossed
   homomorphisms on Lie groups", arXiv:2512.12973, https://arxiv.org/abs/2512.12973, DOI:
   https://doi.org/10.4171/JNCG/695. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.Cohomology.CrossedCohomology

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import TauCeti.Geometry.Lie.Adjoint.Basic
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Lie.RightInvariantVectorField
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Deformations, Infinitesimal 1-Cocycles, Moser Rigidity, and Compact Rigidity

This module develops the smooth deformation theory and rigidity of crossed homomorphisms on real
Lie groups, formalizing Section 3 of the source paper together with a strengthened uniform-interval
Moser trivialization theorem.

## Main declarations

- **Deformations, equivalence, triviality, and rigidity**:
  `CrossedHomDeformation`, `CrossedHomDeformation.atTime`,
  `CrossedHomDeformation.const`, `CrossedHomDeformation.AreEquivOn`,
  `CrossedHomDeformation.IsTrivialOn`, `CrossedHomDeformation.IsTrivialOnUniv`,
  `CrossedHomDeformation.IsTrivial`, `CrossedHomDeformation.IsPointwiseTrivial`,
  `CrossedHomDeformation.IsTrivial.isPointwiseTrivial`, `IsRigid`,
  `IsWeaklyRigid`, `IsRigid.isWeaklyRigid`.
- **Leibniz rule and infinitesimal 1-cocycle**:
  `hasMFDerivAt_mul_curves`, `SmoothCrossedHom.twistedSmoothRep`,
  `CrossedHomDeformation.twistedSmoothRepAt`, `CrossedHomDeformation.infinitesimalCocycleFun`,
  `CrossedHomDeformation.contMDiff_infinitesimalCocycleFun`,
  `CrossedHomDeformation.infinitesimalCochain`, `CrossedHomDeformation.infinitesimalCocycleFun_mul`,
  `CrossedHomDeformation.infinitesimalCochain_mem_cocycles`,
  `CrossedHomDeformation.exists_coboundary_sub_infinitesimalCocycleFun_of_areEquivOn`,
  `CrossedHomDeformation.cohomologyMk_infinitesimalCochain_eq_of_areEquivOn`.
- **Smooth vanishing and Moser trivialization**:
  `CrossedHomDeformation.SmoothlyVanishesOn`,
  `CrossedHomDeformation.smoothlyVanishesOn_of_isTrivialOnUniv`,
  `CrossedHomDeformation.isTrivial_of_smoothlyVanishesOn`,
  `CrossedHomDeformation.isPointwiseTrivial_of_smoothlyVanishesOn`.
- **Compact rigidity**:
  `CrossedHomDeformation.isTrivial_of_compact`, `isRigid_of_compact`.

## Source correspondence

- `deformation-crossed-morphism.tex` (Sections 2 & 3):
  - `\eqref{defileib}`: `hasMFDerivAt_mul_curves`.
  - Definition 3.1: `CrossedHomDeformation`, `CrossedHomDeformation.atTime`,
    `CrossedHomDeformation.const`.
  - Definition 3.2: `CrossedHomDeformation.AreEquivOn`.
  - `\eqref{eqcoD}` and Proposition `\ref{cocycle}`:
    `CrossedHomDeformation.infinitesimalCocycleFun`, `CrossedHomDeformation.infinitesimalCochain`,
    `CrossedHomDeformation.infinitesimalCocycleFun_mul`,
    `CrossedHomDeformation.infinitesimalCochain_mem_cocycles`,
    `CrossedHomDeformation.cohomologyMk_infinitesimalCochain_eq_of_areEquivOn`.
  - Definition 3.4: `CrossedHomDeformation.IsTrivialOn`, `CrossedHomDeformation.IsTrivial`,
    `CrossedHomDeformation.IsPointwiseTrivial`, `IsRigid`,
    `IsWeaklyRigid`.
  - Definition 3.5: `CrossedHomDeformation.SmoothlyVanishesOn`.
  - Theorem `\ref{trivial}`: `CrossedHomDeformation.smoothlyVanishesOn_of_isTrivialOnUniv`,
    `CrossedHomDeformation.isTrivial_of_smoothlyVanishesOn`,
    `CrossedHomDeformation.isPointwiseTrivial_of_smoothlyVanishesOn`.
  - Proposition `\ref{ctri}`: `CrossedHomDeformation.isTrivial_of_compact`,
    `isRigid_of_compact`.

## Formalization Notes

- In the proof of Theorem `\ref{trivial}`, the paper obtains a local agreement interval `I_a`
  depending on `a` and concludes pointwise triviality, then cites Theorem `\ref{trivial}` in
  Proposition `\ref{ctri}` to claim uniform triviality on compact groups. Because the two integral
  curves of the autonomous vector field on `ℝ × H` are both defined on the entire uniform interval
  `I = (-ε, ε)` on which the curve `τ` exists, global uniqueness on the connected open interval
  `I` upgrades the converse of Theorem `\ref{trivial}` directly to uniform triviality
  (`isTrivial_of_smoothlyVanishesOn`), closing the gap in Proposition `\ref{ctri}`.
- In line 745 of the source proof of Theorem `\ref{trivial}`, `R_{(D(a)·Θ(a)τ(s))}` has a missing
  inverse exponent on `τ(s)`; the exact factor is `D(a) · Θ(a)(τ(s)⁻¹)`.
-/

public section

noncomputable section

open Bundle Function Manifold Set Topology TauCeti.Lie LieCohomology
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2512_12973

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Deformations, equivalence, triviality, and rigidity -/

section DeformationDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
  {H : Type*} [TopologicalSpace H] [ChartedSpace M' H] [Group H]
  {Θ : SmoothAutHom I G J H}

/-- A smooth `1`-parameter deformation `𝒟 : G × ℝ → H` of a smooth crossed homomorphism
`D : SmoothCrossedHom Θ`, satisfying `𝒟 (a, 0) = D a` and the crossed-homomorphism law at every
time `s : ℝ`. -/
structure CrossedHomDeformation (D : SmoothCrossedHom Θ) where
  /-- The underlying smooth map `G × ℝ → H`. -/
  toFun : G × ℝ → H
  /-- Joint smoothness of `𝒟 : G × ℝ → H`. -/
  contMDiff_toFun : ContMDiff (I.prod 𝓘(ℝ, ℝ)) J ∞ toFun
  /-- Initial-time condition `𝒟 (a, 0) = D a`. -/
  map_zero' : ∀ a : G, toFun (a, 0) = D a
  /-- Crossed-homomorphism identity at every parameter `s : ℝ`. -/
  isCrossedHom' : ∀ s : ℝ, ∀ a b : G, toFun (a * b, s) = toFun (a, s) * Θ a (toFun (b, s))

end DeformationDef

namespace CrossedHomDeformation

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
  {H : Type*} [TopologicalSpace H] [ChartedSpace M' H] [Group H]
  {Θ : SmoothAutHom I G J H} {D : SmoothCrossedHom Θ}

instance : FunLike (CrossedHomDeformation D) (G × ℝ) H where
  coe 𝒟 := 𝒟.toFun
  coe_injective 𝒟₁ 𝒟₂ h := by cases 𝒟₁; cases 𝒟₂; congr 1

@[simp, grind =]
theorem coe_mk (f : G × ℝ → H) (hsm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) J ∞ f)
    (h0 : ∀ a : G, f (a, 0) = D a)
    (hmul : ∀ s : ℝ, ∀ a b : G, f (a * b, s) = f (a, s) * Θ a (f (b, s))) :
    ⇑(⟨f, hsm, h0, hmul⟩ : CrossedHomDeformation D) = f := rfl

@[simp, grind =]
theorem toFun_apply (𝒟 : CrossedHomDeformation D) (p : G × ℝ) : 𝒟.toFun p = 𝒟 p := rfl

/-- Extensionality for `CrossedHomDeformation`: equal underlying maps give equal deformations. -/
@[ext]
theorem ext {𝒟₁ 𝒟₂ : CrossedHomDeformation D} (h : ∀ p : G × ℝ, 𝒟₁ p = 𝒟₂ p) : 𝒟₁ = 𝒟₂ :=
  DFunLike.ext 𝒟₁ 𝒟₂ h

/-- Joint smoothness of a deformation `𝒟 : G × ℝ → H`. -/
theorem contMDiff (𝒟 : CrossedHomDeformation D) : ContMDiff (I.prod 𝓘(ℝ, ℝ)) J ∞ 𝒟 :=
  𝒟.contMDiff_toFun

/-- Initial-time evaluation `𝒟 (a, 0) = D a`. -/
@[simp]
theorem map_zero (𝒟 : CrossedHomDeformation D) (a : G) : 𝒟 (a, 0) = D a :=
  𝒟.map_zero' a

/-- Crossed-homomorphism identity at time `s`: `𝒟 (a * b, s) = 𝒟 (a, s) * Θ a (𝒟 (b, s))`. -/
theorem map_mul (𝒟 : CrossedHomDeformation D) (s : ℝ) (a b : G) :
    𝒟 (a * b, s) = 𝒟 (a, s) * Θ a (𝒟 (b, s)) :=
  𝒟.isCrossedHom' s a b

/-- The time-`s` slice `D_s = 𝒟 (·, s)` as a `SmoothCrossedHom Θ`. -/
@[expose] def atTime (𝒟 : CrossedHomDeformation D) (s : ℝ) : SmoothCrossedHom Θ where
  toFun a := 𝒟 (a, s)
  contMDiff_toFun := 𝒟.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  map_mul' := 𝒟.map_mul s

@[simp, grind =]
theorem atTime_apply (𝒟 : CrossedHomDeformation D) (s : ℝ) (a : G) : 𝒟.atTime s a = 𝒟 (a, s) :=
  rfl

@[simp]
theorem atTime_zero (𝒟 : CrossedHomDeformation D) : 𝒟.atTime 0 = D :=
  SmoothCrossedHom.ext fun a ↦ 𝒟.map_zero a

@[simp]
theorem map_one (𝒟 : CrossedHomDeformation D) (s : ℝ) : 𝒟 (1, s) = 1 :=
  (𝒟.atTime s).map_one

/-- The constant deformation `(a, s) ↦ D a` of `D`. -/
@[expose] def const (D : SmoothCrossedHom Θ) : CrossedHomDeformation D where
  toFun p := D p.1
  contMDiff_toFun := D.contMDiff.comp contMDiff_fst
  map_zero' _ := rfl
  isCrossedHom' _ a b := D.map_mul a b

@[simp, grind =]
theorem const_apply (D : SmoothCrossedHom Θ) (p : G × ℝ) : const D p = D p.1 := rfl

@[simp]
theorem atTime_const (D : SmoothCrossedHom Θ) (s : ℝ) : (const D).atTime s = D := rfl

/-- Two deformations `𝒟, 𝒟'` of `D` are equivalent on `(-ε, ε)` if `ε > 0` and there exists a
smooth curve `τ : (-ε, ε) → H` with `τ 0 = 1` conjugating `𝒟'` to `𝒟`. -/
@[expose] def AreEquivOn (𝒟 𝒟' : CrossedHomDeformation D) (ε : ℝ) : Prop :=
  0 < ε ∧ ∃ τ : ℝ → H, ContMDiffOn 𝓘(ℝ, ℝ) J ∞ τ (Ioo (-ε) ε) ∧ τ 0 = 1 ∧
    ∀ a : G, ∀ t ∈ Ioo (-ε) ε, 𝒟 (a, t) = τ t * 𝒟' (a, t) * Θ a (τ t)⁻¹

@[simp, grind =]
theorem areEquivOn_iff (𝒟 𝒟' : CrossedHomDeformation D) (ε : ℝ) :
    𝒟.AreEquivOn 𝒟' ε ↔
      0 < ε ∧ ∃ τ : ℝ → H, ContMDiffOn 𝓘(ℝ, ℝ) J ∞ τ (Ioo (-ε) ε) ∧ τ 0 = 1 ∧
        ∀ a : G, ∀ t ∈ Ioo (-ε) ε, 𝒟 (a, t) = τ t * 𝒟' (a, t) * Θ a (τ t)⁻¹ := Iff.rfl

/-- A deformation `𝒟` of `D` is trivial on `(-ε, ε)` if it is equivalent to `const D` there. -/
@[expose] def IsTrivialOn (𝒟 : CrossedHomDeformation D) (ε : ℝ) : Prop :=
  𝒟.AreEquivOn (const D) ε

@[simp, grind =]
theorem isTrivialOn_iff (𝒟 : CrossedHomDeformation D) (ε : ℝ) :
    𝒟.IsTrivialOn ε ↔
      0 < ε ∧ ∃ τ : ℝ → H, ContMDiffOn 𝓘(ℝ, ℝ) J ∞ τ (Ioo (-ε) ε) ∧ τ 0 = 1 ∧
        ∀ a : G, ∀ t ∈ Ioo (-ε) ε, 𝒟 (a, t) = τ t * D a * Θ a (τ t)⁻¹ := Iff.rfl

/-- A deformation `𝒟` of `D` is globally trivial on `ℝ` if there exists a globally smooth curve
`τ : ℝ → H` with `τ 0 = 1` and `𝒟 (a, t) = τ t * D a * Θ a (τ t)⁻¹` for all `a : G` and `t : ℝ`. -/
@[expose] def IsTrivialOnUniv (𝒟 : CrossedHomDeformation D) : Prop :=
  ∃ τ : ℝ → H, ContMDiff 𝓘(ℝ, ℝ) J ∞ τ ∧ τ 0 = 1 ∧
    ∀ a : G, ∀ t : ℝ, 𝒟 (a, t) = τ t * D a * Θ a (τ t)⁻¹

@[simp, grind =]
theorem isTrivialOnUniv_iff (𝒟 : CrossedHomDeformation D) :
    𝒟.IsTrivialOnUniv ↔
      ∃ τ : ℝ → H, ContMDiff 𝓘(ℝ, ℝ) J ∞ τ ∧ τ 0 = 1 ∧
        ∀ a : G, ∀ t : ℝ, 𝒟 (a, t) = τ t * D a * Θ a (τ t)⁻¹ := Iff.rfl

/-- A deformation `𝒟` of `D` is trivial if it is trivial on `(-ε, ε)` for some `ε > 0`. -/
@[expose] def IsTrivial (𝒟 : CrossedHomDeformation D) : Prop :=
  ∃ ε : ℝ, 𝒟.IsTrivialOn ε

@[simp, grind =]
theorem isTrivial_iff (𝒟 : CrossedHomDeformation D) :
    𝒟.IsTrivial ↔ ∃ ε : ℝ, 𝒟.IsTrivialOn ε := Iff.rfl

/-- A deformation `𝒟` of `D` is pointwise trivial if there is a smooth curve `τ : (-ε, ε) → H`
with `τ 0 = 1` such that for each `a : G`, `𝒟 (a, t) = τ t * D a * Θ a (τ t)⁻¹` holds on an
interval `(-ε_a, ε_a) ⊆ (-ε, ε)`. -/
@[expose] def IsPointwiseTrivial (𝒟 : CrossedHomDeformation D) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ τ : ℝ → H, ContMDiffOn 𝓘(ℝ, ℝ) J ∞ τ (Ioo (-ε) ε) ∧ τ 0 = 1 ∧
    ∀ a : G, ∃ ε_a : ℝ, 0 < ε_a ∧ ε_a ≤ ε ∧
      ∀ t ∈ Ioo (-ε_a) ε_a, 𝒟 (a, t) = τ t * D a * Θ a (τ t)⁻¹

@[simp, grind =]
theorem isPointwiseTrivial_iff (𝒟 : CrossedHomDeformation D) :
    𝒟.IsPointwiseTrivial ↔
      ∃ ε : ℝ, 0 < ε ∧ ∃ τ : ℝ → H, ContMDiffOn 𝓘(ℝ, ℝ) J ∞ τ (Ioo (-ε) ε) ∧ τ 0 = 1 ∧
        ∀ a : G, ∃ ε_a : ℝ, 0 < ε_a ∧ ε_a ≤ ε ∧
          ∀ t ∈ Ioo (-ε_a) ε_a, 𝒟 (a, t) = τ t * D a * Θ a (τ t)⁻¹ := Iff.rfl

/-- A globally trivial deformation is trivial. -/
theorem IsTrivialOnUniv.isTrivial {𝒟 : CrossedHomDeformation D} (h : 𝒟.IsTrivialOnUniv) :
    𝒟.IsTrivial := by
  rcases h with ⟨τ, hτ, hτ0, heq⟩
  exact ⟨1, zero_lt_one, τ, hτ.contMDiffOn, hτ0, fun a t _ ↦ heq a t⟩

/-- Every trivial deformation is pointwise trivial. -/
theorem IsTrivial.isPointwiseTrivial {𝒟 : CrossedHomDeformation D} (h : 𝒟.IsTrivial) :
    𝒟.IsPointwiseTrivial := by
  rcases h with ⟨ε, hε, τ, hτ, hτ0, heq⟩
  exact ⟨ε, hε, τ, hτ, hτ0, fun a ↦ ⟨ε, hε, le_rfl, heq a⟩⟩

end Basic

end CrossedHomDeformation

section RigidityDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
  {H : Type*} [TopologicalSpace H] [ChartedSpace M' H] [Group H]
  {Θ : SmoothAutHom I G J H}

/-- A smooth crossed homomorphism `D` is rigid if every smooth deformation of `D` is trivial. -/
@[expose] def IsRigid (D : SmoothCrossedHom Θ) : Prop :=
  ∀ 𝒟 : CrossedHomDeformation D, 𝒟.IsTrivial

@[simp, grind =]
theorem isRigid_iff (D : SmoothCrossedHom Θ) :
    IsRigid D ↔ ∀ 𝒟 : CrossedHomDeformation D, 𝒟.IsTrivial := Iff.rfl

/-- A smooth crossed homomorphism `D` is weakly rigid if every smooth deformation of `D` is
pointwise trivial. -/
@[expose] def IsWeaklyRigid (D : SmoothCrossedHom Θ) : Prop :=
  ∀ 𝒟 : CrossedHomDeformation D, 𝒟.IsPointwiseTrivial

@[simp, grind =]
theorem isWeaklyRigid_iff (D : SmoothCrossedHom Θ) :
    IsWeaklyRigid D ↔ ∀ 𝒟 : CrossedHomDeformation D, 𝒟.IsPointwiseTrivial := Iff.rfl

/-- Every rigid smooth crossed homomorphism is weakly rigid. -/
theorem IsRigid.isWeaklyRigid {D : SmoothCrossedHom Θ} (h : IsRigid D) : IsWeaklyRigid D :=
  fun 𝒟 ↦ (h 𝒟).isPointwiseTrivial

end RigidityDef

/-! ### 2. Leibniz rule for curves and the infinitesimal 1-cocycle -/

section LeibnizAndCocycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
  {H : Type*} [TopologicalSpace H] [ChartedSpace M' H] [Group H]

/-- **Leibniz rule for products of curves in a Lie group.**
If `γ₁, γ₂ : ℝ → H` have tangent velocities `v₁, v₂` at `t₀`, then `t ↦ γ₁ t * γ₂ t` has tangent
velocity `(R_{γ₂ t₀})_* v₁ + (L_{γ₁ t₀})_* v₂` at `t₀`. -/
theorem hasMFDerivAt_mul_curves [ContMDiffMul J 1 H] {γ₁ γ₂ : ℝ → H} {t₀ : ℝ}
    {v₁ : TangentSpace J (γ₁ t₀)} {v₂ : TangentSpace J (γ₂ t₀)}
    (h₁ : HasMFDerivAt 𝓘(ℝ, ℝ) J γ₁ t₀ ((1 : ℝ →L[ℝ] ℝ).smulRight v₁))
    (h₂ : HasMFDerivAt 𝓘(ℝ, ℝ) J γ₂ t₀ ((1 : ℝ →L[ℝ] ℝ).smulRight v₂)) :
    HasMFDerivAt 𝓘(ℝ, ℝ) J (fun t ↦ γ₁ t * γ₂ t) t₀
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mfderiv J J (· * γ₂ t₀) (γ₁ t₀) v₁ + mfderiv J J (γ₁ t₀ * ·) (γ₂ t₀) v₂)) := by
  have hmul : HasMFDerivAt (J.prod J) J (fun p : H × H ↦ p.1 * p.2) (γ₁ t₀, γ₂ t₀)
      (mfderiv (J.prod J) J (fun p : H × H ↦ p.1 * p.2) (γ₁ t₀, γ₂ t₀)) :=
    ((contMDiff_mul J 1).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hcomp := hmul.comp t₀ (h₁.prodMk h₂)
  refine hcomp.congr_mfderiv ?_
  apply ContinuousLinearMap.ext_ring
  change mfderiv (J.prod J) J (fun p : H × H ↦ p.1 * p.2) (γ₁ t₀, γ₂ t₀)
      ((1 : ℝ) • v₁, (1 : ℝ) • v₂) =
    (1 : ℝ) • (mfderiv J J (· * γ₂ t₀) (γ₁ t₀) v₁ + mfderiv J J (γ₁ t₀ * ·) (γ₂ t₀) v₂)
  simp only [one_smul]
  exact mfderiv_prod_eq_add_apply ((contMDiff_mul J 1).mdifferentiableAt one_ne_zero)

private def unitTangent (t : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t := (1 : ℝ)

private def toLie (J : ModelWithCorners ℝ E' M') (v : E') : GroupLieAlgebra J H := v

private lemma toLie_sub (v w : E') : toLie (H := H) J (v - w) = toLie J v - toLie J w := rfl

omit [Group H] in
private def curveVelModel (J : ModelWithCorners ℝ E' M') (γ : ℝ → H) (t : ℝ) : E' :=
  mfderiv 𝓘(ℝ, ℝ) J γ t (unitTangent t)

omit [Group H] in
private def mfderivModel (J : ModelWithCorners ℝ E' M') (f : H → H) (x : H) : E' →L[ℝ] E' :=
  mfderiv J J f x

private def adjModel (J : ModelWithCorners ℝ E' M') [LieGroup J 1 H] (h : H) : E' →L[ℝ] E' :=
  adjointContinuousLinearMap (I := J) h

omit [Group H] in
private lemma hasMFDerivAt_curve_smulRight {γ : ℝ → H} {t₀ : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) J γ t₀) :
    HasMFDerivAt 𝓘(ℝ, ℝ) J γ t₀
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv 𝓘(ℝ, ℝ) J γ t₀ (unitTangent t₀))) := by
  refine hγ.hasMFDerivAt.congr_mfderiv ?_
  apply ContinuousLinearMap.ext_ring
  change mfderiv 𝓘(ℝ, ℝ) J γ t₀ (unitTangent t₀) =
    (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) J γ t₀ (unitTangent t₀)
  exact (one_smul ℝ _).symm

omit [Group H] in
private lemma mfderivModel_id (x : H) (v : E') :
    mfderivModel J (id : H → H) x v = v := by
  have h : mfderiv J J (id : H → H) x (v : TangentSpace J x) = (v : TangentSpace J x) := by
    let w : TangentSpace J x := v
    change mfderiv J J (id : H → H) x w = w
    rw [mfderiv_id]
    rfl
  exact h

omit [Group H] in
private lemma mfderivModel_comp_apply {f g : H → H} {x : H}
    (hg : MDifferentiableAt J J g (f x)) (hf : MDifferentiableAt J J f x) (v : E') :
    mfderivModel J (g ∘ f) x v = mfderivModel J g (f x) (mfderivModel J f x v) :=
  mfderiv_comp_apply (I := J) (I' := J) (I'' := J) x hg hf (v : TangentSpace J x)

omit [Group H] in
private lemma mfderivModel_congr {f g : H → H} (hfg : f = g) (x : H) (v : E') :
    mfderivModel J f x v = mfderivModel J g x v := by
  subst hfg; rfl

omit [Group H] in
private lemma curveVelModel_const (c : H) (t₀ : ℝ) :
    curveVelModel J (fun _ : ℝ ↦ c) t₀ = 0 := by
  change mfderiv 𝓘(ℝ, ℝ) J (fun _ : ℝ ↦ c) t₀ (unitTangent t₀) = 0
  rw [mfderiv_const]
  rfl

omit [Group H] in
private lemma curveVelModel_eventuallyEq {γ₁ γ₂ : ℝ → H} {t₀ : ℝ} (h : γ₁ =ᶠ[𝓝 t₀] γ₂) :
    curveVelModel J γ₁ t₀ = curveVelModel J γ₂ t₀ :=
  DFunLike.congr_fun (h.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := J)) (unitTangent t₀)

omit [Group H] in
private lemma curveVelModel_comp {γ : ℝ → H} {f : H → H} {t₀ : ℝ}
    (hf : MDifferentiableAt J J f (γ t₀)) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) J γ t₀) :
    curveVelModel J (fun t ↦ f (γ t)) t₀ = mfderivModel J f (γ t₀) (curveVelModel J γ t₀) :=
  mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := J) (I'' := J) t₀ hf hγ (unitTangent t₀)

private lemma curveVelModel_mul [ContMDiffMul J 1 H] {γ₁ γ₂ : ℝ → H} {t₀ : ℝ}
    (h₁ : MDifferentiableAt 𝓘(ℝ, ℝ) J γ₁ t₀) (h₂ : MDifferentiableAt 𝓘(ℝ, ℝ) J γ₂ t₀) :
    curveVelModel J (fun t ↦ γ₁ t * γ₂ t) t₀ =
      mfderivModel J (· * γ₂ t₀) (γ₁ t₀) (curveVelModel J γ₁ t₀) +
        mfderivModel J (γ₁ t₀ * ·) (γ₂ t₀) (curveVelModel J γ₂ t₀) := by
  have h := (hasMFDerivAt_mul_curves (hasMFDerivAt_curve_smulRight h₁)
    (hasMFDerivAt_curve_smulRight h₂)).mfderiv
  let v := mfderiv J J (· * γ₂ t₀) (γ₁ t₀) (mfderiv 𝓘(ℝ, ℝ) J γ₁ t₀ (unitTangent t₀)) +
    mfderiv J J (γ₁ t₀ * ·) (γ₂ t₀) (mfderiv 𝓘(ℝ, ℝ) J γ₂ t₀ (unitTangent t₀))
  have hv : ((1 : ℝ →L[ℝ] ℝ).smulRight v) (unitTangent t₀) = v := by
    change (1 : ℝ) • v = v
    exact one_smul ℝ v
  exact (DFunLike.congr_fun h (unitTangent t₀)).trans hv

omit [Group H] in
private lemma curveVelModel_shift_zero {γ : ℝ → H} (s : ℝ) :
    curveVelModel J (fun t : ℝ ↦ γ (t + s)) 0 = curveVelModel J γ s := by
  have hshift : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ t + s) 0
      (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) := by
    have hfd : HasFDerivAt (fun t : ℝ ↦ t + s) (ContinuousLinearMap.id ℝ ℝ) 0 :=
      (hasFDerivAt_id (0 : ℝ)).add_const s
    exact hfd.hasMFDerivAt
  by_cases hγ : MDifferentiableAt 𝓘(ℝ, ℝ) J γ s
  · have hcomp := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := J)
      (f := fun t : ℝ ↦ t + s) (g := γ) 0 hγ hshift.mdifferentiableAt (zero_add s) (unitTangent 0)
    rw [hshift.mfderiv] at hcomp
    exact hcomp
  · have hcomp_not : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) J (fun t : ℝ ↦ γ (t + s)) 0 := by
      intro hdiff
      have hback : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ t - s) s :=
        ((hasFDerivAt_id s).sub_const s).hasMFDerivAt.mdifferentiableAt
      have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) J ((fun t : ℝ ↦ γ (t + s)) ∘ (fun t : ℝ ↦ t - s)) s :=
        hdiff.comp_of_eq s hback (sub_self s)
      have h2 : ((fun t : ℝ ↦ γ (t + s)) ∘ (fun t : ℝ ↦ t - s)) = γ := funext fun t ↦ by simp
      rw [h2] at h1
      exact hγ h1
    change mfderiv 𝓘(ℝ, ℝ) J (fun t : ℝ ↦ γ (t + s)) 0 (unitTangent 0) =
      mfderiv 𝓘(ℝ, ℝ) J γ s (unitTangent s)
    rw [mfderiv_zero_of_not_mdifferentiableAt hcomp_not, mfderiv_zero_of_not_mdifferentiableAt hγ]
    rfl

private lemma mfderiv_mul_right_comp [ContMDiffMul J 1 H] (x g₁ g₂ : H) (v : TangentSpace J x) :
    mfderiv J J (· * g₂) (x * g₁) (mfderiv J J (· * g₁) x v) =
      mfderiv J J (· * (g₁ * g₂)) x v := by
  have hcomp := mfderiv_comp_apply (I := J) (I' := J) (I'' := J)
    (f := fun y : H ↦ y * g₁) (g := fun y : H ↦ y * g₂) x
    (contMDiff_mul_right.mdifferentiableAt one_ne_zero)
    (contMDiff_mul_right.mdifferentiableAt one_ne_zero) v
  have hfun : (fun y : H ↦ y * g₂) ∘ (fun y : H ↦ y * g₁) = fun y : H ↦ y * (g₁ * g₂) := by
    funext y; exact mul_assoc y g₁ g₂
  rw [← hcomp, hfun]

private lemma mfderivModel_mul_right_comp [ContMDiffMul J 1 H] (x g₁ g₂ : H) (v : E') :
    mfderivModel J (· * g₂) (x * g₁) (mfderivModel J (· * g₁) x v) =
      mfderivModel J (· * (g₁ * g₂)) x v := by
  let w : TangentSpace J x := v
  exact mfderiv_mul_right_comp x g₁ g₂ w

private lemma mfderiv_mul_right_cancel_inv [ContMDiffMul J 1 H] (g : H) (v : TangentSpace J g) :
    mfderiv J J (· * g) 1 (mfderiv J J (· * g⁻¹) g v) = v := by
  have h := mfderiv_mul_right_comp (J := J) g g⁻¹ g v
  rw [mul_inv_cancel, inv_mul_cancel] at h
  have hid : (fun y : H ↦ y * 1) = id := funext mul_one
  rw [hid, mfderiv_id] at h
  exact h

private lemma mfderiv_mul_right_mulRightInvariantVectorField [ContMDiffMul J 1 H]
    (g₁ g₂ : H) (v : GroupLieAlgebra J H) :
    mfderiv J J (· * g₂) g₁ (mulRightInvariantVectorField (I := J) v g₁) =
      mulRightInvariantVectorField (I := J) v (g₁ * g₂) := by
  rw [mulRightInvariantVectorField_apply, mulRightInvariantVectorField_apply,
    ← mfderiv_comp_apply_of_eq (I := J) (I' := J) (I'' := J) (1 : H)
      (contMDiff_mul_right.mdifferentiableAt one_ne_zero)
      (contMDiff_mul_right.mdifferentiableAt one_ne_zero) (one_mul g₁)]
  have hfun : (fun y : H ↦ y * g₂) ∘ (fun y : H ↦ y * g₁) = fun y : H ↦ y * (g₁ * g₂) :=
    funext fun y ↦ mul_assoc y g₁ g₂
  rw [hfun]

private lemma mfderiv_mul_right_inv_mul_left [LieGroup J 1 H] (h : H) (v : GroupLieAlgebra J H) :
    mfderiv J J (· * h⁻¹) h (mfderiv J J (h * ·) 1 v) =
      adjointContinuousLinearMap (I := J) h v := by
  have h1 := mfderiv_mul_right_mulInvariantVectorField (I := J) h⁻¹ h v
  rw [mul_inv_cancel, inv_inv, mulInvariantVectorField_one] at h1
  exact h1

private lemma mfderivModel_mul_right_inv_mul_left [LieGroup J 1 H] (h : H) (v : E') :
    mfderivModel J (· * h⁻¹) h (mfderivModel J (h * ·) 1 v) = adjModel J h v := by
  let w : GroupLieAlgebra J H := v
  exact mfderiv_mul_right_inv_mul_left h w

private lemma mfderivModel_inv_one [LieGroup J 1 H] (v : E') :
    mfderivModel J (fun y : H ↦ y⁻¹) 1 v = -v := by
  let w : GroupLieAlgebra J H := v
  exact GroupLieAlgebra.mfderiv_inv_one_apply w

private lemma adjModel_apply [LieGroup J 1 H] (h : H) (v : E') :
    adjModel J h v = mfderivModel J (conjDiffeomorph (I := J) (n := 1) h) 1 v := by
  let w : GroupLieAlgebra J H := v
  exact adjointContinuousLinearMap_apply (I := J) h w

private lemma mulRightInvariantVectorField_adjointContinuousLinearMap [LieGroup J 1 H]
    (h : H) (v : GroupLieAlgebra J H) :
    mulRightInvariantVectorField (I := J) (adjointContinuousLinearMap (I := J) h v) h =
      mulInvariantVectorField (I := J) v h := by
  rw [mulRightInvariantVectorField_apply, ← mfderiv_mul_right_inv_mul_left h v]
  exact mfderiv_mul_right_cancel_inv h (mulInvariantVectorField (I := J) v h)

private lemma mfderiv_inv_mulRightInvariantVectorField [LieGroup J 1 H]
    (v : GroupLieAlgebra J H) (g : H) :
    mfderiv J J (fun k : H ↦ k⁻¹) g (mulRightInvariantVectorField (I := J) v g) =
      -mulInvariantVectorField (I := J) v g⁻¹ := by
  have hinv (k : H) : MDifferentiableAt J J (fun y : H ↦ y⁻¹) k :=
    (contMDiff_inv J 1).mdifferentiableAt one_ne_zero
  have hR : MDifferentiableAt J J (fun y : H ↦ y * g) 1 :=
    (contMDiff_mul_right (n := 1)).mdifferentiableAt one_ne_zero
  have hL : MDifferentiableAt J J (fun y : H ↦ g⁻¹ * y) 1 :=
    (contMDiff_mul_left (n := 1)).mdifferentiableAt one_ne_zero
  have hfun : (fun y : H ↦ y⁻¹) ∘ (fun y : H ↦ y * g) =
      (fun y : H ↦ g⁻¹ * y) ∘ fun y : H ↦ y⁻¹ := by
    funext y; simp
  rw [mulRightInvariantVectorField_apply,
    ← mfderiv_comp_apply_of_eq (1 : H) (hinv g) hR (one_mul g), hfun,
    mfderiv_comp_apply_of_eq (1 : H) hL (hinv 1) inv_one,
    GroupLieAlgebra.mfderiv_inv_one_apply, map_neg,
    GroupLieAlgebra.mulInvariantVectorField_apply]
  rfl

private lemma modelSpace_Ad [FiniteDimensional ℝ E'] [LieGroup J ∞ H] [T2Space H]
    (h : H) (u : LeftInvariantDerivation J H) :
    leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := J) (G := H) (Ad (I := J) h u) =
      adjModel J h
        (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := J) (G := H) u) := by
  have hAd := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_Ad (I := J) h u
  dsimp only at hAd
  let w : GroupLieAlgebra J H :=
    leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := J) (G := H) u
  have ht : tangentAd (I := J) h w = adjointContinuousLinearMap (I := J) h w :=
    tangentAd_apply (I := J) h w
  exact hAd.trans (congrArg (fun X : GroupLieAlgebra J H ↦ show E' from X) ht)

private lemma modelSpace_tilde [FiniteDimensional ℝ E'] [LieGroup J ∞ H] [T2Space H]
    (Θ : SmoothAutHom I G J H) (a : G) (u : LeftInvariantDerivation J H) :
    leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := J) (G := H) (Θ.tilde a u) =
      mfderivModel J (Θ a) 1
        (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := J) (G := H) u) := by
  have hθ := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_lieMap
    (Θ.toContMDiffMonoidMorphism a) u
  dsimp only at hθ
  rw [SmoothAutHom.coe_toContMDiffMonoidMorphism] at hθ
  rw [SmoothAutHom.tilde_apply]
  exact hθ

private lemma mfderiv_smoothAutHom_mulInvariantVectorField [FiniteDimensional ℝ E']
    [LieGroup J ∞ H] [T2Space H] (Θ : SmoothAutHom I G J H) (a : G) (g : H)
    (u : LeftInvariantDerivation J H) :
    mfderiv J J (Θ a) g
        (mulInvariantVectorField (I := J)
          (toLie J
            (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := J) (G := H) u)) g) =
      mulInvariantVectorField (I := J)
        (toLie J
          (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := J) (G := H)
            (Θ.tilde a u))) (Θ a g) := by
  let eu : GroupLieAlgebra J H := toLie J
    (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := J) (G := H) u)
  have hfun : (Θ a : H → H) ∘ (fun y : H ↦ g * y) = (fun y : H ↦ Θ a g * y) ∘ (Θ a : H → H) := by
    funext y; simp [Function.comp_apply]
  have hθ (x : H) : MDifferentiableAt J J (Θ a) x :=
    (Θ.contMDiff_apply a).mdifferentiableAt (by simp)
  have hL (k : H) : MDifferentiableAt J J (fun y : H ↦ k * y) 1 :=
    (contMDiff_mul_left (n := ∞)).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp_apply_of_eq (I := J) (I' := J) (I'' := J) (1 : H)
    (hθ g) (hL g) (mul_one g) eu
  have h2 := mfderiv_comp_apply_of_eq (I := J) (I' := J) (I'' := J) (1 : H)
    (hL (Θ a g)) (hθ 1) (map_one (Θ a)) eu
  have h3 := modelSpace_tilde Θ a u
  have hLhs := GroupLieAlgebra.mulInvariantVectorField_apply (I := J) (G := H) eu g
  have hRhs := GroupLieAlgebra.mulInvariantVectorField_apply (I := J) (G := H)
    (toLie J (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := J) (G := H)
      (Θ.tilde a u))) (Θ a g)
  have hmid := DFunLike.congr_fun (mfderiv_congr (I := J) (I' := J) (x := (1 : H)) hfun) eu
  exact (congrArg (mfderiv J J (Θ a) g) hLhs).trans <|
    h1.symm.trans <| hmid.trans <| h2.trans <|
      (congrArg (fun v : E' ↦ mfderiv J J (fun y : H ↦ Θ a g * y) 1 (toLie J v)) h3.symm).trans
        hRhs.symm

private lemma contMDiff_rightMaurerCartan_family [LieGroup J ∞ H]
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {MP : Type*} [TopologicalSpace MP] {K : ModelWithCorners ℝ EP MP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace MP P] [IsManifold K ∞ P]
    {F : ℝ × P → H} (hF : ContMDiff (𝓘(ℝ, ℝ).prod K) J ∞ F) :
    ContMDiff (𝓘(ℝ, ℝ).prod K) 𝓘(ℝ, E') ∞
      (fun p : ℝ × P ↦
        mfderivModel J (· * (F p)⁻¹) (F p) (curveVelModel J (fun t : ℝ ↦ F (t, p.2)) p.1)) := by
  have hσ₁ : ContMDiff (𝓘(ℝ, ℝ).prod K) 𝓘(ℝ, ℝ).tangent ∞
      (fun p : ℝ × P ↦ (TotalSpace.mk' ℝ p.1 (1 : ℝ) : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const
      𝓘(ℝ, ℝ) (1 : ℝ) ∞).comp contMDiff_fst
  have hσ₂ : ContMDiff (𝓘(ℝ, ℝ).prod K) K.tangent ∞
      (fun p : ℝ × P ↦ (TotalSpace.mk' EP p.2 0 : TangentBundle K P)) :=
    contMDiff_tangentBundle_mk_zero contMDiff_snd
  have hσ : ContMDiff (𝓘(ℝ, ℝ).prod K) (𝓘(ℝ, ℝ).prod K).tangent ∞
      (fun p : ℝ × P ↦ (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ K P).symm
        (TotalSpace.mk' ℝ p.1 (1 : ℝ), TotalSpace.mk' EP p.2 0)) :=
    contMDiff_equivTangentBundleProd_symm.comp (hσ₁.prodMk hσ₂)
  have hV : ContMDiff (𝓘(ℝ, ℝ).prod K) J.tangent ∞
      (fun p : ℝ × P ↦ tangentMap (𝓘(ℝ, ℝ).prod K) J F
        ((equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ K P).symm
          (TotalSpace.mk' ℝ p.1 (1 : ℝ), TotalSpace.mk' EP p.2 0))) :=
    (hF.contMDiff_tangentMap (m := ∞) (by simp)).comp hσ
  have hZ : ContMDiff (𝓘(ℝ, ℝ).prod K) J.tangent ∞
      (fun p : ℝ × P ↦ (TotalSpace.mk' E' (F p)⁻¹ 0 : TangentBundle J H)) :=
    contMDiff_tangentBundle_mk_zero ((contMDiff_inv J ∞).comp hF)
  have hW := contMDiff_tangentMap_mul_prod_comp (I := J) (G := H) (m := ∞) (n := ∞) (by simp)
    _ _ hV hZ
  have hW' : ContMDiff (𝓘(ℝ, ℝ).prod K) J.tangent ∞
      (fun p : ℝ × P ↦
        (TotalSpace.mk' E' (1 : H)
          (mfderiv J J (· * (F p)⁻¹) (F p)
            (mfderiv 𝓘(ℝ, ℝ) J (fun t : ℝ ↦ F (t, p.2)) p.1 (unitTangent p.1))) :
          TangentBundle J H)) := by
    refine hW.congr fun p ↦ ?_
    rw [tangentMap_mul_prod_apply]
    have hVpt : (tangentMap (𝓘(ℝ, ℝ).prod K) J F
        ((equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ K P).symm
          (TotalSpace.mk' ℝ p.1 (1 : ℝ), TotalSpace.mk' EP p.2 0))) =
        TotalSpace.mk' E' (F p)
          (mfderiv 𝓘(ℝ, ℝ) J (fun t : ℝ ↦ F (t, p.2)) p.1 (unitTangent p.1)) := by
      have hpair_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod K) ∞ (fun t : ℝ ↦ (t, p.2)) :=
        contMDiff_id.prodMk contMDiff_const
      have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod K) (I'' := J)
        (f := fun t : ℝ ↦ (t, p.2)) (g := F) p.1
        (hF.mdifferentiableAt (by simp)) (hpair_sm.mdifferentiableAt (by simp)) (unitTangent p.1)
      have hfst : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod K) (fun t : ℝ ↦ (t, p.2)) p.1 (unitTangent p.1) =
          (unitTangent p.1, (0 : TangentSpace K p.2)) := by
        rw [mfderiv_prod_left]
        rfl
      rw [hfst] at hcomp
      change TotalSpace.mk' E' (F p)
        (mfderiv (𝓘(ℝ, ℝ).prod K) J F p (unitTangent p.1, (0 : TangentSpace K p.2))) = _
      exact congrArg (TotalSpace.mk' E' (F p)) hcomp.symm
    rw [hVpt]
    simp only [map_zero, add_zero]
    rw [show F p * (F p)⁻¹ = 1 from mul_inv_cancel (F p)]
  intro p₀
  have hW0 := (Bundle.contMDiffAt_totalSpace_iff (E := TangentSpace J)).mp (hW' p₀)
  refine hW0.2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
  let w : TangentSpace J (1 : H) :=
    mfderiv J J (· * (F p)⁻¹) (F p)
      (mfderiv 𝓘(ℝ, ℝ) J (fun t : ℝ ↦ F (t, p.2)) p.1 (unitTangent p.1))
  have h1 := TangentBundle.trivializationAt_apply_tangentCoordChange (I := J) (x := (1 : H)) w
  have h2 : tangentCoordChange J (1 : H) 1 1 (w : E') = (w : E') :=
    tangentCoordChange_self (mem_extChartAt_source (I := J) (1 : H))
  exact (h1.trans h2).symm

private lemma rightMaurerCartan_conj_curve [LieGroup J ∞ H]
    (Θ : SmoothAutHom I G J H) (a : G) (h₀ : H)
    {σ γ : ℝ → H} (hσ : MDifferentiableAt 𝓘(ℝ, ℝ) J σ 0) (hσ0 : σ 0 = 1)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) J γ 0) (hγ0 : γ 0 = h₀) :
    mfderivModel J (· * h₀⁻¹) h₀
        (curveVelModel J (fun t : ℝ ↦ σ t * γ t * Θ a (σ t)⁻¹) 0) =
      curveVelModel J σ 0 +
        mfderivModel J (· * h₀⁻¹) h₀ (curveVelModel J γ 0) -
        adjModel J h₀ (mfderivModel J (Θ a) 1 (curveVelModel J σ 0)) := by
  have hinv_sm : MDifferentiableAt 𝓘(ℝ, ℝ) J (fun t : ℝ ↦ (σ t)⁻¹) 0 :=
    ((contMDiff_inv J ∞).mdifferentiableAt (by simp)).comp 0 hσ
  have hθ_inv : MDifferentiableAt 𝓘(ℝ, ℝ) J (fun t : ℝ ↦ Θ a (σ t)⁻¹) 0 :=
    ((Θ.contMDiff_apply a).mdifferentiableAt (by simp)).comp 0 hinv_sm
  have hprod : MDifferentiableAt 𝓘(ℝ, ℝ) J (fun t : ℝ ↦ γ t * Θ a (σ t)⁻¹) 0 :=
    ((contMDiff_mul J ∞).mdifferentiableAt (by simp)).comp 0 (hγ.prodMk hθ_inv)
  have hfun_assoc : (fun t : ℝ ↦ σ t * γ t * Θ a (σ t)⁻¹) =
      fun t : ℝ ↦ σ t * (γ t * Θ a (σ t)⁻¹) := funext fun t ↦ mul_assoc _ _ _
  have hθ0 : Θ a (σ 0)⁻¹ = 1 := by rw [hσ0, inv_one, map_one]
  have hprod0 : γ 0 * Θ a (σ 0)⁻¹ = h₀ := by rw [hγ0, hθ0, mul_one]
  have hd_θ_inv : curveVelModel J (fun t : ℝ ↦ Θ a (σ t)⁻¹) 0 =
      -mfderivModel J (Θ a) 1 (curveVelModel J σ 0) := by
    rw [curveVelModel_comp ((Θ.contMDiff_apply a).mdifferentiableAt (by simp)) hinv_sm,
      curveVelModel_comp ((contMDiff_inv J ∞).mdifferentiableAt (by simp)) hσ,
      hσ0, inv_one, mfderivModel_inv_one, map_neg]
  have hd_inner : curveVelModel J (fun t : ℝ ↦ γ t * Θ a (σ t)⁻¹) 0 =
      curveVelModel J γ 0 -
        mfderivModel J (h₀ * ·) 1 (mfderivModel J (Θ a) 1 (curveVelModel J σ 0)) := by
    rw [curveVelModel_mul hγ hθ_inv, hγ0, hθ0, hd_θ_inv,
      show (fun y : H ↦ y * 1) = id from funext mul_one, mfderivModel_id,
      map_neg, sub_eq_add_neg]
  have hd_outer : curveVelModel J (fun t : ℝ ↦ σ t * γ t * Θ a (σ t)⁻¹) 0 =
      mfderivModel J (· * h₀) 1 (curveVelModel J σ 0) +
        (curveVelModel J γ 0 -
          mfderivModel J (h₀ * ·) 1 (mfderivModel J (Θ a) 1 (curveVelModel J σ 0))) := by
    rw [hfun_assoc, curveVelModel_mul hσ hprod, hprod0, hσ0,
      show (fun y : H ↦ 1 * y) = id from funext one_mul, mfderivModel_id, hd_inner]
  rw [hd_outer, map_add, map_sub]
  have hcancel : mfderivModel J (· * h₀⁻¹) h₀ (mfderivModel J (· * h₀) 1 (curveVelModel J σ 0)) =
      curveVelModel J σ 0 := by
    have hc := mfderivModel_mul_right_comp (J := J) (1 : H) h₀ h₀⁻¹ (curveVelModel J σ 0)
    rw [one_mul, mul_inv_cancel, show (fun y : H ↦ y * 1) = id from funext mul_one,
      mfderivModel_id] at hc
    exact hc
  rw [hcancel, mfderivModel_mul_right_inv_mul_left]
  abel

namespace CrossedHomDeformation

variable {Θ : SmoothAutHom I G J H} {D : SmoothCrossedHom Θ}

/-- The smooth twisted adjoint representation associated to the time-`s` slice `𝒟.atTime s`. -/
@[expose] def twistedSmoothRepAt [FiniteDimensional ℝ E'] [IsManifold I ∞ G]
    [LieGroup J ∞ H] [T2Space H] (𝒟 : CrossedHomDeformation D) (s : ℝ) :
    SmoothRep I G (LeftInvariantDerivation J H) :=
  (𝒟.atTime s).twistedSmoothRep

@[simp, grind =]
theorem twistedSmoothRepAt_apply [FiniteDimensional ℝ E'] [IsManifold I ∞ G]
    [LieGroup J ∞ H] [T2Space H] (𝒟 : CrossedHomDeformation D) (s : ℝ) (a : G) :
    𝒟.twistedSmoothRepAt s a = (𝒟.atTime s).twistedRep a := rfl

@[simp]
theorem twistedSmoothRepAt_zero [FiniteDimensional ℝ E'] [IsManifold I ∞ G]
    [LieGroup J ∞ H] [T2Space H] (𝒟 : CrossedHomDeformation D) :
    𝒟.twistedSmoothRepAt 0 = D.twistedSmoothRep := by
  simp [twistedSmoothRepAt]

/-- The infinitesimal `1`-cocycle function `\hat{D}_s(a) ∈ 𝔥` associated to a deformation `𝒟`
at time `s`, given by `(R_{D_s(a)⁻¹})_{* D_s(a)} (d/dt|_{t=0} D_{t+s}(a))`. -/
def infinitesimalCocycleFun [FiniteDimensional ℝ E'] [LieGroup J ∞ H]
    (𝒟 : CrossedHomDeformation D) (s : ℝ) (a : G) : LeftInvariantDerivation J H :=
  (leftInvariantDerivationLieEquivGroupLieAlgebra (I := J) (G := H)
    BoundarylessManifold.isInteriorPoint).symm
    (mfderiv J J (· * (𝒟 (a, s))⁻¹) (𝒟 (a, s))
      (mfderiv 𝓘(ℝ, ℝ) J (fun t : ℝ ↦ 𝒟 (a, t + s)) 0 (1 : ℝ)))

theorem infinitesimalCocycleFun_def [FiniteDimensional ℝ E'] [LieGroup J ∞ H]
    (𝒟 : CrossedHomDeformation D) (s : ℝ) (a : G) :
    𝒟.infinitesimalCocycleFun s a =
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := J) (G := H)
        BoundarylessManifold.isInteriorPoint).symm
        (mfderiv J J (· * (𝒟 (a, s))⁻¹) (𝒟 (a, s))
          (mfderiv 𝓘(ℝ, ℝ) J (fun t : ℝ ↦ 𝒟 (a, t + s)) 0 (1 : ℝ))) :=
  (rfl)

private lemma modelSpace_infinitesimalCocycleFun [FiniteDimensional ℝ E'] [LieGroup J ∞ H]
    [T2Space H] (𝒟 : CrossedHomDeformation D) (s : ℝ) (a : G) :
    leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := J) (G := H)
        (𝒟.infinitesimalCocycleFun s a) =
      mfderivModel J (· * (𝒟 (a, s))⁻¹) (𝒟 (a, s))
        (curveVelModel J (fun t : ℝ ↦ 𝒟 (a, t + s)) 0) := by
  rw [infinitesimalCocycleFun,
    leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply_eq_lieEquiv_apply]
  have h := (leftInvariantDerivationLieEquivGroupLieAlgebra (I := J) (G := H)
    BoundarylessManifold.isInteriorPoint).apply_symm_apply
    (mfderiv J J (· * (𝒟 (a, s))⁻¹) (𝒟 (a, s))
      (mfderiv 𝓘(ℝ, ℝ) J (fun t : ℝ ↦ 𝒟 (a, t + s)) 0 (1 : ℝ)))
  exact congrArg (fun X : GroupLieAlgebra J H ↦ show E' from X) h

/-- Joint smoothness of `(s, a) ↦ \hat{D}_s(a)` on `ℝ × G`. -/
theorem contMDiff_infinitesimalCocycleFun [FiniteDimensional ℝ E'] [IsManifold I ∞ G]
    [LieGroup J ∞ H] [T2Space H] (𝒟 : CrossedHomDeformation D) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, LeftInvariantDerivation J H) ∞
      (Function.uncurry 𝒟.infinitesimalCocycleFun) := by
  let e : LeftInvariantDerivation J H ≃L[ℝ] E' :=
    (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := J)
      (G := H)).toContinuousLinearEquiv
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ (fun p : ℝ × G ↦ 𝒟 (p.2, p.1)) :=
    𝒟.contMDiff.comp (contMDiff_snd.prodMk contMDiff_fst)
  have hmc := contMDiff_rightMaurerCartan_family hF
  have hfun : Function.uncurry 𝒟.infinitesimalCocycleFun =
      fun p : ℝ × G ↦ e.symm
        (mfderivModel J (· * (𝒟 (p.2, p.1))⁻¹) (𝒟 (p.2, p.1))
          (curveVelModel J (fun t : ℝ ↦ 𝒟 (p.2, t)) p.1)) := by
    funext ⟨s, a⟩
    apply e.injective
    dsimp only [Function.uncurry]
    rw [e.apply_symm_apply]
    change leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := J) (G := H)
        (𝒟.infinitesimalCocycleFun s a) = _
    rw [modelSpace_infinitesimalCocycleFun]
    exact congrArg (mfderivModel J (· * (𝒟 (a, s))⁻¹) (𝒟 (a, s)))
      (curveVelModel_shift_zero (J := J) (γ := fun t : ℝ ↦ 𝒟 (a, t)) s)
  rw [hfun]
  exact e.symm.contDiff.contMDiff.comp hmc

/-- The infinitesimal `1`-cochain `\hat{D}_s ∈ C^1_{\mathrm{sm}}(G; 𝔥)` at time `s`. -/
@[expose] def infinitesimalCochain [FiniteDimensional ℝ E'] [IsManifold I ∞ G]
    [LieGroup J ∞ H] [T2Space H] (𝒟 : CrossedHomDeformation D) (s : ℝ) :
    SmoothCochain I G (LeftInvariantDerivation J H) 1 :=
  SmoothCochain.oneEquiv.symm
    ⟨𝒟.infinitesimalCocycleFun s,
      𝒟.contMDiff_infinitesimalCocycleFun.comp (contMDiff_const.prodMk contMDiff_id)⟩

@[simp, grind =]
theorem infinitesimalCochain_apply [FiniteDimensional ℝ E'] [IsManifold I ∞ G]
    [LieGroup J ∞ H] [T2Space H] (𝒟 : CrossedHomDeformation D) (s : ℝ) (a : G) :
    𝒟.infinitesimalCochain s ![a] = 𝒟.infinitesimalCocycleFun s a := rfl

/-- For every `s : ℝ` and `a, b : G`, the infinitesimal cocycle satisfies the `1`-cocycle identity
`\hat{D}_s(a * b) = \hat{D}_s(a) + \Theta_{D_s}(a) \hat{D}_s(b)`. -/
theorem infinitesimalCocycleFun_mul [FiniteDimensional ℝ E'] [LieGroup J ∞ H] [T2Space H]
    (𝒟 : CrossedHomDeformation D) (s : ℝ) (a b : G) :
    𝒟.infinitesimalCocycleFun s (a * b) =
      𝒟.infinitesimalCocycleFun s a +
        (𝒟.atTime s).twistedRep a (𝒟.infinitesimalCocycleFun s b) := by
  let e := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := J) (G := H)
  apply e.injective
  rw [map_add, SmoothCrossedHom.twistedRep_apply, atTime_apply]
  change leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := J) (G := H)
      (𝒟.infinitesimalCocycleFun s (a * b)) =
    leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := J) (G := H)
      (𝒟.infinitesimalCocycleFun s a) +
    leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := J) (G := H)
      (Ad (I := J) (𝒟 (a, s)) (Θ.tilde a (𝒟.infinitesimalCocycleFun s b)))
  rw [modelSpace_infinitesimalCocycleFun, modelSpace_infinitesimalCocycleFun,
    modelSpace_Ad, modelSpace_tilde, modelSpace_infinitesimalCocycleFun]
  let h_a := 𝒟 (a, s)
  let h_b := 𝒟 (b, s)
  let h_ab := 𝒟 (a * b, s)
  have hmul_pt : h_ab = h_a * Θ a h_b := 𝒟.map_mul s a b
  have hγa : MDifferentiableAt 𝓘(ℝ, ℝ) J (fun t : ℝ ↦ 𝒟 (a, t + s)) 0 :=
    (𝒟.contMDiff.comp (contMDiff_const.prodMk (contMDiff_id.add contMDiff_const))).mdifferentiableAt
      (by simp)
  have hγb : MDifferentiableAt 𝓘(ℝ, ℝ) J (fun t : ℝ ↦ 𝒟 (b, t + s)) 0 :=
    (𝒟.contMDiff.comp (contMDiff_const.prodMk (contMDiff_id.add contMDiff_const))).mdifferentiableAt
      (by simp)
  have hθb : MDifferentiableAt 𝓘(ℝ, ℝ) J (fun t : ℝ ↦ Θ a (𝒟 (b, t + s))) 0 :=
    ((Θ.contMDiff_apply a).mdifferentiableAt (by simp)).comp 0 hγb
  have hcurve_eq : (fun t : ℝ ↦ 𝒟 (a * b, t + s)) =
      fun t : ℝ ↦ 𝒟 (a, t + s) * Θ a (𝒟 (b, t + s)) :=
    funext fun t ↦ 𝒟.map_mul (t + s) a b
  have hleib := curveVelModel_mul (J := J) hγa hθb
  rw [← hcurve_eq, zero_add] at hleib
  change mfderivModel J (· * h_ab⁻¹) h_ab (curveVelModel J (fun t : ℝ ↦ 𝒟 (a * b, t + s)) 0) =
    mfderivModel J (· * h_a⁻¹) h_a (curveVelModel J (fun t : ℝ ↦ 𝒟 (a, t + s)) 0) +
      adjModel J h_a
        (mfderivModel J (Θ a) 1
          (mfderivModel J (· * h_b⁻¹) h_b (curveVelModel J (fun t : ℝ ↦ 𝒟 (b, t + s)) 0)))
  rw [hleib, map_add]
  congr 1
  · change mfderivModel J (· * h_ab⁻¹) h_ab
        (mfderivModel J (· * Θ a h_b) h_a (curveVelModel J (fun t : ℝ ↦ 𝒟 (a, t + s)) 0)) = _
    rw [hmul_pt, mul_inv_rev, mfderivModel_mul_right_comp, mul_inv_cancel_left]
  · rw [curveVelModel_comp ((Θ.contMDiff_apply a).mdifferentiableAt (by simp)) hγb, zero_add]
    change mfderivModel J (· * h_ab⁻¹) h_ab
        (mfderivModel J (h_a * ·) (Θ a h_b)
          (mfderivModel J (Θ a) h_b (curveVelModel J (fun t : ℝ ↦ 𝒟 (b, t + s)) 0))) = _
    let vb : E' := curveVelModel J (fun t : ℝ ↦ 𝒟 (b, t + s)) 0
    have hcomp_left :
        ((fun y : H ↦ y * h_ab⁻¹) ∘ (fun y : H ↦ h_a * y)) ∘ (Θ a : H → H) =
          ((conjDiffeomorph (I := J) (n := 1) h_a : H → H) ∘ (Θ a : H → H)) ∘
            (fun y : H ↦ y * h_b⁻¹) := by
      funext y
      simp only [Function.comp_apply, conjDiffeomorph_apply, hmul_pt, mul_inv_rev,
        MulEquiv.map_mul, map_inv, mul_assoc]
    have hL1 := mfderivModel_comp_apply (J := J)
      (g := fun y : H ↦ y * h_ab⁻¹) (f := fun y : H ↦ h_a * y) (x := Θ a h_b)
      ((contMDiff_mul_right (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiff_mul_left (n := ∞)).mdifferentiableAt (by simp))
      (mfderivModel J (Θ a) h_b vb)
    have hL2 := mfderivModel_comp_apply (J := J)
      (g := (fun y : H ↦ y * h_ab⁻¹) ∘ (fun y : H ↦ h_a * y)) (f := Θ a) (x := h_b)
      (((contMDiff_mul_right (n := ∞)).comp (contMDiff_mul_left (n := ∞))).mdifferentiableAt
        (by simp))
      ((Θ.contMDiff_apply a).mdifferentiableAt (by simp)) vb
    have hR2 := mfderivModel_comp_apply (J := J)
      (g := (conjDiffeomorph (I := J) (n := 1) h_a : H → H) ∘ (Θ a : H → H))
      (f := fun y : H ↦ y * h_b⁻¹) (x := h_b)
      (((conjDiffeomorph (I := J) (n := 1) h_a).contMDiff.comp
        ((Θ.contMDiff_apply a).of_le (by simp))).mdifferentiableAt (by simp))
      ((contMDiff_mul_right (n := ∞)).mdifferentiableAt (by simp)) vb
    have hR1 := mfderivModel_comp_apply (J := J)
      (g := conjDiffeomorph (I := J) (n := 1) h_a) (f := Θ a) (x := 1)
      ((conjDiffeomorph (I := J) (n := 1) h_a).mdifferentiable (by simp) _)
      ((Θ.contMDiff_apply a).mdifferentiableAt (by simp))
      (mfderivModel J (· * h_b⁻¹) h_b vb)
    rw [← hmul_pt] at hL1
    rw [mul_inv_cancel] at hR2
    rw [MulEquiv.map_one (Θ a)] at hR1
    exact hL1.symm.trans <| hL2.symm.trans <|
      (mfderivModel_congr hcomp_left h_b vb).trans <| hR2.trans <| hR1.trans <| by
        rw [← adjModel_apply]

/-- For every `s : ℝ`, the infinitesimal cochain `\hat{D}_s` lies in the submodule of smooth
`1`-cocycles of `𝒟.twistedSmoothRepAt s`. -/
theorem infinitesimalCochain_mem_cocycles [FiniteDimensional ℝ E'] [ContMDiffMul I ∞ G]
    [LieGroup J ∞ H] [T2Space H] (𝒟 : CrossedHomDeformation D) (s : ℝ) :
    𝒟.infinitesimalCochain s ∈ (𝒟.twistedSmoothRepAt s).cocycles 1 := by
  rw [SmoothRep.mem_cocycles_one_iff]
  intro a b
  exact 𝒟.infinitesimalCocycleFun_mul s a b

/-- If two deformations `𝒟` and `𝒟'` of `D` are equivalent on `(-ε, ε)`, then the difference
`\hat{D}'_0 - \hat{D}_0` is the `1`-coboundary of a vector `w ∈ 𝔥`. -/
theorem exists_coboundary_sub_infinitesimalCocycleFun_of_areEquivOn [FiniteDimensional ℝ E']
    [LieGroup J ∞ H] [T2Space H] {𝒟 𝒟' : CrossedHomDeformation D} {ε : ℝ}
    (heq : 𝒟.AreEquivOn 𝒟' ε) :
    ∃ w : LeftInvariantDerivation J H,
      ∀ a : G, 𝒟'.infinitesimalCocycleFun 0 a - 𝒟.infinitesimalCocycleFun 0 a =
        D.twistedRep a w - w := by
  rcases heq with ⟨hε, τ, hτ, hτ0, hconj⟩
  have h0mem : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hτ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) J τ 0 :=
    (hτ.contMDiffAt (isOpen_Ioo.mem_nhds h0mem)).mdifferentiableAt (by simp)
  let e := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := J) (G := H)
  let w : LeftInvariantDerivation J H := e.symm (curveVelModel J τ 0)
  refine ⟨w, fun a ↦ ?_⟩
  apply e.injective
  rw [map_sub, map_sub, SmoothCrossedHom.twistedRep_apply]
  have hew : e w = curveVelModel J τ 0 := e.apply_symm_apply _
  rw [hew]
  change leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := J) (G := H)
      (𝒟'.infinitesimalCocycleFun 0 a) -
    leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := J) (G := H)
      (𝒟.infinitesimalCocycleFun 0 a) =
    leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := J) (G := H)
      (Ad (I := J) (D a) (Θ.tilde a w)) - curveVelModel J τ 0
  rw [modelSpace_infinitesimalCocycleFun, modelSpace_infinitesimalCocycleFun,
    modelSpace_Ad, modelSpace_tilde, hew]
  have h𝒟'_diff : MDifferentiableAt 𝓘(ℝ, ℝ) J (fun t : ℝ ↦ 𝒟' (a, t)) 0 :=
    (𝒟'.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have h_ev : (fun t : ℝ ↦ 𝒟 (a, t)) =ᶠ[𝓝 0] (fun t : ℝ ↦ τ t * 𝒟' (a, t) * Θ a (τ t)⁻¹) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0mem) fun t ht ↦ hconj a t ht
  have hsh : (fun t : ℝ ↦ 𝒟 (a, t + 0)) = fun t : ℝ ↦ 𝒟 (a, t) :=
    funext fun t ↦ by rw [add_zero]
  have hsh' : (fun t : ℝ ↦ 𝒟' (a, t + 0)) = fun t : ℝ ↦ 𝒟' (a, t) :=
    funext fun t ↦ by rw [add_zero]
  rw [hsh, hsh', 𝒟.map_zero a, 𝒟'.map_zero a, curveVelModel_eventuallyEq h_ev,
    rightMaurerCartan_conj_curve Θ a (D a) hτ_diff hτ0 h𝒟'_diff (𝒟'.map_zero a)]
  abel

/-- Equivalent deformations of `D` define the same cohomology class in `H^1_{\mathrm{sm}}(G; 𝔥)`
for the twisted representation `D.twistedSmoothRep`. -/
theorem cohomologyMk_infinitesimalCochain_eq_of_areEquivOn [FiniteDimensional ℝ E']
    [ContMDiffMul I ∞ G] [LieGroup J ∞ H] [T2Space H]
    {𝒟 𝒟' : CrossedHomDeformation D} {ε : ℝ} (heq : 𝒟.AreEquivOn 𝒟' ε) :
    D.twistedSmoothRep.cohomologyMk 1
        ⟨𝒟'.infinitesimalCochain 0, by
          simpa only [twistedSmoothRepAt_zero] using 𝒟'.infinitesimalCochain_mem_cocycles 0⟩ =
      D.twistedSmoothRep.cohomologyMk 1
        ⟨𝒟.infinitesimalCochain 0, by
          simpa only [twistedSmoothRepAt_zero] using 𝒟.infinitesimalCochain_mem_cocycles 0⟩ := by
  rw [SmoothRep.cohomologyMk_eq_iff, SmoothRep.mem_coboundaries_one_iff]
  obtain ⟨w, hw⟩ := exists_coboundary_sub_infinitesimalCocycleFun_of_areEquivOn heq
  exact ⟨w, fun a ↦ hw a⟩

end CrossedHomDeformation

end LeibnizAndCocycle

/-! ### 3. Smooth vanishing and Moser trivialization (Theorem `\ref{trivial}`) -/

section MoserRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
  {H : Type*} [TopologicalSpace H] [ChartedSpace M' H] [Group H]
  {Θ : SmoothAutHom I G J H} {D : SmoothCrossedHom Θ}

namespace CrossedHomDeformation

/-- The infinitesimal cohomology classes `[\hat{D}_s] ∈ H^1(D_s)` vanish smoothly on `ℝ` if
there exists a `C^∞` map `κ : ℝ → 𝔥` such that `d^{D_s}(κ s) = \hat{D}_s` for all `s : ℝ`. -/
@[expose] def SmoothlyVanishesOn [FiniteDimensional ℝ E'] [LieGroup J ∞ H]
    (𝒟 : CrossedHomDeformation D) : Prop :=
  let _ : T2Space H := J.t2Space_of_lieGroup ∞
  ∃ κ : ℝ → LeftInvariantDerivation J H, ContDiff ℝ ∞ κ ∧
    ∀ s : ℝ, ∀ a : G, (𝒟.atTime s).twistedRep a (κ s) - κ s = 𝒟.infinitesimalCocycleFun s a

@[simp, grind =]
theorem smoothlyVanishesOn_iff [FiniteDimensional ℝ E'] [LieGroup J ∞ H]
    (𝒟 : CrossedHomDeformation D) :
    𝒟.SmoothlyVanishesOn ↔
      let _ : T2Space H := J.t2Space_of_lieGroup ∞
      ∃ κ : ℝ → LeftInvariantDerivation J H, ContDiff ℝ ∞ κ ∧
        ∀ s : ℝ, ∀ a : G, (𝒟.atTime s).twistedRep a (κ s) - κ s =
          𝒟.infinitesimalCocycleFun s a := Iff.rfl

/-- If a deformation `𝒟` of `D` is globally trivial on `ℝ`, then its infinitesimal cohomology
classes `[\hat{D}_s]` vanish smoothly on `ℝ`. -/
theorem smoothlyVanishesOn_of_isTrivialOnUniv [FiniteDimensional ℝ E']
    [LieGroup J ∞ H] {𝒟 : CrossedHomDeformation D} (htriv : 𝒟.IsTrivialOnUniv) :
    𝒟.SmoothlyVanishesOn := by
  let _ : T2Space H := J.t2Space_of_lieGroup ∞
  dsimp only [SmoothlyVanishesOn]
  rcases htriv with ⟨τ, hτ, _, hconj⟩
  let e : LeftInvariantDerivation J H ≃L[ℝ] E' :=
    (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := J)
      (G := H)).toContinuousLinearEquiv
  let κ : ℝ → LeftInvariantDerivation J H := fun s ↦
    -e.symm (mfderivModel J (· * (τ s)⁻¹) (τ s) (curveVelModel J τ s))
  refine ⟨κ, ?_, fun s a ↦ ?_⟩
  · have hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) J ∞ (fun p : ℝ × ℝ ↦ τ p.1) :=
      hτ.comp contMDiff_fst
    have hmc := (contMDiff_rightMaurerCartan_family hF).comp
      (contMDiff_id.prodMk (contMDiff_const (c := (0 : ℝ))))
    exact (contMDiff_iff_contDiff.mp (e.symm.contDiff.contMDiff.comp hmc)).neg
  · let σ : ℝ → H := fun t ↦ τ (t + s) * (τ s)⁻¹
    have hσ0 : σ 0 = 1 := by simp [σ]
    have hσ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) J σ 0 :=
      (((contMDiff_mul_right (n := ∞)).comp
        (hτ.comp (contMDiff_id.add contMDiff_const))).mdifferentiableAt (by simp))
    have hσ_vel : curveVelModel J σ 0 = -e (κ s) := by
      have hcomp := curveVelModel_comp (J := J) (γ := fun t : ℝ ↦ τ (t + s))
        (f := fun y : H ↦ y * (τ s)⁻¹) (t₀ := 0)
        ((contMDiff_mul_right (n := ∞)).mdifferentiableAt (by simp))
        ((hτ.comp (contMDiff_id.add contMDiff_const)).mdifferentiableAt (by simp))
      rw [zero_add, curveVelModel_shift_zero] at hcomp
      have hκe : e (κ s) = -mfderivModel J (· * (τ s)⁻¹) (τ s) (curveVelModel J τ s) := by
        dsimp only [κ]
        rw [map_neg, e.apply_symm_apply]
      rw [hκe, neg_neg]
      exact hcomp
    have hcurve : (fun t : ℝ ↦ 𝒟 (a, t + s)) = fun t : ℝ ↦ σ t * 𝒟 (a, s) * Θ a (σ t)⁻¹ := by
      funext t
      rw [hconj a (t + s), hconj a s]
      have hθ_cancel : Θ a (τ s)⁻¹ * Θ a (σ t)⁻¹ = Θ a (τ (t + s))⁻¹ := by
        rw [← MulEquiv.map_mul (Θ a), show (τ s)⁻¹ * (σ t)⁻¹ = (τ (t + s))⁻¹ by simp [σ]]
      simp only [mul_assoc]
      rw [show σ t * (τ s * (D a * (Θ a (τ s)⁻¹ * Θ a (σ t)⁻¹))) =
          (σ t * τ s) * (D a * (Θ a (τ s)⁻¹ * Θ a (σ t)⁻¹)) by simp [mul_assoc],
        hθ_cancel, show σ t * τ s = τ (t + s) by simp [σ]]
    have hrc := rightMaurerCartan_conj_curve Θ a (𝒟 (a, s)) hσ_diff hσ0
      (mdifferentiableAt_const (c := 𝒟 (a, s))) rfl
    rw [curveVelModel_const, ContinuousLinearMap.map_zero, add_zero, ← hcurve] at hrc
    apply e.injective
    rw [map_sub, SmoothCrossedHom.twistedRep_apply, atTime_apply]
    change leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := J) (G := H)
        (Ad (I := J) (𝒟 (a, s)) (Θ.tilde a (κ s))) - e (κ s) =
      leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := J) (G := H)
        (𝒟.infinitesimalCocycleFun s a)
    rw [modelSpace_Ad, modelSpace_tilde, modelSpace_infinitesimalCocycleFun]
    change adjModel J (𝒟 (a, s)) (mfderivModel J (Θ a) 1 (e (κ s))) - e (κ s) = _
    generalize κ s = w at hσ_vel ⊢
    rw [hrc, hσ_vel, map_neg, map_neg]
    abel

private lemma contMDiff_prod_vectorField [LieGroup J ∞ H]
    (W : (p : ℝ × H) → TangentSpace J p.2)
    (hW : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent ∞
      (fun p : ℝ × H ↦ (TotalSpace.mk' E' p.2 (W p) : TangentBundle J H))) :
    ContMDiff (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J).tangent ∞
      (fun p : ℝ × H ↦ (⟨p, ((1 : ℝ), W p)⟩ : TangentBundle (𝓘(ℝ, ℝ).prod J) (ℝ × H))) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ).tangent ∞
      (fun p : ℝ × H ↦ (TotalSpace.mk' ℝ p.1 (1 : ℝ) : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const 𝓘(ℝ, ℝ) (1 : ℝ) ∞).comp
      contMDiff_fst
  exact (contMDiff_equivTangentBundleProd_symm.comp (h1.prodMk hW)).congr fun p ↦ rfl

omit [Group H] in
private lemma isMIntegralCurveOn_prod_id_iff
    (W : (p : ℝ × H) → TangentSpace J p.2) {η : ℝ → H} {s : Set ℝ}
    (hη : ∀ t ∈ s, HasMFDerivAt 𝓘(ℝ, ℝ) J η t ((1 : ℝ →L[ℝ] ℝ).smulRight (W (t, η t)))) :
    IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ).prod J) (fun t : ℝ ↦ (t, η t))
      (fun p : ℝ × H ↦ (((1 : ℝ), W p) : TangentSpace (𝓘(ℝ, ℝ).prod J) p)) s := by
  intro t ht
  have hpair := (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).prodMk (hη t ht)
  refine hpair.hasMFDerivWithinAt.congr_mfderiv ?_
  apply ContinuousLinearMap.ext_ring
  change ((1 : ℝ), (1 : ℝ) • W (t, η t)) = ((1 : ℝ) • (1 : ℝ), (1 : ℝ) • W (t, η t))
  exact Prod.ext (one_smul ℝ (1 : ℝ)).symm rfl

/-- If the infinitesimal cohomology classes `[\hat{D}_s]` vanish smoothly on `ℝ`, then `𝒟` is
uniformly trivial on an open interval `(-ε, ε)` independent of `a : G`. -/
theorem isTrivial_of_smoothlyVanishesOn [FiniteDimensional ℝ E']
    [LieGroup J ∞ H] {𝒟 : CrossedHomDeformation D} (hvan : 𝒟.SmoothlyVanishesOn) :
    𝒟.IsTrivial := by
  let _ : T2Space H := J.t2Space_of_lieGroup ∞
  let _ : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  dsimp only [SmoothlyVanishesOn] at hvan
  rcases hvan with ⟨α, hα, hα_eq⟩
  let e : LeftInvariantDerivation J H ≃L[ℝ] E' :=
    (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := J)
      (G := H)).toContinuousLinearEquiv
  let αE : ℝ → E' := fun s ↦ e (α s)
  have hαE : ContDiff ℝ ∞ αE := e.contDiff.comp hα
  -- Step 1: autonomous vector field `V_R (s, h) = (1, -mulRightInvariantVectorField (α s) h)`.
  let WR : (p : ℝ × H) → TangentSpace J p.2 := fun p ↦
    -mulRightInvariantVectorField (I := J) (toLie J (αE p.1)) p.2
  let VR : (p : ℝ × H) → TangentSpace (𝓘(ℝ, ℝ).prod J) p := fun p ↦ ((1 : ℝ), WR p)
  have hWR : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent ∞
      (fun p : ℝ × H ↦ (TotalSpace.mk' E' p.2 (WR p) : TangentBundle J H)) := by
    have hbase := (contMDiff_mulRightInvariantVectorField_modelSpace (I := J) (G := H)
      (m := ∞) (n := ∞) (by simp)).comp
      ((hαE.neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
    refine hbase.congr fun p ↦ ?_
    have hneg (v : GroupLieAlgebra J H) (g : H) :
        -mulRightInvariantVectorField (I := J) v g =
          mulRightInvariantVectorField (I := J) (-v) g := by
      rw [mulRightInvariantVectorField_apply, mulRightInvariantVectorField_apply, map_neg]
      rfl
    exact congrArg (TotalSpace.mk' E' p.2) (hneg (toLie J (αE p.1)) p.2)
  have hVR : ContMDiff (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J).tangent ∞
      (fun p : ℝ × H ↦ (⟨p, VR p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod J) (ℝ × H))) :=
    contMDiff_prod_vectorField WR hWR
  have hint_prod : ∀ p : ℝ × H, (𝓘(ℝ, ℝ).prod J).IsInteriorPoint p := fun _ ↦
    BoundarylessManifold.isInteriorPoint
  obtain ⟨γ, hγ0, hγ_at⟩ := exists_isMIntegralCurveAt_of_contMDiffAt (I := 𝓘(ℝ, ℝ).prod J)
    (v := VR) (x₀ := ((0 : ℝ), (1 : H))) 0 ((hVR.of_le (by simp)).contMDiffAt) (hint_prod (0, 1))
  obtain ⟨ε, hε, hγ_ball⟩ := isMIntegralCurveAt_iff'.mp hγ_at
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hγ_ball
  have hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) ∞ γ (Ioo (-ε) ε) := by
    rw [contMDiffOn_infty]
    intro n
    let _ : IsManifold (𝓘(ℝ, ℝ).prod J) (n + 1 : ℕ) (ℝ × H) :=
      IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
    exact (TauCeti.Manifold.contMDiffOn_succ_of_isMIntegralCurveOn n
      isOpen_Ioo.uniqueDiffOn hγ_ball (fun t _ ↦ hint_prod (γ t))
      (fun t _ ↦ (hVR.of_le (by exact_mod_cast le_top)).contMDiffAt)).of_le
      (by exact_mod_cast Nat.le_succ n)
  have hγ_fst : ∀ s ∈ Ioo (-ε) ε, (γ s).1 = s := by
    have hderiv : ∀ s ∈ Ioo (-ε) ε, HasDerivAt (fun t : ℝ ↦ (γ t).1) 1 s := by
      intro s hs
      have hγs := (hγ_ball s hs).hasMFDerivAt (isOpen_Ioo.mem_nhds hs)
      have hfst := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := J) (x := γ s)).comp s hγs
      have hfst' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ (γ t).1) s
          (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) := by
        refine hfst.congr_mfderiv ?_
        apply ContinuousLinearMap.ext
        intro r
        change ((show ℝ from r) • (VR (γ s))).1 = (show ℝ from r) • (1 : ℝ)
        rfl
      rw [hasDerivAt_iff_hasFDerivAt]
      exact hasMFDerivAt_iff_hasFDerivAt.mp hfst'
    have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
    have heq := isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
      (fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt)
      (fun s _ ↦ (hasDerivAt_id s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hderiv s hs).deriv, (hasDerivAt_id s).deriv])
      h0 (congrArg Prod.fst hγ0)
    intro s hs
    exact heq hs
  let τ : ℝ → H := fun s ↦ (γ s).2
  have hτ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) J ∞ τ (Ioo (-ε) ε) :=
    contMDiff_snd.comp_contMDiffOn hγ_smooth
  have hτ0 : τ 0 = 1 := congrArg Prod.snd hγ0
  have hτ_deriv : ∀ s ∈ Ioo (-ε) ε,
      HasMFDerivAt 𝓘(ℝ, ℝ) J τ s
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (-mulRightInvariantVectorField (I := J) (toLie J (αE s)) (τ s))) := by
    intro s hs
    have hγs := (hγ_ball s hs).hasMFDerivAt (isOpen_Ioo.mem_nhds hs)
    have hsnd := (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := J) (x := γ s)).comp s hγs
    refine hsnd.congr_mfderiv ?_
    apply ContinuousLinearMap.ext
    intro r
    change (show ℝ from r) • WR (γ s) =
      (show ℝ from r) • (-mulRightInvariantVectorField (I := J) (toLie J (αE s)) (τ s))
    congr 1
    dsimp only [WR, τ]
    rw [hγ_fst s hs]
  -- Step 2: for each `a : G`, compare `t ↦ (t, 𝒟 (a, t))` and `t ↦ (t, τ t * D a * Θ a (τ t)⁻¹)`
  -- as integral curves on `Ioo (-ε) ε` of the same smooth autonomous vector field `V_a` on `ℝ × H`.
  refine ⟨ε, hε, τ, hτ_smooth, hτ0, fun a s hs ↦ ?_⟩
  let v_a : ℝ → H → E' := fun t h ↦ e (Ad (I := J) h (Θ.tilde a (α t)) - α t)
  let Wa : (p : ℝ × H) → TangentSpace J p.2 := fun p ↦
    mulRightInvariantVectorField (I := J) (toLie J (v_a p.1 p.2)) p.2
  let Va : (p : ℝ × H) → TangentSpace (𝓘(ℝ, ℝ).prod J) p := fun p ↦ ((1 : ℝ), Wa p)
  have hWa_smooth : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent ∞
      (fun p : ℝ × H ↦ (TotalSpace.mk' E' p.2 (Wa p) : TangentBundle J H)) := by
    let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    let θL : LeftInvariantDerivation J H →L[ℝ] LeftInvariantDerivation J H :=
      LinearMap.toContinuousLinearMap (Θ.tilde a).toLinearMap
    have hθ_α : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, LeftInvariantDerivation J H) ∞
        (fun p : ℝ × H ↦ Θ.tilde a (α p.1)) :=
      (θL.contDiff.comp hα).contMDiff.comp contMDiff_fst
    have hAd_sm : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, LeftInvariantDerivation J H) ∞
        (fun p : ℝ × H ↦ Ad (I := J) p.2 (Θ.tilde a (α p.1))) :=
      (contMDiff_Ad_apply (I := J) (G := H)).comp (contMDiff_snd.prodMk hθ_α)
    have hva_sm : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E') ∞ (fun p : ℝ × H ↦ v_a p.1 p.2) :=
      e.contDiff.contMDiff.comp (hAd_sm.sub (hα.contMDiff.comp contMDiff_fst))
    exact (contMDiff_mulRightInvariantVectorField_modelSpace (I := J) (G := H)
      (m := ∞) (n := ∞) (by simp)).comp (hva_sm.prodMk contMDiff_snd)
  have hVa_smooth : ContMDiff (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J).tangent ∞
      (fun p : ℝ × H ↦ (⟨p, Va p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod J) (ℝ × H))) :=
    contMDiff_prod_vectorField Wa hWa_smooth
  have hWa_split (t : ℝ) (h : H) :
      Wa (t, h) =
        mulInvariantVectorField (I := J) (toLie J (e (Θ.tilde a (α t)))) h -
          mulRightInvariantVectorField (I := J) (toLie J (αE t)) h := by
    have hv_eq : v_a t h =
        adjModel J h (e (Θ.tilde a (α t))) - αE t := by
      dsimp only [v_a, αE]
      rw [map_sub]
      congr 1
      exact modelSpace_Ad h (Θ.tilde a (α t))
    dsimp only [Wa]
    rw [hv_eq, toLie_sub, mulRightInvariantVectorField_apply, map_sub]
    exact congrArg₂ (· - ·)
      ((mulRightInvariantVectorField_apply _ h).symm.trans
        (mulRightInvariantVectorField_adjointContinuousLinearMap h
          (toLie J (e (Θ.tilde a (α t))))))
      (mulRightInvariantVectorField_apply _ h).symm
  -- Curve 1: `t ↦ (t, 𝒟 (a, t))` is an integral curve of `Va` on `Ioo (-ε) ε`.
  have hcurve1 : IsMIntegralCurveOn (fun t : ℝ ↦ (t, 𝒟 (a, t))) Va (Ioo (-ε) ε) := by
    apply isMIntegralCurveOn_prod_id_iff Wa
    intro t _
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) J (fun u : ℝ ↦ 𝒟 (a, u)) t :=
      (𝒟.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
    refine (hasMFDerivAt_curve_smulRight hd).congr_mfderiv ?_
    apply ContinuousLinearMap.ext
    intro r
    change (show ℝ from r) •
        (mfderiv 𝓘(ℝ, ℝ) J (fun u : ℝ ↦ 𝒟 (a, u)) t (unitTangent t)) =
      (show ℝ from r) • Wa (t, 𝒟 (a, t))
    congr 1
    have htw : Ad (I := J) (𝒟 (a, t)) (Θ.tilde a (α t)) - α t = 𝒟.infinitesimalCocycleFun t a := by
      simpa [SmoothCrossedHom.twistedRep_apply] using hα_eq t a
    have hva : v_a t (𝒟 (a, t)) =
        mfderivModel J (· * (𝒟 (a, t))⁻¹) (𝒟 (a, t))
          (curveVelModel J (fun u : ℝ ↦ 𝒟 (a, u)) t) := by
      dsimp only [v_a]
      rw [htw]
      exact (modelSpace_infinitesimalCocycleFun 𝒟 t a).trans
        (congrArg (mfderivModel J (· * (𝒟 (a, t))⁻¹) (𝒟 (a, t)))
          (curveVelModel_shift_zero (J := J) (γ := fun u : ℝ ↦ 𝒟 (a, u)) t))
    dsimp only [Wa]
    rw [hva, mulRightInvariantVectorField_apply]
    let u₀ : TangentSpace J (𝒟 (a, t)) :=
      mfderiv 𝓘(ℝ, ℝ) J (fun u : ℝ ↦ 𝒟 (a, u)) t (unitTangent t)
    exact (mfderiv_mul_right_cancel_inv (𝒟 (a, t)) u₀).symm
  -- Curve 2: `t ↦ (t, τ t * D a * Θ a (τ t)⁻¹)` is an integral curve of `Va` on `Ioo (-ε) ε`.
  let F : ℝ → H := fun t ↦ τ t * D a * Θ a (τ t)⁻¹
  have hcurve2 : IsMIntegralCurveOn (fun t : ℝ ↦ (t, F t)) Va (Ioo (-ε) ε) := by
    apply isMIntegralCurveOn_prod_id_iff Wa
    intro t ht
    have hτt := hτ_deriv t ht
    have hinv_t : HasMFDerivAt 𝓘(ℝ, ℝ) J (fun u : ℝ ↦ (τ u)⁻¹) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (mulInvariantVectorField (I := J) (toLie J (αE t)) (τ t)⁻¹)) := by
      have hc := ((contMDiff_inv J ∞).mdifferentiableAt (by simp)).hasMFDerivAt.comp t hτt
      refine hc.congr_mfderiv ?_
      apply ContinuousLinearMap.ext
      intro r
      change mfderiv J J (fun y : H ↦ y⁻¹) (τ t)
          ((show ℝ from r) • (-mulRightInvariantVectorField (I := J) (toLie J (αE t)) (τ t))) =
        (show ℝ from r) • mulInvariantVectorField (I := J) (toLie J (αE t)) (τ t)⁻¹
      rw [map_smul, map_neg, mfderiv_inv_mulRightInvariantVectorField, neg_neg]
    have hθ_t : HasMFDerivAt 𝓘(ℝ, ℝ) J (fun u : ℝ ↦ Θ a (τ u)⁻¹) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (mulInvariantVectorField (I := J)
            (toLie J (e (Θ.tilde a (α t)))) (Θ a (τ t)⁻¹))) := by
      have hc := ((Θ.contMDiff_apply a).mdifferentiableAt (by simp)).hasMFDerivAt.comp t hinv_t
      refine hc.congr_mfderiv ?_
      apply ContinuousLinearMap.ext
      intro r
      let e0 := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := J) (G := H)
      change mfderiv J J (Θ a) (τ t)⁻¹
          ((show ℝ from r) • mulInvariantVectorField (I := J) (toLie J (e0 (α t))) (τ t)⁻¹) =
        (show ℝ from r) •
          mulInvariantVectorField (I := J) (toLie J (e0 (Θ.tilde a (α t)))) (Θ a (τ t)⁻¹)
      rw [map_smul, mfderiv_smoothAutHom_mulInvariantVectorField Θ a (τ t)⁻¹ (α t)]
    have hright_t : HasMFDerivAt 𝓘(ℝ, ℝ) J (fun u : ℝ ↦ D a * Θ a (τ u)⁻¹) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (mulInvariantVectorField (I := J)
            (toLie J (e (Θ.tilde a (α t)))) (D a * Θ a (τ t)⁻¹))) := by
      have hc := ((contMDiff_mul_left (a := D a) (n := ∞)).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp t hθ_t
      refine hc.congr_mfderiv ?_
      apply ContinuousLinearMap.ext
      intro r
      change mfderiv J J (fun y : H ↦ D a * y) (Θ a (τ t)⁻¹)
          ((show ℝ from r) • mulInvariantVectorField (I := J)
            (toLie J (e (Θ.tilde a (α t)))) (Θ a (τ t)⁻¹)) =
        (show ℝ from r) • mulInvariantVectorField (I := J)
          (toLie J (e (Θ.tilde a (α t)))) (D a * Θ a (τ t)⁻¹)
      rw [map_smul, mfderiv_mul_left_mulInvariantVectorField]
    have hmul_t := hasMFDerivAt_mul_curves hτt hright_t
    have hF_eq : F = fun u : ℝ ↦ τ u * (D a * Θ a (τ u)⁻¹) := funext fun u ↦ mul_assoc _ _ _
    rw [hF_eq]
    refine hmul_t.congr_mfderiv ?_
    apply ContinuousLinearMap.ext
    intro r
    change (show ℝ from r) • (mfderiv J J (· * (D a * Θ a (τ t)⁻¹)) (τ t)
          (-mulRightInvariantVectorField (I := J) (toLie J (αE t)) (τ t)) +
        mfderiv J J (τ t * ·) (D a * Θ a (τ t)⁻¹)
          (mulInvariantVectorField (I := J)
            (toLie J (e (Θ.tilde a (α t)))) (D a * Θ a (τ t)⁻¹))) =
      (show ℝ from r) • Wa (t, τ t * (D a * Θ a (τ t)⁻¹))
    congr 1
    rw [map_neg, mfderiv_mul_right_mulRightInvariantVectorField,
      mfderiv_mul_left_mulInvariantVectorField, hWa_split t (τ t * (D a * Θ a (τ t)⁻¹))]
    abel
  -- Step 3: uniqueness of integral curves on the connected open interval `Ioo (-ε) ε`.
  have h0_mem : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have h0_eq : ((0 : ℝ), 𝒟 (a, 0)) = ((0 : ℝ), F 0) := by
    simp [F, hτ0]
  have heqOn := hcurve1.eqOn_of_isPreconnected hcurve2 isPreconnected_Ioo h0_mem
    (fun t _ ↦ hint_prod (t, 𝒟 (a, t)))
    (fun t _ ↦ (hVa_smooth.of_le (by simp)).contMDiffAt) h0_eq
  exact congrArg Prod.snd (heqOn hs)

/-- If the infinitesimal cohomology classes `[\hat{D}_s]` vanish smoothly on `ℝ`, then `𝒟` is a
pointwise trivial deformation of `D`. -/
theorem isPointwiseTrivial_of_smoothlyVanishesOn [FiniteDimensional ℝ E']
    [LieGroup J ∞ H] {𝒟 : CrossedHomDeformation D} (hvan : 𝒟.SmoothlyVanishesOn) :
    𝒟.IsPointwiseTrivial :=
  (𝒟.isTrivial_of_smoothlyVanishesOn hvan).isPointwiseTrivial

end CrossedHomDeformation

end MoserRigidity

/-! ### 4. Compact rigidity theorem (Proposition `\ref{ctri}`) -/

section CompactRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G] [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type*} [TopologicalSpace M'] {J : ModelWithCorners ℝ E' M'}
  {H : Type*} [TopologicalSpace H] [ChartedSpace M' H] [Group H] [LieGroup J ∞ H]
  {Θ : SmoothAutHom I G J H}

/-- Every smooth deformation of a smooth crossed homomorphism out of a compact Lie group `G` is
trivial. -/
theorem CrossedHomDeformation.isTrivial_of_compact {D : SmoothCrossedHom Θ}
    (𝒟 : CrossedHomDeformation D) : 𝒟.IsTrivial := by
  let _ : T2Space H := J.t2Space_of_lieGroup ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation J H) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : CompleteSpace (LeftInvariantDerivation J H) :=
    FiniteDimensional.completeSpace ℝ (LeftInvariantDerivation J H)
  have hvan : 𝒟.SmoothlyVanishesOn := by
    dsimp only [SmoothlyVanishesOn]
    exact SmoothRep.exists_smooth_primitive_family_of_compact
      (ρ := 𝒟.twistedSmoothRepAt) (c := 𝒟.infinitesimalCocycleFun)
      𝒟.contMDiff_infinitesimalCocycleFun (fun s a b ↦ 𝒟.infinitesimalCocycleFun_mul s a b)
  exact 𝒟.isTrivial_of_smoothlyVanishesOn hvan

/-- Every smooth crossed homomorphism out of a compact Lie group `G` is rigid. -/
theorem isRigid_of_compact (D : SmoothCrossedHom Θ) : IsRigid D :=
  fun 𝒟 ↦ 𝒟.isTrivial_of_compact

end CompactRigidity

end Papers.arxiv_2512_12973
