module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "An Equivalence Result on the
Order of Differentiability in Frobenius' Theorem", arXiv:2512.24218 (v3),
https://arxiv.org/abs/2512.24218 (DOI: 10.23952/cot.2027.11). Original paper copyright (c)
2025-2026 Yuhki Hosoya, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2512_24218.EuclideanDefs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Analysis.Calculus.TangentCone.Chart
import TauCeti.Geometry.Manifold.Topology

/-!
# Euclidean Embedded Submanifolds, Tangent Spaces, and Normal Vector Fields

Foundational embedded Euclidean submanifold definitions and calculus characterizations for the
formalization of Yuhki Hosoya's "An Equivalence Result on the Order of Differentiability in
Frobenius' Theorem" (`arXiv:2512.24218v3`).

## Main declarations

- `TotalDiffEq.IsEuclideanSubmanifold`, `TotalDiffEq.euclideanTangentSpace`,
  `TotalDiffEq.IsNormalVectorField`.
- Connectedness/path-connectedness equivalence
  (`TotalDiffEq.isPathConnected_iff_isConnected_of_isEuclideanSubmanifold`) and slice-chart
  flattening (`TotalDiffEq.IsEuclideanSubmanifold.exists_slice_chart`).
- Regular level sets (`TotalDiffEq.isEuclideanSubmanifold_levelSet_of_gradient_ne_zero`,
  `TotalDiffEq.euclideanTangentSpace_levelSet_of_gradient_ne_zero`) and graph submanifolds
  (`TotalDiffEq.isEuclideanSubmanifold_graph_joinLast`,
  `TotalDiffEq.mem_euclideanTangentSpace_graph_joinLast`).
- Tangent vector characterization by `C^1` curves
  (`TotalDiffEq.deriv_mem_euclideanTangentSpace`,
  `TotalDiffEq.exists_c1_curve_of_mem_euclideanTangentSpace`), codimension-1 normal
  proportionality (`TotalDiffEq.exists_smul_of_orthogonal_codim_one`), and coordinate-swap
  invariance (`TotalDiffEq.isEuclideanSubmanifold_preimage_swapCoordLIE`,
  `TotalDiffEq.euclideanTangentSpace_preimage_swapCoordLIE`).

## Source correspondence

Read against `LI4.tex` (`arXiv:2512.24218v3`):
- Section 2.3 (lines 116-130): embedded Euclidean submanifolds, tangent spaces, normal vector
  fields, regular level sets, graphs, curve characterizations, and codimension-1 proportionality.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Module Set Topology
open scoped ContDiff Gradient Manifold RealInnerProductSpace

namespace Papers.arxiv_2512_24218

namespace TotalDiffEq

/-! ### Euclidean Embedded Submanifolds and Tangent Spaces -/

section EuclideanSubmanifolds

/-- A subset `X ⊆ EuclideanSpace ℝ (Fin n)` is a `d`-dimensional `C^r` embedded Euclidean
submanifold. -/
def IsEuclideanSubmanifold {n : ℕ} (r : ℕ∞ω) (d : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) :
    Prop :=
  Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r d X

/-- Unfolding formula for `TotalDiffEq.IsEuclideanSubmanifold`. -/
theorem isEuclideanSubmanifold_def {n : ℕ} (r : ℕ∞ω) (d : ℕ)
    (X : Set (EuclideanSpace ℝ (Fin n))) :
    IsEuclideanSubmanifold r d X ↔
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r d X :=
  Iff.rfl

@[simp, grind =]
theorem isEuclideanSubmanifold_iff {n : ℕ} (r : ℕ∞ω) (d : ℕ)
    (X : Set (EuclideanSpace ℝ (Fin n))) :
    IsEuclideanSubmanifold r d X ↔
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r d X :=
  Iff.rfl

/-- The intrinsic tangent space `T_x(X)` of `X ⊆ EuclideanSpace ℝ (Fin n)` at `x`. -/
def euclideanTangentSpace {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) X x

/-- Unfolding formula for `TotalDiffEq.euclideanTangentSpace`. -/
theorem euclideanTangentSpace_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    euclideanTangentSpace X x =
      Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) X x :=
  rfl

/-- A vector field `g` is normal to `X` if `g x` is orthogonal to `T_x(X)` at every `x ∈ X`. -/
def IsNormalVectorField {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x ∈ X, ∀ v ∈ euclideanTangentSpace X x, ⟪g x, v⟫ = 0

/-- Unfolding formula for `TotalDiffEq.IsNormalVectorField`. -/
theorem isNormalVectorField_def {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsNormalVectorField X g ↔ ∀ x ∈ X, ∀ v ∈ euclideanTangentSpace X x, ⟪g x, v⟫ = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isNormalVectorField_iff {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsNormalVectorField X g ↔ ∀ x ∈ X, ∀ v ∈ euclideanTangentSpace X x, ⟪g x, v⟫ = 0 :=
  Iff.rfl

theorem isEuclideanSubmanifold_empty {n : ℕ} (r : ℕ∞ω) {d : ℕ} (hd : d ≤ n) :
    IsEuclideanSubmanifold r d (∅ : Set (EuclideanSpace ℝ (Fin n))) :=
  Manifold.isEmbeddedSubmanifold_empty 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r
    (by simpa [finrank_euclideanSpace_fin] using hd)

theorem IsEuclideanSubmanifold.inter_isOpen {n : ℕ} {r : ℕ∞ω} {d : ℕ}
    {X U : Set (EuclideanSpace ℝ (Fin n))} (hX : IsEuclideanSubmanifold r d X) (hU : IsOpen U) :
    IsEuclideanSubmanifold r d (X ∩ U) :=
  Manifold.isEmbeddedSubmanifold_inter_isOpen hX hU

theorem euclideanTangentSpace_inter_isOpen {n : ℕ} {X U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    euclideanTangentSpace (X ∩ U) x = euclideanTangentSpace X x :=
  Manifold.submanifoldTangentSubspace_inter_isOpen hU hx

theorem IsEuclideanSubmanifold.mono_regularity {n : ℕ} {r r' : ℕ∞ω} (hrr' : r' ≤ r) {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsEuclideanSubmanifold r d X) :
    IsEuclideanSubmanifold r' d X :=
  Manifold.isEmbeddedSubmanifold_mono_regularity hrr' hX

theorem IsEuclideanSubmanifold.finrank_euclideanTangentSpace {n : ℕ} {r : ℕ∞ω} (hr : 1 ≤ r)
    {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsEuclideanSubmanifold r d X)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    Module.finrank ℝ (euclideanTangentSpace X x) = d :=
  hX.finrank_submanifoldTangentSubspace hr hx

theorem IsEuclideanSubmanifold.dim_le {n : ℕ} {r : ℕ∞ω} {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsEuclideanSubmanifold r d X) : d ≤ n := by
  have h := (Manifold.isEmbeddedSubmanifold_def 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r d X).1 hX
  simpa [finrank_euclideanSpace_fin] using h.1

theorem isPathConnected_iff_isConnected_of_isEuclideanSubmanifold {n : ℕ} {r : ℕ∞ω}
    {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsEuclideanSubmanifold r d X) :
    IsPathConnected X ↔ IsConnected X := by
  refine ⟨IsPathConnected.isConnected, fun hconn ↦ ?_⟩
  obtain ⟨C, _, _⟩ := hX.exists_inducedManifold
  have hloc : LocallyPathConnectedSpace X :=
    ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace 𝓘(ℝ, Fin d → ℝ) X
  have hne : Nonempty X := hconn.nonempty.to_subtype
  have hcs : ConnectedSpace X := isConnected_iff_connectedSpace.1 hconn
  have hpcs : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  exact isPathConnected_iff_pathConnectedSpace.2 hpcs

/-- Slice-chart flattening extraction around `x ∈ X` with open convex target `W` centered at `0`. -/
theorem IsEuclideanSubmanifold.exists_slice_chart {n : ℕ} {r : ℕ∞ω} {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsEuclideanSubmanifold r d X)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    ∃ (Z : Set (EuclideanSpace ℝ (Fin n)))
      (W : Set ((Fin d → ℝ) × (Fin (n - d) → ℝ)))
      (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) ((Fin d → ℝ) × (Fin (n - d) → ℝ))),
      IsOpen Z ∧ x ∈ Z ∧ IsOpen W ∧ Convex ℝ W ∧ (0 : (Fin d → ℝ) × (Fin (n - d) → ℝ)) ∈ W ∧
      e x = 0 ∧ e.source = Z ∧ e.target = W ∧
      (∀ z ∈ Z, z ∈ X ↔ (e z).2 = 0) ∧
      ContDiffOn ℝ r e Z ∧ ContDiffOn ℝ r e.symm W := by
  classical
  have hX' := (Manifold.isEmbeddedSubmanifold_iff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r d X).1 hX
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  obtain ⟨e₀, hxe₀, hfl₀, he₀, he₀s⟩ := hX'.2 x hx
  let G := Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - d) → ℝ
  let G' := Fin (n - d) → ℝ
  let Ψ : G ≃L[ℝ] G' :=
    (LinearEquiv.funCongrLeft ℝ ℝ (finCongr (by rw [hdim]))).toContinuousLinearEquiv
  let L : ((Fin d → ℝ) × G) ≃L[ℝ] ((Fin d → ℝ) × G') :=
    (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ)).prodCongr Ψ
  let e₁ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) ((Fin d → ℝ) × G') :=
    (e₀.transHomeomorph L.toHomeomorph).transHomeomorph
      (Homeomorph.addRight (-(L (e₀ x))))
  have hxe₁ : x ∈ e₁.source := by simpa [e₁] using hxe₀
  have he₁x : e₁ x = 0 := by simp [e₁]
  have hte₁ : (0 : (Fin d → ℝ) × G') ∈ e₁.target := he₁x ▸ e₁.map_source hxe₁
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e₁.open_target 0 hte₁
  let W : Set ((Fin d → ℝ) × G') := Metric.ball (0 : (Fin d → ℝ) × G') ε
  let e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) ((Fin d → ℝ) × G') :=
    e₁.restrOpen (e₁.source ∩ e₁ ⁻¹' W) (e₁.isOpen_inter_preimage Metric.isOpen_ball)
  have he_src : e.source = e₁.source ∩ e₁ ⁻¹' W := by
    rw [OpenPartialHomeomorph.restrOpen_source, inter_eq_right.2 inter_subset_left]
  have he_tgt : e.target = W := by
    ext w
    simp only [e, OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target,
      mem_inter_iff, mem_preimage, OpenPartialHomeomorph.coe_toPartialEquiv_symm]
    refine ⟨fun hw ↦ ?_, fun hw ↦ ⟨hball hw, e₁.map_target (hball hw), ?_⟩⟩
    · have := hw.2.2
      rwa [e₁.right_inv hw.1] at this
    · rw [e₁.right_inv (hball hw)]
      exact hw
  have hxe : x ∈ e.source := by
    rw [he_src]
    refine ⟨hxe₁, ?_⟩
    rw [mem_preimage, he₁x]
    exact Metric.mem_ball_self hε
  have he_cd : ContDiffOn ℝ r e e.source := by
    have he₁_cd : ContDiffOn ℝ r e₁ e₁.source := by
      have h1 : ContDiffOn ℝ r (e₀ : EuclideanSpace ℝ (Fin n) → (Fin d → ℝ) × G) e₀.source :=
        contMDiffOn_iff_contDiffOn.1 he₀
      have haff : ContDiff ℝ r (fun p : (Fin d → ℝ) × G ↦ L p + -(L (e₀ x))) :=
        L.contDiff.add contDiff_const
      exact haff.comp_contDiffOn h1
    exact he₁_cd.mono (by rw [he_src]; exact inter_subset_left)
  have hes_cd : ContDiffOn ℝ r e.symm e.target := by
    have he₁s_cd : ContDiffOn ℝ r e₁.symm e₁.target := by
      have h1 : ContDiffOn ℝ r (e₀.symm : (Fin d → ℝ) × G → EuclideanSpace ℝ (Fin n)) e₀.target :=
        contMDiffOn_iff_contDiffOn.1 he₀s
      have hfun : (e₁.symm : (Fin d → ℝ) × G' → EuclideanSpace ℝ (Fin n)) =
          fun w ↦ e₀.symm (L.symm (w + L (e₀ x))) := by
        funext w
        simp [e₁, Homeomorph.addRight]
      rw [hfun]
      have haff : ContDiff ℝ r (fun w : (Fin d → ℝ) × G' ↦ L.symm (w + L (e₀ x))) :=
        L.symm.contDiff.comp (contDiff_id.add contDiff_const)
      refine h1.comp haff.contDiffOn fun w hw ↦ ?_
      simpa [e₁, Homeomorph.addRight] using hw
    exact he₁s_cd.mono (by rw [he_tgt]; exact hball)
  refine ⟨e.source, W, e, e.open_source, hxe, Metric.isOpen_ball, convex_ball _ _,
    Metric.mem_ball_self hε, he₁x, rfl, he_tgt, fun z hz ↦ ?_, he_cd, ?_⟩
  · have hz₁ : z ∈ e₀.source := by
      rw [he_src] at hz
      simpa [e₁] using hz.1
    rw [hfl₀ z hz₁]
    have hL2 : (e₁ z).2 = Ψ (e₀ z).2 - Ψ (e₀ x).2 := by
      change (L (e₀ z) + -(L (e₀ x))).2 = Ψ (e₀ z).2 - Ψ (e₀ x).2
      simp [L, sub_eq_add_neg]
    have hx2 : (e₀ x).2 = 0 := (hfl₀ x hxe₀).1 hx
    change (e₀ z).2 = 0 ↔ (e₁ z).2 = 0
    rw [hL2, hx2, map_zero, sub_zero, map_eq_zero_iff Ψ Ψ.injective]
  · simpa only [he_tgt] using hes_cd

/-- Regular level set on an open domain `V`: `{x ∈ V | u x = c}` is an `(n - 1)`-dimensional
`C^r` embedded Euclidean submanifold when `∇ u ≠ 0` along the level set. -/
theorem isEuclideanSubmanifold_levelSet_of_gradient_ne_zero {n : ℕ} [NeZero n] {r : ℕ∞ω}
    (hr : 1 ≤ r) {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ r u V) {c : ℝ}
    (hgrad : ∀ x ∈ V, u x = c → gradient u x ≠ 0) :
    IsEuclideanSubmanifold r (n - 1) {x ∈ V | u x = c} := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hcod : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n - 1) = 1 := by
    rw [hfin]; have := NeZero.pos n; omega
  refine Manifold.isEmbeddedSubmanifold_of_local_submersion hr (by rw [hfin]; exact Nat.sub_le n 1)
    fun y hy ↦ ?_
  let g : EuclideanSpace ℝ (Fin n) →
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n - 1)) → ℝ) :=
    fun z _ ↦ u z - c
  have hg_cd : ContDiffOn ℝ r g V :=
    contDiffOn_pi.2 fun _ ↦ hu.sub contDiffOn_const
  have hg_mdiff : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, Fin _ → ℝ) r g V :=
    contMDiffOn_iff_contDiffOn.2 hg_cd
  have hZU : {x ∈ V | u x = c} ∩ V = {z ∈ V | g z = 0} := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, funext_iff, Pi.zero_apply, g, sub_eq_zero]
    constructor
    · rintro ⟨⟨hzV, huz⟩, -⟩
      exact ⟨hzV, fun _ ↦ huz⟩
    · rintro ⟨hzV, hz⟩
      exact ⟨⟨hzV, hz ⟨0, by rw [hcod]; exact zero_lt_one⟩⟩, hzV⟩
  have hdiff_u : DifferentiableAt ℝ u y :=
    (hu.contDiffAt (hV.mem_nhds hy.1)).differentiableAt hr0
  have hsurj : Function.Surjective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n - 1)) → ℝ) g y) := by
    rw [mfderiv_eq_fderiv]
    intro w
    have hgn0 : gradient u y ≠ 0 := hgrad y hy.1 hy.2
    have hnorm_pos : 0 < ‖gradient u y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hgn0)
    let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n - 1)) :=
      ⟨0, by rw [hcod]; exact zero_lt_one⟩
    let w' : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n - 1)) → ℝ :=
      NormedSpace.fromTangentSpace (g y) w
    let v : EuclideanSpace ℝ (Fin n) := (w' i₀ / ‖gradient u y‖ ^ 2) • gradient u y
    refine ⟨(NormedSpace.fromTangentSpace y).symm v, ?_⟩
    apply (NormedSpace.fromTangentSpace (g y)).injective
    have hfg' : fderiv ℝ g y = ContinuousLinearMap.pi fun _ ↦ fderiv ℝ u y :=
      (hasFDerivAt_pi.2 fun _ ↦ hdiff_u.hasFDerivAt.sub_const c).fderiv
    change (fderiv ℝ g y) v = w'
    rw [hfg']
    funext i
    have hi : i = i₀ := Fin.ext (by have := i.2; omega)
    subst hi
    change (fderiv ℝ u y) v = w' i₀
    simp only [v, ← inner_gradient_left, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hnorm_pos.ne']
  exact ⟨V, g, hV, hy.1, hg_mdiff, hZU, hsurj⟩

/-- The tangent space of `{x ∈ V | u x = c}` at `x ∈ V` with `u x = c` and `∇ u x ≠ 0` is
`(ℝ ∙ gradient u x)ᗮ`. -/
theorem euclideanTangentSpace_levelSet_of_gradient_ne_zero {n : ℕ} {r : ℕ∞ω}
    (hr : 1 ≤ r) {V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ r u V) {c : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hxV : x ∈ V) (hux : u x = c) (hgrad : gradient u x ≠ 0) :
    euclideanTangentSpace {z ∈ V | u z = c} x = (ℝ ∙ gradient u x)ᗮ := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ u z - c
  have hg_cd : ContDiffOn ℝ r g V := hu.sub contDiffOn_const
  have hg_mdiff : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) r g V :=
    contMDiffOn_iff_contDiffOn.2 hg_cd
  have hZU : {z ∈ V | u z = c} ∩ V = {z ∈ V | g z = 0} := by
    ext z
    simp [g, sub_eq_zero]
  have hdiff_u : DifferentiableAt ℝ u x :=
    (hu.contDiffAt (hV.mem_nhds hxV)).differentiableAt hr0
  have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) g x) := by
    rw [mfderiv_eq_fderiv]
    have hfg : fderiv ℝ g x = fderiv ℝ u x :=
      (hdiff_u.hasFDerivAt.sub_const c).fderiv
    intro w
    let w' : ℝ := NormedSpace.fromTangentSpace (g x) w
    have hnorm_pos : 0 < ‖gradient u x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hgrad)
    refine ⟨(NormedSpace.fromTangentSpace x).symm ((w' / ‖gradient u x‖ ^ 2) • gradient u x), ?_⟩
    apply (NormedSpace.fromTangentSpace (g x)).injective
    change (fderiv ℝ g x) ((w' / ‖gradient u x‖ ^ 2) • gradient u x) = w'
    rw [hfg, ← inner_gradient_left, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hnorm_pos.ne']
  have hxmem : x ∈ {z ∈ V | u z = c} := ⟨hxV, hux⟩
  have hker := Manifold.submanifoldTangentSubspace_eq_ker_mfderiv_of_local_submersion
    hr hV hxV hxmem hg_mdiff hZU hsurj
  rw [euclideanTangentSpace_def, hker, mfderiv_eq_fderiv]
  have hfg : fderiv ℝ g x = fderiv ℝ u x := (hdiff_u.hasFDerivAt.sub_const c).fderiv
  ext v
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  have heq1 : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g x)).symm
      (fderiv ℝ g x (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v)) = 0 ↔
      fderiv ℝ u x (NormedSpace.fromTangentSpace (𝕜 := ℝ) x v) = 0 := by
    rw [map_eq_zero_iff _ (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g x)).symm.injective, hfg]
  change (NormedSpace.fromTangentSpace (g x)).symm
      (fderiv ℝ g x (NormedSpace.fromTangentSpace x v)) = 0 ↔ v ∈ (ℝ ∙ gradient u x)ᗮ
  rw [heq1]
  have heq2 : fderiv ℝ u x (NormedSpace.fromTangentSpace x v) = 0 ↔
      ⟪NormedSpace.fromTangentSpace x v, gradient u x⟫ = 0 := by
    rw [← inner_gradient_left, real_inner_comm]
  rw [heq2]
  have heq3 : ⟪NormedSpace.fromTangentSpace (𝕜 := ℝ) x v, gradient u x⟫ = 0 ↔
      v ∈ (ℝ ∙ gradient u x)ᗮ := by
    change ⟪NormedSpace.fromTangentSpace (𝕜 := ℝ) x v, gradient u x⟫ = 0 ↔
      NormedSpace.fromTangentSpace (𝕜 := ℝ) x v ∈ (ℝ ∙ gradient u x)ᗮ
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).symm
  exact heq3

/-- A graph `{joinLast y (E y) | y ∈ W}` over an open subset `W ⊆ EuclideanSpace ℝ (Fin (n - 1))`
for a `C^r` function `E` (`1 ≤ r`) is an `(n - 1)`-dimensional `C^r` embedded submanifold. -/
theorem isEuclideanSubmanifold_graph_joinLast {n : ℕ} [NeZero n] {r : ℕ∞ω} (hr : 1 ≤ r)
    {W : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hW : IsOpen W)
    {E : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hE : ContDiffOn ℝ r E W) :
    IsEuclideanSubmanifold r (n - 1) {joinLast y (E y) | y ∈ W} := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hcod : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n - 1) = 1 := by
    rw [hfin]; have := NeZero.pos n; omega
  let V : Set (EuclideanSpace ℝ (Fin n)) := projInit ⁻¹' W
  have hV : IsOpen V := hW.preimage continuous_projInit
  let g : EuclideanSpace ℝ (Fin n) →
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n - 1)) → ℝ) :=
    fun z _ ↦ coordLast z - E (projInit z)
  have hg_cd : ContDiffOn ℝ r g V := by
    refine contDiffOn_pi.2 fun _ ↦ contDiff_coordLast.contDiffOn.sub ?_
    exact hE.comp contDiff_projInit.contDiffOn (mapsTo_preimage _ W)
  have hg_mdiff : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, Fin _ → ℝ) r g V :=
    contMDiffOn_iff_contDiffOn.2 hg_cd
  refine Manifold.isEmbeddedSubmanifold_of_local_submersion hr (by rw [hfin]; exact Nat.sub_le n 1)
    fun z hz ↦ ?_
  obtain ⟨y, hyW, rfl⟩ := hz
  have hzV : joinLast y (E y) ∈ V := by simpa [V] using hyW
  have hZU : {joinLast y (E y) | y ∈ W} ∩ V = {x ∈ V | g x = 0} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, funext_iff, Pi.zero_apply, g, sub_eq_zero]
    constructor
    · rintro ⟨⟨w, hwW, rfl⟩, hxV⟩
      exact ⟨hxV, fun _ ↦ by simp⟩
    · rintro ⟨hxV, hx⟩
      have hx' := hx ⟨0, by rw [hcod]; exact zero_lt_one⟩
      refine ⟨⟨projInit x, hxV, ?_⟩, hxV⟩
      rw [← hx', joinLast_projInit_coordLast]
  have hsurj : Function.Surjective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n - 1)) → ℝ)
        g (joinLast y (E y))) := by
    rw [mfderiv_eq_fderiv]
    have hE_diff : DifferentiableAt ℝ E (projInit (joinLast y (E y))) := by
      simpa only [projInit_joinLast] using
        (hE.contDiffAt (hW.mem_nhds hyW)).differentiableAt hr0
    have hE_comp : HasFDerivAt (fun x ↦ E (projInit x))
        (fderiv ℝ E y ∘L projInitCLM n) (joinLast y (E y)) := by
      have hc := hE_diff.hasFDerivAt.comp (joinLast y (E y)) (projInitCLM n).hasFDerivAt
      rw [projInit_joinLast] at hc
      exact hc
    have hlast : HasFDerivAt coordLast (EuclideanSpace.proj (𝕜 := ℝ) (lastIdx n))
        (joinLast y (E y)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (lastIdx n)).hasFDerivAt
    have hderiv_g : fderiv ℝ g (joinLast y (E y)) =
        ContinuousLinearMap.pi fun _ ↦
          EuclideanSpace.proj (𝕜 := ℝ) (lastIdx n) - fderiv ℝ E y ∘L projInitCLM n :=
      (hasFDerivAt_pi.2 fun _ ↦ hlast.sub hE_comp).fderiv
    intro w
    let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n - 1)) :=
      ⟨0, by rw [hcod]; exact zero_lt_one⟩
    let w' : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - (n - 1)) → ℝ :=
      NormedSpace.fromTangentSpace (g (joinLast y (E y))) w
    refine ⟨(NormedSpace.fromTangentSpace (joinLast y (E y))).symm
      ((w' i₀) • eVec (lastIdx n)), ?_⟩
    apply (NormedSpace.fromTangentSpace (g (joinLast y (E y)))).injective
    change fderiv ℝ g (joinLast y (E y)) ((w' i₀) • eVec (lastIdx n)) = w'
    rw [hderiv_g]
    funext i
    have hi : i = i₀ := Fin.ext (by have := i.2; omega)
    subst hi
    change (EuclideanSpace.proj (𝕜 := ℝ) (lastIdx n) - fderiv ℝ E y ∘L projInitCLM n)
      ((w' i₀) • eVec (lastIdx n)) = w' i₀
    have hp0 : projInit (eVec (lastIdx n)) = 0 := by
      ext k
      simp [projInit_apply, eVec_apply, castInit_ne_lastIdx]
    simp [hp0]
  exact ⟨V, g, hV, hzV, hg_mdiff, hZU, hsurj⟩

/-- Tangent space of the graph `{joinLast y (E y) | y ∈ W}` at `joinLast y (E y)` (`y ∈ W`). -/
theorem mem_euclideanTangentSpace_graph_joinLast {n : ℕ} [NeZero n] {r : ℕ∞ω} (hr : 1 ≤ r)
    {W : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hW : IsOpen W)
    {E : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hE : ContDiffOn ℝ r E W)
    {y : EuclideanSpace ℝ (Fin (n - 1))} (hy : y ∈ W)
    (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ euclideanTangentSpace {joinLast y (E y) | y ∈ W} (joinLast y (E y)) ↔
      v = joinLast (projInit v) (fderiv ℝ E y (projInit v)) := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  let V : Set (EuclideanSpace ℝ (Fin n)) := projInit ⁻¹' W
  have hV : IsOpen V := hW.preimage continuous_projInit
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ coordLast z - E (projInit z)
  have hg_cd : ContDiffOn ℝ r g V :=
    contDiff_coordLast.contDiffOn.sub (hE.comp contDiff_projInit.contDiffOn (mapsTo_preimage _ W))
  have hg_mdiff : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) r g V :=
    contMDiffOn_iff_contDiffOn.2 hg_cd
  have hzV : joinLast y (E y) ∈ V := by simpa [V] using hy
  have hZU : {joinLast y (E y) | y ∈ W} ∩ V = {x ∈ V | g x = 0} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, g, sub_eq_zero]
    constructor
    · rintro ⟨⟨w, hwW, rfl⟩, hxV⟩
      exact ⟨hxV, by simp⟩
    · rintro ⟨hxV, hx⟩
      refine ⟨⟨projInit x, hxV, ?_⟩, hxV⟩
      rw [← hx, joinLast_projInit_coordLast]
  have hE_diff : DifferentiableAt ℝ E (projInit (joinLast y (E y))) := by
    simpa only [projInit_joinLast] using
      (hE.contDiffAt (hW.mem_nhds hy)).differentiableAt hr0
  have hE_comp : HasFDerivAt (fun x ↦ E (projInit x))
      (fderiv ℝ E y ∘L projInitCLM n) (joinLast y (E y)) := by
    have hc := hE_diff.hasFDerivAt.comp (joinLast y (E y)) (projInitCLM n).hasFDerivAt
    rw [projInit_joinLast] at hc
    exact hc
  have hlast : HasFDerivAt coordLast (EuclideanSpace.proj (𝕜 := ℝ) (lastIdx n))
      (joinLast y (E y)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (lastIdx n)).hasFDerivAt
  have hderiv_g : fderiv ℝ g (joinLast y (E y)) =
      EuclideanSpace.proj (𝕜 := ℝ) (lastIdx n) - fderiv ℝ E y ∘L projInitCLM n :=
    (hlast.sub hE_comp).fderiv
  have hsurj : Function.Surjective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) g (joinLast y (E y))) := by
    rw [mfderiv_eq_fderiv]
    intro w
    let w' : ℝ := NormedSpace.fromTangentSpace (g (joinLast y (E y))) w
    refine ⟨(NormedSpace.fromTangentSpace (joinLast y (E y))).symm (w' • eVec (lastIdx n)), ?_⟩
    apply (NormedSpace.fromTangentSpace (g (joinLast y (E y)))).injective
    change fderiv ℝ g (joinLast y (E y)) (w' • eVec (lastIdx n)) = w'
    rw [hderiv_g]
    have hp0 : projInit (eVec (lastIdx n)) = 0 := by
      ext k
      simp [projInit_apply, eVec_apply, castInit_ne_lastIdx]
    simp [hp0]
  have hzmem : joinLast y (E y) ∈ {joinLast y (E y) | y ∈ W} := ⟨y, hy, rfl⟩
  have hker := Manifold.submanifoldTangentSubspace_eq_ker_mfderiv_of_local_submersion
    hr hV hzV hzmem hg_mdiff hZU hsurj
  have hiff :
      (NormedSpace.fromTangentSpace (joinLast y (E y))).symm v ∈
        LinearMap.ker (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) g
          (joinLast y (E y))).toLinearMap ↔
        coordLast v = fderiv ℝ E y (projInit v) := by
    rw [mfderiv_eq_fderiv, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change (NormedSpace.fromTangentSpace (g (joinLast y (E y)))).symm
        (fderiv ℝ g (joinLast y (E y)) v) = 0 ↔
      coordLast v = fderiv ℝ E y (projInit v)
    rw [map_eq_zero_iff _ (NormedSpace.fromTangentSpace (g (joinLast y (E y)))).symm.injective,
      hderiv_g, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
      EuclideanSpace.coe_proj, coe_projInitCLM, sub_eq_zero]
    rfl
  change (NormedSpace.fromTangentSpace (joinLast y (E y))).symm v ∈
      Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        {joinLast y (E y) | y ∈ W} (joinLast y (E y)) ↔
    v = joinLast (projInit v) (fderiv ℝ E y (projInit v))
  rw [hker, hiff]
  constructor
  · intro hv
    conv_lhs => rw [← joinLast_projInit_coordLast v]
    rw [hv]
  · intro hv
    have := congrArg coordLast hv
    simpa only [coordLast_joinLast] using this

/-- The velocity of any curve staying in `X` near `0` lies in `euclideanTangentSpace X (c 0)`. -/
theorem deriv_mem_euclideanTangentSpace {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {c : ℝ → EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : 0 < ε)
    (hc_mem : MapsTo c (Ioo (-ε) ε) X) (hc_diff : DifferentiableAt ℝ c 0) :
    deriv c 0 ∈ euclideanTangentSpace X (c 0) := by
  have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ X :=
    eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.2 hε) hε) fun _ ht ↦ hc_mem ht
  have htcone : deriv c 0 ∈ tangentConeAt ℝ X (c 0) :=
    hc_diff.hasDerivAt.mem_tangentConeAt hnhds
  rw [euclideanTangentSpace_def, Manifold.submanifoldTangentSubspace_eq_span_mtangentConeAt,
    TauCeti.mtangentConeAt_eq_tangentConeAt]
  exact Submodule.subset_span htcone

/-- Conversely, every vector in the tangent space of a `C^1` embedded Euclidean submanifold is the
initial velocity of a `C^1` curve in `X` on some `(-ε, ε)`. -/
theorem exists_c1_curve_of_mem_euclideanTangentSpace {n : ℕ} {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsEuclideanSubmanifold 1 d X)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ euclideanTangentSpace X x) :
    ∃ (ε : ℝ) (c : ℝ → EuclideanSpace ℝ (Fin n)),
      0 < ε ∧ ContDiffOn ℝ 1 c (Ioo (-ε) ε) ∧ MapsTo c (Ioo (-ε) ε) X ∧
      c 0 = x ∧ deriv c 0 = v := by
  obtain ⟨Z, W, e, hZ, hxZ, hW, _, h0W, hex, hes, het, hslice, he_cd, hes_cd⟩ :=
    hX.exists_slice_chart hx
  let e_mdiff : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      𝓘(ℝ, (Fin d → ℝ) × (Fin (n - d) → ℝ)) 1 e e.source := by
    rw [hes]; exact contMDiffOn_iff_contDiffOn.2 he_cd
  let es_mdiff : ContMDiffOn 𝓘(ℝ, (Fin d → ℝ) × (Fin (n - d) → ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 e.symm e.target := by
    rw [het]; exact contMDiffOn_iff_contDiffOn.2 hes_cd
  have he_slice : TauCeti.IsSliceChart e
      (Set.univ ×ˢ ({0} : Set (Fin (n - d) → ℝ))) X :=
    TauCeti.isSliceChart_iff.2 fun z hz ↦ by
      rw [hes] at hz
      simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using hslice z hz
  have hker : euclideanTangentSpace X x =
      LinearMap.ker ((ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin (n - d) → ℝ)).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          𝓘(ℝ, (Fin d → ℝ) × (Fin (n - d) → ℝ)) e x)).toLinearMap := by
    rw [euclideanTangentSpace_def]
    exact Manifold.submanifoldTangentSubspace_eq_ker_snd_mfderiv le_rfl (hes ▸ hxZ) hx he_slice
      e_mdiff es_mdiff
  have hv_snd : (fderiv ℝ e x v).2 = 0 := by
    rw [hker] at hv
    have hv' : ((ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin (n - d) → ℝ))
        ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          𝓘(ℝ, (Fin d → ℝ) × (Fin (n - d) → ℝ)) e x) v)) = 0 := hv
    change (NormedSpace.fromTangentSpace (e x)
      ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, (Fin d → ℝ) × (Fin (n - d) → ℝ)) e x) v)).2 = 0 at hv'
    rw [mfderiv_eq_fderiv] at hv'
    exact hv'
  let u : Fin d → ℝ := (fderiv ℝ e x v).1
  have hu0 : (u, (0 : Fin (n - d) → ℝ)) = fderiv ℝ e x v := Prod.ext rfl hv_snd.symm
  have hcont_line : Continuous (fun t : ℝ ↦ (t • u, (0 : Fin (n - d) → ℝ))) := by fun_prop
  have hnhds : (fun t : ℝ ↦ (t • u, (0 : Fin (n - d) → ℝ))) ⁻¹' W ∈ 𝓝 (0 : ℝ) := by
    refine hcont_line.continuousAt.tendsto.eventually (hW.mem_nhds ?_)
    show ((0 : ℝ) • u, (0 : Fin (n - d) → ℝ)) ∈ W
    rw [zero_smul]
    exact h0W
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hnhds
  let c : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ e.symm (t • u, 0)
  have hc_maps : MapsTo c (Ioo (-ε) ε) X := by
    intro t ht
    have htW : (t • u, (0 : Fin (n - d) → ℝ)) ∈ e.target := by
      rw [het]
      exact hεW (by simpa [Real.dist_eq, abs_lt] using ht)
    exact (hslice _ (hes ▸ e.map_target htW)).2 (by simp [c, e.right_inv htW])
  have hc_cd : ContDiffOn ℝ 1 c (Ioo (-ε) ε) := by
    have hline : ContDiff ℝ 1 (fun t : ℝ ↦ (t • u, (0 : Fin (n - d) → ℝ))) :=
      (contDiff_id.smul contDiff_const).prodMk contDiff_const
    exact hes_cd.comp hline.contDiffOn fun t ht ↦
      hεW (by simpa [Real.dist_eq, abs_lt] using ht)
  have hc0 : c 0 = x := by
    simp only [c, zero_smul]
    change e.symm (0 : (Fin d → ℝ) × (Fin (n - d) → ℝ)) = x
    rw [← hex, e.left_inv (hes ▸ hxZ)]
  have hdiff_e : DifferentiableAt ℝ e x :=
    (he_cd.contDiffAt (hZ.mem_nhds hxZ)).differentiableAt one_ne_zero
  have hdiff_es : DifferentiableAt ℝ e.symm 0 :=
    (hes_cd.contDiffAt (hW.mem_nhds h0W)).differentiableAt one_ne_zero
  have hinv_deriv : fderiv ℝ e.symm 0 ∘L fderiv ℝ e x = ContinuousLinearMap.id ℝ _ := by
    have hleft : e.symm ∘ e =ᶠ[𝓝 x] id :=
      eventually_of_mem (hZ.mem_nhds hxZ) fun z hz ↦ e.left_inv (hes ▸ hz)
    have hes' : HasFDerivAt e.symm (fderiv ℝ e.symm 0) (e x) := by
      rw [hex]
      exact hdiff_es.hasFDerivAt
    exact ((hes'.comp x hdiff_e.hasFDerivAt).congr_of_eventuallyEq hleft.symm).unique
      (hasFDerivAt_id x)
  have hderiv : deriv c 0 = v := by
    have hline_deriv : HasDerivAt (fun t : ℝ ↦ (t • u, (0 : Fin (n - d) → ℝ)))
        (u, (0 : Fin (n - d) → ℝ)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t • u) u 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
      exact h1.prodMk (hasDerivAt_const 0 (0 : Fin (n - d) → ℝ))
    have hes' : HasFDerivAt e.symm (fderiv ℝ e.symm 0) ((0 : ℝ) • u, (0 : Fin (n - d) → ℝ)) := by
      rw [zero_smul]
      exact hdiff_es.hasFDerivAt
    have hcomp := (hes'.comp_hasDerivAt 0 hline_deriv).deriv
    change deriv c 0 = (fderiv ℝ e.symm 0) (u, (0 : Fin (n - d) → ℝ)) at hcomp
    rw [hcomp, hu0]
    exact DFunLike.congr_fun hinv_deriv v
  exact ⟨ε, c, hε, hc_cd, hc_maps, hc0, hderiv⟩

/-- In codimension `1`, any two vectors orthogonal to the tangent space with the first nonzero are
proportional. -/
theorem exists_smul_of_orthogonal_codim_one {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsEuclideanSubmanifold 1 (n - 1) X)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X)
    {p q : EuclideanSpace ℝ (Fin n)} (hp0 : p ≠ 0)
    (hp : ∀ v ∈ euclideanTangentSpace X x, ⟪p, v⟫ = 0)
    (hq : ∀ v ∈ euclideanTangentSpace X x, ⟪q, v⟫ = 0) :
    ∃ a : ℝ, q = a • p := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn ↦ hp0 <| by subst hn; exact Subsingleton.elim p 0
  let T := euclideanTangentSpace X x
  have hdimT : Module.finrank ℝ T = n - 1 := hX.finrank_euclideanTangentSpace le_rfl hx
  have hdim_tot : Module.finrank ℝ T + Module.finrank ℝ Tᗮ = n := by
    rw [Submodule.finrank_add_finrank_orthogonal, finrank_euclideanSpace_fin]
  have hdimT_orth : Module.finrank ℝ Tᗮ = 1 := by
    omega
  have hp_mem : p ∈ Tᗮ := fun v hv ↦ by rw [real_inner_comm]; exact hp v hv
  have hq_mem : q ∈ Tᗮ := fun v hv ↦ by rw [real_inner_comm]; exact hq v hv
  have hspan : Tᗮ = ℝ ∙ p := eq_span_singleton_of_mem_of_finrank_eq_one hdimT_orth hp_mem hp0
  rw [hspan, Submodule.mem_span_singleton] at hq_mem
  obtain ⟨a, rfl⟩ := hq_mem
  exact ⟨a, rfl⟩

theorem isEuclideanSubmanifold_preimage_swapCoordLIE {n : ℕ} {r : ℕ∞ω} {d : ℕ}
    (i j : Fin n) {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsEuclideanSubmanifold r d X) :
    IsEuclideanSubmanifold r d (swapCoordLIE i j ⁻¹' X) := by
  let L := swapCoordLIE i j
  rw [isEuclideanSubmanifold_iff, Manifold.isEmbeddedSubmanifold_iff] at hX ⊢
  refine ⟨hX.1, fun y hy ↦ ?_⟩
  obtain ⟨e, hye, hslice, he, hes⟩ := hX.2 (L y) hy
  let e' : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      ((Fin d → ℝ) × (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - d) → ℝ)) :=
    L.toHomeomorph.toOpenPartialHomeomorph.trans e
  refine ⟨e', ?_, fun z hz ↦ ?_, ?_, ?_⟩
  · simpa [e', L] using hye
  · simpa [e', L] using hslice (L z) hz.2
  · have hcd : ContDiffOn ℝ r e' e'.source := by
      have he_cd : ContDiffOn ℝ r e e.source := contMDiffOn_iff_contDiffOn.1 he
      exact he_cd.comp L.toContinuousLinearEquiv.contDiff.contDiffOn fun z hz ↦ hz.2
    exact contMDiffOn_iff_contDiffOn.2 hcd
  · have hcds : ContDiffOn ℝ r e'.symm e'.target := by
      have hes_cd : ContDiffOn ℝ r e.symm e.target := contMDiffOn_iff_contDiffOn.1 hes
      have hfun : (e'.symm : _ → EuclideanSpace ℝ (Fin n)) = L.symm ∘ e.symm := by
        funext w
        rfl
      rw [hfun]
      exact L.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
        (hes_cd.mono fun w hw ↦ hw.1)
    exact contMDiffOn_iff_contDiffOn.2 hcds

theorem euclideanTangentSpace_preimage_swapCoordLIE {n : ℕ} (i j : Fin n)
    (X : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanTangentSpace (swapCoordLIE i j ⁻¹' X) x =
      (euclideanTangentSpace X (swapCoordLIE i j x)).comap
        (swapCoordLIE i j : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  let L := swapCoordLIE i j
  have himg := TauCeti.image_tangentConeAt_eq_of_preimage_eq (Φ := L.toHomeomorph)
    (S := L ⁻¹' X) (T := X) (y := x) (A := L.toContinuousLinearEquiv) rfl L.hasFDerivAt
  rw [euclideanTangentSpace_def, Manifold.submanifoldTangentSubspace_eq_span_mtangentConeAt,
    TauCeti.mtangentConeAt_eq_tangentConeAt, euclideanTangentSpace_def,
    Manifold.submanifoldTangentSubspace_eq_span_mtangentConeAt,
    TauCeti.mtangentConeAt_eq_tangentConeAt]
  have h1 : Submodule.map (L.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)) (Submodule.span ℝ (tangentConeAt ℝ (L ⁻¹' X) x)) =
      Submodule.span ℝ (tangentConeAt ℝ X (L x)) := by
    have himg' : ((L.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n)) '' tangentConeAt ℝ (L ⁻¹' X) x) = tangentConeAt ℝ X (L x) :=
      himg
    calc Submodule.map (L.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin n)) (Submodule.span ℝ (tangentConeAt ℝ (L ⁻¹' X) x))
        = Submodule.span ℝ ((L.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin n)) '' tangentConeAt ℝ (L ⁻¹' X) x) := Submodule.map_span _ _
      _ = Submodule.span ℝ (tangentConeAt ℝ X (L x)) := by rw [himg']
  ext v
  simp only [Submodule.mem_comap]
  constructor
  · intro hv
    exact h1 ▸ Submodule.mem_map_of_mem hv
  · intro hv
    rw [← h1, Submodule.mem_map] at hv
    obtain ⟨w, hw, hweq⟩ := hv
    exact L.injective hweq ▸ hw

end EuclideanSubmanifolds

end TotalDiffEq

end Papers.arxiv_2512_24218
