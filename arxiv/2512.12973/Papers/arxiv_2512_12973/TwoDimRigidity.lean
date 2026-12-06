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

public import Papers.arxiv_2512_12973.Deformation
public import Papers.arxiv_2512_12973.TwoDimClassify

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Deformation Analysis and Complete Rigidity Classification on `Aff2D`

This module formalizes the deformation and rigidity analysis of smooth crossed homomorphisms on the
two-dimensional connected simply connected matrix Lie group `Aff2D` with respect to the conjugation
action (Section 4, Cases 1–3, Remark, and Conclusion of `arXiv:2512.12973`), together with explicit
smooth counterexamples to the unguarded stratum-persistence and rigidity claims in the source paper.

## Main declarations

- **Erratum 1 counterexamples (`\ref{formular}`)**: `aff2DBridgeDeformation`,
  `aff2DBridgeDeformation_atTime_mem_gamma3`, `aff2DBridgeShiftDeformation`,
  `refute_formular_gamma1`, `refute_formular_gamma2_neg_one`.
- **Cocycle and coboundary calculus on `Aff2D`**: `aff2D_infinitesimalCocycleFun_eq`,
  `aff2D_twistedCoboundary_eq`, `coboundary_gamma1`, `coboundary_gamma2`, `coboundary_gamma3`.
- **Case 1 (`\ref{def1}`) and Erratum 2 on `Γ₁`**: `infinitesimalCocycle_gamma1`,
  `gamma1_exists_smooth_primitive_of_ne_zero`, `gamma1_isTrivial_of_ne_zero`,
  `gamma1_not_exists_smooth_primitive_of_zero`, `gamma1_not_isPointwiseTrivial_of_zero`,
  `gamma1_not_isTrivial_of_zero`, `not_isWeaklyRigid_aff2DGamma1`, `not_isRigid_aff2DGamma1`.
- **Case 2 (`\ref{def3}`) and Remark on `Γ₂`**: `infinitesimalCocycle_gamma2`,
  `gamma2_exists_smooth_primitive_of_ne_neg_one`, `gamma2_isTrivial_of_ne_neg_one`,
  `isRigid_aff2DGamma2_of_ne_neg_one`, `gamma2_not_exists_smooth_primitive_of_neg_one_not_flat`,
  `gamma2_not_isPointwiseTrivial_of_neg_one_not_flat`, `gamma2_not_isTrivial_of_neg_one_not_flat`,
  `not_isWeaklyRigid_aff2DGamma2_neg_one`, `not_isRigid_aff2DGamma2_neg_one`,
  `flatGamma2NontrivialDeformation`, `not_isTrivial_flatGamma2NontrivialDeformation`,
  `flatGamma2_ode_sol_eq_neg_inv_cube`, `flatGamma2_not_exists_continuous_ode_sol`,
  `flatGamma2TrivialDeformation`, `isTrivialOnUniv_flatGamma2TrivialDeformation`,
  `isTrivial_flatGamma2TrivialDeformation`.
- **Case 3 (`\ref{def2}`) and Erratum 3 on `Γ₃`**: `infinitesimalCocycle_gamma3`,
  `gamma3_exists_smooth_primitive_of_locally_const`, `gamma3_isTrivial_of_locally_const`,
  `gamma3_not_exists_smooth_primitive_of_not_locally_const`,
  `gamma3_not_isPointwiseTrivial_of_not_locally_const`, `gamma3_not_isTrivial_of_not_locally_const`,
  `gamma3_isTrivial_iff`, `erratum3Deformation`, `not_isTrivial_erratum3Deformation`,
  `not_isWeaklyRigid_aff2DGamma3`, `not_isRigid_aff2DGamma3`.
- **Complete rigidity classification on `Aff2D`**: `aff2D_isWeaklyRigid_iff`, `aff2D_isRigid_iff`.

## Formalization Notes

- **Errata 1 & 2 (`\ref{formular}` and `Γ₁` summary table)**: `aff2DBridgeDeformation q` leaves `Γ₁`
  into `Γ₃` for all `s ∉ {0, 1}`, refuting local stratum persistence on `Γ₁` (and on `μ = -1` in
  `Γ₂` via `aff2DBridgeShiftDeformation q`) and showing every `aff2DGamma1 q` is non-rigid.
- **Erratum 3 (`\ref{def2}`)**: `erratum3Deformation` satisfies `g'(s) = 0` on `(1/2, 1)` yet is
  nontrivial; the open interval `I` where `g' = 0` must contain `0` (`gamma3_isTrivial_iff`).
- **Sign in `τ(s)` for `μ < -1` (`\ref{def3}` proof, line 1512)**: Writing the denominator of
  `τ(s)_{0,1}` as `2 √((k(0)+1)(k(s)+1))` flips the sign when `k(0) = μ < -1`; the unsimplified
  denominator `2 (μ + 1) √((k(s)+1)/(μ+1))` in `gamma2_isTrivial_of_ne_neg_one` holds for all
  `μ ≠ -1`.
-/

public section

noncomputable section

open Function Manifold Set Topology TauCeti.Lie LieCohomology
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2512_12973

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Erratum 1 counterexamples to Proposition `\ref{formular}` -/

/-- Smooth deformation of `aff2DGamma1 q ∈ Γ₁` given by `aff2DBridge q`, leaving `Γ₁` into `Γ₃`
for every `s ∉ {0, 1}`. -/
@[expose] def aff2DBridgeDeformation (q : ℝ) : CrossedHomDeformation (aff2DGamma1 q) where
  toFun := Function.uncurry (aff2DBridge q)
  contMDiff_toFun := contMDiff_aff2DBridge q
  map_zero' g := aff2DBridge_zero q g
  isCrossedHom' s a b := (isSmoothCrossedHom_aff2DBridge q s).2 a b

@[simp, grind =]
theorem aff2DBridgeDeformation_apply (q : ℝ) (g : Aff2D) (s : ℝ) :
    aff2DBridgeDeformation q (g, s) = aff2DBridge q g s := rfl

/-- For `s ≠ 0` and `s ≠ 1`, the time-`s` slice of `aff2DBridgeDeformation q` lies in `Γ₃`. -/
theorem aff2DBridgeDeformation_atTime_mem_gamma3 (q : ℝ) {s : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    (aff2DBridgeDeformation q).atTime s ∈ aff2DGamma3Set :=
  ⟨s - 1, q, sub_ne_zero.mpr hs1, fun h ↦ hs0 (by linarith),
    SmoothCrossedHom.ext fun g ↦ aff2DBridge_of_ne q hs0 hs1 g⟩

/-- Smooth deformation of `aff2DGamma2 (-1) q ∈ Γ₂` given by `(g, s) ↦ aff2DBridge q g (1 + s)`,
leaving `Γ₂` into `Γ₃` for every `s ∉ {-1, 0}`. -/
@[expose] def aff2DBridgeShiftDeformation (q : ℝ) :
    CrossedHomDeformation (aff2DGamma2 (-1) q) where
  toFun p := aff2DBridge q p.1 (1 + p.2)
  contMDiff_toFun :=
    (contMDiff_aff2DBridge q).comp (contMDiff_fst.prodMk (contMDiff_const.add contMDiff_snd))
  map_zero' g := by simp [aff2DBridge_one]
  isCrossedHom' s a b := (isSmoothCrossedHom_aff2DBridge q (1 + s)).2 a b

@[simp, grind =]
theorem aff2DBridgeShiftDeformation_apply (q : ℝ) (g : Aff2D) (s : ℝ) :
    aff2DBridgeShiftDeformation q (g, s) = aff2DBridge q g (1 + s) := rfl

/-- For every `q : ℝ` and `ε > 0`, some slice `s ∈ (-ε, ε)` of `aff2DBridgeDeformation q` leaves
the stratum `Γ₁`. -/
theorem refute_formular_gamma1 (q : ℝ) :
    ∀ ε > 0, ∃ s ∈ Set.Ioo (-ε) ε, (aff2DBridgeDeformation q).atTime s ∉ aff2DGamma1Set := by
  intro ε hε
  let s : ℝ := min (ε / 2) (1 / 2)
  have hs_pos : 0 < s := lt_min (half_pos hε) (by norm_num)
  have hs_lt_ε : s < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hs_lt_one : s < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  exact ⟨s, ⟨by linarith, hs_lt_ε⟩, disjoint_aff2DGamma1Set_aff2DGamma3Set.notMem_of_mem_right
    (aff2DBridgeDeformation_atTime_mem_gamma3 q hs_pos.ne' hs_lt_one.ne)⟩

/-- For every `q : ℝ` and `ε > 0`, some slice `s ∈ (-ε, ε)` of `aff2DBridgeShiftDeformation q`
leaves the stratum `Γ₂`. -/
theorem refute_formular_gamma2_neg_one (q : ℝ) :
    ∀ ε > 0, ∃ s ∈ Set.Ioo (-ε) ε,
      (aff2DBridgeShiftDeformation q).atTime s ∉ aff2DGamma2Set := by
  intro ε hε
  let s : ℝ := min (ε / 2) (1 / 2)
  have hs_pos : 0 < s := lt_min (half_pos hε) (by norm_num)
  have hs_lt_ε : s < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have h10 : 1 + s ≠ 0 := by linarith
  have h11 : 1 + s ≠ 1 := by linarith
  have hmem3 : (aff2DBridgeShiftDeformation q).atTime s ∈ aff2DGamma3Set :=
    ⟨(1 + s) - 1, q, sub_ne_zero.mpr h11, fun h ↦ h10 (by linarith),
      SmoothCrossedHom.ext fun g ↦ aff2DBridge_of_ne q h10 h11 g⟩
  exact ⟨s, ⟨by linarith, hs_lt_ε⟩,
    disjoint_aff2DGamma2Set_aff2DGamma3Set.notMem_of_mem_right hmem3⟩

/-! ### 2. Infinitesimal cocycle and twisted coboundary calculus on `Aff2D` -/

private theorem mfderiv_toCoord_eq_id (x : Aff2D) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Aff2D.toCoord x = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  apply Aff2D.mfderiv_toNormed_eq_of_hasFDerivAt
  rw [show (fun p : ℝ × ℝ ↦ Aff2D.toCoord (Aff2D.toCoord.symm p)) = id from
    funext Aff2D.toCoord.apply_symm_apply]
  exact hasFDerivAt_id (Aff2D.toCoord x)

/-- Coordinate formula for the infinitesimal `1`-cocycle `𝒟.infinitesimalCocycleFun s g` of any
smooth deformation `𝒟` on `Aff2D` in the basis `{e₁, e₂}`:
`\hat{D}_s(g) = (A'(s) / A(s)) • e₁ + (A(s) B'(s) - B(s) A'(s)) • e₂`, where
`A(t) = (𝒟 (g, t)).diag` and `B(t) = (𝒟 (g, t)).offDiag`. -/
theorem aff2D_infinitesimalCocycleFun_eq
    {D : SmoothCrossedHom (SmoothAutHom.conj (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D))}
    (𝒟 : CrossedHomDeformation D) (s : ℝ) (g : Aff2D) :
    Aff2D.lieEquiv (𝒟.infinitesimalCocycleFun s g) =
      (deriv (fun t ↦ (𝒟 (g, t)).diag) s / (𝒟 (g, s)).diag) • e1 +
        ((𝒟 (g, s)).diag * deriv (fun t ↦ (𝒟 (g, t)).offDiag) s -
          (𝒟 (g, s)).offDiag * deriv (fun t ↦ (𝒟 (g, t)).diag) s) • e2 := by
  let A : ℝ → ℝ := fun t ↦ (𝒟 (g, t)).diag
  let B : ℝ → ℝ := fun t ↦ (𝒟 (g, t)).offDiag
  have hL : ContDiff ℝ ∞ (fun t ↦ Real.log (A t)) :=
    aff2D_contDiff_log_diag_of_family 𝒟.contMDiff g
  have hA : ContDiff ℝ ∞ A :=
    (funext fun t ↦ (Real.exp_log (𝒟 (g, t)).diag_pos).symm : A = _) ▸ hL.exp
  have hB : ContDiff ℝ ∞ B := aff2D_contDiff_offDiag_of_family 𝒟.contMDiff g
  have hAdiff : DifferentiableAt ℝ A s := hA.differentiable (by simp) s
  have hBdiff : DifferentiableAt ℝ B s := hB.differentiable (by simp) s
  let u0 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
  let f₁ : ℝ → Aff2D := fun t ↦ 𝒟 (g, t + s)
  let f₂ : Aff2D → Aff2D := fun y ↦ y * (𝒟 (g, s))⁻¹
  let γ : ℝ → Aff2D := fun t ↦ f₂ (f₁ t)
  have hf₁ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) f₁ 0 :=
    (𝒟.contMDiff.comp
      (contMDiff_const.prodMk (contMDiff_id.add contMDiff_const))).mdifferentiableAt (by simp)
  have hf₂ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f₂ (𝒟 (g, s)) :=
    (contMDiff_mul_right (n := ∞)).mdifferentiableAt (by simp)
  have hf₁0 : f₁ 0 = 𝒟 (g, s) := congrArg (fun t ↦ 𝒟 (g, t)) (zero_add s)
  have hcomp₁ := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓘(ℝ, ℝ × ℝ))
    (0 : ℝ) hf₂ hf₁ hf₁0 u0
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ 0 := hf₂.comp_of_eq 0 hf₁ hf₁0
  have htc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Aff2D.toCoord (γ 0) :=
    Aff2D.toCoordDiffeomorph.contMDiff.mdifferentiableAt (by simp)
  have hcomp₂ := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓘(ℝ, ℝ × ℝ))
    (0 : ℝ) htc hγ u0
  let vTC : ℝ × ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (Aff2D.toCoord ∘ γ) 0 u0
  let vγ : ℝ × ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ 0 u0
  have hcomp₂' : vTC = vγ := by
    have hid : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Aff2D.toCoord (γ 0)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ 0 u0) = vγ := by
      change (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Aff2D.toCoord (γ 0) :
        (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) vγ = vγ
      rw [mfderiv_toCoord_eq_id]; rfl
    exact (congrArg (fun v : TangentSpace 𝓘(ℝ, ℝ × ℝ) (Aff2D.toCoord (γ 0)) ↦
      (v : ℝ × ℝ)) hcomp₂).trans hid
  have hcoord_eq : (Aff2D.toCoord ∘ γ) =
      fun t : ℝ ↦ (Real.log (A (t + s)) - Real.log (A s),
        A s * B (t + s) - B s * A (t + s)) := by
    funext t
    dsimp only [Function.comp_apply, γ, f₁, f₂, A, B]
    ext
    · simp only [Aff2D.toCoord_apply, Aff2D.diag_mul, Aff2D.diag_inv]
      rw [Real.log_mul (𝒟 (g, t + s)).diag_ne_zero (inv_ne_zero (𝒟 (g, s)).diag_ne_zero),
        Real.log_inv, sub_eq_add_neg]
    · simp only [Aff2D.toCoord_apply, Aff2D.offDiag_mul, Aff2D.diag_inv, Aff2D.offDiag_inv,
        inv_inv]
      ring
  have hsh : HasDerivAt (fun t : ℝ ↦ t + s) 1 0 := (hasDerivAt_id (0 : ℝ)).add_const s
  have h0s : s = (fun t : ℝ ↦ t + s) 0 := (zero_add s).symm
  have hLs : HasDerivAt (fun t : ℝ ↦ Real.log (A (t + s))) (deriv A s / A s) 0 :=
    ((hAdiff.hasDerivAt.log (𝒟 (g, s)).diag_ne_zero).comp_of_eq 0 hsh h0s).congr_deriv (mul_one _)
  have hAs : HasDerivAt (fun t : ℝ ↦ A (t + s)) (deriv A s) 0 :=
    (hAdiff.hasDerivAt.comp_of_eq 0 hsh h0s).congr_deriv (mul_one _)
  have hBs : HasDerivAt (fun t : ℝ ↦ B (t + s)) (deriv B s) 0 :=
    (hBdiff.hasDerivAt.comp_of_eq 0 hsh h0s).congr_deriv (mul_one _)
  have hd₁ : HasDerivAt (fun t : ℝ ↦ Real.log (A (t + s)) - Real.log (A s))
      (deriv A s / A s) 0 := hLs.sub_const (Real.log (A s))
  have hd₂ : HasDerivAt (fun t : ℝ ↦ A s * B (t + s) - B s * A (t + s))
      (A s * deriv B s - B s * deriv A s) 0 :=
    (hBs.const_mul (A s)).sub (hAs.const_mul (B s))
  let L : ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.toSpanSingleton ℝ (deriv A s / A s)).prod
      (ContinuousLinearMap.toSpanSingleton ℝ (A s * deriv B s - B s * deriv A s))
  have hd_pair : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (Aff2D.toCoord ∘ γ) 0 L := by
    rw [hcoord_eq]
    exact (hd₁.hasFDerivAt.prodMk hd₂.hasFDerivAt).hasMFDerivAt
  rw [CrossedHomDeformation.infinitesimalCocycleFun_def]
  let w : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2D :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f₂ (𝒟 (g, s))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) f₁ 0 u0)
  let eLie := leftInvariantDerivationLieEquivGroupLieAlgebra (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D)
    BoundarylessManifold.isInteriorPoint
  let eIso := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := 𝓘(ℝ, ℝ × ℝ))
    (G := Aff2D)
  change Aff2DLie.coordEquiv (eIso (eLie.symm w)) = _
  have hw : eIso (eLie.symm w) = (w : ℝ × ℝ) := by
    rw [leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply_eq_lieEquiv_apply,
      eLie.apply_symm_apply]
  have hw_vγ : (w : ℝ × ℝ) = vγ :=
    congrArg (fun v : TangentSpace 𝓘(ℝ, ℝ × ℝ) (f₂ (f₁ 0)) ↦ (v : ℝ × ℝ)) hcomp₁.symm
  have hvTC : vTC = (deriv A s / A s, A s * deriv B s - B s * deriv A s) := by
    dsimp only [vTC]
    rw [hd_pair.mfderiv]
    change L (1 : ℝ) = _
    simp [L]
  rw [hw.trans (hw_vγ.trans (hcomp₂'.symm.trans hvTC)), Aff2DLie.coordEquiv_apply]

/-- Coordinate formula for `(d^D w)(g) = D.twistedRep g w - w` on `Aff2D` for the conjugation
action on `w = Aff2D.lieEquiv.symm (κ₁ • e1 + κ₂ • e2)`: its `e1` component vanishes, and its `e2`
component is `(((D g * g).diag ^ 2 - 1) * κ₂ - 2 * (D g * g).diag * (D g * g).offDiag * κ₁) • e2`.
-/
theorem aff2D_twistedCoboundary_eq
    (D : SmoothCrossedHom (SmoothAutHom.conj (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D)))
    (κ₁ κ₂ : ℝ) (g : Aff2D) :
    Aff2D.lieEquiv
        (D.twistedRep g (Aff2D.lieEquiv.symm (κ₁ • e1 + κ₂ • e2)) -
          Aff2D.lieEquiv.symm (κ₁ • e1 + κ₂ • e2)) =
      (((D g * g).diag ^ 2 - 1) * κ₂ -
        2 * (D g * g).diag * (D g * g).offDiag * κ₁) • e2 := by
  let u := Aff2D.lieEquiv.symm (κ₁ • e1 + κ₂ • e2)
  let eIso := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := 𝓘(ℝ, ℝ × ℝ))
    (G := Aff2D)
  rw [map_sub, SmoothCrossedHom.twistedRep_conj_apply, Aff2D.lieEquiv.apply_symm_apply]
  have hAd : Aff2D.lieEquiv (Ad (I := 𝓘(ℝ, ℝ × ℝ)) (D g * g) u) =
      κ₁ • e1 + ((D g * g).diag ^ 2 * κ₂ -
        2 * (D g * g).diag * (D g * g).offDiag * κ₁) • e2 := by
    change Aff2DLie.coordEquiv (eIso (Ad (I := 𝓘(ℝ, ℝ × ℝ)) (D g * g) u)) = _
    have h1 := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_Ad
      (I := 𝓘(ℝ, ℝ × ℝ)) (D g * g) u
    dsimp only at h1
    have hu : eIso u = (κ₁, κ₂) := Aff2D.modelSpaceEquiv_lieEquiv_symm κ₁ κ₂
    have ht : (tangentAd (I := 𝓘(ℝ, ℝ × ℝ)) (D g * g)
        ((eIso u : ℝ × ℝ) : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2D) : ℝ × ℝ) =
        (κ₁, (D g * g).diag ^ 2 * κ₂ - 2 * (D g * g).diag * (D g * g).offDiag * κ₁) := by
      rw [hu]; exact Aff2D.tangentAd_apply (D g * g) (κ₁, κ₂)
    rw [h1.trans ht, Aff2DLie.coordEquiv_apply]
  rw [hAd]
  apply Aff2DLie.ext_coords <;> simp
  ring

/-- Explicit `0`-coboundary formula on `Γ₁`: `(-2 * κ₁ * q * Real.log g.diag) • e2`. -/
theorem coboundary_gamma1 (q κ₁ κ₂ : ℝ) (g : Aff2D) :
    Aff2D.lieEquiv
        ((aff2DGamma1 q).twistedRep g (Aff2D.lieEquiv.symm (κ₁ • e1 + κ₂ • e2)) -
          Aff2D.lieEquiv.symm (κ₁ • e1 + κ₂ • e2)) =
      (-2 * κ₁ * q * Real.log g.diag) • e2 := by
  have hg := g.diag_ne_zero
  rw [aff2D_twistedCoboundary_eq]
  congr 1
  simp only [Aff2D.diag_mul, Aff2D.offDiag_mul, aff2DGamma1_diag, aff2DGamma1_offDiag]
  field_simp; ring

/-- Explicit `0`-coboundary formula on `Γ₂`. -/
theorem coboundary_gamma2 (μ lam κ₁ κ₂ : ℝ) (g : Aff2D) :
    Aff2D.lieEquiv
        ((aff2DGamma2 μ lam).twistedRep g (Aff2D.lieEquiv.symm (κ₁ • e1 + κ₂ • e2)) -
          Aff2D.lieEquiv.symm (κ₁ • e1 + κ₂ • e2)) =
      (-2 * (μ * κ₁ + κ₁) * g.diag * g.offDiag +
        (κ₂ - lam * κ₁) * (g.diag ^ 2 - 1)) • e2 := by
  have hg := g.diag_ne_zero
  rw [aff2D_twistedCoboundary_eq]
  congr 1
  simp only [Aff2D.diag_mul, Aff2D.offDiag_mul, aff2DGamma2_diag, aff2DGamma2_offDiag]
  field_simp; ring

/-- Explicit `0`-coboundary formula on `Γ₃`. -/
theorem coboundary_gamma3 (p q : ℝ) (hp0 : p ≠ 0) (hp1 : p ≠ -1) (κ₁ κ₂ : ℝ) (g : Aff2D) :
    Aff2D.lieEquiv
        ((aff2DGamma3 p q hp0 hp1).twistedRep g (Aff2D.lieEquiv.symm (κ₁ • e1 + κ₂ • e2)) -
          Aff2D.lieEquiv.symm (κ₁ • e1 + κ₂ • e2)) =
      (κ₂ * (g.diag ^ (2 + 2 * p) - 1) -
        q * κ₁ * (g.diag ^ (2 + 2 * p) - 1) / (p + 1)) • e2 := by
  have hg := g.diag_ne_zero
  have hgp : 0 < g.diag := g.diag_pos
  have hp1' : p + 1 ≠ 0 := fun h ↦ hp1 (by linarith)
  rw [aff2D_twistedCoboundary_eq]
  congr 1
  simp only [Aff2D.diag_mul, Aff2D.offDiag_mul, aff2DGamma3_diag, aff2DGamma3_offDiag]
  have h1 : g.diag ^ (2 + p) = g.diag ^ p * g.diag ^ 2 := by
    rw [add_comm, Real.rpow_add hgp, Real.rpow_two]
  have h2 : g.diag ^ (1 + p) = g.diag ^ p * g.diag := by
    rw [add_comm, Real.rpow_add hgp, Real.rpow_one]
  have h3 : g.diag ^ (-p) = (g.diag ^ p)⁻¹ := Real.rpow_neg hgp.le p
  have h4 : g.diag ^ (2 + 2 * p) = (g.diag ^ p) ^ 2 * g.diag ^ 2 := by
    rw [show (2 + 2 * p : ℝ) = 2 * p + 2 by ring, Real.rpow_add hgp, Real.rpow_two, mul_comm 2 p,
      Real.rpow_mul hgp.le, Real.rpow_two]
  have hr : g.diag ^ p ≠ 0 := (Real.rpow_pos_of_pos hgp p).ne'
  rw [h1, h2, h3, h4]
  field_simp; ring

/-! ### Private regularity, neighborhood, and linear ODE helpers -/

private theorem contDiffOn_deriv_of_isOpen {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (deriv f) U := by
  have hfd : ContDiffOn ℝ ∞ (fun s ↦ fderivWithin ℝ f U s 1) U :=
    (hf.fderivWithin hU.uniqueDiffOn (m := ∞) (by simp)).clm_apply contDiffOn_const
  refine hfd.congr fun s hs ↦ ?_
  have hd : DifferentiableAt ℝ f s :=
    (hf.contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp)
  rw [fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hs) hd, fderiv_apply_one_eq_deriv]

private theorem contDiffOn_sqrt_of_pos {u : ℝ → ℝ} {U : Set ℝ}
    (hu : ContDiffOn ℝ ∞ u U) (hpos : ∀ s ∈ U, 0 < u s) :
    ContDiffOn ℝ ∞ (fun s ↦ Real.sqrt (u s)) U := by
  have hexp : ContDiffOn ℝ ∞ (fun s ↦ Real.exp (Real.log (u s) / 2)) U :=
    ((hu.log fun s hs ↦ (hpos s hs).ne').div_const 2).exp
  refine hexp.congr fun s hs ↦ ?_
  rw [Real.sqrt_eq_iff_eq_sq (hpos s hs).le (Real.exp_pos _).le, ← Real.exp_nat_mul,
    show (2 : ℕ) * (Real.log (u s) / 2) = Real.log (u s) by ring, Real.exp_log (hpos s hs)]

private theorem contMDiffOn_aff2D_of_coords {τ : ℝ → Aff2D} {τ₁ τ₂ : ℝ → ℝ} {U : Set ℝ}
    (h₁ : ContDiffOn ℝ ∞ τ₁ U) (h₂ : ContDiffOn ℝ ∞ τ₂ U) (hpos : ∀ s ∈ U, 0 < τ₁ s)
    (hcoord : ∀ s ∈ U, (τ s).diag = τ₁ s ∧ (τ s).offDiag = τ₂ s) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ τ U := by
  have hlog : ContDiffOn ℝ ∞ (fun s ↦ (Real.log (τ₁ s), τ₂ s)) U :=
    (h₁.log fun s hs ↦ (hpos s hs).ne').prodMk h₂
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun s ↦ Aff2D.toCoordDiffeomorph.symm (Real.log (τ₁ s), τ₂ s)) U :=
    Aff2D.toCoordDiffeomorph.symm.contMDiff.comp_contMDiffOn hlog.contMDiffOn
  refine hsm.congr fun s hs ↦ ?_
  apply Aff2D.ext_coords
  · rw [(hcoord s hs).1]; simp [Real.exp_log (hpos s hs)]
  · rw [(hcoord s hs).2]; simp

private theorem contDiffOn_lieEquiv_symm {κ₁ κ₂ : ℝ → ℝ} {U : Set ℝ}
    (h₁ : ContDiffOn ℝ ∞ κ₁ U) (h₂ : ContDiffOn ℝ ∞ κ₂ U) :
    ContDiffOn ℝ ∞ (fun s ↦ Aff2D.lieEquiv.symm (κ₁ s • e1 + κ₂ s • e2)) U := by
  let eIso := (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
    (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D)).toContinuousLinearEquiv
  have hsm : ContDiffOn ℝ ∞ (fun s ↦ eIso.symm (κ₁ s, κ₂ s)) U :=
    eIso.symm.contDiff.comp_contDiffOn (h₁.prodMk h₂)
  refine hsm.congr fun s _ ↦ eIso.injective ?_
  rw [eIso.apply_symm_apply]
  exact Aff2D.modelSpaceEquiv_lieEquiv_symm (κ₁ s) (κ₂ s)

private theorem exists_Ioo_subset_of_continuousAt {ε : ℝ} (hε : 0 < ε) {u : ℝ → ℝ}
    (hu : ContinuousAt u 0) {P : ℝ → Prop} (hP : IsOpen {y | P y}) (h0 : P (u 0)) :
    ∃ δ > 0, δ ≤ ε ∧ Set.Ioo (-δ) δ ⊆ Set.Ioo (-ε) ε ∧ ∀ s ∈ Set.Ioo (-δ) δ, P (u s) := by
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.mp (hu.preimage_mem_nhds (hP.mem_nhds h0))
  let δ : ℝ := min ε δ₀
  have hδ_le : δ ≤ ε := min_le_left _ _
  refine ⟨δ, lt_min hε hδ₀, hδ_le, Ioo_subset_Ioo (neg_le_neg hδ_le) hδ_le, fun s hs ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1,
    lt_of_lt_of_le hs.2 (min_le_right _ _)⟩

private theorem exists_local_conj_of_isPointwiseTrivial
    {D : SmoothCrossedHom (SmoothAutHom.conj (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D))}
    {𝒟 : CrossedHomDeformation D} (hpt : 𝒟.IsPointwiseTrivial) (g₀ : Aff2D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∃ τ : ℝ → Aff2D,
      ∀ s ∈ Set.Ioo (-δ) δ,
        s ∈ Set.Ioo (-ε) ε ∧ 𝒟 (g₀, s) = τ s * D g₀ * g₀ * (τ s)⁻¹ * g₀⁻¹ := by
  rcases hpt with ⟨_, _, τ, _, _, hpt_g⟩
  obtain ⟨ε_g, hε_g, _, hconj⟩ := hpt_g g₀
  let δ : ℝ := min ε ε_g
  refine ⟨δ, lt_min hε hε_g, min_le_left _ _, τ, fun s hs ↦ ⟨?_, ?_⟩⟩
  · exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1,
      lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
  · have hs_g : s ∈ Set.Ioo (-ε_g) ε_g :=
      ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1,
        lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
    simpa only [SmoothAutHom.conj_apply, mul_assoc] using hconj s hs_g

private theorem eq_zero_on_Ioo_of_deriv_add_mul_eq_zero {F κ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hF : DifferentiableOn ℝ F (Set.Ioo (-δ) δ))
    (hκ : ContinuousOn κ (Set.Ioo (-δ) δ))
    (h0 : F 0 = 0)
    (hode : ∀ s ∈ Set.Ioo (-δ) δ, deriv F s + κ s * F s = 0) :
    ∀ s ∈ Set.Ioo (-δ) δ, F s = 0 := by
  intro s₀ hs₀
  have hs₀_abs : |s₀| < δ := abs_lt.mpr hs₀
  let r : ℝ := (|s₀| + δ) / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < δ := by dsimp only [r]; linarith
  have hs₀_r : s₀ ∈ Set.Ioo (-r) r := abs_lt.mp (by dsimp only [r]; linarith)
  have h0_r : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩
  have hIcc_sub : Set.Icc (-r) r ⊆ Set.Ioo (-δ) δ :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hIoo_sub : Set.Ioo (-r) r ⊆ Set.Ioo (-δ) δ := Ioo_subset_Icc_self.trans hIcc_sub
  have hle_r : -r ≤ r := by linarith
  let κExt : ℝ → ℝ := fun u ↦ κ (Set.projIcc (-r) r hle_r u)
  have hκExt : Continuous κExt :=
    (hκ.mono hIcc_sub).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun u ↦ (Set.projIcc (-r) r hle_r u).2
  let K : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..u, κExt t
  let G : ℝ → ℝ := fun u ↦ F u * Real.exp (K u)
  have hG_deriv : ∀ u ∈ Set.Ioo (-r) r, HasDerivAt G 0 u := by
    intro u hu
    have hKu : HasDerivAt K (κ u) u := by
      have hp : (Set.projIcc (-r) r hle_r u : ℝ) = u :=
        congrArg Subtype.val (Set.projIcc_of_mem hle_r (Ioo_subset_Icc_self hu))
      simpa [K, κExt, hp] using (hκExt.integral_hasStrictDerivAt 0 u).hasDerivAt
    have hFu : HasDerivAt F (deriv F u) u :=
      (hF.differentiableAt (isOpen_Ioo.mem_nhds (hIoo_sub hu))).hasDerivAt
    refine (hFu.mul hKu.exp).congr_deriv ?_
    have hlin := hode u (hIoo_sub hu)
    linear_combination Real.exp (K u) * hlin
  have heq := isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun u hu ↦ (hG_deriv u hu).differentiableAt.differentiableWithinAt)
    (fun u _ ↦ (hasDerivAt_const u (0 : ℝ)).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ by rw [(hG_deriv u hu).deriv, (hasDerivAt_const u (0 : ℝ)).deriv])
    h0_r (by simp [G, h0])
  exact (mul_eq_zero.mp (heq hs₀_r)).resolve_right (Real.exp_pos (K s₀)).ne'

private theorem iteratedDeriv_const_of_pos (c : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    iteratedDeriv n (fun _ : ℝ ↦ c) x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  clear hn
  induction m generalizing c x with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ', show (deriv fun _ : ℝ ↦ c) = fun _ : ℝ ↦ (0 : ℝ) from
      funext fun y ↦ deriv_const y c]
    exact ih 0 x

/-! ### 3. Case 1 (`Theorem \ref{def1}`) and Erratum 2 on `Γ₁` -/

/-- Infinitesimal `1`-cocycle of a deformation staying in `Γ₁` with parameter `f(s)`:
`\hat{D}_s(g) = (f'(s) * Real.log g.diag) • e2`. -/
theorem infinitesimalCocycle_gamma1
    {q : ℝ} {𝒟 : CrossedHomDeformation (aff2DGamma1 q)} {ε : ℝ} {f : ℝ → ℝ}
    (h𝒟 : ∀ s ∈ Set.Ioo (-ε) ε, ∀ g : Aff2D, 𝒟 (g, s) = aff2DGamma1 (f s) g)
    {s : ℝ} (hs : s ∈ Set.Ioo (-ε) ε) (g : Aff2D) :
    Aff2D.lieEquiv (𝒟.infinitesimalCocycleFun s g) =
      (deriv f s * Real.log g.diag) • e2 := by
  have hg := g.diag_ne_zero
  have hev_diag : (fun t ↦ (𝒟 (g, t)).diag) =ᶠ[𝓝 s] fun _ ↦ g.diag⁻¹ := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht; rw [h𝒟 t ht g, aff2DGamma1_diag]
  have hev_off : (fun t ↦ (𝒟 (g, t)).offDiag) =ᶠ[𝓝 s]
      fun t ↦ -g.offDiag + f t * (g.diag * Real.log g.diag) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    rw [h𝒟 t ht g, aff2DGamma1_offDiag, mul_assoc]
  rw [aff2D_infinitesimalCocycleFun_eq, hev_diag.deriv_eq, deriv_const, zero_div, zero_smul,
    zero_add, mul_zero, sub_zero, hev_off.deriv_eq, deriv_const_add, deriv_mul_const_field,
    h𝒟 s hs g, aff2DGamma1_diag]
  congr 1; field_simp

/-- Smooth local `1`-coboundary primitive near `0` for a deformation staying in `Γ₁` with
nonzero base parameter `q ≠ 0`. -/
theorem gamma1_exists_smooth_primitive_of_ne_zero
    {q : ℝ} (hq : q ≠ 0) {𝒟 : CrossedHomDeformation (aff2DGamma1 q)} {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Ioo (-ε) ε)) (hf0 : f 0 = q)
    (h𝒟 : ∀ s ∈ Set.Ioo (-ε) ε, ∀ g : Aff2D, 𝒟 (g, s) = aff2DGamma1 (f s) g) :
    ∃ δ > 0, δ ≤ ε ∧ ∃ κ : ℝ → LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ) Aff2D,
      ContDiffOn ℝ ∞ κ (Set.Ioo (-δ) δ) ∧
      ∀ s ∈ Set.Ioo (-δ) δ, ∀ g : Aff2D,
        (𝒟.atTime s).twistedRep g (κ s) - κ s = 𝒟.infinitesimalCocycleFun s g := by
  have hf_cont := (hf.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε, hε⟩)).continuousAt
  obtain ⟨δ, hδ, hδ_le, hsub, hf_ne⟩ :=
    exists_Ioo_subset_of_continuousAt hε hf_cont isOpen_ne (hf0.symm ▸ hq)
  let κ₁ : ℝ → ℝ := fun s ↦ -deriv f s / (2 * f s)
  let κ : ℝ → LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ) Aff2D :=
    fun s ↦ Aff2D.lieEquiv.symm (κ₁ s • e1 + (0 : ℝ) • e2)
  have hκ₁ : ContDiffOn ℝ ∞ κ₁ (Set.Ioo (-δ) δ) :=
    ((contDiffOn_deriv_of_isOpen isOpen_Ioo hf).mono hsub).neg.div
      (contDiffOn_const.mul (hf.mono hsub)) fun s hs ↦ mul_ne_zero two_ne_zero (hf_ne s hs)
  refine ⟨δ, hδ, hδ_le, κ, contDiffOn_lieEquiv_symm hκ₁ contDiffOn_const, fun s hs g ↦ ?_⟩
  suffices Aff2D.lieEquiv ((𝒟.atTime s).twistedRep g (κ s) - κ s) =
      Aff2D.lieEquiv (𝒟.infinitesimalCocycleFun s g) from Aff2D.lieEquiv.injective this
  have hDs : 𝒟.atTime s = aff2DGamma1 (f s) := SmoothCrossedHom.ext fun x ↦ h𝒟 s (hsub hs) x
  rw [hDs, coboundary_gamma1 (f s) (κ₁ s) 0 g, infinitesimalCocycle_gamma1 h𝒟 (hsub hs) g]
  have hfs := hf_ne s hs
  congr 1; dsimp only [κ₁]; field_simp

/-- If a deformation `𝒟` stays in `Γ₁` on `(-ε, ε)` with `f(0) = q ≠ 0`, then `𝒟` is trivial via
`τ(s) = diag(√(f(s)/q), √(q/f(s)))`. -/
theorem gamma1_isTrivial_of_ne_zero
    {q : ℝ} (hq : q ≠ 0) {𝒟 : CrossedHomDeformation (aff2DGamma1 q)} {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Ioo (-ε) ε)) (hf0 : f 0 = q)
    (h𝒟 : ∀ s ∈ Set.Ioo (-ε) ε, ∀ g : Aff2D, 𝒟 (g, s) = aff2DGamma1 (f s) g) :
    𝒟.IsTrivial := by
  have hq_cont : ContinuousAt (fun s ↦ f s / q) 0 :=
    ((hf.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε, hε⟩)).continuousAt).div_const q
  have hpos0 : (0 : ℝ) < f 0 / q := by rw [hf0, div_self hq]; exact zero_lt_one
  obtain ⟨δ, hδ, hδ_le, hsub, hpos⟩ :=
    exists_Ioo_subset_of_continuousAt hε hq_cont (isOpen_lt continuous_const continuous_id') hpos0
  let τ : ℝ → Aff2D := fun s ↦
    if h : 0 < f s / q then Aff2D.mk (Real.sqrt (f s / q)) (Real.sqrt_pos.mpr h) 0 else 1
  have hτ_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ τ (Set.Ioo (-δ) δ) :=
    contMDiffOn_aff2D_of_coords (τ₁ := fun s ↦ Real.sqrt (f s / q)) (τ₂ := fun _ ↦ 0)
      (contDiffOn_sqrt_of_pos ((hf.mono hsub).div_const q) hpos) contDiffOn_const
      (fun s hs ↦ Real.sqrt_pos.mpr (hpos s hs)) (fun s hs ↦ by simp [τ, hpos s hs])
  have hτ0 : τ 0 = 1 := by apply Aff2D.ext_coords <;> simp [τ, hf0, div_self hq]
  refine ⟨δ, hδ, τ, hτ_sm, hτ0, fun g s hs ↦ ?_⟩
  dsimp only [CrossedHomDeformation.const_apply]
  rw [h𝒟 s (hsub hs) g, SmoothAutHom.conj_apply]
  have hassoc : τ s * aff2DGamma1 q g * (g * (τ s)⁻¹ * g⁻¹) =
      τ s * aff2DGamma1 q g * g * (τ s)⁻¹ * g⁻¹ := by simp [mul_assoc]
  rw [hassoc, aff2DGamma1_conjAction]
  have hdiag : (τ s).diag ^ 2 * q = f s := by
    simp only [τ, hpos s hs, ↓reduceDIte, Aff2D.diag_mk]
    rw [Real.sq_sqrt (hpos s hs).le, div_mul_cancel₀ _ hq]
  rw [hdiag]

/-- No smooth `1`-coboundary primitive exists near `0` for a deformation staying in `Γ₁` at
`q = 0` whose parameter `f` does not vanish identically near `0`. -/
theorem gamma1_not_exists_smooth_primitive_of_zero
    {𝒟 : CrossedHomDeformation (aff2DGamma1 0)} {ε : ℝ}
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Ioo (-ε) ε)) (hf0 : f 0 = 0)
    (h𝒟 : ∀ s ∈ Set.Ioo (-ε) ε, ∀ g : Aff2D, 𝒟 (g, s) = aff2DGamma1 (f s) g)
    (hne : ∀ δ > 0, δ ≤ ε → ∃ s ∈ Set.Ioo (-δ) δ, f s ≠ 0) :
    ¬ ∃ δ > 0, δ ≤ ε ∧ ∃ κ : ℝ → LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ) Aff2D,
      ContDiffOn ℝ ∞ κ (Set.Ioo (-δ) δ) ∧
      ∀ s ∈ Set.Ioo (-δ) δ, ∀ g : Aff2D,
        (𝒟.atTime s).twistedRep g (κ s) - κ s = 𝒟.infinitesimalCocycleFun s g := by
  rintro ⟨δ, hδ, hδ_le, κ, hκ, hsol⟩
  have hsub : Set.Ioo (-δ) δ ⊆ Set.Ioo (-ε) ε := Ioo_subset_Ioo (neg_le_neg hδ_le) hδ_le
  let eIso := (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
    (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D)).toContinuousLinearEquiv
  let κ₁ : ℝ → ℝ := fun s ↦ (eIso (κ s)).1
  have hκ₁_cont : ContinuousOn κ₁ (Set.Ioo (-δ) δ) :=
    (continuous_fst.comp eIso.continuous).comp_continuousOn hκ.continuousOn
  let g₀ : Aff2D := Aff2D.mk (Real.exp 1) (Real.exp_pos 1) 0
  have hode : ∀ s ∈ Set.Ioo (-δ) δ, deriv f s + (2 * κ₁ s) * f s = 0 := by
    intro s hs
    have hDs : 𝒟.atTime s = aff2DGamma1 (f s) := SmoothCrossedHom.ext fun x ↦ h𝒟 s (hsub hs) x
    have hκs : κ s = Aff2D.lieEquiv.symm (κ₁ s • e1 + (eIso (κ s)).2 • e2) :=
      eIso.injective ((Prod.ext rfl rfl).trans
        (Aff2D.modelSpaceEquiv_lieEquiv_symm (κ₁ s) (eIso (κ s)).2).symm)
    have heq := congrArg (fun u ↦ (Aff2DLie.coordEquiv.symm (Aff2D.lieEquiv u)).2)
      (hsol s hs g₀)
    rw [hDs, hκs, coboundary_gamma1, infinitesimalCocycle_gamma1 h𝒟 (hsub hs) g₀] at heq
    simp only [g₀, Aff2D.diag_mk, Real.log_exp, mul_one, Aff2DLie.coordEquiv_symm_apply,
      SetLike.val_smul, Matrix.smul_apply, Aff2DLie.e2_val_01, smul_eq_mul] at heq
    linarith
  have hf_zero := eq_zero_on_Ioo_of_deriv_add_mul_eq_zero hδ
    ((hf.mono hsub).differentiableOn (by simp)) (continuousOn_const.mul hκ₁_cont) hf0 hode
  obtain ⟨s, hs, hfs⟩ := hne δ hδ hδ_le
  exact hfs (hf_zero s hs)

/-- Any deformation staying in `Γ₁` at `q = 0` whose parameter `f` does not vanish identically
near `0` fails to be pointwise trivial. -/
theorem gamma1_not_isPointwiseTrivial_of_zero
    {𝒟 : CrossedHomDeformation (aff2DGamma1 0)} {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (h𝒟 : ∀ s ∈ Set.Ioo (-ε) ε, ∀ g : Aff2D, 𝒟 (g, s) = aff2DGamma1 (f s) g)
    (hne : ∀ δ > 0, δ ≤ ε → ∃ s ∈ Set.Ioo (-δ) δ, f s ≠ 0) :
    ¬ 𝒟.IsPointwiseTrivial := by
  intro hpt
  let g₀ : Aff2D := Aff2D.mk (Real.exp 1) (Real.exp_pos 1) 0
  obtain ⟨δ, hδ, hδ_le, τ, hconj⟩ := exists_local_conj_of_isPointwiseTrivial hpt g₀ hε
  obtain ⟨s, hs, hfs⟩ := hne δ hδ hδ_le
  obtain ⟨hs_ε, heq⟩ := hconj s hs
  rw [h𝒟 s hs_ε g₀, aff2DGamma1_conjAction, mul_zero] at heq
  have hoff := congrArg Aff2D.offDiag heq
  simp only [g₀, aff2DGamma1_offDiag, Aff2D.offDiag_mk, Aff2D.diag_mk, Real.log_exp,
    neg_zero, zero_add, mul_one, zero_mul] at hoff
  exact hfs ((mul_eq_zero.mp hoff).resolve_right (Real.exp_pos 1).ne')

/-- Any deformation staying in `Γ₁` at `q = 0` whose parameter `f` does not vanish identically
near `0` is nontrivial. -/
theorem gamma1_not_isTrivial_of_zero
    {𝒟 : CrossedHomDeformation (aff2DGamma1 0)} {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (h𝒟 : ∀ s ∈ Set.Ioo (-ε) ε, ∀ g : Aff2D, 𝒟 (g, s) = aff2DGamma1 (f s) g)
    (hne : ∀ δ > 0, δ ≤ ε → ∃ s ∈ Set.Ioo (-δ) δ, f s ≠ 0) :
    ¬ 𝒟.IsTrivial :=
  fun h ↦ gamma1_not_isPointwiseTrivial_of_zero hε h𝒟 hne h.isPointwiseTrivial

/-- For every `q : ℝ`, `aff2DGamma1 q` fails to be weakly rigid. -/
theorem not_isWeaklyRigid_aff2DGamma1 (q : ℝ) : ¬ IsWeaklyRigid (aff2DGamma1 q) := by
  intro hwr
  let g₀ : Aff2D := Aff2D.mk (Real.exp 1) (Real.exp_pos 1) 0
  obtain ⟨δ, hδ, _, τ, hconj⟩ :=
    exists_local_conj_of_isPointwiseTrivial (hwr (aff2DBridgeDeformation q)) g₀ zero_lt_one
  have heq := (hconj (δ / 2) ⟨by linarith, half_lt_self hδ⟩).2
  rw [aff2DBridgeDeformation_apply, aff2DGamma1_conjAction] at heq
  have hdiag := congrArg (fun x : Aff2D ↦ Real.log x.diag) heq
  simp only [g₀, aff2DBridge_diag, aff2DGamma1_diag, Aff2D.diag_mk, ← Real.exp_mul,
    ← Real.exp_neg, Real.log_exp, one_mul] at hdiag
  linarith

/-- For every `q : ℝ`, `aff2DGamma1 q` is not rigid. -/
theorem not_isRigid_aff2DGamma1 (q : ℝ) : ¬ IsRigid (aff2DGamma1 q) :=
  fun hr ↦ not_isWeaklyRigid_aff2DGamma1 q hr.isWeaklyRigid

/-! ### 4. Case 2 (`Theorem \ref{def3}`) and Flat-Boundary Remark on `Γ₂` -/

/-- Infinitesimal `1`-cocycle of a deformation staying in `Γ₂` with smooth parameters `k(s), m(s)`:
`\hat{D}_s(g) = (k'(s) * g.diag * g.offDiag + (m'(s) / 2) * (g.diag ^ 2 - 1)) • e2`. -/
theorem infinitesimalCocycle_gamma2
    {μ lam : ℝ} {𝒟 : CrossedHomDeformation (aff2DGamma2 μ lam)} {ε : ℝ} {k m : ℝ → ℝ}
    (hk : ContDiffOn ℝ ∞ k (Set.Ioo (-ε) ε)) (hm : ContDiffOn ℝ ∞ m (Set.Ioo (-ε) ε))
    (h𝒟 : ∀ s ∈ Set.Ioo (-ε) ε, ∀ g : Aff2D, 𝒟 (g, s) = aff2DGamma2 (k s) (m s) g)
    {s : ℝ} (hs : s ∈ Set.Ioo (-ε) ε) (g : Aff2D) :
    Aff2D.lieEquiv (𝒟.infinitesimalCocycleFun s g) =
      (deriv k s * g.diag * g.offDiag + (deriv m s / 2) * (g.diag ^ 2 - 1)) • e2 := by
  have hev_diag : (fun t ↦ (𝒟 (g, t)).diag) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht; rw [h𝒟 t ht g, aff2DGamma2_diag]
  have hev_off : (fun t ↦ (𝒟 (g, t)).offDiag) =ᶠ[𝓝 s]
      fun t ↦ k t * (g.diag * g.offDiag) + m t * ((g.diag ^ 2 - 1) / 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    rw [h𝒟 t ht g, aff2DGamma2_offDiag]; ring
  have hk_d : HasDerivAt k (deriv k s) s :=
    ((hk.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have hm_d : HasDerivAt m (deriv m s) s :=
    ((hm.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have hoff_d := (hk_d.mul_const (g.diag * g.offDiag)).add
    (hm_d.mul_const ((g.diag ^ 2 - 1) / 2))
  have hoff_deriv : deriv (fun t ↦ k t * (g.diag * g.offDiag) + m t * ((g.diag ^ 2 - 1) / 2)) s =
      deriv k s * (g.diag * g.offDiag) + deriv m s * ((g.diag ^ 2 - 1) / 2) := hoff_d.deriv
  rw [aff2D_infinitesimalCocycleFun_eq, hev_diag.deriv_eq, deriv_const, zero_div, zero_smul,
    zero_add, mul_zero, sub_zero, hev_off.deriv_eq, hoff_deriv, h𝒟 s hs g, aff2DGamma2_diag,
    one_mul]
  congr 1; ring

/-- Smooth local `1`-coboundary primitive near `0` for a deformation staying in `Γ₂` with
`k(0) = μ ≠ -1`. -/
theorem gamma2_exists_smooth_primitive_of_ne_neg_one
    {μ lam : ℝ} (hμ : μ ≠ -1) {𝒟 : CrossedHomDeformation (aff2DGamma2 μ lam)}
    {ε : ℝ} (hε : 0 < ε) {k m : ℝ → ℝ}
    (hk : ContDiffOn ℝ ∞ k (Set.Ioo (-ε) ε)) (hm : ContDiffOn ℝ ∞ m (Set.Ioo (-ε) ε))
    (hk0 : k 0 = μ)
    (h𝒟 : ∀ s ∈ Set.Ioo (-ε) ε, ∀ g : Aff2D, 𝒟 (g, s) = aff2DGamma2 (k s) (m s) g) :
    ∃ δ > 0, δ ≤ ε ∧ ∃ α : ℝ → LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ) Aff2D,
      ContDiffOn ℝ ∞ α (Set.Ioo (-δ) δ) ∧
      ∀ s ∈ Set.Ioo (-δ) δ, ∀ g : Aff2D,
        (𝒟.atTime s).twistedRep g (α s) - α s = 𝒟.infinitesimalCocycleFun s g := by
  have hμ1 : μ + 1 ≠ 0 := fun h ↦ hμ (by linarith)
  have hk_cont : ContinuousAt (fun s ↦ k s + 1) 0 :=
    ((hk.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε, hε⟩)).continuousAt).add
      continuousAt_const
  obtain ⟨δ, hδ, hδ_le, hsub, hk_ne⟩ :=
    exists_Ioo_subset_of_continuousAt hε hk_cont isOpen_ne (by simpa [hk0] using hμ1)
  let α₁ : ℝ → ℝ := fun s ↦ -deriv k s / (2 * (k s + 1))
  let α₂ : ℝ → ℝ := fun s ↦ deriv m s / 2 - m s * deriv k s / (2 * (k s + 1))
  let α : ℝ → LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ) Aff2D :=
    fun s ↦ Aff2D.lieEquiv.symm (α₁ s • e1 + α₂ s • e2)
  have hdk : ContDiffOn ℝ ∞ (deriv k) (Set.Ioo (-δ) δ) :=
    (contDiffOn_deriv_of_isOpen isOpen_Ioo hk).mono hsub
  have hdm : ContDiffOn ℝ ∞ (deriv m) (Set.Ioo (-δ) δ) :=
    (contDiffOn_deriv_of_isOpen isOpen_Ioo hm).mono hsub
  have hden : ContDiffOn ℝ ∞ (fun s ↦ 2 * (k s + 1)) (Set.Ioo (-δ) δ) :=
    contDiffOn_const.mul ((hk.mono hsub).add contDiffOn_const)
  have hden_ne : ∀ s ∈ Set.Ioo (-δ) δ, 2 * (k s + 1) ≠ 0 :=
    fun s hs ↦ mul_ne_zero two_ne_zero (hk_ne s hs)
  have hα₁ : ContDiffOn ℝ ∞ α₁ (Set.Ioo (-δ) δ) := hdk.neg.div hden hden_ne
  have hα₂ : ContDiffOn ℝ ∞ α₂ (Set.Ioo (-δ) δ) :=
    (hdm.div_const 2).sub (((hm.mono hsub).mul hdk).div hden hden_ne)
  refine ⟨δ, hδ, hδ_le, α, contDiffOn_lieEquiv_symm hα₁ hα₂, fun s hs g ↦ ?_⟩
  suffices Aff2D.lieEquiv ((𝒟.atTime s).twistedRep g (α s) - α s) =
      Aff2D.lieEquiv (𝒟.infinitesimalCocycleFun s g) from Aff2D.lieEquiv.injective this
  have hDs : 𝒟.atTime s = aff2DGamma2 (k s) (m s) := SmoothCrossedHom.ext fun x ↦ h𝒟 s (hsub hs) x
  rw [hDs, coboundary_gamma2 (k s) (m s) (α₁ s) (α₂ s) g,
    infinitesimalCocycle_gamma2 hk hm h𝒟 (hsub hs) g]
  have hks := hk_ne s hs
  congr 1; dsimp only [α₁, α₂]; field_simp; ring

/-- If a deformation `𝒟` stays in `Γ₂` on `(-ε, ε)` with `k(0) = μ ≠ -1` and `m(0) = lam`, then
`𝒟` is trivial via
`τ(s) = [[√((k(s)+1)/(μ+1)), (-m(s)(μ+1) + λ(k(s)+1)) / (2(μ+1)√((k(s)+1)/(μ+1)))],
         [0, √((μ+1)/(k(s)+1))]]`. -/
theorem gamma2_isTrivial_of_ne_neg_one
    {μ lam : ℝ} (hμ : μ ≠ -1) {𝒟 : CrossedHomDeformation (aff2DGamma2 μ lam)}
    {ε : ℝ} (hε : 0 < ε) {k m : ℝ → ℝ}
    (hk : ContDiffOn ℝ ∞ k (Set.Ioo (-ε) ε)) (hm : ContDiffOn ℝ ∞ m (Set.Ioo (-ε) ε))
    (hk0 : k 0 = μ) (hm0 : m 0 = lam)
    (h𝒟 : ∀ s ∈ Set.Ioo (-ε) ε, ∀ g : Aff2D, 𝒟 (g, s) = aff2DGamma2 (k s) (m s) g) :
    𝒟.IsTrivial := by
  have hμ1 : μ + 1 ≠ 0 := fun h ↦ hμ (by linarith)
  let u : ℝ → ℝ := fun s ↦ (k s + 1) / (μ + 1)
  have hu_cont : ContinuousAt u 0 :=
    (((hk.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε, hε⟩)).continuousAt).add
      continuousAt_const).div_const (μ + 1)
  have hu0 : (0 : ℝ) < u 0 := by dsimp only [u]; rw [hk0, div_self hμ1]; exact zero_lt_one
  obtain ⟨δ, hδ, hδ_le, hsub, hpos⟩ :=
    exists_Ioo_subset_of_continuousAt hε hu_cont (isOpen_lt continuous_const continuous_id') hu0
  let τ₁ : ℝ → ℝ := fun s ↦ Real.sqrt (u s)
  let τ₂ : ℝ → ℝ := fun s ↦ (-m s * (μ + 1) + lam * (k s + 1)) / (2 * (μ + 1) * τ₁ s)
  let τ : ℝ → Aff2D := fun s ↦
    if h : 0 < u s then Aff2D.mk (τ₁ s) (Real.sqrt_pos.mpr h) (τ₂ s) else 1
  have hτ₁_sm : ContDiffOn ℝ ∞ τ₁ (Set.Ioo (-δ) δ) :=
    contDiffOn_sqrt_of_pos (((hk.mono hsub).add contDiffOn_const).div_const (μ + 1)) hpos
  have hτ₂_sm : ContDiffOn ℝ ∞ τ₂ (Set.Ioo (-δ) δ) :=
    (((hm.mono hsub).neg.mul contDiffOn_const).add
      (contDiffOn_const.mul ((hk.mono hsub).add contDiffOn_const))).div
      (contDiffOn_const.mul hτ₁_sm) fun s hs ↦
        mul_ne_zero (mul_ne_zero two_ne_zero hμ1) (Real.sqrt_pos.mpr (hpos s hs)).ne'
  have hτ_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ τ (Set.Ioo (-δ) δ) :=
    contMDiffOn_aff2D_of_coords hτ₁_sm hτ₂_sm
      (fun s hs ↦ Real.sqrt_pos.mpr (hpos s hs)) (fun s hs ↦ by simp [τ, hpos s hs])
  have hτ0 : τ 0 = 1 := by
    apply Aff2D.ext_coords
    · simp [τ, τ₁, u, hk0, div_self hμ1]
    · simp only [τ, hu0, ↓reduceDIte, Aff2D.offDiag_mk, Aff2D.offDiag_one, τ₂, hk0, hm0]
      rw [show -lam * (μ + 1) + lam * (μ + 1) = 0 by ring, zero_div]
  refine ⟨δ, hδ, τ, hτ_sm, hτ0, fun g s hs ↦ ?_⟩
  dsimp only [CrossedHomDeformation.const_apply]
  rw [h𝒟 s (hsub hs) g, SmoothAutHom.conj_apply]
  have hassoc : τ s * aff2DGamma2 μ lam g * (g * (τ s)⁻¹ * g⁻¹) =
      τ s * aff2DGamma2 μ lam g * g * (τ s)⁻¹ * g⁻¹ := by simp [mul_assoc]
  rw [hassoc, aff2DGamma2_conjAction]
  have hτd : (τ s).diag = τ₁ s := by simp [τ, hpos s hs]
  have hτo : (τ s).offDiag = τ₂ s := by simp [τ, hpos s hs]
  have hsq : (τ₁ s) ^ 2 = (k s + 1) / (μ + 1) := Real.sq_sqrt (hpos s hs).le
  have hτ₁_ne : τ₁ s ≠ 0 := (Real.sqrt_pos.mpr (hpos s hs)).ne'
  have hp1 : (τ s).diag ^ 2 * (μ + 1) - 1 = k s := by
    rw [hτd, hsq, div_mul_cancel₀ _ hμ1, add_sub_cancel_right]
  have hp2 : (τ s).diag ^ 2 * lam - 2 * (τ s).diag * (τ s).offDiag = m s := by
    rw [hτd, hτo]; dsimp only [τ₂]; field_simp; rw [hsq]; field_simp; ring
  rw [hp1, hp2]

/-- When `μ < -1` and `k < -1`, rewriting the denominator factor `(μ + 1) * √((k + 1) / (μ + 1))`
as the principal square root `√((μ + 1) * (k + 1))` negates the off-diagonal entry of `τ(s)`. -/
theorem gamma2_source_tau_offDiag_eq_neg_of_lt_neg_one
    {μ lam k m : ℝ} (hμ : μ < -1) (hk : k < -1) :
    (-m * (μ + 1) + lam * (k + 1)) / (2 * Real.sqrt ((μ + 1) * (k + 1))) =
      -((-m * (μ + 1) + lam * (k + 1)) /
        (2 * (μ + 1) * Real.sqrt ((k + 1) / (μ + 1)))) := by
  have hμ1 : μ + 1 < 0 := by linarith
  have hk1 : k + 1 < 0 := by linarith
  have hdiv : 0 ≤ (k + 1) / (μ + 1) := div_nonneg_of_nonpos hk1.le hμ1.le
  have hprod : (μ + 1) * (k + 1) = ((k + 1) / (μ + 1)) * (-(μ + 1)) ^ 2 := by
    have hne : μ + 1 ≠ 0 := hμ1.ne
    field_simp
  have hsqrt : Real.sqrt ((μ + 1) * (k + 1)) = -(μ + 1) * Real.sqrt ((k + 1) / (μ + 1)) := by
    rw [hprod, Real.sqrt_mul hdiv, Real.sqrt_sq (by linarith), mul_comm]
  rw [hsqrt, show 2 * (-(μ + 1) * Real.sqrt ((k + 1) / (μ + 1))) =
    -(2 * (μ + 1) * Real.sqrt ((k + 1) / (μ + 1))) by ring, div_neg]

/-- **Rigidity of `aff2DGamma2 μ lam` for `μ ≠ -1`.** -/
theorem isRigid_aff2DGamma2_of_ne_neg_one {μ lam : ℝ} (hμ : μ ≠ -1) :
    IsRigid (aff2DGamma2 μ lam) := fun 𝒟 ↦ by
  obtain ⟨ε, hε, k, m, hk, hm, hk0, hm0, h𝒟⟩ :=
    aff2D_family_stays_in_gamma2_of_ne_neg_one 𝒟.contMDiff
      (fun s ↦ isSmoothCrossedHom_toFun (𝒟.atTime s)) hμ 𝒟.map_zero
  exact gamma2_isTrivial_of_ne_neg_one hμ hε hk hm hk0 hm0 h𝒟

/-- No smooth `1`-coboundary primitive exists near `0` for a deformation staying in `Γ₂` at
`μ = -1` whose parameter `k` has a nonzero `n`-th derivative at `0` for some `n ≥ 1`. -/
theorem gamma2_not_exists_smooth_primitive_of_neg_one_not_flat
    {lam : ℝ} {𝒟 : CrossedHomDeformation (aff2DGamma2 (-1) lam)} {ε : ℝ}
    {k m : ℝ → ℝ} (hk : ContDiffOn ℝ ∞ k (Set.Ioo (-ε) ε))
    (hm : ContDiffOn ℝ ∞ m (Set.Ioo (-ε) ε)) (hk0 : k 0 = -1)
    (h𝒟 : ∀ s ∈ Set.Ioo (-ε) ε, ∀ g : Aff2D, 𝒟 (g, s) = aff2DGamma2 (k s) (m s) g)
    (hflat : ∃ n : ℕ, 1 ≤ n ∧
      (∀ j : ℕ, 1 ≤ j → j < n → iteratedDeriv j k 0 = 0) ∧ iteratedDeriv n k 0 ≠ 0) :
    ¬ ∃ δ > 0, δ ≤ ε ∧ ∃ α : ℝ → LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ) Aff2D,
      ContDiffOn ℝ ∞ α (Set.Ioo (-δ) δ) ∧
      ∀ s ∈ Set.Ioo (-δ) δ, ∀ g : Aff2D,
        (𝒟.atTime s).twistedRep g (α s) - α s = 𝒟.infinitesimalCocycleFun s g := by
  rintro ⟨δ, hδ, hδ_le, α, hα, hsol⟩
  rcases hflat with ⟨n, hn1, _, hn_ne⟩
  have hsub : Set.Ioo (-δ) δ ⊆ Set.Ioo (-ε) ε := Ioo_subset_Ioo (neg_le_neg hδ_le) hδ_le
  let eIso := (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
    (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D)).toContinuousLinearEquiv
  let α₁ : ℝ → ℝ := fun s ↦ (eIso (α s)).1
  have hα₁_cont : ContinuousOn α₁ (Set.Ioo (-δ) δ) :=
    (continuous_fst.comp eIso.continuous).comp_continuousOn hα.continuousOn
  let g₁ : Aff2D := Aff2D.mk 1 zero_lt_one 1
  have hode : ∀ s ∈ Set.Ioo (-δ) δ, deriv (fun u ↦ k u + 1) s + (2 * α₁ s) * (k s + 1) = 0 := by
    intro s hs
    have hDs : 𝒟.atTime s = aff2DGamma2 (k s) (m s) := SmoothCrossedHom.ext fun x ↦ h𝒟 s (hsub hs) x
    have hαs : α s = Aff2D.lieEquiv.symm (α₁ s • e1 + (eIso (α s)).2 • e2) :=
      eIso.injective ((Prod.ext rfl rfl).trans
        (Aff2D.modelSpaceEquiv_lieEquiv_symm (α₁ s) (eIso (α s)).2).symm)
    have heq := congrArg (fun u ↦ (Aff2DLie.coordEquiv.symm (Aff2D.lieEquiv u)).2)
      (hsol s hs g₁)
    rw [hDs, hαs, coboundary_gamma2, infinitesimalCocycle_gamma2 hk hm h𝒟 (hsub hs) g₁] at heq
    simp only [g₁, Aff2D.diag_mk, Aff2D.offDiag_mk, one_pow, sub_self, mul_zero, add_zero,
      mul_one, Aff2DLie.coordEquiv_symm_apply, SetLike.val_smul, Matrix.smul_apply,
      Aff2DLie.e2_val_01, smul_eq_mul] at heq
    rw [deriv_add_const]; linarith
  have hk1_zero := eq_zero_on_Ioo_of_deriv_add_mul_eq_zero hδ
    (((hk.mono hsub).add contDiffOn_const).differentiableOn (by simp))
    (continuousOn_const.mul hα₁_cont) (by linarith [hk0]) hode
  have hev : k =ᶠ[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (-1 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩] with s hs
    linarith [hk1_zero s hs]
  exact hn_ne ((hev.iteratedDeriv n).eq_of_nhds.trans (iteratedDeriv_const_of_pos (-1) hn1 0))

/-- Any deformation staying in `Γ₂` at `μ = -1` whose parameter `k` has a nonzero `n`-th
derivative at `0` for some `n ≥ 1` fails to be pointwise trivial. -/
theorem gamma2_not_isPointwiseTrivial_of_neg_one_not_flat
    {lam : ℝ} {𝒟 : CrossedHomDeformation (aff2DGamma2 (-1) lam)} {ε : ℝ} (hε : 0 < ε)
    {k m : ℝ → ℝ} (h𝒟 : ∀ s ∈ Set.Ioo (-ε) ε, ∀ g : Aff2D, 𝒟 (g, s) = aff2DGamma2 (k s) (m s) g)
    (hflat : ∃ n : ℕ, 1 ≤ n ∧
      (∀ j : ℕ, 1 ≤ j → j < n → iteratedDeriv j k 0 = 0) ∧ iteratedDeriv n k 0 ≠ 0) :
    ¬ 𝒟.IsPointwiseTrivial := by
  intro hpt
  rcases hflat with ⟨n, hn1, _, hn_ne⟩
  let g₁ : Aff2D := Aff2D.mk 1 zero_lt_one 1
  obtain ⟨δ, hδ, _, τ, hconj⟩ := exists_local_conj_of_isPointwiseTrivial hpt g₁ hε
  have hev : k =ᶠ[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (-1 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩] with s hs
    obtain ⟨hs_ε, heq⟩ := hconj s hs
    rw [h𝒟 s hs_ε g₁, aff2DGamma2_conjAction] at heq
    have hoff := congrArg Aff2D.offDiag heq
    simp only [g₁, aff2DGamma2_offDiag, Aff2D.diag_mk, Aff2D.offDiag_mk] at hoff
    linarith
  exact hn_ne ((hev.iteratedDeriv n).eq_of_nhds.trans (iteratedDeriv_const_of_pos (-1) hn1 0))

/-- Any deformation staying in `Γ₂` at `μ = -1` whose parameter `k` has a nonzero `n`-th
derivative at `0` for some `n ≥ 1` is nontrivial. -/
theorem gamma2_not_isTrivial_of_neg_one_not_flat
    {lam : ℝ} {𝒟 : CrossedHomDeformation (aff2DGamma2 (-1) lam)} {ε : ℝ} (hε : 0 < ε)
    {k m : ℝ → ℝ} (h𝒟 : ∀ s ∈ Set.Ioo (-ε) ε, ∀ g : Aff2D, 𝒟 (g, s) = aff2DGamma2 (k s) (m s) g)
    (hflat : ∃ n : ℕ, 1 ≤ n ∧
      (∀ j : ℕ, 1 ≤ j → j < n → iteratedDeriv j k 0 = 0) ∧ iteratedDeriv n k 0 ≠ 0) :
    ¬ 𝒟.IsTrivial :=
  fun h ↦ gamma2_not_isPointwiseTrivial_of_neg_one_not_flat hε h𝒟 hflat h.isPointwiseTrivial

/-- Smooth global deformation `(g, s) ↦ aff2DGamma2 (k s) (m s) g` inside `Γ₂`. -/
@[expose] def aff2DGamma2Deformation {μ lam : ℝ} (k m : ℝ → ℝ)
    (hk : ContDiff ℝ ∞ k) (hm : ContDiff ℝ ∞ m) (hk0 : k 0 = μ) (hm0 : m 0 = lam) :
    CrossedHomDeformation (aff2DGamma2 μ lam) where
  toFun p := aff2DGamma2 (k p.2) (m p.2) p.1
  contMDiff_toFun := by
    let Φ : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun p ↦
      (0, k p.2 * Real.exp p.1.1 * p.1.2 + (m p.2 / 2) * (Real.exp p.1.1 ^ 2 - 1))
    have hΦ : ContDiff ℝ ∞ Φ := by
      have hx : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 := contDiff_fst.comp contDiff_fst
      have hy : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ ↦ p.1.2 := contDiff_snd.comp contDiff_fst
      have hs : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ ↦ p.2 := contDiff_snd
      exact contDiff_const.prodMk
        ((((hk.comp hs).mul hx.exp).mul hy).add
          (((hm.comp hs).div_const 2).mul ((hx.exp.pow 2).sub contDiff_const)))
    have hpair : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞
        (fun p : Aff2D × ℝ ↦ (Aff2D.toCoordDiffeomorph p.1, p.2)) :=
      (Aff2D.toCoordDiffeomorph.contMDiff.comp contMDiff_fst).prodMk_space contMDiff_snd
    refine (Aff2D.toCoordDiffeomorph.symm.contMDiff.comp (hΦ.contMDiff.comp hpair)).congr
      fun ⟨g, s⟩ ↦ ?_
    apply Aff2D.ext_coords <;> simp [Φ, Real.exp_log g.diag_pos]
  map_zero' g := by rw [hk0, hm0]
  isCrossedHom' s a b := (aff2DGamma2 (k s) (m s)).map_mul a b

@[simp, grind =]
theorem aff2DGamma2Deformation_apply {μ lam : ℝ} (k m : ℝ → ℝ)
    (hk : ContDiff ℝ ∞ k) (hm : ContDiff ℝ ∞ m) (hk0 : k 0 = μ) (hm0 : m 0 = lam)
    (g : Aff2D) (s : ℝ) :
    aff2DGamma2Deformation k m hk hm hk0 hm0 (g, s) = aff2DGamma2 (k s) (m s) g := rfl

/-- Non-weak-rigidity on the `μ = -1` slice of `Γ₂` for every `lam : ℝ`. -/
theorem not_isWeaklyRigid_aff2DGamma2_neg_one (lam : ℝ) :
    ¬ IsWeaklyRigid (aff2DGamma2 (-1) lam) := by
  intro hwr
  let 𝒟 := aff2DGamma2Deformation (μ := -1) (lam := lam) (fun s ↦ -1 + s) (fun _ ↦ lam)
    (contDiff_const.add contDiff_id) contDiff_const (by ring) rfl
  refine gamma2_not_isPointwiseTrivial_of_neg_one_not_flat (𝒟 := 𝒟) zero_lt_one
    (k := fun s ↦ -1 + s) (m := fun _ ↦ lam) (fun _ _ _ ↦ rfl) ⟨1, le_rfl, ?_, by simp⟩ (hwr 𝒟)
  intro j hj1 hjn; omega

/-- Non-rigidity on the `μ = -1` slice of `Γ₂` for every `lam : ℝ`. -/
theorem not_isRigid_aff2DGamma2_neg_one (lam : ℝ) : ¬ IsRigid (aff2DGamma2 (-1) lam) :=
  fun hr ↦ not_isWeaklyRigid_aff2DGamma2_neg_one lam hr.isWeaklyRigid

/-- Smooth deformation of `aff2DGamma2 (-1) lam` in `Γ₂` with flat parameter
`k = flatNegOneFunc` and constant `m = lam`. -/
@[expose] def flatGamma2NontrivialDeformation (lam : ℝ) :
    CrossedHomDeformation (aff2DGamma2 (-1) lam) :=
  aff2DGamma2Deformation flatNegOneFunc (fun _ ↦ lam)
    contDiff_flatNegOneFunc contDiff_const flatNegOneFunc_zero rfl

@[simp, grind =]
theorem flatGamma2NontrivialDeformation_apply (lam : ℝ) (g : Aff2D) (s : ℝ) :
    flatGamma2NontrivialDeformation lam (g, s) = aff2DGamma2 (flatNegOneFunc s) lam g := rfl

/-- `flatGamma2NontrivialDeformation lam` is not pointwise trivial, despite `flatNegOneFunc` being
flat at `0`. -/
theorem not_isPointwiseTrivial_flatGamma2NontrivialDeformation (lam : ℝ) :
    ¬ (flatGamma2NontrivialDeformation lam).IsPointwiseTrivial := by
  intro hpt
  let g₁ : Aff2D := Aff2D.mk 1 zero_lt_one 1
  obtain ⟨δ, hδ, _, τ, hconj⟩ := exists_local_conj_of_isPointwiseTrivial hpt g₁ zero_lt_one
  have heq := (hconj (δ / 2) ⟨by linarith, half_lt_self hδ⟩).2
  rw [flatGamma2NontrivialDeformation_apply, aff2DGamma2_conjAction] at heq
  have hoff := congrArg Aff2D.offDiag heq
  simp only [g₁, aff2DGamma2_offDiag, Aff2D.diag_mk, Aff2D.offDiag_mk] at hoff
  exact flatNegOneFunc_ne_neg_one (half_pos hδ).ne' (by linarith)

/-- `flatGamma2NontrivialDeformation lam` is nontrivial. -/
theorem not_isTrivial_flatGamma2NontrivialDeformation (lam : ℝ) :
    ¬ (flatGamma2NontrivialDeformation lam).IsTrivial :=
  fun h ↦ not_isPointwiseTrivial_flatGamma2NontrivialDeformation lam h.isPointwiseTrivial

/-- For `s ≠ 0`, the coboundary ODE `2 * (flatNegOneFunc s + 1) * α₁(s) = -deriv flatNegOneFunc s`
forces `α₁(s) = -1 / s ^ 3`. -/
theorem flatGamma2_ode_sol_eq_neg_inv_cube {α₁ : ℝ → ℝ} {s : ℝ} (hs : s ≠ 0)
    (hode : 2 * (flatNegOneFunc s + 1) * α₁ s = -deriv flatNegOneFunc s) :
    α₁ s = -1 / s ^ 3 := by
  rw [deriv_flatNegOneFunc_of_ne_zero hs] at hode
  have hfk : flatNegOneFunc s + 1 = Real.exp (-1 / s ^ 2) := by
    change (if s = 0 then -1 else -1 + Real.exp (-1 / s ^ 2)) + 1 = _
    rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]; ring
  rw [hfk] at hode
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (Real.exp_pos (-1 / s ^ 2)).ne')
  calc 2 * Real.exp (-1 / s ^ 2) * α₁ s
      = -(2 / s ^ 3 * Real.exp (-1 / s ^ 2)) := hode
    _ = 2 * Real.exp (-1 / s ^ 2) * (-1 / s ^ 3) := by ring

/-- For every `δ > 0`, no continuous function `α₁` on `(-δ, δ)` satisfies
`2 * (flatNegOneFunc s + 1) * α₁ s = -deriv flatNegOneFunc s` on `(-δ, δ)`. -/
theorem flatGamma2_not_exists_continuous_ode_sol {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ α₁ : ℝ → ℝ, ContinuousOn α₁ (Set.Ioo (-δ) δ) ∧
      ∀ s ∈ Set.Ioo (-δ) δ, 2 * (flatNegOneFunc s + 1) * α₁ s = -deriv flatNegOneFunc s := by
  rintro ⟨α₁, hα₁, hode⟩
  have hzero := eq_zero_on_Ioo_of_deriv_add_mul_eq_zero (F := fun s ↦ flatNegOneFunc s + 1)
    (κ := fun s ↦ 2 * α₁ s) hδ
    ((contDiff_flatNegOneFunc.contDiffOn.add contDiffOn_const).differentiableOn (by simp))
    (continuousOn_const.mul hα₁) (by simp)
    (fun s hs ↦ by rw [deriv_add_const]; linarith [hode s hs])
  exact flatNegOneFunc_ne_neg_one (half_pos hδ).ne'
    (by linarith [hzero (δ / 2) ⟨by linarith, half_lt_self hδ⟩])

/-- Smooth deformation of `aff2DGamma2 (-1) lam` in `Γ₂` with constant `k = -1` and smooth
parameter `m` satisfying `m 0 = lam`. -/
@[expose] def flatGamma2TrivialDeformation (lam : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ ∞ m)
    (hm0 : m 0 = lam) : CrossedHomDeformation (aff2DGamma2 (-1) lam) :=
  aff2DGamma2Deformation (fun _ ↦ -1) m contDiff_const hm rfl hm0

@[simp, grind =]
theorem flatGamma2TrivialDeformation_apply (lam : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ ∞ m)
    (hm0 : m 0 = lam) (g : Aff2D) (s : ℝ) :
    flatGamma2TrivialDeformation lam m hm hm0 (g, s) = aff2DGamma2 (-1) (m s) g := rfl

/-- `flatGamma2TrivialDeformation lam m hm hm0` is globally trivial on `ℝ` via
`τ(s) = [[1, (lam - m(s)) / 2], [0, 1]]`. -/
theorem isTrivialOnUniv_flatGamma2TrivialDeformation (lam : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ ∞ m)
    (hm0 : m 0 = lam) :
    (flatGamma2TrivialDeformation lam m hm hm0).IsTrivialOnUniv := by
  let τ : ℝ → Aff2D := fun s ↦ Aff2D.mk 1 zero_lt_one ((lam - m s) / 2)
  have hτ_sm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ τ := by
    have hcoord : ContDiff ℝ ∞ (fun s : ℝ ↦ ((0 : ℝ), (lam - m s) / 2)) :=
      contDiff_const.prodMk ((contDiff_const.sub hm).div_const 2)
    refine (Aff2D.toCoordDiffeomorph.symm.contMDiff.comp hcoord.contMDiff).congr fun s ↦ ?_
    apply Aff2D.ext_coords <;> simp [τ]
  have hτ0 : τ 0 = 1 := by apply Aff2D.ext_coords <;> simp [τ, hm0]
  refine ⟨τ, hτ_sm, hτ0, fun g s ↦ ?_⟩
  rw [flatGamma2TrivialDeformation_apply, SmoothAutHom.conj_apply]
  have hassoc : τ s * aff2DGamma2 (-1) lam g * (g * (τ s)⁻¹ * g⁻¹) =
      τ s * aff2DGamma2 (-1) lam g * g * (τ s)⁻¹ * g⁻¹ := by simp [mul_assoc]
  rw [hassoc, aff2DGamma2_conjAction]
  have hp1 : (τ s).diag ^ 2 * (-1 + 1) - 1 = -1 := by simp [τ]
  have hp2 : (τ s).diag ^ 2 * lam - 2 * (τ s).diag * (τ s).offDiag = m s := by
    simp only [τ, Aff2D.diag_mk, Aff2D.offDiag_mk]; ring
  rw [hp1, hp2]

/-- `flatGamma2TrivialDeformation lam m hm hm0` is trivial. -/
theorem isTrivial_flatGamma2TrivialDeformation (lam : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ ∞ m)
    (hm0 : m 0 = lam) :
    (flatGamma2TrivialDeformation lam m hm hm0).IsTrivial :=
  (isTrivialOnUniv_flatGamma2TrivialDeformation lam m hm hm0).isTrivial

/-! ### 5. Case 3 (`Theorem \ref{def2}`) and Erratum 3 on `Γ₃` -/

/-- Infinitesimal `1`-cocycle of a deformation staying in `Γ₃` with smooth parameters `g(s), h(s)`
(`g(s) ≠ 0, -1`). -/
theorem infinitesimalCocycle_gamma3
    {p q : ℝ} {hp0 : p ≠ 0} {hp1 : p ≠ -1}
    {𝒟 : CrossedHomDeformation (aff2DGamma3 p q hp0 hp1)} {ε : ℝ} {g h : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Set.Ioo (-ε) ε)) (hh : ContDiffOn ℝ ∞ h (Set.Ioo (-ε) ε))
    (hne : ∀ s ∈ Set.Ioo (-ε) ε, g s ≠ 0 ∧ g s ≠ -1)
    (h𝒟 : ∀ s ∈ Set.Ioo (-ε) ε, ∀ (hg0 : g s ≠ 0) (hg1 : g s ≠ -1) (x : Aff2D),
      𝒟 (x, s) = aff2DGamma3 (g s) (h s) hg0 hg1 x)
    {s : ℝ} (hs : s ∈ Set.Ioo (-ε) ε) (x : Aff2D) :
    Aff2D.lieEquiv (𝒟.infinitesimalCocycleFun s x) =
      (deriv g s * Real.log x.diag) • e1 +
        (h s * deriv g s * Real.log x.diag / (g s + 1) +
          deriv h s * (x.diag ^ (2 + 2 * g s) - 1) / (2 * g s + 2) -
          2 * h s * deriv g s * (x.diag ^ (2 + 2 * g s) - 1) / (2 * g s + 2) ^ 2) • e2 := by
  let a : ℝ := x.diag
  let b : ℝ := x.offDiag
  have ha_pos : 0 < a := x.diag_pos
  have hg_d : HasDerivAt g (deriv g s) s :=
    ((hg.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have hh_d : HasDerivAt h (deriv h s) s :=
    ((hh.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have hrpow_d (c : ℝ) : HasDerivAt (fun t ↦ a ^ (c + g t))
      (a ^ (c + g s) * (deriv g s * Real.log a)) s := by
    rw [show (fun t ↦ a ^ (c + g t)) = fun t ↦ Real.exp ((c + g t) * Real.log a) from
      funext fun t ↦ by rw [Real.rpow_def_of_pos ha_pos, mul_comm]]
    refine (((hg_d.const_add c).mul_const (Real.log a)).exp).congr_deriv ?_
    rw [Real.rpow_def_of_pos ha_pos, mul_comm (Real.log a)]
  have hrpow_neg_d : HasDerivAt (fun t ↦ a ^ (-g t))
      (-(a ^ (-g s) * (deriv g s * Real.log a))) s := by
    rw [show (fun t ↦ a ^ (-g t)) = fun t ↦ Real.exp ((-g t) * Real.log a) from
      funext fun t ↦ by rw [Real.rpow_def_of_pos ha_pos, mul_comm]]
    refine ((hg_d.neg.mul_const (Real.log a)).exp).congr_deriv ?_
    dsimp only [Pi.neg_apply]
    rw [Real.rpow_def_of_pos ha_pos, mul_comm (Real.log a)]; ring
  have hev_diag : (fun t ↦ (𝒟 (x, t)).diag) =ᶠ[𝓝 s] fun t ↦ a ^ (0 + g t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    rw [h𝒟 t ht (hne t ht).1 (hne t ht).2 x, aff2DGamma3_diag, zero_add]
  have hev_off : (fun t ↦ (𝒟 (x, t)).offDiag) =ᶠ[𝓝 s]
      fun t ↦ h t * (a ^ (2 + g t) - a ^ (-g t)) / (2 * (g t + 1)) - b * a ^ (1 + g t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    rw [h𝒟 t ht (hne t ht).1 (hne t ht).2 x, aff2DGamma3_offDiag]
  have hg1_ne : g s + 1 ≠ 0 := fun h0 ↦ (hne s hs).2 (by linarith)
  have hden_ne : 2 * (g s + 1) ≠ 0 := mul_ne_zero two_ne_zero hg1_ne
  have hnum_d := hh_d.mul ((hrpow_d 2).sub hrpow_neg_d)
  have hden_d : HasDerivAt (fun t ↦ 2 * (g t + 1)) (2 * deriv g s) s :=
    (hg_d.add_const 1).const_mul 2
  have hoff_d := (hnum_d.div hden_d hden_ne).sub ((hrpow_d 1).const_mul b)
  have hoff_deriv : deriv (fun t ↦ h t * (a ^ (2 + g t) - a ^ (-g t)) / (2 * (g t + 1)) -
      b * a ^ (1 + g t)) s =
      ((deriv h s * (a ^ (2 + g s) - a ^ (-g s)) +
          h s * (a ^ (2 + g s) * (deriv g s * Real.log a) -
            -(a ^ (-g s) * (deriv g s * Real.log a)))) * (2 * (g s + 1)) -
        h s * (a ^ (2 + g s) - a ^ (-g s)) * (2 * deriv g s)) / (2 * (g s + 1)) ^ 2 -
        b * (a ^ (1 + g s) * (deriv g s * Real.log a)) := hoff_d.deriv
  have hdiag_s : (𝒟 (x, s)).diag = a ^ g s := by
    rw [h𝒟 s hs (hne s hs).1 (hne s hs).2 x, aff2DGamma3_diag]
  have hoff_s : (𝒟 (x, s)).offDiag =
      h s * (a ^ (2 + g s) - a ^ (-g s)) / (2 * (g s + 1)) - b * a ^ (1 + g s) := by
    rw [h𝒟 s hs (hne s hs).1 (hne s hs).2 x, aff2DGamma3_offDiag]
  rw [aff2D_infinitesimalCocycleFun_eq, hev_diag.deriv_eq, (hrpow_d 0).deriv, zero_add,
    hev_off.deriv_eq, hoff_deriv, hdiag_s, hoff_s]
  have hr_ne : a ^ g s ≠ 0 := (Real.rpow_pos_of_pos ha_pos (g s)).ne'
  have hp2 : a ^ (2 + g s) = a ^ g s * a ^ 2 := by
    rw [add_comm, Real.rpow_add ha_pos, Real.rpow_two]
  have hp1 : a ^ (1 + g s) = a ^ g s * a := by
    rw [add_comm, Real.rpow_add ha_pos, Real.rpow_one]
  have hpm : a ^ (-g s) = (a ^ g s)⁻¹ := Real.rpow_neg ha_pos.le (g s)
  have hp22 : a ^ (2 + 2 * g s) = (a ^ g s) ^ 2 * a ^ 2 := by
    rw [show (2 + 2 * g s : ℝ) = 2 * g s + 2 by ring, Real.rpow_add ha_pos, Real.rpow_two,
      mul_comm 2 (g s), Real.rpow_mul ha_pos.le, Real.rpow_two]
  refine congrArg₂ (fun c₁ c₂ : ℝ ↦ c₁ • e1 + c₂ • e2) ?_ ?_
  · dsimp only [a] at hr_ne ⊢; field_simp
  · dsimp only [a, b]
    rw [hp2, hp1, hpm, hp22, show 2 * g s + 2 = 2 * (g s + 1) by ring]
    field_simp; ring

private theorem gamma3_param_eq_const_of_deriv_eq_zero
    {p : ℝ} {ε δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ ε) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Set.Ioo (-ε) ε)) (hg0 : g 0 = p)
    (hderiv : ∀ s ∈ Set.Ioo (-δ) δ, deriv g s = 0) :
    ∀ s ∈ Set.Ioo (-δ) δ, g s = p := by
  have hsub : Set.Ioo (-δ) δ ⊆ Set.Ioo (-ε) ε := Ioo_subset_Ioo (neg_le_neg hδ_le) hδ_le
  have heq := isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    ((hg.mono hsub).differentiableOn (by simp))
    (fun s _ ↦ (hasDerivAt_const s p).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [hderiv s hs, deriv_const]) ⟨neg_lt_zero.mpr hδ, hδ⟩ hg0
  exact fun s hs ↦ heq hs

/-- Smooth local `1`-coboundary primitive on `(-δ, δ)` for a deformation in `Γ₃` whose parameter
`g` has vanishing derivative on `(-δ, δ)`. -/
theorem gamma3_exists_smooth_primitive_of_locally_const
    {p q : ℝ} {hp0 : p ≠ 0} {hp1 : p ≠ -1}
    {𝒟 : CrossedHomDeformation (aff2DGamma3 p q hp0 hp1)} {ε : ℝ} {g h : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Set.Ioo (-ε) ε)) (hh : ContDiffOn ℝ ∞ h (Set.Ioo (-ε) ε))
    (hg0 : g 0 = p)
    (hne : ∀ s ∈ Set.Ioo (-ε) ε, g s ≠ 0 ∧ g s ≠ -1)
    (h𝒟 : ∀ s ∈ Set.Ioo (-ε) ε, ∀ (hg0' : g s ≠ 0) (hg1' : g s ≠ -1) (x : Aff2D),
      𝒟 (x, s) = aff2DGamma3 (g s) (h s) hg0' hg1' x)
    {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ ε)
    (hderiv : ∀ s ∈ Set.Ioo (-δ) δ, deriv g s = 0) :
    ∃ κ : ℝ → LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ) Aff2D,
      ContDiffOn ℝ ∞ κ (Set.Ioo (-δ) δ) ∧
      ∀ s ∈ Set.Ioo (-δ) δ, ∀ x : Aff2D,
        (𝒟.atTime s).twistedRep x (κ s) - κ s = 𝒟.infinitesimalCocycleFun s x := by
  have hsub : Set.Ioo (-δ) δ ⊆ Set.Ioo (-ε) ε := Ioo_subset_Ioo (neg_le_neg hδ_le) hδ_le
  have hg_const := gamma3_param_eq_const_of_deriv_eq_zero hδ hδ_le hg hg0 hderiv
  let κ₂ : ℝ → ℝ := fun s ↦ deriv h s / (2 + 2 * p)
  let κ : ℝ → LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ) Aff2D :=
    fun s ↦ Aff2D.lieEquiv.symm ((0 : ℝ) • e1 + κ₂ s • e2)
  have hκ₂ : ContDiffOn ℝ ∞ κ₂ (Set.Ioo (-δ) δ) :=
    ((contDiffOn_deriv_of_isOpen isOpen_Ioo hh).mono hsub).div_const (2 + 2 * p)
  refine ⟨κ, contDiffOn_lieEquiv_symm contDiffOn_const hκ₂, fun s hs x ↦ ?_⟩
  suffices Aff2D.lieEquiv ((𝒟.atTime s).twistedRep x (κ s) - κ s) =
      Aff2D.lieEquiv (𝒟.infinitesimalCocycleFun s x) from Aff2D.lieEquiv.injective this
  have hgs : g s = p := hg_const s hs
  have hDs : 𝒟.atTime s = aff2DGamma3 p (h s) hp0 hp1 := by
    refine SmoothCrossedHom.ext fun y ↦ ?_
    rw [CrossedHomDeformation.atTime_apply, h𝒟 s (hsub hs) (hne s (hsub hs)).1 (hne s (hsub hs)).2]
    apply Aff2D.ext_coords <;> simp [hgs]
  rw [hDs, coboundary_gamma3 p (h s) hp0 hp1 0 (κ₂ s) x,
    infinitesimalCocycle_gamma3 hg hh hne h𝒟 (hsub hs) x, hderiv s hs, hgs]
  simp only [zero_mul, zero_smul, zero_add]
  congr 1; dsimp only [κ₂]; ring

/-- If `g'(s) = 0` on an open interval `(-δ, δ) ⊆ (-ε, ε)` around `0`, then the deformation `𝒟` in
`Γ₃` is trivial via `τ(s) = [[1, (q - h(s)) / (2(p + 1))], [0, 1]]`. -/
theorem gamma3_isTrivial_of_locally_const
    {p q : ℝ} {hp0 : p ≠ 0} {hp1 : p ≠ -1}
    {𝒟 : CrossedHomDeformation (aff2DGamma3 p q hp0 hp1)} {ε : ℝ} {g h : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Set.Ioo (-ε) ε)) (hh : ContDiffOn ℝ ∞ h (Set.Ioo (-ε) ε))
    (hg0 : g 0 = p) (hh0 : h 0 = q)
    (hne : ∀ s ∈ Set.Ioo (-ε) ε, g s ≠ 0 ∧ g s ≠ -1)
    (h𝒟 : ∀ s ∈ Set.Ioo (-ε) ε, ∀ (hg0' : g s ≠ 0) (hg1' : g s ≠ -1) (x : Aff2D),
      𝒟 (x, s) = aff2DGamma3 (g s) (h s) hg0' hg1' x)
    (hloc : ∃ δ > 0, δ ≤ ε ∧ ∀ s ∈ Set.Ioo (-δ) δ, deriv g s = 0) :
    𝒟.IsTrivial := by
  rcases hloc with ⟨δ, hδ, hδ_le, hderiv⟩
  have hp1' : p + 1 ≠ 0 := fun h0 ↦ hp1 (by linarith)
  have hsub : Set.Ioo (-δ) δ ⊆ Set.Ioo (-ε) ε := Ioo_subset_Ioo (neg_le_neg hδ_le) hδ_le
  have hg_const := gamma3_param_eq_const_of_deriv_eq_zero hδ hδ_le hg hg0 hderiv
  let τ₂ : ℝ → ℝ := fun s ↦ (q - h s) / (2 * (p + 1))
  let τ : ℝ → Aff2D := fun s ↦ Aff2D.mk 1 zero_lt_one (τ₂ s)
  have hτ_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ τ (Set.Ioo (-δ) δ) :=
    contMDiffOn_aff2D_of_coords (τ₁ := fun _ ↦ 1) (τ₂ := τ₂) contDiffOn_const
      ((contDiffOn_const.sub (hh.mono hsub)).div_const (2 * (p + 1)))
      (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ ⟨rfl, rfl⟩)
  have hτ0 : τ 0 = 1 := by apply Aff2D.ext_coords <;> simp [τ, τ₂, hh0]
  refine ⟨δ, hδ, τ, hτ_sm, hτ0, fun x s hs ↦ ?_⟩
  dsimp only [CrossedHomDeformation.const_apply]
  rw [h𝒟 s (hsub hs) (hne s (hsub hs)).1 (hne s (hsub hs)).2 x, SmoothAutHom.conj_apply]
  have hassoc : τ s * aff2DGamma3 p q hp0 hp1 x * (x * (τ s)⁻¹ * x⁻¹) =
      τ s * aff2DGamma3 p q hp0 hp1 x * x * (τ s)⁻¹ * x⁻¹ := by simp [mul_assoc]
  rw [hassoc, aff2DGamma3_conjAction]
  have hp_off : (τ s).diag ^ 2 * q - 2 * (p + 1) * (τ s).diag * (τ s).offDiag = h s := by
    simp only [τ, τ₂, Aff2D.diag_mk, Aff2D.offDiag_mk]; field_simp; ring
  rw [hp_off]
  apply Aff2D.ext_coords <;> simp [hg_const s hs]

/-- No smooth `1`-coboundary primitive exists near `0` for a deformation staying in `Γ₃` whose
parameter `g` does not have vanishing derivative on any open interval around `0`. -/
theorem gamma3_not_exists_smooth_primitive_of_not_locally_const
    {p q : ℝ} {hp0 : p ≠ 0} {hp1 : p ≠ -1}
    {𝒟 : CrossedHomDeformation (aff2DGamma3 p q hp0 hp1)} {ε : ℝ} {g h : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Set.Ioo (-ε) ε)) (hh : ContDiffOn ℝ ∞ h (Set.Ioo (-ε) ε))
    (hne : ∀ s ∈ Set.Ioo (-ε) ε, g s ≠ 0 ∧ g s ≠ -1)
    (h𝒟 : ∀ s ∈ Set.Ioo (-ε) ε, ∀ (hg0' : g s ≠ 0) (hg1' : g s ≠ -1) (x : Aff2D),
      𝒟 (x, s) = aff2DGamma3 (g s) (h s) hg0' hg1' x)
    (hnot : ∀ δ > 0, δ ≤ ε → ∃ s ∈ Set.Ioo (-δ) δ, deriv g s ≠ 0) :
    ¬ ∃ δ > 0, δ ≤ ε ∧ ∃ κ : ℝ → LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ) Aff2D,
      ContDiffOn ℝ ∞ κ (Set.Ioo (-δ) δ) ∧
      ∀ s ∈ Set.Ioo (-δ) δ, ∀ x : Aff2D,
        (𝒟.atTime s).twistedRep x (κ s) - κ s = 𝒟.infinitesimalCocycleFun s x := by
  rintro ⟨δ, hδ, hδ_le, κ, _, hsol⟩
  have hsub : Set.Ioo (-δ) δ ⊆ Set.Ioo (-ε) ε := Ioo_subset_Ioo (neg_le_neg hδ_le) hδ_le
  obtain ⟨s, hs, hgs_ne⟩ := hnot δ hδ hδ_le
  let eIso := (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
    (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D)).toContinuousLinearEquiv
  have hκs : κ s = Aff2D.lieEquiv.symm ((eIso (κ s)).1 • e1 + (eIso (κ s)).2 • e2) :=
    eIso.injective ((Prod.ext rfl rfl).trans
      (Aff2D.modelSpaceEquiv_lieEquiv_symm (eIso (κ s)).1 (eIso (κ s)).2).symm)
  let x₀ : Aff2D := Aff2D.mk (Real.exp 1) (Real.exp_pos 1) 0
  have heq := congrArg (fun u ↦ (Aff2DLie.coordEquiv.symm (Aff2D.lieEquiv u)).1) (hsol s hs x₀)
  rw [hκs, aff2D_twistedCoboundary_eq, infinitesimalCocycle_gamma3 hg hh hne h𝒟 (hsub hs) x₀] at heq
  let hx : Aff2D := (𝒟.atTime s) x₀ * x₀
  have hL : (Aff2DLie.coordEquiv.symm
      (((hx.diag ^ 2 - 1) * (eIso (κ s)).2 -
        2 * hx.diag * hx.offDiag * (eIso (κ s)).1) • e2)).1 = 0 := by simp
  have hR : (Aff2DLie.coordEquiv.symm
      ((deriv g s * Real.log x₀.diag) • e1 +
        (h s * deriv g s * Real.log x₀.diag / (g s + 1) +
          deriv h s * (x₀.diag ^ (2 + 2 * g s) - 1) / (2 * g s + 2) -
          2 * h s * deriv g s * (x₀.diag ^ (2 + 2 * g s) - 1) / (2 * g s + 2) ^ 2) • e2)).1 =
      deriv g s := by
    change (Aff2DLie.coordEquiv.symm (Aff2DLie.coordEquiv (deriv g s * Real.log x₀.diag, _))).1 = _
    rw [Aff2DLie.coordEquiv.symm_apply_apply]; simp [x₀]
  exact hgs_ne (hR.symm.trans (heq.symm.trans hL))

/-- Any deformation staying in `Γ₃` whose parameter `g` is not locally constant near `0` fails to
be pointwise trivial. -/
theorem gamma3_not_isPointwiseTrivial_of_not_locally_const
    {p q : ℝ} {hp0 : p ≠ 0} {hp1 : p ≠ -1}
    {𝒟 : CrossedHomDeformation (aff2DGamma3 p q hp0 hp1)} {ε : ℝ} (hε : 0 < ε) {g h : ℝ → ℝ}
    (hne : ∀ s ∈ Set.Ioo (-ε) ε, g s ≠ 0 ∧ g s ≠ -1)
    (h𝒟 : ∀ s ∈ Set.Ioo (-ε) ε, ∀ (hg0' : g s ≠ 0) (hg1' : g s ≠ -1) (x : Aff2D),
      𝒟 (x, s) = aff2DGamma3 (g s) (h s) hg0' hg1' x)
    (hnot : ∀ δ > 0, δ ≤ ε → ∃ s ∈ Set.Ioo (-δ) δ, deriv g s ≠ 0) :
    ¬ 𝒟.IsPointwiseTrivial := by
  intro hpt
  let x₀ : Aff2D := Aff2D.mk (Real.exp 1) (Real.exp_pos 1) 0
  obtain ⟨δ, hδ, hδ_le, τ, hconj⟩ := exists_local_conj_of_isPointwiseTrivial hpt x₀ hε
  have hg_eq : ∀ s ∈ Set.Ioo (-δ) δ, g s = p := by
    intro s hs
    obtain ⟨hs_ε, heq⟩ := hconj s hs
    rw [h𝒟 s hs_ε (hne s hs_ε).1 (hne s hs_ε).2 x₀, aff2DGamma3_conjAction] at heq
    have hdiag := congrArg (fun y : Aff2D ↦ Real.log y.diag) heq
    simpa only [x₀, aff2DGamma3_diag, Aff2D.diag_mk, ← Real.exp_mul, Real.log_exp,
      one_mul] using hdiag
  obtain ⟨s, hs, hgs_ne⟩ := hnot δ hδ hδ_le
  have hev : g =ᶠ[𝓝 s] fun _ : ℝ ↦ p :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht ↦ hg_eq t ht
  rw [hev.deriv_eq, deriv_const] at hgs_ne
  exact hgs_ne rfl

/-- Any deformation staying in `Γ₃` whose parameter `g` is not locally constant near `0` is
nontrivial. -/
theorem gamma3_not_isTrivial_of_not_locally_const
    {p q : ℝ} {hp0 : p ≠ 0} {hp1 : p ≠ -1}
    {𝒟 : CrossedHomDeformation (aff2DGamma3 p q hp0 hp1)} {ε : ℝ} (hε : 0 < ε) {g h : ℝ → ℝ}
    (hne : ∀ s ∈ Set.Ioo (-ε) ε, g s ≠ 0 ∧ g s ≠ -1)
    (h𝒟 : ∀ s ∈ Set.Ioo (-ε) ε, ∀ (hg0' : g s ≠ 0) (hg1' : g s ≠ -1) (x : Aff2D),
      𝒟 (x, s) = aff2DGamma3 (g s) (h s) hg0' hg1' x)
    (hnot : ∀ δ > 0, δ ≤ ε → ∃ s ∈ Set.Ioo (-δ) δ, deriv g s ≠ 0) :
    ¬ 𝒟.IsTrivial :=
  fun htr ↦ gamma3_not_isPointwiseTrivial_of_not_locally_const hε hne h𝒟 hnot htr.isPointwiseTrivial

/-- A deformation staying in `Γ₃` with smooth parameters `g, h` on `(-ε, ε)` is trivial if and only
if `deriv g` vanishes identically on some open interval `(-δ, δ) ⊆ (-ε, ε)` around `0`. -/
theorem gamma3_isTrivial_iff
    {p q : ℝ} {hp0 : p ≠ 0} {hp1 : p ≠ -1}
    {𝒟 : CrossedHomDeformation (aff2DGamma3 p q hp0 hp1)} {ε : ℝ} (hε : 0 < ε) {g h : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Set.Ioo (-ε) ε)) (hh : ContDiffOn ℝ ∞ h (Set.Ioo (-ε) ε))
    (hg0 : g 0 = p) (hh0 : h 0 = q)
    (hne : ∀ s ∈ Set.Ioo (-ε) ε, g s ≠ 0 ∧ g s ≠ -1)
    (h𝒟 : ∀ s ∈ Set.Ioo (-ε) ε, ∀ (hg0' : g s ≠ 0) (hg1' : g s ≠ -1) (x : Aff2D),
      𝒟 (x, s) = aff2DGamma3 (g s) (h s) hg0' hg1' x) :
    𝒟.IsTrivial ↔ ∃ δ > 0, δ ≤ ε ∧ ∀ s ∈ Set.Ioo (-δ) δ, deriv g s = 0 := by
  constructor
  · intro htr; by_contra! hnot
    exact gamma3_not_isTrivial_of_not_locally_const hε hne h𝒟 hnot htr
  · exact gamma3_isTrivial_of_locally_const hg hh hg0 hh0 hne h𝒟

/-- Smooth global deformation `(x, s) ↦ aff2DGamma3 (g s) (h s) _ _ x` inside `Γ₃`. -/
@[expose] def aff2DGamma3Deformation {p q : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ -1)
    (g h : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hg0 : g 0 = p) (hh0 : h 0 = q)
    (hne0 : ∀ s : ℝ, g s ≠ 0) (hne1 : ∀ s : ℝ, g s ≠ -1) :
    CrossedHomDeformation (aff2DGamma3 p q hp0 hp1) where
  toFun u := aff2DGamma3 (g u.2) (h u.2) (hne0 u.2) (hne1 u.2) u.1
  contMDiff_toFun := by
    let Φ : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun u ↦
      (g u.2 * u.1.1,
        h u.2 * (Real.exp ((2 + g u.2) * u.1.1) - Real.exp ((-g u.2) * u.1.1)) /
          (2 * (g u.2 + 1)) - u.1.2 * Real.exp ((1 + g u.2) * u.1.1))
    have hΦ : ContDiff ℝ ∞ Φ := by
      have hx : ContDiff ℝ ∞ fun u : (ℝ × ℝ) × ℝ ↦ u.1.1 := contDiff_fst.comp contDiff_fst
      have hy : ContDiff ℝ ∞ fun u : (ℝ × ℝ) × ℝ ↦ u.1.2 := contDiff_snd.comp contDiff_fst
      have hs : ContDiff ℝ ∞ fun u : (ℝ × ℝ) × ℝ ↦ u.2 := contDiff_snd
      have hgs := hg.comp hs
      have hhs := hh.comp hs
      have hden_ne : ∀ u : (ℝ × ℝ) × ℝ, 2 * (g u.2 + 1) ≠ 0 :=
        fun u h0 ↦ hne1 u.2 (by linarith)
      exact (hgs.mul hx).prodMk
        (((hhs.mul ((((contDiff_const.add hgs).mul hx).exp).sub
          ((hgs.neg.mul hx).exp))).div (contDiff_const.mul (hgs.add contDiff_const))
          hden_ne).sub (hy.mul (((contDiff_const.add hgs).mul hx).exp)))
    have hpair : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞
        (fun u : Aff2D × ℝ ↦ (Aff2D.toCoordDiffeomorph u.1, u.2)) :=
      (Aff2D.toCoordDiffeomorph.contMDiff.comp contMDiff_fst).prodMk_space contMDiff_snd
    refine (Aff2D.toCoordDiffeomorph.symm.contMDiff.comp (hΦ.contMDiff.comp hpair)).congr
      fun ⟨x, s⟩ ↦ ?_
    apply Aff2D.ext_coords
    · simp only [Function.comp_apply, Aff2D.toCoordDiffeomorph_apply,
        Aff2D.toCoordDiffeomorph_symm_apply, Aff2D.toCoord_apply, Aff2D.toCoord_symm_apply,
        Aff2D.diag_mk, aff2DGamma3_diag, Φ]
      rw [Real.rpow_def_of_pos x.diag_pos, mul_comm]
    · simp only [Function.comp_apply, Aff2D.toCoordDiffeomorph_apply,
        Aff2D.toCoordDiffeomorph_symm_apply, Aff2D.toCoord_apply, Aff2D.toCoord_symm_apply,
        Aff2D.offDiag_mk, aff2DGamma3_offDiag, Φ]
      rw [Real.rpow_def_of_pos x.diag_pos, Real.rpow_def_of_pos x.diag_pos,
        Real.rpow_def_of_pos x.diag_pos]
      ring_nf
  map_zero' x := by apply Aff2D.ext_coords <;> simp [hg0, hh0]
  isCrossedHom' s a b := (aff2DGamma3 (g s) (h s) (hne0 s) (hne1 s)).map_mul a b

@[simp, grind =]
theorem aff2DGamma3Deformation_apply {p q : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ -1)
    (g h : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hg0 : g 0 = p) (hh0 : h 0 = q)
    (hne0 : ∀ s : ℝ, g s ≠ 0) (hne1 : ∀ s : ℝ, g s ≠ -1) (x : Aff2D) (s : ℝ) :
    aff2DGamma3Deformation hp0 hp1 g h hg hh hg0 hh0 hne0 hne1 (x, s) =
      aff2DGamma3 (g s) (h s) (hne0 s) (hne1 s) x := rfl

/-- Smooth deformation of `aff2DGamma3 1 0` in `Γ₃` with parameters `g = erratum3Param` and `h = 0`,
satisfying `g'(s) = 0` on `(1/2, 1) ⊂ (-2, 2)` while `g'(0) = 1 ≠ 0`. -/
@[expose] def erratum3Deformation :
    CrossedHomDeformation (aff2DGamma3 1 0 one_ne_zero (by norm_num)) :=
  aff2DGamma3Deformation one_ne_zero (by norm_num) erratum3Param (fun _ ↦ 0)
    contDiff_erratum3Param contDiff_const erratum3Param_zero rfl
    erratum3Param_ne_zero erratum3Param_ne_neg_one

/-- `erratum3Deformation` is not pointwise trivial. -/
theorem not_isPointwiseTrivial_erratum3Deformation :
    ¬ erratum3Deformation.IsPointwiseTrivial :=
  gamma3_not_isPointwiseTrivial_of_not_locally_const (ε := 2) (by norm_num)
    (g := erratum3Param) (h := fun _ ↦ 0)
    (fun s _ ↦ ⟨erratum3Param_ne_zero s, erratum3Param_ne_neg_one s⟩)
    (fun _ _ _ _ _ ↦ rfl) (fun δ hδ _ ↦ ⟨0, ⟨neg_lt_zero.mpr hδ, hδ⟩, deriv_erratum3Param_zero_ne⟩)

/-- Although `deriv erratum3Param` vanishes on `(1 / 2, 1)`, `erratum3Deformation` is nontrivial. -/
theorem not_isTrivial_erratum3Deformation :
    (∀ s ∈ Set.Ioo (1 / 2 : ℝ) 1, deriv erratum3Param s = 0) ∧
      ¬ erratum3Deformation.IsTrivial :=
  ⟨deriv_erratum3Param_eq_zero_on,
    fun h ↦ not_isPointwiseTrivial_erratum3Deformation h.isPointwiseTrivial⟩

/-- Non-weak-rigidity of every crossed homomorphism `aff2DGamma3 p q hp0 hp1 ∈ Γ₃`. -/
theorem not_isWeaklyRigid_aff2DGamma3 {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ -1) (q : ℝ) :
    ¬ IsWeaklyRigid (aff2DGamma3 p q hp0 hp1) := by
  intro hwr
  have hp1' : p + 1 ≠ 0 := fun h ↦ hp1 (by linarith)
  let c : ℝ := min |p| |p + 1| / 2
  have hc_pos : 0 < c := half_pos (lt_min (abs_pos.mpr hp0) (abs_pos.mpr hp1'))
  let g : ℝ → ℝ := fun s ↦ p + c * s / (1 + s ^ 2)
  have hg_sm : ContDiff ℝ ∞ g :=
    contDiff_const.add ((contDiff_const.mul contDiff_id).div
      (contDiff_const.add (contDiff_id.pow 2)) fun s ↦ by positivity)
  have hg_bound : ∀ s : ℝ, |g s - p| ≤ c := by
    intro s
    have hden_pos : 0 < 1 + s ^ 2 := by positivity
    have hs_le : |s| ≤ 1 + s ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
    rw [show g s - p = c * s / (1 + s ^ 2) by ring, abs_div, abs_mul, abs_of_pos hc_pos,
      abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    exact mul_le_mul_of_nonneg_left hs_le hc_pos.le
  have hne0 : ∀ s : ℝ, g s ≠ 0 := by
    intro s hs0
    have hb := hg_bound s
    rw [hs0, zero_sub, abs_neg] at hb
    have hle' : min |p| |p + 1| ≤ |p| := min_le_left _ _
    have hp_pos : 0 < |p| := abs_pos.mpr hp0
    dsimp only [c] at hb; linarith
  have hne1 : ∀ s : ℝ, g s ≠ -1 := by
    intro s hs1
    have hb := hg_bound s
    rw [hs1, show (-1 - p : ℝ) = -(p + 1) by ring, abs_neg] at hb
    have hle' : min |p| |p + 1| ≤ |p + 1| := min_le_right _ _
    have hp1_pos : 0 < |p + 1| := abs_pos.mpr hp1'
    dsimp only [c] at hb; linarith
  have hg_deriv0 : deriv g 0 = c := by
    have hd_num : HasDerivAt (fun s : ℝ ↦ c * s) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
    have hd_den : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_add 1
    exact (((hd_num.div hd_den (by norm_num)).const_add p).deriv).trans (by norm_num)
  let 𝒟 := aff2DGamma3Deformation hp0 hp1 g (fun _ ↦ q) hg_sm contDiff_const
    (by simp [g]) rfl hne0 hne1
  exact gamma3_not_isPointwiseTrivial_of_not_locally_const (𝒟 := 𝒟) (ε := 1) zero_lt_one
    (g := g) (h := fun _ ↦ q) (fun s _ ↦ ⟨hne0 s, hne1 s⟩) (fun _ _ _ _ _ ↦ rfl)
    (fun δ hδ _ ↦ ⟨0, ⟨neg_lt_zero.mpr hδ, hδ⟩, hg_deriv0 ▸ hc_pos.ne'⟩) (hwr 𝒟)

/-- Non-rigidity of every crossed homomorphism `aff2DGamma3 p q hp0 hp1 ∈ Γ₃`. -/
theorem not_isRigid_aff2DGamma3 {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ -1) (q : ℝ) :
    ¬ IsRigid (aff2DGamma3 p q hp0 hp1) :=
  fun hr ↦ not_isWeaklyRigid_aff2DGamma3 hp0 hp1 q hr.isWeaklyRigid

/-! ### 6. Complete Rigidity Classification on `Aff2D` -/

/-- A smooth crossed homomorphism `D` on `Aff2D` with respect to the conjugation action is weakly
rigid if and only if `D = aff2DGamma2 μ lam` for some `μ, lam : ℝ` with `μ ≠ -1`. -/
theorem aff2D_isWeaklyRigid_iff
    (D : SmoothCrossedHom (SmoothAutHom.conj (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D))) :
    IsWeaklyRigid D ↔ ∃ μ lam : ℝ, μ ≠ -1 ∧ D = aff2DGamma2 μ lam := by
  constructor
  · intro hwr
    rcases aff2D_crossedHom_classify_params D with
      ⟨q, rfl⟩ | ⟨μ, lam, rfl⟩ | ⟨p, q, hp0, hp1, rfl⟩
    · exact absurd hwr (not_isWeaklyRigid_aff2DGamma1 q)
    · by_cases hμ : μ = -1
      · subst hμ; exact absurd hwr (not_isWeaklyRigid_aff2DGamma2_neg_one lam)
      · exact ⟨μ, lam, hμ, rfl⟩
    · exact absurd hwr (not_isWeaklyRigid_aff2DGamma3 hp0 hp1 q)
  · rintro ⟨μ, lam, hμ, rfl⟩
    exact (isRigid_aff2DGamma2_of_ne_neg_one hμ).isWeaklyRigid

/-- A smooth crossed homomorphism `D` on `Aff2D` with respect to the conjugation action is rigid if
and only if `D = aff2DGamma2 μ lam` for some `μ, lam : ℝ` with `μ ≠ -1`. -/
theorem aff2D_isRigid_iff
    (D : SmoothCrossedHom (SmoothAutHom.conj (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D))) :
    IsRigid D ↔ ∃ μ lam : ℝ, μ ≠ -1 ∧ D = aff2DGamma2 μ lam :=
  ⟨fun hr ↦ (aff2D_isWeaklyRigid_iff D).mp hr.isWeaklyRigid,
    fun ⟨_, _, hμ, hD⟩ ↦ hD ▸ isRigid_aff2DGamma2_of_ne_neg_one hμ⟩

end Papers.arxiv_2512_12973
