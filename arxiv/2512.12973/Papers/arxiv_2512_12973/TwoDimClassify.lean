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

public import PaperLib.Geometry.Lie.Cohomology.Semidirect
public import Papers.arxiv_2512_12973.TwoDimModel

import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Classification, Local Stratum Persistence, and Smooth Witnesses on `Aff2D`

This module completes the classification of smooth crossed homomorphisms on the two-dimensional
connected simply connected matrix Lie group `Aff2D` with respect to the conjugation action,
establishes smooth parameter extraction and local stratum persistence for smooth families in the
non-degenerate strata (`Γ₂` with `μ ≠ -1`, and `Γ₃`), and constructs the explicit `C^∞` real
functions witnessing the flat boundary remark and the Erratum 3 counterexample to the unguarded
Theorem `\ref{def2}` of Section 4.

## Main declarations

- **Complete classification (Proposition `\ref{classfy}`)**:
  `aff2D_lieCrossedHom_eq_gamma1`, `aff2D_lieCrossedHom_eq_gamma2`,
  `aff2D_lieCrossedHom_eq_gamma3`, `aff2D_crossedHom_classify_params`, `aff2D_crossedHom_classify`.
- **Smooth family parameter extraction & local stratum persistence (repaired `\ref{formular}`)**:
  `aff2D_contDiff_log_diag_of_family`, `aff2D_contDiff_offDiag_of_family`,
  `aff2D_diag_two_of_family`, `aff2D_params_of_eq_gamma1`, `aff2D_params_of_eq_gamma2`,
  `aff2D_params_of_eq_gamma3`, `aff2D_family_stays_in_gamma2_of_ne_neg_one`,
  `aff2D_family_stays_in_gamma3`.
- **Smooth analysis witnesses for Section 4 Remarks & Erratum 3**:
  `flatNegOneFunc`, `contDiff_flatNegOneFunc`, `flatNegOneFunc_zero`,
  `flatNegOneFunc_ne_neg_one`, `iteratedDeriv_flatNegOneFunc_zero`,
  `deriv_flatNegOneFunc_of_ne_zero`, `erratum3Param`, `contDiff_erratum3Param`,
  `erratum3Param_zero`, `erratum3Param_pos`, `erratum3Param_ne_zero`, `erratum3Param_ne_neg_one`,
  `deriv_erratum3Param_zero`, `deriv_erratum3Param_zero_ne`, `deriv_erratum3Param_eq_zero_on`.

## Source correspondence

- `deformation-crossed-morphism.tex` (Section 4):
  - Proposition `\label{classfy}` (lines 806–1024): `aff2D_lieCrossedHom_eq_gamma1`,
    `aff2D_lieCrossedHom_eq_gamma2`, `aff2D_lieCrossedHom_eq_gamma3`,
    `aff2D_crossedHom_classify_params`, `aff2D_crossedHom_classify`.
  - Repaired Proposition `\label{formular}` (lines 1025–1155): `aff2D_diag_two_of_family`,
    `aff2D_params_of_eq_gamma1`, `aff2D_params_of_eq_gamma2`, `aff2D_params_of_eq_gamma3`,
    `aff2D_family_stays_in_gamma2_of_ne_neg_one`, `aff2D_family_stays_in_gamma3`.
  - Flat-function Remark (lines 1573–1583): `flatNegOneFunc`, `contDiff_flatNegOneFunc`,
    `flatNegOneFunc_zero`, `flatNegOneFunc_ne_neg_one`, `iteratedDeriv_flatNegOneFunc_zero`,
    `deriv_flatNegOneFunc_of_ne_zero`.
  - Theorem `\label{def2}` (lines 1667–1669, Erratum 3): `erratum3Param`,
    `contDiff_erratum3Param`, `erratum3Param_zero`, `erratum3Param_pos`,
    `deriv_erratum3Param_zero_ne`, `deriv_erratum3Param_eq_zero_on`.

## Formalization Notes

- **Erratum 1 (Proposition `\label{formular}`)**: The claimed local stratum persistence fails at
  every element of `Γ₁` and at the `μ = -1` slice of `Γ₂`, as witnessed by `aff2DBridge` in
  `TwoDimModel.lean`. The sharp valid statement holds for `Γ₂` with `μ ≠ -1`
  (`aff2D_family_stays_in_gamma2_of_ne_neg_one`) and for all of `Γ₃`
  (`aff2D_family_stays_in_gamma3`).
- **Erratum 3 (Theorem `\label{def2}`)**: The hypothesis that an open interval `I ⊂ (-ε, ε)`
  satisfies `g'(s) = 0` on `I` must additionally require `0 ∈ I`. Without `0 ∈ I`, the smooth
  function `erratum3Param` satisfies `erratum3Param 0 = 1`, `erratum3Param s > 0` everywhere,
  `deriv erratum3Param s = 0` on `(1/2, 1)`, yet `deriv erratum3Param 0 = 1 ≠ 0`.
-/

public section

noncomputable section

open Function Manifold Set Topology TauCeti.Lie LieCohomology
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2512_12973

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Complete classification of smooth crossed homomorphisms on `Aff2D` -/

/-- Infinitesimal Lie crossed homomorphism of `aff2DGamma1 q` in `Aff2DLie` coordinates:
`x • e1 + y • e2 ↦ (-x) • e1 + (q * x - y) • e2`. -/
theorem aff2D_lieCrossedHom_eq_gamma1 (q x y : ℝ) :
    Aff2D.lieEquiv
        ((aff2DGamma1 q).lieCrossedHom (Aff2D.lieEquiv.symm (x • e1 + y • e2))) =
      (-x) • e1 + (q * x - y) • e2 := by
  let X := Aff2D.lieEquiv.symm (x • e1 + y • e2)
  have h1 : leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := 𝓘(ℝ, ℝ × ℝ))
      (G := Aff2D) ((aff2DGamma1 q).lieCrossedHom X) =
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (aff2DGamma1 q) 1
      (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := 𝓘(ℝ, ℝ × ℝ))
        (G := Aff2D) X) := by
    have ha := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply_eq_lieEquiv_apply
      (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D) ((aff2DGamma1 q).lieCrossedHom X)
    have hb := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply_eq_lieEquiv_apply
      (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D) X
    dsimp only at ha hb
    exact ha.trans ((SmoothCrossedHom.lieCrossedHom_apply_eval (aff2DGamma1 q) X).trans
      (congrArg (fun z : ℝ × ℝ ↦
        show ℝ × ℝ from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (aff2DGamma1 q) 1 z) hb.symm))
  change Aff2DLie.coordEquiv
      (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D)
        ((aff2DGamma1 q).lieCrossedHom X)) = _
  rw [h1, Aff2D.modelSpaceEquiv_lieEquiv_symm, mfderiv_aff2DGamma1_one, Aff2DLie.coordEquiv_apply]

/-- Infinitesimal Lie crossed homomorphism of `aff2DGamma2 μ lam` in `Aff2DLie` coordinates:
`x • e1 + y • e2 ↦ (lam * x + μ * y) • e2`. -/
theorem aff2D_lieCrossedHom_eq_gamma2 (μ lam x y : ℝ) :
    Aff2D.lieEquiv
        ((aff2DGamma2 μ lam).lieCrossedHom (Aff2D.lieEquiv.symm (x • e1 + y • e2))) =
      (lam * x + μ * y) • e2 := by
  let X := Aff2D.lieEquiv.symm (x • e1 + y • e2)
  have h1 : leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := 𝓘(ℝ, ℝ × ℝ))
      (G := Aff2D) ((aff2DGamma2 μ lam).lieCrossedHom X) =
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (aff2DGamma2 μ lam) 1
      (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := 𝓘(ℝ, ℝ × ℝ))
        (G := Aff2D) X) := by
    have ha := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply_eq_lieEquiv_apply
      (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D) ((aff2DGamma2 μ lam).lieCrossedHom X)
    have hb := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply_eq_lieEquiv_apply
      (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D) X
    dsimp only at ha hb
    exact ha.trans ((SmoothCrossedHom.lieCrossedHom_apply_eval (aff2DGamma2 μ lam) X).trans
      (congrArg (fun z : ℝ × ℝ ↦
        show ℝ × ℝ from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (aff2DGamma2 μ lam) 1 z) hb.symm))
  change Aff2DLie.coordEquiv
      (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D)
        ((aff2DGamma2 μ lam).lieCrossedHom X)) = _
  rw [h1, Aff2D.modelSpaceEquiv_lieEquiv_symm, mfderiv_aff2DGamma2_one, Aff2DLie.coordEquiv_apply,
    zero_smul, zero_add]

/-- Infinitesimal Lie crossed homomorphism of `aff2DGamma3 p q hp0 hp1` in `Aff2DLie` coordinates:
`x • e1 + y • e2 ↦ (p * x) • e1 + (q * x - y) • e2`. -/
theorem aff2D_lieCrossedHom_eq_gamma3 (p q : ℝ) (hp0 : p ≠ 0) (hp1 : p ≠ -1) (x y : ℝ) :
    Aff2D.lieEquiv
        ((aff2DGamma3 p q hp0 hp1).lieCrossedHom (Aff2D.lieEquiv.symm (x • e1 + y • e2))) =
      (p * x) • e1 + (q * x - y) • e2 := by
  let X := Aff2D.lieEquiv.symm (x • e1 + y • e2)
  have h1 : leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := 𝓘(ℝ, ℝ × ℝ))
      (G := Aff2D) ((aff2DGamma3 p q hp0 hp1).lieCrossedHom X) =
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (aff2DGamma3 p q hp0 hp1) 1
      (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := 𝓘(ℝ, ℝ × ℝ))
        (G := Aff2D) X) := by
    have ha := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply_eq_lieEquiv_apply
      (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D) ((aff2DGamma3 p q hp0 hp1).lieCrossedHom X)
    have hb := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply_eq_lieEquiv_apply
      (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D) X
    dsimp only at ha hb
    exact ha.trans
      ((SmoothCrossedHom.lieCrossedHom_apply_eval (aff2DGamma3 p q hp0 hp1) X).trans
        (congrArg (fun z : ℝ × ℝ ↦
          show ℝ × ℝ from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (aff2DGamma3 p q hp0 hp1) 1 z)
          hb.symm))
  change Aff2DLie.coordEquiv
      (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D)
        ((aff2DGamma3 p q hp0 hp1).lieCrossedHom X)) = _
  rw [h1, Aff2D.modelSpaceEquiv_lieEquiv_symm, mfderiv_aff2DGamma3_one, Aff2DLie.coordEquiv_apply]

private theorem aff2D_lieCrossedHom_ext
    {d₁ d₂ : LieCrossedHom
      (SmoothAutHom.conj (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D)).toLieDerivationHom}
    (h : ∀ x y : ℝ,
      Aff2D.lieEquiv (d₁ (Aff2D.lieEquiv.symm (x • e1 + y • e2))) =
        Aff2D.lieEquiv (d₂ (Aff2D.lieEquiv.symm (x • e1 + y • e2)))) :
    d₁ = d₂ := by
  apply LieCrossedHom.ext
  intro X
  apply Aff2D.lieEquiv.injective
  have hX : X = Aff2D.lieEquiv.symm
      ((Aff2D.lieEquiv X).1 0 0 • e1 + (Aff2D.lieEquiv X).1 0 1 • e2) := by
    rw [← Aff2DLie.eq_smul_e1_add_smul_e2, LieEquiv.symm_apply_apply]
  rw [hX]
  exact h _ _

/-- Complete classification of smooth crossed homomorphisms on `Aff2D` for the conjugation action
in explicit parameter form. -/
theorem aff2D_crossedHom_classify_params
    (D : SmoothCrossedHom (SmoothAutHom.conj (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D))) :
    (∃ q : ℝ, D = aff2DGamma1 q) ∨
      (∃ μ lam : ℝ, D = aff2DGamma2 μ lam) ∨
      (∃ (p q : ℝ) (hp0 : p ≠ 0) (hp1 : p ≠ -1), D = aff2DGamma3 p q hp0 hp1) := by
  rcases Aff2D.classify_lieCrossedHom D.lieCrossedHom with ⟨μ, lam, h⟩ | ⟨p, q, hp0, h⟩
  · right
    left
    refine ⟨μ, lam, SmoothCrossedHom.eq_of_lieCrossedHom_eq ?_⟩
    exact aff2D_lieCrossedHom_ext fun x y ↦
      (h x y).trans (aff2D_lieCrossedHom_eq_gamma2 μ lam x y).symm
  · by_cases hp1 : p = -1
    · subst hp1
      left
      refine ⟨q, SmoothCrossedHom.eq_of_lieCrossedHom_eq ?_⟩
      refine aff2D_lieCrossedHom_ext fun x y ↦ ?_
      rw [h x y, aff2D_lieCrossedHom_eq_gamma1]
      simp
    · right
      right
      refine ⟨p, q, hp0, hp1, SmoothCrossedHom.eq_of_lieCrossedHom_eq ?_⟩
      exact aff2D_lieCrossedHom_ext fun x y ↦
        (h x y).trans (aff2D_lieCrossedHom_eq_gamma3 p q hp0 hp1 x y).symm

/-- Complete classification of smooth crossed homomorphisms on `Aff2D` for the conjugation action
into the three disjoint strata `Γ₁`, `Γ₂`, `Γ₃`. -/
theorem aff2D_crossedHom_classify
    (D : SmoothCrossedHom (SmoothAutHom.conj (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D))) :
    D ∈ aff2DGamma1Set ∨ D ∈ aff2DGamma2Set ∨ D ∈ aff2DGamma3Set :=
  aff2D_crossedHom_classify_params D

/-! ### 2. Smooth family parameter extraction and local stratum persistence -/

/-- For a smooth family `Φ : Aff2D × ℝ → Aff2D` and fixed `g₀ : Aff2D`, the function
`s ↦ Real.log (Φ (g₀, s)).diag` is `C^∞`. -/
theorem aff2D_contDiff_log_diag_of_family {Φ : Aff2D × ℝ → Aff2D}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ Φ) (g₀ : Aff2D) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ Real.log (Φ (g₀, s)).diag) := by
  have hcoord : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun s : ℝ ↦ Aff2D.toCoord (Φ (g₀, s))) :=
    Aff2D.toCoordDiffeomorph.contMDiff.comp (hΦ.comp (contMDiff_const.prodMk contMDiff_id))
  exact (contMDiff_iff_contDiff.mp hcoord).fst

/-- For a smooth family `Φ : Aff2D × ℝ → Aff2D` and fixed `g₀ : Aff2D`, the function
`s ↦ (Φ (g₀, s)).offDiag` is `C^∞`. -/
theorem aff2D_contDiff_offDiag_of_family {Φ : Aff2D × ℝ → Aff2D}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ Φ) (g₀ : Aff2D) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ (Φ (g₀, s)).offDiag) := by
  have hcoord : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun s : ℝ ↦ Aff2D.toCoord (Φ (g₀, s))) :=
    Aff2D.toCoordDiffeomorph.contMDiff.comp (hΦ.comp (contMDiff_const.prodMk contMDiff_id))
  exact (contMDiff_iff_contDiff.mp hcoord).snd

/-- For a smooth family `Φ : Aff2D × ℝ → Aff2D`, the extracted exponent function
`s ↦ Real.log (Φ (Aff2D.mk 2 zero_lt_two 0, s)).diag / Real.log 2` is `C^∞`. -/
theorem aff2D_diag_two_of_family {Φ : Aff2D × ℝ → Aff2D}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ Φ) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ Real.log (Φ (Aff2D.mk 2 zero_lt_two 0, s)).diag / Real.log 2) :=
  (aff2D_contDiff_log_diag_of_family hΦ (Aff2D.mk 2 zero_lt_two 0)).div_const (Real.log 2)

private theorem log_two_ne_zero : Real.log 2 ≠ 0 :=
  (Real.log_pos one_lt_two).ne'

private theorem two_rpow_sub_ne_zero {p : ℝ} (hp1 : p ≠ -1) :
    (2 : ℝ) ^ (2 + p) - (2 : ℝ) ^ (-p) ≠ 0 := by
  intro h0
  have heq : (2 : ℝ) ^ (2 + p) = (2 : ℝ) ^ (-p) := sub_eq_zero.mp h0
  have hlog := congrArg Real.log heq
  rw [Real.log_rpow zero_lt_two, Real.log_rpow zero_lt_two] at hlog
  have hlin : 2 + p = -p := mul_right_cancel₀ log_two_ne_zero hlog
  exact hp1 (by linarith)

/-- Exact parameter extraction when a slice `Φ (·, s)` equals `aff2DGamma1 q`. -/
theorem aff2D_params_of_eq_gamma1 {Φ : Aff2D × ℝ → Aff2D} {s q : ℝ}
    (hs : ∀ g : Aff2D, Φ (g, s) = aff2DGamma1 q g) :
    Real.log (Φ (Aff2D.mk 2 zero_lt_two 0, s)).diag / Real.log 2 = -1 ∧
      q = (Φ (Aff2D.mk 2 zero_lt_two 0, s)).offDiag / (2 * Real.log 2) := by
  have hlog2 : Real.log 2 ≠ 0 := log_two_ne_zero
  rw [hs]
  simp only [aff2DGamma1_diag, aff2DGamma1_offDiag, Aff2D.diag_mk, Aff2D.offDiag_mk,
    Real.log_inv, neg_zero, zero_add]
  constructor
  · field_simp
  · field_simp

/-- Exact parameter extraction when a slice `Φ (·, s)` equals `aff2DGamma2 μ lam`. -/
theorem aff2D_params_of_eq_gamma2 {Φ : Aff2D × ℝ → Aff2D} {s μ lam : ℝ}
    (hs : ∀ g : Aff2D, Φ (g, s) = aff2DGamma2 μ lam g) :
    Real.log (Φ (Aff2D.mk 2 zero_lt_two 0, s)).diag / Real.log 2 = 0 ∧
      μ = (Φ (Aff2D.mk 1 zero_lt_one 1, s)).offDiag ∧
      lam = (2 / 3) * (Φ (Aff2D.mk 2 zero_lt_two 0, s)).offDiag := by
  rw [hs, hs]
  simp only [aff2DGamma2_diag, aff2DGamma2_offDiag, Aff2D.diag_mk, Aff2D.offDiag_mk, Real.log_one,
    zero_div, true_and]
  constructor <;> ring

/-- Exact parameter extraction when a slice `Φ (·, s)` equals `aff2DGamma3 p₀ q hp0 hp1`. -/
theorem aff2D_params_of_eq_gamma3 {Φ : Aff2D × ℝ → Aff2D} {s p₀ q : ℝ}
    (hp0 : p₀ ≠ 0) (hp1 : p₀ ≠ -1)
    (hs : ∀ g : Aff2D, Φ (g, s) = aff2DGamma3 p₀ q hp0 hp1 g) :
    Real.log (Φ (Aff2D.mk 2 zero_lt_two 0, s)).diag / Real.log 2 = p₀ ∧
      q = (2 * (p₀ + 1)) * (Φ (Aff2D.mk 2 zero_lt_two 0, s)).offDiag /
        ((2 : ℝ) ^ (2 + p₀) - (2 : ℝ) ^ (-p₀)) := by
  have hlog2 : Real.log 2 ≠ 0 := log_two_ne_zero
  have hp1' : p₀ + 1 ≠ 0 := fun h ↦ hp1 (by linarith)
  have hden : (2 : ℝ) ^ (2 + p₀) - (2 : ℝ) ^ (-p₀) ≠ 0 := two_rpow_sub_ne_zero hp1
  rw [hs]
  simp only [aff2DGamma3_diag, aff2DGamma3_offDiag, Aff2D.diag_mk, Aff2D.offDiag_mk, zero_mul,
    sub_zero, Real.log_rpow zero_lt_two]
  constructor
  · field_simp
  · field_simp

/-- Sharp local stratum persistence in `Γ₂` away from `μ = -1`: any smooth family of crossed
homomorphisms on `Aff2D` starting at `aff2DGamma2 μ lam` with `μ ≠ -1` remains inside `Γ₂` on a
neighborhood `(-ε, ε)` of `0` with smooth parameter functions `k, m`. -/
theorem aff2D_family_stays_in_gamma2_of_ne_neg_one {Φ : Aff2D × ℝ → Aff2D}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ Φ)
    (hslice : ∀ s : ℝ,
      IsSmoothCrossedHom (SmoothAutHom.conj (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D))
        (fun g ↦ Φ (g, s)))
    {μ lam : ℝ} (hμ : μ ≠ -1)
    (h0 : ∀ g : Aff2D, Φ (g, 0) = aff2DGamma2 μ lam g) :
    ∃ ε > 0, ∃ k m : ℝ → ℝ,
      ContDiffOn ℝ ∞ k (Set.Ioo (-ε) ε) ∧
      ContDiffOn ℝ ∞ m (Set.Ioo (-ε) ε) ∧
      k 0 = μ ∧ m 0 = lam ∧
      ∀ s ∈ Set.Ioo (-ε) ε, ∀ g : Aff2D, Φ (g, s) = aff2DGamma2 (k s) (m s) g := by
  let k : ℝ → ℝ := fun s ↦ (Φ (Aff2D.mk 1 zero_lt_one 1, s)).offDiag
  let m : ℝ → ℝ := fun s ↦ (2 / 3) * (Φ (Aff2D.mk 2 zero_lt_two 0, s)).offDiag
  have hk : ContDiff ℝ ∞ k := aff2D_contDiff_offDiag_of_family hΦ (Aff2D.mk 1 zero_lt_one 1)
  have hm : ContDiff ℝ ∞ m :=
    contDiff_const.mul (aff2D_contDiff_offDiag_of_family hΦ (Aff2D.mk 2 zero_lt_two 0))
  have hparams0 := aff2D_params_of_eq_gamma2 h0
  have hk0 : k 0 = μ := hparams0.2.1.symm
  have hm0 : m 0 = lam := hparams0.2.2.symm
  have hopen : IsOpen {s : ℝ | k s ≠ -1} := isOpen_ne.preimage hk.continuous
  have hmem0 : (0 : ℝ) ∈ {s : ℝ | k s ≠ -1} := by
    change k 0 ≠ -1
    rwa [hk0]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hmem0
  refine ⟨ε, hε, k, m, hk.contDiffOn, hm.contDiffOn, hk0, hm0, fun s hs ↦ ?_⟩
  have hs_ball : s ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hs
  have hks_ne : k s ≠ -1 := hball hs_ball
  let Ds : SmoothCrossedHom (SmoothAutHom.conj (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D)) :=
    ⟨fun g ↦ Φ (g, s), (hslice s).1, (hslice s).2⟩
  rcases aff2D_crossedHom_classify_params Ds with
    ⟨q, hq⟩ | ⟨μ', lam', h2⟩ | ⟨p', q', hp'0, hp'1, h3⟩
  · exfalso
    apply hks_ne
    have hval := congrArg (fun F : SmoothCrossedHom _ ↦ (F (Aff2D.mk 1 zero_lt_one 1)).offDiag) hq
    simpa [k, Ds, aff2DGamma1_offDiag] using hval
  · have hslice_eq : ∀ g : Aff2D, Φ (g, s) = aff2DGamma2 μ' lam' g := fun g ↦
      congrArg (fun F : SmoothCrossedHom _ ↦ F g) h2
    have hp := aff2D_params_of_eq_gamma2 hslice_eq
    intro g
    rw [hslice_eq g, hp.2.1, hp.2.2]
  · exfalso
    apply hks_ne
    have hval := congrArg (fun F : SmoothCrossedHom _ ↦ (F (Aff2D.mk 1 zero_lt_one 1)).offDiag) h3
    simpa [k, Ds, aff2DGamma3_offDiag] using hval

/-- Sharp local stratum persistence in `Γ₃`: any smooth family of crossed homomorphisms on `Aff2D`
starting at `aff2DGamma3 p₀ q₀` remains inside `Γ₃` on a neighborhood `(-ε, ε)` of `0` with smooth
parameter functions `g, h` satisfying `g s ≠ 0` and `g s ≠ -1`. -/
theorem aff2D_family_stays_in_gamma3 {Φ : Aff2D × ℝ → Aff2D}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ Φ)
    (hslice : ∀ s : ℝ,
      IsSmoothCrossedHom (SmoothAutHom.conj (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D))
        (fun g ↦ Φ (g, s)))
    {p₀ q₀ : ℝ} (hp0 : p₀ ≠ 0) (hp1 : p₀ ≠ -1)
    (h0 : ∀ g : Aff2D, Φ (g, 0) = aff2DGamma3 p₀ q₀ hp0 hp1 g) :
    ∃ ε > 0, ∃ g h : ℝ → ℝ,
      ContDiffOn ℝ ∞ g (Set.Ioo (-ε) ε) ∧
      ContDiffOn ℝ ∞ h (Set.Ioo (-ε) ε) ∧
      g 0 = p₀ ∧ h 0 = q₀ ∧
      (∀ s ∈ Set.Ioo (-ε) ε, g s ≠ 0 ∧ g s ≠ -1) ∧
      ∀ s ∈ Set.Ioo (-ε) ε, ∀ (hg0 : g s ≠ 0) (hg1 : g s ≠ -1) (x : Aff2D),
        Φ (x, s) = aff2DGamma3 (g s) (h s) hg0 hg1 x := by
  let g : ℝ → ℝ := fun s ↦ Real.log (Φ (Aff2D.mk 2 zero_lt_two 0, s)).diag / Real.log 2
  let h : ℝ → ℝ := fun s ↦
    (2 * (g s + 1)) * (Φ (Aff2D.mk 2 zero_lt_two 0, s)).offDiag /
      ((2 : ℝ) ^ (2 + g s) - (2 : ℝ) ^ (-g s))
  have hg : ContDiff ℝ ∞ g := aff2D_diag_two_of_family hΦ
  have hparams0 := aff2D_params_of_eq_gamma3 hp0 hp1 h0
  have hg0_eq : g 0 = p₀ := hparams0.1
  have hh0_eq : h 0 = q₀ := by
    simp only [h, hg0_eq]
    exact hparams0.2.symm
  have hopen : IsOpen {s : ℝ | g s ≠ 0 ∧ g s ≠ -1} :=
    (isOpen_ne.preimage hg.continuous).inter (isOpen_ne.preimage hg.continuous)
  have hmem0 : (0 : ℝ) ∈ {s : ℝ | g s ≠ 0 ∧ g s ≠ -1} := by
    change g 0 ≠ 0 ∧ g 0 ≠ -1
    rw [hg0_eq]
    exact ⟨hp0, hp1⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hmem0
  have hne : ∀ s ∈ Set.Ioo (-ε) ε, g s ≠ 0 ∧ g s ≠ -1 := fun s hs ↦ by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hs
  have hnum : ContDiff ℝ ∞ (fun s : ℝ ↦
      (2 * (g s + 1)) * (Φ (Aff2D.mk 2 zero_lt_two 0, s)).offDiag) :=
    (contDiff_const.mul (hg.add contDiff_const)).mul
      (aff2D_contDiff_offDiag_of_family hΦ (Aff2D.mk 2 zero_lt_two 0))
  have hden_eq : (fun s : ℝ ↦ (2 : ℝ) ^ (2 + g s) - (2 : ℝ) ^ (-g s)) =
      fun s : ℝ ↦ Real.exp (Real.log 2 * (2 + g s)) - Real.exp (Real.log 2 * (-g s)) := by
    funext s
    rw [Real.rpow_def_of_pos zero_lt_two, Real.rpow_def_of_pos zero_lt_two]
  have hden : ContDiff ℝ ∞ (fun s : ℝ ↦ (2 : ℝ) ^ (2 + g s) - (2 : ℝ) ^ (-g s)) := by
    rw [hden_eq]
    exact ((contDiff_const.mul (contDiff_const.add hg)).exp).sub
      ((contDiff_const.mul hg.neg).exp)
  have hh : ContDiffOn ℝ ∞ h (Set.Ioo (-ε) ε) :=
    hnum.contDiffOn.div hden.contDiffOn fun s hs ↦ two_rpow_sub_ne_zero (hne s hs).2
  refine ⟨ε, hε, g, h, hg.contDiffOn, hh, hg0_eq, hh0_eq, hne, fun s hs hg0 hg1 ↦ ?_⟩
  let Ds : SmoothCrossedHom (SmoothAutHom.conj (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D)) :=
    ⟨fun x ↦ Φ (x, s), (hslice s).1, (hslice s).2⟩
  rcases aff2D_crossedHom_classify_params Ds with ⟨q, hq⟩ | ⟨μ, lam, h2⟩ | ⟨p', q', hp'0, hp'1, h3⟩
  · exfalso
    have hslice_eq : ∀ x : Aff2D, Φ (x, s) = aff2DGamma1 q x := fun x ↦
      congrArg (fun F : SmoothCrossedHom _ ↦ F x) hq
    exact hg1 (aff2D_params_of_eq_gamma1 hslice_eq).1
  · exfalso
    have hslice_eq : ∀ x : Aff2D, Φ (x, s) = aff2DGamma2 μ lam x := fun x ↦
      congrArg (fun F : SmoothCrossedHom _ ↦ F x) h2
    exact hg0 (aff2D_params_of_eq_gamma2 hslice_eq).1
  · have hslice_eq : ∀ x : Aff2D, Φ (x, s) = aff2DGamma3 p' q' hp'0 hp'1 x := fun x ↦
      congrArg (fun F : SmoothCrossedHom _ ↦ F x) h3
    have hp := aff2D_params_of_eq_gamma3 hp'0 hp'1 hslice_eq
    have hp_eq : p' = g s := hp.1.symm
    have hq_eq : q' = h s := by
      simpa [h, ← hp_eq] using hp.2
    intro x
    rw [hslice_eq x]
    subst hp_eq
    subst hq_eq
    rfl

/-! ### 3. Smooth analysis witnesses for Section 4 Remarks and Erratum 3 -/

/-- The flat smooth function `k(s) = -1 + exp(-1/s²)` for `s ≠ 0` and `k(0) = -1`. -/
@[expose] def flatNegOneFunc (s : ℝ) : ℝ :=
  if s = 0 then -1 else -1 + Real.exp (-1 / s ^ 2)

private theorem flatNegOneFunc_eq_expNegInvGlue (s : ℝ) :
    flatNegOneFunc s = -1 + expNegInvGlue (s ^ 2) := by
  by_cases hs : s = 0
  · subst hs
    simp [flatNegOneFunc]
  · have hpos : 0 < s ^ 2 := sq_pos_of_ne_zero hs
    simp [flatNegOneFunc, hs, expNegInvGlue, not_le.mpr hpos, neg_div, one_div]

/-- `flatNegOneFunc` is `C^∞` on `ℝ`. -/
theorem contDiff_flatNegOneFunc : ContDiff ℝ ∞ flatNegOneFunc := by
  have heq : flatNegOneFunc = fun s : ℝ ↦ -1 + expNegInvGlue (s ^ 2) :=
    funext flatNegOneFunc_eq_expNegInvGlue
  rw [heq]
  exact contDiff_const.add (expNegInvGlue.contDiff.comp (contDiff_id.pow 2))

@[simp, grind =]
theorem flatNegOneFunc_zero : flatNegOneFunc 0 = -1 := by
  simp [flatNegOneFunc]

/-- For `s ≠ 0`, `flatNegOneFunc s ≠ -1`. -/
theorem flatNegOneFunc_ne_neg_one {s : ℝ} (hs : s ≠ 0) : flatNegOneFunc s ≠ -1 := by
  simp [flatNegOneFunc, hs, (Real.exp_pos _).ne']

/-- Explicit first derivative of `flatNegOneFunc` away from `0`:
`deriv flatNegOneFunc s = (2 / s ^ 3) * Real.exp (-1 / s ^ 2)`. -/
theorem deriv_flatNegOneFunc_of_ne_zero {s : ℝ} (hs : s ≠ 0) :
    deriv flatNegOneFunc s = (2 / s ^ 3) * Real.exp (-1 / s ^ 2) := by
  have hsq : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hev : flatNegOneFunc =ᶠ[𝓝 s] fun x : ℝ ↦ -1 + Real.exp (-1 / x ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds hs] with x hx
    simp [flatNegOneFunc, hx]
  rw [hev.deriv_eq]
  have hinner : HasDerivAt (fun x : ℝ ↦ -1 / x ^ 2) (2 / s ^ 3) s := by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    have hdiv := (hasDerivAt_const s (-1 : ℝ)).div hpow hsq
    convert hdiv using 1
    field_simp
    ring
  have hfull := hinner.exp
  rw [deriv_const_add]
  simpa [mul_comm] using hfull.deriv

private theorem iteratedFDeriv_expNegInvGlue_zero (k : ℕ) :
    iteratedFDeriv ℝ k expNegInvGlue 0 = 0 := by
  have hneg : ∀ x : ℝ, x < 0 → iteratedFDeriv ℝ k expNegInvGlue x = 0 := by
    intro x hx
    have hev : expNegInvGlue =ᶠ[𝓝 x] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [gt_mem_nhds hx] with y hy
      exact expNegInvGlue.zero_of_nonpos hy.le
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
    simp
  have hcont : Continuous (iteratedFDeriv ℝ k expNegInvGlue) :=
    expNegInvGlue.contDiff.continuous_iteratedFDeriv (mod_cast le_top)
  have ht1 : Filter.Tendsto (iteratedFDeriv ℝ k expNegInvGlue) (𝓝[<] (0 : ℝ))
      (𝓝 (iteratedFDeriv ℝ k expNegInvGlue 0)) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Filter.Tendsto (iteratedFDeriv ℝ k expNegInvGlue) (𝓝[<] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hneg x hx).symm
  exact tendsto_nhds_unique ht1 ht2

/-- Every derivative of `flatNegOneFunc` of order `n ≥ 1` vanishes at `0` (flatness at `0`). -/
theorem iteratedDeriv_flatNegOneFunc_zero (n : ℕ) (hn : 1 ≤ n) :
    iteratedDeriv n flatNegOneFunc 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have hderiv_eq : deriv flatNegOneFunc = deriv (fun s : ℝ ↦ expNegInvGlue (s ^ 2)) := by
    funext s
    have heq : flatNegOneFunc = fun x : ℝ ↦ -1 + expNegInvGlue (x ^ 2) :=
      funext flatNegOneFunc_eq_expNegInvGlue
    rw [heq, deriv_const_add]
  rw [iteratedDeriv_succ', hderiv_eq, ← iteratedDeriv_succ', iteratedDeriv_eq_iteratedFDeriv]
  have hcomp : iteratedFDeriv ℝ (m + 1) (expNegInvGlue ∘ fun s : ℝ ↦ s ^ 2) 0 =
      (ftaylorSeries ℝ expNegInvGlue ((0 : ℝ) ^ 2)).taylorComp
        (ftaylorSeries ℝ (fun s : ℝ ↦ s ^ 2) 0) (m + 1) :=
    iteratedFDeriv_comp expNegInvGlue.contDiff.contDiffAt (contDiff_id.pow 2).contDiffAt
      (mod_cast le_top)
  change iteratedFDeriv ℝ (m + 1) (expNegInvGlue ∘ fun s : ℝ ↦ s ^ 2) 0 (fun _ ↦ 1) = 0
  rw [hcomp]
  have hft : ftaylorSeries ℝ expNegInvGlue ((0 : ℝ) ^ 2) = 0 := by
    funext k
    change iteratedFDeriv ℝ k expNegInvGlue ((0 : ℝ) ^ 2) = 0
    simp [iteratedFDeriv_expNegInvGlue_zero k]
  rw [hft]
  simp [FormalMultilinearSeries.taylorComp, FormalMultilinearSeries.compAlongOrderedFinpartition]

/-- Explicit smooth parameter function `g(s) = 1 + s * smoothTransition (2 - 16 s²)`: strictly
positive everywhere, with `g(0) = 1`, `g'(0) = 1 ≠ 0`, and `g'(s) = 0` on the open interval
`(1/2, 1)` not containing `0`. -/
def erratum3Param (s : ℝ) : ℝ :=
  1 + s * Real.smoothTransition (2 - 16 * s ^ 2)

/-- `erratum3Param` is `C^∞` on `ℝ`. -/
theorem contDiff_erratum3Param : ContDiff ℝ ∞ erratum3Param :=
  contDiff_const.add
    (contDiff_id.mul
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))))

@[simp, grind =]
theorem erratum3Param_zero : erratum3Param 0 = 1 := by
  simp [erratum3Param]

/-- `erratum3Param s` is strictly positive for all `s : ℝ` (hence never `0` or `-1`). -/
theorem erratum3Param_pos (s : ℝ) : 0 < erratum3Param s := by
  unfold erratum3Param
  by_cases h : |s| < 1 / 2
  · have hle : Real.smoothTransition (2 - 16 * s ^ 2) ≤ 1 := Real.smoothTransition.le_one _
    have hnn : 0 ≤ Real.smoothTransition (2 - 16 * s ^ 2) := Real.smoothTransition.nonneg _
    have h1 : -(1 / 2 : ℝ) < s := (abs_lt.mp h).1
    nlinarith
  · have habs : 1 / 2 ≤ |s| := le_of_not_gt h
    have hsq : 1 / 4 ≤ s ^ 2 := by
      have h' : (1 / 2 : ℝ) ^ 2 ≤ |s| ^ 2 := by gcongr
      rw [sq_abs] at h'
      linarith
    have hzero : Real.smoothTransition (2 - 16 * s ^ 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hzero, mul_zero, add_zero]
    exact zero_lt_one

/-- `erratum3Param s ≠ 0` for all `s : ℝ`. -/
theorem erratum3Param_ne_zero (s : ℝ) : erratum3Param s ≠ 0 :=
  (erratum3Param_pos s).ne'

/-- `erratum3Param s ≠ -1` for all `s : ℝ`. -/
theorem erratum3Param_ne_neg_one (s : ℝ) : erratum3Param s ≠ -1 := by
  linarith [erratum3Param_pos s]

/-- Near `0`, `erratum3Param s = 1 + s`, so `deriv erratum3Param 0 = 1`. -/
theorem deriv_erratum3Param_zero : deriv erratum3Param 0 = 1 := by
  have hev : erratum3Param =ᶠ[𝓝 (0 : ℝ)] fun s : ℝ ↦ 1 + s := by
    have hmem : Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hmem] with s hs
    have hsq : s ^ 2 ≤ 1 / 16 := by nlinarith [hs.1, hs.2]
    have hone : Real.smoothTransition (2 - 16 * s ^ 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    simp [erratum3Param, hone]
  rw [hev.deriv_eq]
  simp

/-- `deriv erratum3Param 0 ≠ 0`, so `erratum3Param` is not locally constant at `0`. -/
theorem deriv_erratum3Param_zero_ne : deriv erratum3Param 0 ≠ 0 := by
  rw [deriv_erratum3Param_zero]
  exact one_ne_zero

/-- For all `s ∈ (1 / 2, 1)`, `erratum3Param` is locally constant equal to `1`, so its derivative
vanishes on `(1 / 2, 1)`. -/
theorem deriv_erratum3Param_eq_zero_on :
    ∀ s ∈ Set.Ioo (1 / 2 : ℝ) 1, deriv erratum3Param s = 0 := by
  intro s hs
  have hev : erratum3Param =ᶠ[𝓝 s] fun _ : ℝ ↦ (1 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx
    have hsq : 1 / 4 ≤ x ^ 2 := by nlinarith [hx.1]
    have hzero : Real.smoothTransition (2 - 16 * x ^ 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [erratum3Param, hzero]
  rw [hev.deriv_eq, deriv_const]

end Papers.arxiv_2512_12973
