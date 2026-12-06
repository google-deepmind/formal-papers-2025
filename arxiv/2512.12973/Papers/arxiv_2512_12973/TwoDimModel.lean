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

public import PaperLib.Geometry.Lie.Cohomology.CrossedHom
public import Mathlib.Algebra.Lie.AdjointAction.Derivation
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Lie.Adjoint.Infinitesimal

/-!
# Two-Dimensional Connected Simply Connected Matrix Lie Group and Crossed Homomorphism Families

This module formalizes the concrete two-dimensional real matrix Lie group
$$G = \left\{ \begin{pmatrix} a & b \\ 0 & a^{-1} \end{pmatrix}
  \,\middle|\, a > 0,\; b \in \mathbb{R} \right\},$$
its two-dimensional real matrix Lie algebra $\mathfrak{g} = \mathrm{span}\{e_1, e_2\}$ with
$[e_1, e_2] = 2 e_2$, the classification of Lie algebra crossed homomorphisms with respect to
the adjoint action, the three families $\Gamma_1, \Gamma_2, \Gamma_3$ of smooth Lie group crossed
homomorphisms for the conjugation action, their identity differentials and exact conjugation-action
formulas, and the smooth bridge family connecting $\Gamma_1$, $\Gamma_3$, and the $\mu = -1$ slice
of $\Gamma_2$.

## Main declarations

- **Matrix Lie group `Aff2D`**: `Aff2D`, `Aff2D.mk`, `Aff2D.diag`, `Aff2D.offDiag`,
  `Aff2D.ext_coords`, `Group Aff2D`, `Aff2D.toCoord`, `Aff2D.toCoordDiffeomorph`,
  `T2Space Aff2D`, `ContractibleSpace Aff2D`, `ConnectedSpace Aff2D`, `SimplyConnectedSpace Aff2D`,
  `ChartedSpace (ℝ × ℝ) Aff2D`, `IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ Aff2D`,
  `LieGroup 𝓘(ℝ, ℝ × ℝ) ∞ Aff2D`.
- **Matrix Lie algebra `Aff2DLie` and classification**: `e1Mat`, `e2Mat`, `Aff2DLie`, `e1`, `e2`,
  `Aff2DLie.bracket_e1_e2`, `Aff2D.tangentAd_apply`, `Aff2D.lieEquiv`,
  `Aff2D.modelSpaceEquiv_lieEquiv_symm`, `Aff2DLie.classify_lieCrossedHom`,
  `Aff2D.classify_lieCrossedHom`.
- **Three crossed homomorphism families**: `aff2DGamma1`, `aff2DGamma2`, `aff2DGamma3`,
  `aff2DGamma1Set`, `aff2DGamma2Set`, `aff2DGamma3Set`, pairwise disjointness, parameter
  injectivity, identity differentials `mfderiv_aff2DGamma1_one`, `mfderiv_aff2DGamma2_one`,
  `mfderiv_aff2DGamma3_one`, and conjugation action identities `aff2DGamma1_conjAction`,
  `aff2DGamma2_conjAction`, `aff2DGamma3_conjAction`.
- **Smooth `sinch` function and bridge deformation**: `sinch`, `contDiff_sinch`, `sinch_zero`,
  `sinch_of_ne_zero`, `aff2DBridge`, `contMDiff_aff2DBridge`, `aff2DBridge_zero`,
  `aff2DBridge_one`, `aff2DBridge_of_ne`, `isSmoothCrossedHom_aff2DBridge`.

## Source correspondence

- `deformation-crossed-morphism.tex` (Section 4):
  - Matrix Lie algebra $\mathfrak{g}$ and Lie group $G$: `Aff2DLie`, `e1`, `e2`, `Aff2D`,
    `Aff2D.lieEquiv`.
  - `\label{classfy}`: `Aff2DLie.classify_lieCrossedHom`, `Aff2D.classify_lieCrossedHom`,
    `aff2DGamma1`, `aff2DGamma2`, `aff2DGamma3`, `aff2DGamma1Set`, `aff2DGamma2Set`,
    `aff2DGamma3Set`, `mfderiv_aff2DGamma1_one`, `mfderiv_aff2DGamma2_one`,
    `mfderiv_aff2DGamma3_one`.
  - Conjugation action computations in `\label{def1}`, `\label{def2}`:
    `aff2DGamma1_conjAction`, `aff2DGamma2_conjAction`, `aff2DGamma3_conjAction`.

## Formalization Notes

- **Errata 1 & 2 (refuting `\label{formular}` and the claimed rigidity of $\Gamma_1$ for
  $q \neq 0$)**: The smooth family `aff2DBridge q g s` satisfies `aff2DBridge q · 0 = aff2DGamma1 q`
  ($\in \Gamma_1$), `aff2DBridge q · 1 = aff2DGamma2 (-1) q` ($\in \Gamma_2$), and
  `aff2DBridge q · s = aff2DGamma3 (s - 1) q _ _` ($\in \Gamma_3$) for all $s \notin \{0, 1\}$,
  providing an explicit smooth deformation of every element of $\Gamma_1$ (and every $\mu = -1$
  element of $\Gamma_2$) immediately leaving its stratum into $\Gamma_3$.
- In the proof of `\label{def1}`, the middle display carries a sign typo `-b - f(s) a ln a`
  instead of `-b + f(s) a ln a`; `aff2DGamma1_conjAction` proves the exact identity with `+`.
-/

public section

noncomputable section

open Function Manifold Matrix TauCeti.Lie LieCohomology
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2512_12973

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. The 2D matrix Lie group `Aff2D` -/

/-- The two-dimensional connected and simply connected real matrix Lie group
`G = { [[a, b], [0, a⁻¹]] | a > 0, b ∈ ℝ }`. -/
@[expose] def Aff2D : Type :=
  {M : Matrix (Fin 2) (Fin 2) ℝ // 0 < M 0 0 ∧ M 1 0 = 0 ∧ M 0 0 * M 1 1 = 1}

namespace Aff2D

/-- Construct an element of `Aff2D` from a positive diagonal entry `a > 0` and an upper-right
entry `b : ℝ`. -/
@[expose] def mk (a : ℝ) (ha : 0 < a) (b : ℝ) : Aff2D :=
  ⟨Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => 0
    | 1, 1 => a⁻¹,
    ⟨ha, rfl, mul_inv_cancel₀ ha.ne'⟩⟩

/-- The upper-left positive diagonal entry `a = M 0 0` of `g : Aff2D`. -/
@[expose] def diag (g : Aff2D) : ℝ := g.1 0 0

/-- The upper-right entry `b = M 0 1` of `g : Aff2D`. -/
@[expose] def offDiag (g : Aff2D) : ℝ := g.1 0 1

/-- The upper-left entry `g.diag` is strictly positive. -/
theorem diag_pos (g : Aff2D) : 0 < g.diag := g.2.1

/-- The upper-left entry `g.diag` is nonzero. -/
theorem diag_ne_zero (g : Aff2D) : g.diag ≠ 0 := g.diag_pos.ne'

@[simp, grind =]
theorem val_00 (g : Aff2D) : g.1 0 0 = g.diag := rfl

@[simp, grind =]
theorem val_01 (g : Aff2D) : g.1 0 1 = g.offDiag := rfl

@[simp, grind =]
theorem val_10 (g : Aff2D) : g.1 1 0 = 0 := g.2.2.1

@[simp, grind =]
theorem val_11 (g : Aff2D) : g.1 1 1 = g.diag⁻¹ := by
  have h : g.diag * g.1 1 1 = 1 := g.2.2.2
  exact eq_inv_of_mul_eq_one_right h

@[simp, grind =]
theorem diag_mk (a : ℝ) (ha : 0 < a) (b : ℝ) : (mk a ha b).diag = a := rfl

@[simp, grind =]
theorem offDiag_mk (a : ℝ) (ha : 0 < a) (b : ℝ) : (mk a ha b).offDiag = b := rfl

/-- Two elements of `Aff2D` are equal if and only if their `diag` and `offDiag` entries agree. -/
@[ext]
theorem ext_coords {g₁ g₂ : Aff2D} (hd : g₁.diag = g₂.diag) (ho : g₁.offDiag = g₂.offDiag) :
    g₁ = g₂ := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact hd
  · exact ho
  · simp
  · simp [hd]

@[simp]
theorem mk_diag_offDiag (g : Aff2D) : mk g.diag g.diag_pos g.offDiag = g :=
  ext_coords rfl rfl

/-- Group structure on `Aff2D` induced by genuine `2 × 2` matrix multiplication and inversion. -/
instance instGroup : Group Aff2D where
  mul g₁ g₂ := ⟨g₁.1 * g₂.1, by
    have h00 : (g₁.1 * g₂.1) 0 0 = g₁.diag * g₂.diag := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have h10 : (g₁.1 * g₂.1) 1 0 = 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have h11 : (g₁.1 * g₂.1) 1 1 = g₁.diag⁻¹ * g₂.diag⁻¹ := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨h00 ▸ mul_pos g₁.diag_pos g₂.diag_pos, h10, ?_⟩
    rw [h00, h11]
    have h1 := g₁.diag_ne_zero
    have h2 := g₂.diag_ne_zero
    field_simp⟩
  one := ⟨1, by simp⟩
  inv g := mk g.diag⁻¹ (inv_pos.mpr g.diag_pos) (-g.offDiag)
  mul_assoc g₁ g₂ g₃ := Subtype.ext (Matrix.mul_assoc g₁.1 g₂.1 g₃.1)
  one_mul g := Subtype.ext (Matrix.one_mul g.1)
  mul_one g := Subtype.ext (Matrix.mul_one g.1)
  inv_mul_cancel g := Subtype.ext
    (show (mk g.diag⁻¹ (inv_pos.mpr g.diag_pos) (-g.offDiag)).1 * g.1 = 1 by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mk, g.diag_ne_zero]
      ring)

@[simp, grind =]
theorem val_one : (1 : Aff2D).1 = 1 := rfl

@[simp, grind =]
theorem val_mul (g₁ g₂ : Aff2D) : (g₁ * g₂).1 = g₁.1 * g₂.1 := rfl

@[simp, grind =]
theorem val_inv_mul (g : Aff2D) : g⁻¹.1 * g.1 = 1 := by
  have h := congrArg Subtype.val (inv_mul_cancel g)
  simpa only [val_mul, val_one] using h

@[simp, grind =]
theorem val_mul_inv (g : Aff2D) : g.1 * g⁻¹.1 = 1 := by
  have h := congrArg Subtype.val (mul_inv_cancel g)
  simpa only [val_mul, val_one] using h

@[simp, grind =]
theorem diag_one : (1 : Aff2D).diag = 1 := rfl

@[simp, grind =]
theorem offDiag_one : (1 : Aff2D).offDiag = 0 := rfl

@[simp, grind =]
theorem diag_mul (g₁ g₂ : Aff2D) : (g₁ * g₂).diag = g₁.diag * g₂.diag := by
  change (g₁.1 * g₂.1) 0 0 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =]
theorem offDiag_mul (g₁ g₂ : Aff2D) :
    (g₁ * g₂).offDiag = g₁.diag * g₂.offDiag + g₁.offDiag * g₂.diag⁻¹ := by
  change (g₁.1 * g₂.1) 0 1 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =]
theorem diag_inv (g : Aff2D) : g⁻¹.diag = g.diag⁻¹ := rfl

@[simp, grind =]
theorem offDiag_inv (g : Aff2D) : g⁻¹.offDiag = -g.offDiag := rfl

theorem diag_conj (g h : Aff2D) : (g * h * g⁻¹).diag = h.diag := by
  have hg := g.diag_ne_zero
  simp only [diag_mul, diag_inv]
  field_simp

theorem offDiag_conj (g h : Aff2D) :
    (g * h * g⁻¹).offDiag =
      g.diag ^ 2 * h.offDiag + g.diag * g.offDiag * (h.diag⁻¹ - h.diag) := by
  simp only [offDiag_mul, diag_mul, diag_inv, offDiag_inv, inv_inv]
  ring

/-! ### 2. Subspace topology, global coordinates, manifold and Lie group structure -/

/-- Subspace topology on `Aff2D` inherited from `Matrix (Fin 2) (Fin 2) ℝ`. -/
instance instTopologicalSpace : TopologicalSpace Aff2D :=
  inferInstanceAs (TopologicalSpace
    {M : Matrix (Fin 2) (Fin 2) ℝ // 0 < M 0 0 ∧ M 1 0 = 0 ∧ M 0 0 * M 1 1 = 1})

/-- `Aff2D` is Hausdorff as a subspace of `Matrix (Fin 2) (Fin 2) ℝ`. -/
instance instT2Space : T2Space Aff2D :=
  inferInstanceAs (T2Space
    {M : Matrix (Fin 2) (Fin 2) ℝ // 0 < M 0 0 ∧ M 1 0 = 0 ∧ M 0 0 * M 1 1 = 1})

/-- Global coordinate homeomorphism `Aff2D ≃ₜ ℝ × ℝ`, sending `[[a, b], [0, a⁻¹]]` to
`(Real.log a, b)`. -/
@[expose] def toCoord : Aff2D ≃ₜ ℝ × ℝ where
  toFun g := (Real.log g.diag, g.offDiag)
  invFun p := mk (Real.exp p.1) (Real.exp_pos p.1) p.2
  left_inv g := by
    apply ext_coords
    · simp [Real.exp_log g.diag_pos]
    · simp
  right_inv p := by
    ext
    · simp
    · simp
  continuous_toFun := by
    have hrow0 : Continuous fun g : Aff2D ↦ g.1 0 :=
      (continuous_apply (0 : Fin 2)).comp continuous_subtype_val
    have h00 : Continuous fun g : Aff2D ↦ g.diag :=
      (continuous_apply (0 : Fin 2)).comp hrow0
    have h01 : Continuous fun g : Aff2D ↦ g.offDiag :=
      (continuous_apply (1 : Fin 2)).comp hrow0
    refine Continuous.prodMk ?_ h01
    refine continuous_iff_continuousAt.mpr fun g ↦ ?_
    exact (Real.continuousAt_log g.diag_ne_zero).comp h00.continuousAt
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact Real.continuous_exp.comp continuous_fst
    · exact continuous_snd
    · exact continuous_const
    · exact (Real.continuous_exp.comp continuous_fst).inv₀ fun p ↦ (Real.exp_pos p.1).ne'

@[simp, grind =]
theorem toCoord_apply (g : Aff2D) : toCoord g = (Real.log g.diag, g.offDiag) := rfl

@[simp, grind =]
theorem toCoord_symm_apply (p : ℝ × ℝ) :
    toCoord.symm p = mk (Real.exp p.1) (Real.exp_pos p.1) p.2 := rfl

theorem toCoord_one : toCoord (1 : Aff2D) = (0, 0) := by
  simp

theorem toCoord_symm_zero : toCoord.symm (0, 0) = (1 : Aff2D) := by
  apply ext_coords <;> simp

/-- `Aff2D` is contractible via its global homeomorphism onto `ℝ × ℝ`. -/
instance instContractibleSpace : ContractibleSpace Aff2D :=
  toCoord.contractibleSpace

/-- `Aff2D` is connected. -/
instance instConnectedSpace : ConnectedSpace Aff2D := inferInstance

/-- `Aff2D` is simply connected since it is contractible. -/
instance instSimplyConnectedSpace : SimplyConnectedSpace Aff2D :=
  SimplyConnectedSpace.ofContractible Aff2D

/-- Global `ℝ × ℝ`-charted space structure on `Aff2D` given by the single chart `toCoord`. -/
instance instChartedSpace : ChartedSpace (ℝ × ℝ) Aff2D :=
  toCoord.toOpenPartialHomeomorph.singletonChartedSpace
    (Homeomorph.toOpenPartialHomeomorph_source toCoord)

/-- `Aff2D` is a smooth `C^∞` manifold modeled on `𝓘(ℝ, ℝ × ℝ)`. -/
instance instIsManifold : IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ Aff2D :=
  toCoord.toOpenPartialHomeomorph.isManifold_singleton
    (Homeomorph.toOpenPartialHomeomorph_source toCoord)

private theorem extChartAt_apply (g x : Aff2D) :
    extChartAt 𝓘(ℝ, ℝ × ℝ) g x = toCoord x := by
  simp [extChartAt]

private theorem extChartAt_symm_apply (g : Aff2D) (p : ℝ × ℝ) :
    (extChartAt 𝓘(ℝ, ℝ × ℝ) g).symm p = toCoord.symm p := by
  simp [extChartAt]

/-- The global coordinate map `Aff2D.toCoord` promoted to a smooth diffeomorphism
`Aff2D ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ)`. -/
@[expose] def toCoordDiffeomorph : Aff2D ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) where
  toEquiv := toCoord.toEquiv
  contMDiff_toFun := by
    rw [contMDiff_iff]
    refine ⟨toCoord.continuous, fun x y ↦ ?_⟩
    have hfun :
        (extChartAt 𝓘(ℝ, ℝ × ℝ) y ∘ ⇑toCoord.toEquiv ∘ (extChartAt 𝓘(ℝ, ℝ × ℝ) x).symm) = id := by
      funext p
      simp
    rw [hfun]
    exact contDiffOn_id
  contMDiff_invFun := by
    rw [contMDiff_iff]
    refine ⟨toCoord.symm.continuous, fun x y ↦ ?_⟩
    have hfun :
        (extChartAt 𝓘(ℝ, ℝ × ℝ) y ∘ ⇑toCoord.toEquiv.symm ∘ (extChartAt 𝓘(ℝ, ℝ × ℝ) x).symm) =
          id := by
      funext p
      simp
    rw [hfun]
    exact contDiffOn_id

@[simp, grind =]
theorem toCoordDiffeomorph_apply (g : Aff2D) : toCoordDiffeomorph g = toCoord g := rfl

@[simp, grind =]
theorem toCoordDiffeomorph_symm_apply (p : ℝ × ℝ) :
    toCoordDiffeomorph.symm p = toCoord.symm p := rfl

/-- A map `f : Aff2D → Aff2D` is `C^∞` if and only if its coordinate representation
`toCoord ∘ f ∘ toCoord.symm : ℝ × ℝ → ℝ × ℝ` is `ContDiff ℝ ∞`. -/
theorem contMDiff_iff_coord {f : Aff2D → Aff2D} :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f ↔
      ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ toCoord (f (toCoord.symm p))) := by
  constructor
  · intro hf
    rw [← contMDiff_iff_contDiff]
    exact (toCoordDiffeomorph.contMDiff.comp hf).comp toCoordDiffeomorph.symm.contMDiff
  · intro hf
    have hmf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun p : ℝ × ℝ ↦ toCoord (f (toCoord.symm p))) := hf.contMDiff
    have hcomp := (toCoordDiffeomorph.symm.contMDiff.comp hmf).comp toCoordDiffeomorph.contMDiff
    have heq : (fun g : Aff2D ↦ toCoordDiffeomorph.symm (toCoord (f (toCoord.symm
        (toCoordDiffeomorph g))))) = f := by
      funext g
      simp only [toCoordDiffeomorph_apply, toCoordDiffeomorph_symm_apply,
        Homeomorph.symm_apply_apply]
    simpa only [Function.comp_def, heq] using hcomp

private theorem mul_in_coord (p₁ p₂ : ℝ × ℝ) :
    toCoord (toCoord.symm p₁ * toCoord.symm p₂) =
      (p₁.1 + p₂.1, Real.exp p₁.1 * p₂.2 + p₁.2 * Real.exp (-p₂.1)) := by
  ext
  · simp [← Real.exp_add]
  · simp [Real.exp_neg]

private theorem inv_in_coord (p : ℝ × ℝ) :
    toCoord (toCoord.symm p)⁻¹ = (-p.1, -p.2) := by
  ext
  · simp [← Real.exp_neg]
  · simp

/-- Multiplication on `Aff2D` is `C^∞`. -/
instance instContMDiffMul : ContMDiffMul 𝓘(ℝ, ℝ × ℝ) ∞ Aff2D where
  contMDiff_mul := by
    let Φ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ :=
      fun q ↦ (q.1.1 + q.2.1, Real.exp q.1.1 * q.2.2 + q.1.2 * Real.exp (-q.2.1))
    have hΦ : ContDiff ℝ ∞ Φ := by
      have h11 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ q.1.1 :=
        contDiff_fst.comp contDiff_fst
      have h12 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ q.1.2 :=
        contDiff_snd.comp contDiff_fst
      have h21 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ q.2.1 :=
        contDiff_fst.comp contDiff_snd
      have h22 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ q.2.2 :=
        contDiff_snd.comp contDiff_snd
      exact (h11.add h21).prodMk ((h11.exp.mul h22).add (h12.mul h21.neg.exp))
    have hpair : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) ∞
        (fun p : Aff2D × Aff2D ↦ (toCoordDiffeomorph p.1, toCoordDiffeomorph p.2)) :=
      (toCoordDiffeomorph.contMDiff.comp contMDiff_fst).prodMk_space
        (toCoordDiffeomorph.contMDiff.comp contMDiff_snd)
    have hcomp : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun p : Aff2D × Aff2D ↦ toCoordDiffeomorph.symm
          (Φ (toCoordDiffeomorph p.1, toCoordDiffeomorph p.2))) :=
      toCoordDiffeomorph.symm.contMDiff.comp (hΦ.contMDiff.comp hpair)
    have heq : (fun p : Aff2D × Aff2D ↦ toCoordDiffeomorph.symm
        (Φ (toCoordDiffeomorph p.1, toCoordDiffeomorph p.2))) = fun p ↦ p.1 * p.2 := by
      funext ⟨g₁, g₂⟩
      apply toCoord.injective
      have hm := mul_in_coord (toCoord g₁) (toCoord g₂)
      simp only [toCoordDiffeomorph_apply, toCoordDiffeomorph_symm_apply,
        Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply] at hm ⊢
      exact hm.symm
    rwa [heq] at hcomp

/-- `Aff2D` is a real Lie group modeled on `𝓘(ℝ, ℝ × ℝ)`. -/
instance instLieGroup : LieGroup 𝓘(ℝ, ℝ × ℝ) ∞ Aff2D where
  contMDiff_inv := by
    rw [contMDiff_iff_coord]
    have heq : (fun p : ℝ × ℝ ↦ toCoord (toCoord.symm p)⁻¹) = fun p ↦ (-p.1, -p.2) :=
      funext inv_in_coord
    rw [heq]
    exact contDiff_fst.neg.prodMk contDiff_snd.neg

/-- Computing `mfderiv` of a map `f : Aff2D → Aff2D` at `g` directly from the Fréchet derivative
of its global coordinate representation `toCoord ∘ f ∘ toCoord.symm` at `toCoord g`. -/
theorem mfderiv_eq_of_hasFDerivAt {f : Aff2D → Aff2D} {g : Aff2D}
    {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    (hL : HasFDerivAt (fun p : ℝ × ℝ ↦ toCoord (f (toCoord.symm p))) L (toCoord g)) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f g = L := by
  have h2 : ContinuousAt (fun x ↦ toCoord (f x)) g := by
    have h := hL.continuousAt.comp (toCoord.continuous.continuousAt (x := g))
    exact h.congr (Filter.Eventually.of_forall fun x ↦ by
      simp only [Function.comp_apply, Homeomorph.symm_apply_apply])
  have hcont : ContinuousAt f g := by
    have h := ContinuousAt.comp (g := toCoord.symm) (f := fun x ↦ toCoord (f x))
      toCoord.symm.continuous.continuousAt h2
    exact h.congr (Filter.Eventually.of_forall fun x ↦ by
      simp only [Function.comp_apply, Homeomorph.symm_apply_apply])
  let L' : TangentSpace 𝓘(ℝ, ℝ × ℝ) g →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) (f g) := L
  have hmf : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f g L' := by
    refine ⟨hcont, ?_⟩
    have hfun : writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g f =
        fun p : ℝ × ℝ ↦ toCoord (f (toCoord.symm p)) := by
      funext p
      simp [writtenInExtChartAt]
    rw [hfun, extChartAt_apply]
    have hcast :
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (f g)).toContinuousLinearMap.comp
          (L'.comp (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) g).symm.toContinuousLinearMap)) = L :=
      ContinuousLinearMap.ext fun _ ↦ rfl
    rw [hcast]
    exact hL.hasFDerivWithinAt
  exact hmf.mfderiv

/-- Computing `mfderiv` of a map `f : Aff2D → E'` into a normed space at `g` from the Fréchet
derivative of `f ∘ toCoord.symm` at `toCoord g`. -/
theorem mfderiv_toNormed_eq_of_hasFDerivAt {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : Aff2D → E'} {g : Aff2D} {L : (ℝ × ℝ) →L[ℝ] E'}
    (hL : HasFDerivAt (fun p : ℝ × ℝ ↦ f (toCoord.symm p)) L (toCoord g)) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E') f g = L := by
  have hcont : ContinuousAt f g := by
    have h := hL.continuousAt.comp (toCoord.continuous.continuousAt (x := g))
    exact h.congr (Filter.Eventually.of_forall fun x ↦ by
      simp only [Function.comp_apply, Homeomorph.symm_apply_apply])
  let L' : TangentSpace 𝓘(ℝ, ℝ × ℝ) g →L[ℝ] TangentSpace 𝓘(ℝ, E') (f g) := L
  have hmf : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E') f g L' := by
    refine ⟨hcont, ?_⟩
    have hfun : writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E') g f =
        fun p : ℝ × ℝ ↦ f (toCoord.symm p) := by
      funext p
      simp [writtenInExtChartAt]
    rw [hfun, extChartAt_apply]
    have hcast :
        ((tangentSpaceCastModel 𝓘(ℝ, E') (f g)).toContinuousLinearMap.comp
          (L'.comp (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) g).symm.toContinuousLinearMap)) = L :=
      ContinuousLinearMap.ext fun _ ↦ rfl
    rw [hcast]
    exact hL.hasFDerivWithinAt
  exact hmf.mfderiv

end Aff2D

/-! ### 3. The 2D matrix Lie algebra `Aff2DLie`, `Aff2D.lieEquiv`, and Lie classification -/

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The diagonal generator `e₁ = diag(1, -1)` of the two-dimensional matrix Lie algebra. -/
@[expose] def e1Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 1, 1 => -1
    | _, _ => 0

/-- The strictly upper-triangular generator `e₂ = E₀₁` of the two-dimensional matrix Lie algebra. -/
@[expose] def e2Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | _, _ => 0

/-- The two-dimensional real matrix Lie subalgebra
`Aff2DLie = { X ∈ M₂(ℝ) | X 1 0 = 0 ∧ X 0 0 + X 1 1 = 0 }` spanned by `e1Mat` and `e2Mat`. -/
@[expose] def Aff2DLie : LieSubalgebra ℝ (Matrix (Fin 2) (Fin 2) ℝ) where
  carrier := {X | X 1 0 = 0 ∧ X 0 0 + X 1 1 = 0}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    refine ⟨by simp [hX.1, hY.1], ?_⟩
    simp only [Matrix.add_apply]
    linarith [hX.2, hY.2]
  smul_mem' c {X} hX := by
    refine ⟨by simp [hX.1], ?_⟩
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [← mul_add, hX.2, mul_zero]
  lie_mem' {X Y} hX hY := by
    change (X * Y - Y * X) 1 0 = 0 ∧ (X * Y - Y * X) 0 0 + (X * Y - Y * X) 1 1 = 0
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, hX.1, hY.1,
      mul_zero, zero_mul, add_zero, zero_add]
    constructor
    · ring
    · ring

@[simp, grind =]
theorem mem_Aff2DLie_iff (X : Matrix (Fin 2) (Fin 2) ℝ) :
    X ∈ Aff2DLie ↔ X 1 0 = 0 ∧ X 0 0 + X 1 1 = 0 := Iff.rfl

/-- The first basis vector `e₁ = diag(1, -1)` in `Aff2DLie`. -/
@[expose] def e1 : Aff2DLie := ⟨e1Mat, by simp [e1Mat]⟩

/-- The second basis vector `e₂ = E₀₁` in `Aff2DLie`. -/
@[expose] def e2 : Aff2DLie := ⟨e2Mat, by simp [e2Mat]⟩

namespace Aff2DLie

@[simp, grind =]
theorem e1_val_00 : (e1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := rfl

@[simp, grind =]
theorem e1_val_01 : (e1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := rfl

@[simp, grind =]
theorem e1_val_10 : (e1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := rfl

@[simp, grind =]
theorem e1_val_11 : (e1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = -1 := rfl

@[simp, grind =]
theorem e2_val_00 : (e2 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 := rfl

@[simp, grind =]
theorem e2_val_01 : (e2 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 1 := rfl

@[simp, grind =]
theorem e2_val_10 : (e2 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := rfl

@[simp, grind =]
theorem e2_val_11 : (e2 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 := rfl

/-- Two elements of `Aff2DLie` are equal iff their `(0, 0)` and `(0, 1)` entries agree. -/
@[ext]
theorem ext_coords {X Y : Aff2DLie} (h0 : X.1 0 0 = Y.1 0 0) (h1 : X.1 0 1 = Y.1 0 1) :
    X = Y := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact h0
  · exact h1
  · exact X.2.1.trans Y.2.1.symm
  · change X.1 1 1 = Y.1 1 1
    linarith [X.2.2, Y.2.2, h0]

/-- Every element `X : Aff2DLie` decomposes uniquely as `X.1 0 0 • e1 + X.1 0 1 • e2`. -/
theorem eq_smul_e1_add_smul_e2 (X : Aff2DLie) : X = X.1 0 0 • e1 + X.1 0 1 • e2 := by
  apply ext_coords <;> simp

/-- The defining Lie bracket relation `[e₁, e₂] = 2 e₂` in `Aff2DLie`. -/
@[simp]
theorem bracket_e1_e2 : ⁅e1, e2⁆ = (2 : ℝ) • e2 := by
  apply ext_coords
  · change (e1Mat * e2Mat - e2Mat * e1Mat) 0 0 = _
    simp [e1Mat, e2Mat, Matrix.mul_apply, Fin.sum_univ_two]
  · change (e1Mat * e2Mat - e2Mat * e1Mat) 0 1 = _
    simp [e1Mat, e2Mat, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num

@[simp]
theorem bracket_e2_e1 : ⁅e2, e1⁆ = (-2 : ℝ) • e2 := by
  rw [← lie_skew, bracket_e1_e2, neg_smul]

/-- Coordinate formula for the Lie bracket in `Aff2DLie`. -/
theorem bracket_smul (x₁ y₁ x₂ y₂ : ℝ) :
    ⁅x₁ • e1 + y₁ • e2, x₂ • e1 + y₂ • e2⁆ = (2 * (x₁ * y₂ - y₁ * x₂)) • e2 := by
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero, zero_add,
    bracket_e1_e2, bracket_e2_e1, smul_smul, ← add_smul]
  congr 1
  ring

/-- Linear equivalence `(ℝ × ℝ) ≃ₗ[ℝ] Aff2DLie` sending `(x, y)` to `x • e1 + y • e2`. -/
@[expose] def coordEquiv : (ℝ × ℝ) ≃ₗ[ℝ] Aff2DLie where
  toFun p := p.1 • e1 + p.2 • e2
  invFun X := (X.1 0 0, X.1 0 1)
  map_add' p q := by apply ext_coords <;> simp
  map_smul' c p := by apply ext_coords <;> simp
  left_inv p := by ext <;> simp
  right_inv X := (eq_smul_e1_add_smul_e2 X).symm

@[simp, grind =]
theorem coordEquiv_apply (p : ℝ × ℝ) : coordEquiv p = p.1 • e1 + p.2 • e2 := rfl

@[simp, grind =]
theorem coordEquiv_symm_apply (X : Aff2DLie) : coordEquiv.symm X = (X.1 0 0, X.1 0 1) := rfl

/-- Classification of Lie algebra crossed homomorphisms on `Aff2DLie` with respect to the
adjoint action `LieDerivation.ad ℝ Aff2DLie` (equivalently `LieAlgebra.ad ℝ Aff2DLie`). -/
theorem classify_lieCrossedHom (d : LieCrossedHom (LieDerivation.ad ℝ Aff2DLie)) :
    (∃ μ lam : ℝ, ∀ x y : ℝ, d (x • e1 + y • e2) = (lam * x + μ * y) • e2) ∨
      (∃ p q : ℝ, p ≠ 0 ∧ ∀ x y : ℝ, d (x • e1 + y • e2) = (p * x) • e1 + (q * x - y) • e2) := by
  let d11 : ℝ := (d e1).1 0 0
  let d21 : ℝ := (d e1).1 0 1
  let d12 : ℝ := (d e2).1 0 0
  let d22 : ℝ := (d e2).1 0 1
  have hde1 : d e1 = d11 • e1 + d21 • e2 := eq_smul_e1_add_smul_e2 (d e1)
  have hde2 : d e2 = d12 • e1 + d22 • e2 := eq_smul_e1_add_smul_e2 (d e2)
  have hcoc := d.map_lie e1 e2
  rw [bracket_e1_e2, map_smul, LieDerivation.ad_apply_apply, LieDerivation.ad_apply_apply,
    hde1, hde2] at hcoc
  have h1 : ⁅e1, d12 • e1 + d22 • e2⁆ = (2 * d22) • e2 := by
    simpa [one_smul, zero_smul] using bracket_smul 1 0 d12 d22
  have h2 : ⁅e2, d11 • e1 + d21 • e2⁆ = (-2 * d11) • e2 := by
    simpa [one_smul, zero_smul] using bracket_smul 0 1 d11 d21
  have h3 : ⁅d11 • e1 + d21 • e2, d12 • e1 + d22 • e2⁆ = (2 * (d11 * d22 - d21 * d12)) • e2 :=
    bracket_smul d11 d21 d12 d22
  rw [h1, h2, h3] at hcoc
  have h00 : 2 * d12 = 0 := by
    have := congrArg (fun X : Aff2DLie ↦ X.1 0 0) hcoc
    simpa using this
  have h01 : 2 * d22 = 2 * d22 - (-2 * d11) + 2 * (d11 * d22 - d21 * d12) := by
    have := congrArg (fun X : Aff2DLie ↦ X.1 0 1) hcoc
    simpa using this
  have hd12 : d12 = 0 := by linarith
  have hprod : d11 * (1 + d22) = 0 := by
    rw [hd12] at h01
    linarith
  by_cases hp : d11 = 0
  · left
    refine ⟨d22, d21, fun x y ↦ ?_⟩
    rw [map_add, map_smul, map_smul, hde1, hde2, hp, hd12]
    apply ext_coords
    · simp
    · simp
      ring
  · right
    have hd22' : 1 + d22 = 0 := (mul_eq_zero.mp hprod).resolve_left hp
    have hd22 : d22 = -1 := by linarith
    refine ⟨d11, d21, hp, fun x y ↦ ?_⟩
    rw [map_add, map_smul, map_smul, hde1, hde2, hd12, hd22]
    apply ext_coords
    · simp
      ring
    · simp
      ring

end Aff2DLie

namespace Aff2D

/-- Explicit formula for the tangent adjoint representation `tangentAd g` on `Aff2D` in the
global `toCoord` model space `ℝ × ℝ`. -/
theorem tangentAd_apply (g : Aff2D) (v : ℝ × ℝ) :
    (show ℝ × ℝ from tangentAd (I := 𝓘(ℝ, ℝ × ℝ)) g (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2D)) =
      (v.1, g.diag ^ 2 * v.2 - 2 * g.diag * g.offDiag * v.1) := by
  have hfun : (fun p : ℝ × ℝ ↦ toCoord (conjDiffeomorph (I := 𝓘(ℝ, ℝ × ℝ)) (n := 1) g
      (toCoord.symm p))) =
      fun p : ℝ × ℝ ↦ (p.1, g.diag ^ 2 * p.2 + g.diag * g.offDiag * (Real.exp (-p.1) -
        Real.exp p.1)) := by
    funext p
    have hg := g.diag_ne_zero
    ext
    · simp only [toCoord_apply, conjDiffeomorph_apply, diag_conj, toCoord_symm_apply, diag_mk,
        Real.log_exp]
    · simp only [toCoord_apply, conjDiffeomorph_apply, offDiag_conj, toCoord_symm_apply, diag_mk,
        offDiag_mk, Real.exp_neg]
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((g.diag ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ -
        (2 * g.diag * g.offDiag) • ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hderiv : HasFDerivAt
      (fun p : ℝ × ℝ ↦ toCoord (conjDiffeomorph (I := 𝓘(ℝ, ℝ × ℝ)) (n := 1) g (toCoord.symm p)))
      L (toCoord (1 : Aff2D)) := by
    rw [hfun, toCoord_one]
    have hf1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
      hasFDerivAt_fst
    have hf2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
      hasFDerivAt_snd
    have hexp_pos := hf1.exp
    have hexp_neg := hf1.neg.exp
    have hdiff := (hf2.const_mul (g.diag ^ 2)).add
      ((hexp_neg.sub hexp_pos).const_mul (g.diag * g.offDiag))
    refine hf1.prodMk (hdiff.congr_fderiv ?_)
    apply ContinuousLinearMap.ext
    intro w
    simp
    ring
  have hmf : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (conjDiffeomorph (I := 𝓘(ℝ, ℝ × ℝ)) (n := 1) g) 1 =
      L := mfderiv_eq_of_hasFDerivAt hderiv
  have ht : (show ℝ × ℝ from tangentAd (I := 𝓘(ℝ, ℝ × ℝ)) g
      (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2D)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (conjDiffeomorph (I := 𝓘(ℝ, ℝ × ℝ)) (n := 1) g) 1 v := by
    have h1 := TauCeti.Lie.tangentAd_apply (I := 𝓘(ℝ, ℝ × ℝ)) g
      (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2D)
    have h2 := adjointContinuousLinearMap_apply (I := 𝓘(ℝ, ℝ × ℝ)) g
      (v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2D)
    exact congrArg (fun x : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2D ↦ show ℝ × ℝ from x) (h1.trans h2)
  rw [ht, hmf]
  rfl

private theorem groupLieAlgebra_bracket (u v : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2D) :
    (show ℝ × ℝ from (⁅u, v⁆ : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2D)) =
      (0, 2 * ((show ℝ × ℝ from u).1 * (show ℝ × ℝ from v).2 -
        (show ℝ × ℝ from u).2 * (show ℝ × ℝ from v).1)) := by
  let u₀ : ℝ × ℝ := u
  let v₀ : ℝ × ℝ := v
  have hmvf := mvfderiv_tangentAd_apply_one (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D) u v
  dsimp only at hmvf
  rw [mvfderiv_apply_eq_mfderiv_apply (I := 𝓘(ℝ, ℝ × ℝ))
    (f := fun g : Aff2D ↦ show ℝ × ℝ from tangentAd (I := 𝓘(ℝ, ℝ × ℝ)) g v)] at hmvf
  rw [LieAlgebra.ad_apply] at hmvf
  rw [← hmvf]
  have hfun : (fun p : ℝ × ℝ ↦
      show ℝ × ℝ from tangentAd (I := 𝓘(ℝ, ℝ × ℝ)) (toCoord.symm p) v) =
      fun p : ℝ × ℝ ↦ (v₀.1, Real.exp (2 * p.1) * v₀.2 - 2 * Real.exp p.1 * p.2 * v₀.1) := by
    funext p
    have ht := Aff2D.tangentAd_apply (toCoord.symm p) v₀
    refine ht.trans ?_
    ext
    · rfl
    · simp only [toCoord_symm_apply, diag_mk, offDiag_mk, ← Real.exp_nat_mul]
      norm_cast
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod
      ((2 * v₀.2) • ContinuousLinearMap.fst ℝ ℝ ℝ - (2 * v₀.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hderiv : HasFDerivAt
      (fun p : ℝ × ℝ ↦
        show ℝ × ℝ from tangentAd (I := 𝓘(ℝ, ℝ × ℝ)) (toCoord.symm p) v)
      L (toCoord (1 : Aff2D)) := by
    rw [hfun, toCoord_one]
    have hf1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
      hasFDerivAt_fst
    have hf2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
      hasFDerivAt_snd
    have hexp1 := hf1.exp
    have hexp2 := (hf1.const_mul (2 : ℝ)).exp
    have hterm1 := hexp2.mul_const v₀.2
    have hterm2 := ((hexp1.const_mul (2 : ℝ)).mul hf2).mul_const v₀.1
    refine (hasFDerivAt_const v₀.1 (0, 0)).prodMk ((hterm1.sub hterm2).congr_fderiv ?_)
    apply ContinuousLinearMap.ext
    intro w
    simp
    ring
  have hmf := mfderiv_toNormed_eq_of_hasFDerivAt
    (f := fun g : Aff2D ↦ show ℝ × ℝ from tangentAd (I := 𝓘(ℝ, ℝ × ℝ)) g v) hderiv
  rw [hmf]
  apply Prod.ext
  · rfl
  · change (2 * v₀.2) * u₀.1 - (2 * v₀.1) * u₀.2 = _
    ring

/-- Canonical Lie algebra isomorphism between the Lie algebra of left-invariant derivations on
`Aff2D` and the concrete matrix Lie algebra `Aff2DLie`, intertwining the model-space coordinates
`(x, y)` with `x • e1 + y • e2`. -/
@[expose] def lieEquiv : LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ) Aff2D ≃ₗ⁅ℝ⁆ Aff2DLie :=
  { (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
      (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D)).toLinearEquiv.trans Aff2DLie.coordEquiv with
    map_lie' := fun {X Y} ↦ by
      let eLie := leftInvariantDerivationLieEquivGroupLieAlgebra
        (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D) BoundarylessManifold.isInteriorPoint
      let eIso := leftInvariantDerivationLinearIsometryEquivModelVectorSpace
        (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D)
      have hXY : eIso ⁅X, Y⁆ =
          (show ℝ × ℝ from (⁅eLie X, eLie Y⁆ : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ) Aff2D)) := by
        rw [leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply_eq_lieEquiv_apply,
          LieEquiv.map_lie]
      have hX : (show ℝ × ℝ from eLie X) = eIso X :=
        (leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply_eq_lieEquiv_apply X).symm
      have hY : (show ℝ × ℝ from eLie Y) = eIso Y :=
        (leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply_eq_lieEquiv_apply Y).symm
      change Aff2DLie.coordEquiv (eIso ⁅X, Y⁆) =
        ⁅Aff2DLie.coordEquiv (eIso X), Aff2DLie.coordEquiv (eIso Y)⁆
      rw [hXY, groupLieAlgebra_bracket (eLie X) (eLie Y), hX, hY,
        Aff2DLie.coordEquiv_apply, Aff2DLie.coordEquiv_apply, Aff2DLie.coordEquiv_apply,
        Aff2DLie.bracket_smul]
      simp }

/-- Under `leftInvariantDerivationLinearIsometryEquivModelVectorSpace`,
`lieEquiv.symm (x • e1 + y • e2)` corresponds to `(x, y) ∈ ℝ × ℝ`. -/
theorem modelSpaceEquiv_lieEquiv_symm (x y : ℝ) :
    leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D)
      (lieEquiv.symm (x • e1 + y • e2)) = (x, y) := by
  let eIso := leftInvariantDerivationLinearIsometryEquivModelVectorSpace
    (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D)
  change eIso (eIso.symm (Aff2DLie.coordEquiv.symm (Aff2DLie.coordEquiv (x, y)))) = (x, y)
  rw [eIso.apply_symm_apply, Aff2DLie.coordEquiv.symm_apply_apply]

/-- Classification of Lie algebra crossed homomorphisms on
`LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ) Aff2D` with respect to the infinitesimal conjugation action
`(SmoothAutHom.conj).toLieDerivationHom`. -/
theorem classify_lieCrossedHom
    (d : LieCrossedHom (SmoothAutHom.conj (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D)).toLieDerivationHom) :
    (∃ μ lam : ℝ, ∀ x y : ℝ,
      lieEquiv (d (lieEquiv.symm (x • e1 + y • e2))) = (lam * x + μ * y) • e2) ∨
      (∃ p q : ℝ, p ≠ 0 ∧ ∀ x y : ℝ,
        lieEquiv (d (lieEquiv.symm (x • e1 + y • e2))) = (p * x) • e1 + (q * x - y) • e2) := by
  let d' : LieCrossedHom (LieDerivation.ad ℝ Aff2DLie) :=
    { toLinearMap := lieEquiv.toLinearMap.comp (d.toLinearMap.comp lieEquiv.symm.toLinearMap)
      map_lie' := fun X Y ↦ by
        simp only [LinearMap.comp_apply, LieDerivation.ad_apply_apply]
        change lieEquiv (d (lieEquiv.symm ⁅X, Y⁆)) =
          ⁅X, lieEquiv (d (lieEquiv.symm Y))⁆ - ⁅Y, lieEquiv (d (lieEquiv.symm X))⁆ +
            ⁅lieEquiv (d (lieEquiv.symm X)), lieEquiv (d (lieEquiv.symm Y))⁆
        rw [lieEquiv.symm.map_lie, d.map_lie, SmoothAutHom.toLieDerivationHom_conj,
          SmoothAutHom.toLieDerivationHom_conj, map_add, map_sub, lieEquiv.map_lie,
          lieEquiv.map_lie, lieEquiv.map_lie, lieEquiv.apply_symm_apply,
          lieEquiv.apply_symm_apply] }
  exact Aff2DLie.classify_lieCrossedHom d'

end Aff2D

/-! ### 4. The three smooth crossed homomorphism families `Γ₁, Γ₂, Γ₃` -/

/-- Family `Γ₁`: `g ↦ [[a⁻¹, -b + q a log a], [0, a]]` as a smooth crossed homomorphism on `Aff2D`
for the conjugation action. -/
@[expose] def aff2DGamma1 (q : ℝ) :
    SmoothCrossedHom (SmoothAutHom.conj (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D)) where
  toFun g := Aff2D.mk g.diag⁻¹ (inv_pos.mpr g.diag_pos) (-g.offDiag + q * g.diag * Real.log g.diag)
  contMDiff_toFun := by
    rw [Aff2D.contMDiff_iff_coord]
    have heq : (fun p : ℝ × ℝ ↦ Aff2D.toCoord (Aff2D.mk (Aff2D.toCoord.symm p).diag⁻¹
        (inv_pos.mpr (Aff2D.toCoord.symm p).diag_pos)
        (-(Aff2D.toCoord.symm p).offDiag + q * (Aff2D.toCoord.symm p).diag *
          Real.log (Aff2D.toCoord.symm p).diag))) =
        fun p : ℝ × ℝ ↦ (-p.1, -p.2 + q * Real.exp p.1 * p.1) := by
      funext p
      apply Prod.ext
      · simp [← Real.exp_neg]
      · simp
    rw [heq]
    exact contDiff_fst.neg.prodMk
      (contDiff_snd.neg.add ((contDiff_const.mul contDiff_fst.exp).mul contDiff_fst))
  map_mul' g₁ g₂ := by
    have h1 := g₁.diag_ne_zero
    have h2 := g₂.diag_ne_zero
    apply Aff2D.ext_coords
    · simp only [SmoothAutHom.conj_apply, Aff2D.diag_mk, Aff2D.diag_mul, Aff2D.diag_inv]
      field_simp
    · simp only [SmoothAutHom.conj_apply, Aff2D.offDiag_mk, Aff2D.offDiag_mul, Aff2D.diag_mul,
        Aff2D.diag_inv, Aff2D.offDiag_inv, Aff2D.diag_mk, inv_inv]
      rw [Real.log_mul h1 h2]
      field_simp
      ring

@[simp, grind =]
theorem aff2DGamma1_diag (q : ℝ) (g : Aff2D) : (aff2DGamma1 q g).diag = g.diag⁻¹ := rfl

@[simp, grind =]
theorem aff2DGamma1_offDiag (q : ℝ) (g : Aff2D) :
    (aff2DGamma1 q g).offDiag = -g.offDiag + q * g.diag * Real.log g.diag := rfl

/-- Family `Γ₂`: `g ↦ [[1, μ a b + (λ / 2)(a² - 1)], [0, 1]]` as a smooth crossed homomorphism on
`Aff2D` for the conjugation action. -/
@[expose] def aff2DGamma2 (μ lam : ℝ) :
    SmoothCrossedHom (SmoothAutHom.conj (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D)) where
  toFun g := Aff2D.mk 1 zero_lt_one (μ * g.diag * g.offDiag + (lam / 2) * (g.diag ^ 2 - 1))
  contMDiff_toFun := by
    rw [Aff2D.contMDiff_iff_coord]
    have heq : (fun p : ℝ × ℝ ↦ Aff2D.toCoord (Aff2D.mk 1 zero_lt_one
        (μ * (Aff2D.toCoord.symm p).diag * (Aff2D.toCoord.symm p).offDiag +
          (lam / 2) * ((Aff2D.toCoord.symm p).diag ^ 2 - 1)))) =
        fun p : ℝ × ℝ ↦ (0, μ * Real.exp p.1 * p.2 + (lam / 2) * (Real.exp p.1 ^ 2 - 1)) := by
      funext p
      apply Prod.ext <;> simp
    rw [heq]
    exact contDiff_const.prodMk
      (((contDiff_const.mul contDiff_fst.exp).mul contDiff_snd).add
        (contDiff_const.mul ((contDiff_fst.exp.pow 2).sub contDiff_const)))
  map_mul' g₁ g₂ := by
    have h1 := g₁.diag_ne_zero
    have h2 := g₂.diag_ne_zero
    apply Aff2D.ext_coords
    · simp only [SmoothAutHom.conj_apply, Aff2D.diag_mk, Aff2D.diag_mul, Aff2D.diag_inv]
      field_simp
    · simp only [SmoothAutHom.conj_apply, Aff2D.offDiag_mk, Aff2D.offDiag_mul, Aff2D.diag_mul,
        Aff2D.diag_inv, Aff2D.offDiag_inv, Aff2D.diag_mk, inv_inv]
      field_simp
      ring

@[simp, grind =]
theorem aff2DGamma2_diag (μ lam : ℝ) (g : Aff2D) : (aff2DGamma2 μ lam g).diag = 1 := rfl

@[simp, grind =]
theorem aff2DGamma2_offDiag (μ lam : ℝ) (g : Aff2D) :
    (aff2DGamma2 μ lam g).offDiag =
      μ * g.diag * g.offDiag + (lam / 2) * (g.diag ^ 2 - 1) := rfl

/-- Family `Γ₃`: `g ↦ [[a^p, q (a^(2+p) - a^(-p)) / (2(p+1)) - b a^(1+p)], [0, a^(-p)]]` for
`p ≠ 0, -1`, as a smooth crossed homomorphism on `Aff2D` for the conjugation action. -/
@[expose] def aff2DGamma3 (p q : ℝ) (_hp0 : p ≠ 0) (hp1 : p ≠ -1) :
    SmoothCrossedHom (SmoothAutHom.conj (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D)) where
  toFun g := Aff2D.mk (g.diag ^ p) (Real.rpow_pos_of_pos g.diag_pos p)
    (q * (g.diag ^ (2 + p) - g.diag ^ (-p)) / (2 * (p + 1)) - g.offDiag * g.diag ^ (1 + p))
  contMDiff_toFun := by
    rw [Aff2D.contMDiff_iff_coord]
    have heq : (fun u : ℝ × ℝ ↦ Aff2D.toCoord (Aff2D.mk ((Aff2D.toCoord.symm u).diag ^ p)
        (Real.rpow_pos_of_pos (Aff2D.toCoord.symm u).diag_pos p)
        (q * ((Aff2D.toCoord.symm u).diag ^ (2 + p) - (Aff2D.toCoord.symm u).diag ^ (-p)) /
          (2 * (p + 1)) - (Aff2D.toCoord.symm u).offDiag *
          (Aff2D.toCoord.symm u).diag ^ (1 + p)))) =
        fun u : ℝ × ℝ ↦ (p * u.1,
          q * (Real.exp ((2 + p) * u.1) - Real.exp ((-p) * u.1)) / (2 * (p + 1)) -
            u.2 * Real.exp ((1 + p) * u.1)) := by
      funext u
      apply Prod.ext
      · simp only [Aff2D.toCoord_apply, Aff2D.diag_mk, Aff2D.toCoord_symm_apply,
          ← Real.exp_mul, Real.log_exp]
        ring
      · simp only [Aff2D.toCoord_apply, Aff2D.offDiag_mk, Aff2D.toCoord_symm_apply,
          Aff2D.diag_mk, ← Real.exp_mul]
        ring_nf
    rw [heq]
    exact (contDiff_const.mul contDiff_fst).prodMk
      (((contDiff_const.mul (((contDiff_const.mul contDiff_fst).exp).sub
        ((contDiff_const.mul contDiff_fst).exp))).div_const (2 * (p + 1))).sub
        (contDiff_snd.mul ((contDiff_const.mul contDiff_fst).exp)))
  map_mul' g₁ g₂ := by
    have ha1 : 0 < g₁.diag := g₁.diag_pos
    have ha2 : 0 < g₂.diag := g₂.diag_pos
    have h1 := g₁.diag_ne_zero
    have h2 := g₂.diag_ne_zero
    apply Aff2D.ext_coords
    · simp only [SmoothAutHom.conj_apply, Aff2D.diag_mk, Aff2D.diag_mul, Aff2D.diag_inv]
      rw [Real.mul_rpow ha1.le ha2.le]
      field_simp
    · simp only [SmoothAutHom.conj_apply, Aff2D.offDiag_mk, Aff2D.offDiag_mul, Aff2D.diag_mul,
        Aff2D.diag_inv, Aff2D.offDiag_inv, Aff2D.diag_mk, inv_inv]
      rw [Real.mul_rpow ha1.le ha2.le, Real.mul_rpow ha1.le ha2.le, Real.mul_rpow ha1.le ha2.le]
      have h12 : g₁.diag ^ (2 + p) = g₁.diag ^ p * g₁.diag ^ 2 := by
        rw [add_comm, Real.rpow_add ha1, Real.rpow_two]
      have h11 : g₁.diag ^ (1 + p) = g₁.diag ^ p * g₁.diag := by
        rw [add_comm, Real.rpow_add ha1, Real.rpow_one]
      have hg2p : g₂.diag ^ (1 + p) = g₂.diag ^ p * g₂.diag := by
        rw [add_comm, Real.rpow_add ha2, Real.rpow_one]
      have h2m : g₂.diag ^ (-p) = (g₂.diag ^ p)⁻¹ := Real.rpow_neg ha2.le p
      have hg2pne : g₂.diag ^ p ≠ 0 := (Real.rpow_pos_of_pos ha2 p).ne'
      have hden : (2 * (p + 1) : ℝ) ≠ 0 := by
        intro h0
        exact hp1 (by linarith)
      rw [h12, h11, hg2p, h2m]
      field_simp
      ring

@[simp, grind =]
theorem aff2DGamma3_diag (p q : ℝ) (hp0 : p ≠ 0) (hp1 : p ≠ -1) (g : Aff2D) :
    (aff2DGamma3 p q hp0 hp1 g).diag = g.diag ^ p := rfl

@[simp, grind =]
theorem aff2DGamma3_offDiag (p q : ℝ) (hp0 : p ≠ 0) (hp1 : p ≠ -1) (g : Aff2D) :
    (aff2DGamma3 p q hp0 hp1 g).offDiag =
      q * (g.diag ^ (2 + p) - g.diag ^ (-p)) / (2 * (p + 1)) -
        g.offDiag * g.diag ^ (1 + p) := rfl

/-- The set `Γ₁` of smooth crossed homomorphisms on `Aff2D`. -/
@[expose] def aff2DGamma1Set :
    Set (SmoothCrossedHom (SmoothAutHom.conj (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D))) :=
  {D | ∃ q : ℝ, D = aff2DGamma1 q}

/-- The set `Γ₂` of smooth crossed homomorphisms on `Aff2D`. -/
@[expose] def aff2DGamma2Set :
    Set (SmoothCrossedHom (SmoothAutHom.conj (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D))) :=
  {D | ∃ μ lam : ℝ, D = aff2DGamma2 μ lam}

/-- The set `Γ₃` of smooth crossed homomorphisms on `Aff2D`. -/
@[expose] def aff2DGamma3Set :
    Set (SmoothCrossedHom (SmoothAutHom.conj (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D))) :=
  {D | ∃ (p q : ℝ) (hp0 : p ≠ 0) (hp1 : p ≠ -1), D = aff2DGamma3 p q hp0 hp1}

@[simp, grind =]
theorem mem_aff2DGamma1Set_iff
    {D : SmoothCrossedHom (SmoothAutHom.conj (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D))} :
    D ∈ aff2DGamma1Set ↔ ∃ q : ℝ, D = aff2DGamma1 q := Iff.rfl

@[simp, grind =]
theorem mem_aff2DGamma2Set_iff
    {D : SmoothCrossedHom (SmoothAutHom.conj (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D))} :
    D ∈ aff2DGamma2Set ↔ ∃ μ lam : ℝ, D = aff2DGamma2 μ lam := Iff.rfl

@[simp, grind =]
theorem mem_aff2DGamma3Set_iff
    {D : SmoothCrossedHom (SmoothAutHom.conj (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D))} :
    D ∈ aff2DGamma3Set ↔
      ∃ (p q : ℝ) (hp0 : p ≠ 0) (hp1 : p ≠ -1), D = aff2DGamma3 p q hp0 hp1 := Iff.rfl

private def testElem : Aff2D := Aff2D.mk (Real.exp 1) (Real.exp_pos 1) 0

/-- The families `Γ₁` and `Γ₂` are disjoint. -/
theorem disjoint_aff2DGamma1Set_aff2DGamma2Set : Disjoint aff2DGamma1Set aff2DGamma2Set := by
  rw [Set.disjoint_left]
  rintro D ⟨q, rfl⟩ ⟨μ, lam, h⟩
  have hdiag := congrArg (fun F : SmoothCrossedHom _ ↦ Real.log (F testElem).diag) h
  simp [testElem, ← Real.exp_neg] at hdiag

/-- The families `Γ₁` and `Γ₃` are disjoint. -/
theorem disjoint_aff2DGamma1Set_aff2DGamma3Set : Disjoint aff2DGamma1Set aff2DGamma3Set := by
  rw [Set.disjoint_left]
  rintro D ⟨q, rfl⟩ ⟨p, q', hp0, hp1, h⟩
  have hdiag := congrArg (fun F : SmoothCrossedHom _ ↦ Real.log (F testElem).diag) h
  simp only [aff2DGamma1_diag, aff2DGamma3_diag, testElem, Aff2D.diag_mk, ← Real.exp_neg,
    ← Real.exp_mul, Real.log_exp, one_mul] at hdiag
  exact hp1 hdiag.symm

/-- The families `Γ₂` and `Γ₃` are disjoint. -/
theorem disjoint_aff2DGamma2Set_aff2DGamma3Set : Disjoint aff2DGamma2Set aff2DGamma3Set := by
  rw [Set.disjoint_left]
  rintro D ⟨μ, lam, rfl⟩ ⟨p, q, hp0, hp1, h⟩
  have hdiag := congrArg (fun F : SmoothCrossedHom _ ↦ Real.log (F testElem).diag) h
  simp only [aff2DGamma2_diag, aff2DGamma3_diag, testElem, Aff2D.diag_mk, Real.log_one,
    ← Real.exp_mul, Real.log_exp, one_mul] at hdiag
  exact hp0 hdiag.symm

/-- Parameter injectivity of `aff2DGamma1`. -/
theorem aff2DGamma1_injective : Function.Injective aff2DGamma1 := by
  intro q₁ q₂ h
  have hoff := congrArg (fun F : SmoothCrossedHom _ ↦ (F testElem).offDiag) h
  simp only [aff2DGamma1_offDiag, testElem, Aff2D.offDiag_mk, Aff2D.diag_mk, Real.log_exp,
    neg_zero, zero_add, mul_one] at hoff
  exact mul_right_cancel₀ (Real.exp_pos 1).ne' hoff

/-- Parameter injectivity of `aff2DGamma2`. -/
theorem aff2DGamma2_injective : Function.Injective (Function.uncurry aff2DGamma2) := by
  rintro ⟨μ₁, lam₁⟩ ⟨μ₂, lam₂⟩ h
  have h1 := congrArg (fun F : SmoothCrossedHom _ ↦ (F (Aff2D.mk 1 zero_lt_one 1)).offDiag) h
  have h2 := congrArg (fun F : SmoothCrossedHom _ ↦ (F (Aff2D.mk 2 zero_lt_two 0)).offDiag) h
  simp only [Function.uncurry_apply_pair, aff2DGamma2_offDiag, Aff2D.diag_mk,
    Aff2D.offDiag_mk] at h1 h2
  ext <;> linarith

/-- Parameter injectivity of `aff2DGamma3`. -/
theorem aff2DGamma3_eq_iff {p₁ q₁ p₂ q₂ : ℝ} (hp10 : p₁ ≠ 0) (hp11 : p₁ ≠ -1)
    (hp20 : p₂ ≠ 0) (hp21 : p₂ ≠ -1) :
    aff2DGamma3 p₁ q₁ hp10 hp11 = aff2DGamma3 p₂ q₂ hp20 hp21 ↔ p₁ = p₂ ∧ q₁ = q₂ := by
  constructor
  · intro h
    have hdiag := congrArg (fun F : SmoothCrossedHom _ ↦ Real.log (F testElem).diag) h
    simp only [aff2DGamma3_diag, testElem, Aff2D.diag_mk, ← Real.exp_mul, Real.log_exp,
      one_mul] at hdiag
    subst hdiag
    refine ⟨rfl, ?_⟩
    have hoff := congrArg (fun F : SmoothCrossedHom _ ↦ (F testElem).offDiag) h
    simp only [aff2DGamma3_offDiag, testElem, Aff2D.diag_mk, Aff2D.offDiag_mk, zero_mul,
      sub_zero, ← Real.exp_mul, one_mul] at hoff
    have hden : (2 * (p₁ + 1) : ℝ) ≠ 0 := by
      intro h0
      exact hp11 (by linarith)
    have hexp_ne : Real.exp (2 + p₁) - Real.exp (-p₁) ≠ 0 := by
      intro h0
      have heq : 2 + p₁ = -p₁ := Real.exp_injective (sub_eq_zero.mp h0)
      exact hp11 (by linarith)
    have hmul : q₁ * (Real.exp (2 + p₁) - Real.exp (-p₁)) =
        q₂ * (Real.exp (2 + p₁) - Real.exp (-p₁)) :=
      (div_left_inj₀ hden).mp hoff
    exact mul_right_cancel₀ hexp_ne hmul
  · rintro ⟨rfl, rfl⟩
    rfl

/-! ### 5. Identity differentials of `Γ₁, Γ₂, Γ₃` -/

/-- Identity differential of `aff2DGamma1 q` in global `toCoord` coordinates:
`d(aff2DGamma1 q)_1 (x, y) = (-x, q x - y)`. -/
theorem mfderiv_aff2DGamma1_one (q : ℝ) (v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (aff2DGamma1 q) 1 v = (-v.1, q * v.1 - v.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ Aff2D.toCoord (aff2DGamma1 q (Aff2D.toCoord.symm p))) =
      fun p : ℝ × ℝ ↦ (-p.1, -p.2 + q * Real.exp p.1 * p.1) := by
    funext p
    apply Prod.ext
    · simp [← Real.exp_neg]
    · simp
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (q • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hderiv : HasFDerivAt
      (fun p : ℝ × ℝ ↦ Aff2D.toCoord (aff2DGamma1 q (Aff2D.toCoord.symm p)))
      L (Aff2D.toCoord (1 : Aff2D)) := by
    rw [hfun, Aff2D.toCoord_one]
    have hf1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
      hasFDerivAt_fst
    have hf2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
      hasFDerivAt_snd
    have hexp := hf1.exp
    have h2 := hf2.neg.add ((hexp.const_mul q).mul hf1)
    refine hf1.neg.prodMk (h2.congr_fderiv ?_)
    apply ContinuousLinearMap.ext
    intro w
    simp
    ring
  rw [Aff2D.mfderiv_eq_of_hasFDerivAt hderiv]
  rfl

/-- Identity differential of `aff2DGamma2 μ lam` in global `toCoord` coordinates:
`d(aff2DGamma2 μ lam)_1 (x, y) = (0, lam * x + μ * y)`. -/
theorem mfderiv_aff2DGamma2_one (μ lam : ℝ) (v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (aff2DGamma2 μ lam) 1 v = (0, lam * v.1 + μ * v.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ Aff2D.toCoord (aff2DGamma2 μ lam (Aff2D.toCoord.symm p))) =
      fun p : ℝ × ℝ ↦ (0, μ * Real.exp p.1 * p.2 + (lam / 2) * (Real.exp (2 * p.1) - 1)) := by
    funext p
    apply Prod.ext
    · simp
    · simp [← Real.exp_nat_mul]
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod
      (lam • ContinuousLinearMap.fst ℝ ℝ ℝ + μ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hderiv : HasFDerivAt
      (fun p : ℝ × ℝ ↦ Aff2D.toCoord (aff2DGamma2 μ lam (Aff2D.toCoord.symm p)))
      L (Aff2D.toCoord (1 : Aff2D)) := by
    rw [hfun, Aff2D.toCoord_one]
    have hf1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
      hasFDerivAt_fst
    have hf2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
      hasFDerivAt_snd
    have hexp1 := hf1.exp
    have hexp2 := (hf1.const_mul (2 : ℝ)).exp
    have h2 := ((hexp1.const_mul μ).mul hf2).add ((hexp2.sub_const 1).const_mul (lam / 2))
    refine (hasFDerivAt_const (0 : ℝ) (0, 0)).prodMk (h2.congr_fderiv ?_)
    apply ContinuousLinearMap.ext
    intro w
    simp
    ring
  rw [Aff2D.mfderiv_eq_of_hasFDerivAt hderiv]
  rfl

/-- Identity differential of `aff2DGamma3 p q hp0 hp1` in global `toCoord` coordinates:
`d(aff2DGamma3 p q)_1 (x, y) = (p * x, q * x - y)`. -/
theorem mfderiv_aff2DGamma3_one (p q : ℝ) (hp0 : p ≠ 0) (hp1 : p ≠ -1) (v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (aff2DGamma3 p q hp0 hp1) 1 v =
      (p * v.1, q * v.1 - v.2) := by
  have hfun : (fun u : ℝ × ℝ ↦ Aff2D.toCoord (aff2DGamma3 p q hp0 hp1 (Aff2D.toCoord.symm u))) =
      fun u : ℝ × ℝ ↦ (p * u.1,
        (q / (2 * (p + 1))) * (Real.exp ((2 + p) * u.1) - Real.exp ((-p) * u.1)) -
          u.2 * Real.exp ((1 + p) * u.1)) := by
    funext u
    apply Prod.ext
    · simp only [Aff2D.toCoord_apply, aff2DGamma3_diag, Aff2D.toCoord_symm_apply, Aff2D.diag_mk,
        ← Real.exp_mul, Real.log_exp]
      ring
    · simp only [Aff2D.toCoord_apply, aff2DGamma3_offDiag, Aff2D.toCoord_symm_apply, Aff2D.diag_mk,
        Aff2D.offDiag_mk, ← Real.exp_mul]
      ring_nf
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (p • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (q • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hderiv : HasFDerivAt
      (fun u : ℝ × ℝ ↦ Aff2D.toCoord (aff2DGamma3 p q hp0 hp1 (Aff2D.toCoord.symm u)))
      L (Aff2D.toCoord (1 : Aff2D)) := by
    rw [hfun, Aff2D.toCoord_one]
    have hf1 : HasFDerivAt (fun u : ℝ × ℝ ↦ u.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
      hasFDerivAt_fst
    have hf2 : HasFDerivAt (fun u : ℝ × ℝ ↦ u.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
      hasFDerivAt_snd
    have hexp (c : ℝ) := (hf1.const_mul c).exp
    have hnum := ((hexp (2 + p)).sub (hexp (-p))).const_mul (q / (2 * (p + 1)))
    have hsub := hf2.mul (hexp (1 + p))
    have hp1' : p + 1 ≠ 0 := by intro h; exact hp1 (by linarith)
    refine (hf1.const_mul p).prodMk ((hnum.sub hsub).congr_fderiv ?_)
    apply ContinuousLinearMap.ext
    intro w
    simp
    field_simp
    ring
  rw [Aff2D.mfderiv_eq_of_hasFDerivAt hderiv]
  rfl

/-! ### 6. Exact conjugation action formulas on `Γ₁, Γ₂, Γ₃` -/

/-- Exact conjugation gauge action on `aff2DGamma1`:
`τ * aff2DGamma1 q g * g * τ⁻¹ * g⁻¹ = aff2DGamma1 (τ.diag ^ 2 * q) g`. -/
theorem aff2DGamma1_conjAction (q : ℝ) (τ g : Aff2D) :
    τ * aff2DGamma1 q g * g * τ⁻¹ * g⁻¹ = aff2DGamma1 (τ.diag ^ 2 * q) g := by
  have hτ := τ.diag_ne_zero
  have hg := g.diag_ne_zero
  apply Aff2D.ext_coords
  · simp only [Aff2D.diag_mul, Aff2D.diag_inv, aff2DGamma1_diag]
    field_simp
  · simp only [Aff2D.offDiag_mul, Aff2D.diag_mul, Aff2D.diag_inv, Aff2D.offDiag_inv,
      aff2DGamma1_diag, aff2DGamma1_offDiag, inv_inv]
    field_simp
    ring

/-- Exact conjugation gauge action on `aff2DGamma2`:
`τ * aff2DGamma2 μ lam g * g * τ⁻¹ * g⁻¹ =
  aff2DGamma2 (τ.diag ^ 2 * (μ + 1) - 1) (τ.diag ^ 2 * lam - 2 * τ.diag * τ.offDiag) g`. -/
theorem aff2DGamma2_conjAction (μ lam : ℝ) (τ g : Aff2D) :
    τ * aff2DGamma2 μ lam g * g * τ⁻¹ * g⁻¹ =
      aff2DGamma2 (τ.diag ^ 2 * (μ + 1) - 1) (τ.diag ^ 2 * lam - 2 * τ.diag * τ.offDiag) g := by
  have hτ := τ.diag_ne_zero
  have hg := g.diag_ne_zero
  apply Aff2D.ext_coords
  · simp only [Aff2D.diag_mul, Aff2D.diag_inv, aff2DGamma2_diag]
    field_simp
  · simp only [Aff2D.offDiag_mul, Aff2D.diag_mul, Aff2D.diag_inv, Aff2D.offDiag_inv,
      aff2DGamma2_diag, aff2DGamma2_offDiag, inv_inv]
    field_simp
    ring

/-- Exact conjugation gauge action on `aff2DGamma3`:
`τ * aff2DGamma3 p q hp0 hp1 g * g * τ⁻¹ * g⁻¹ =
  aff2DGamma3 p (τ.diag ^ 2 * q - 2 * (p + 1) * τ.diag * τ.offDiag) hp0 hp1 g`. -/
theorem aff2DGamma3_conjAction (p q : ℝ) (hp0 : p ≠ 0) (hp1 : p ≠ -1) (τ g : Aff2D) :
    τ * aff2DGamma3 p q hp0 hp1 g * g * τ⁻¹ * g⁻¹ =
      aff2DGamma3 p (τ.diag ^ 2 * q - 2 * (p + 1) * τ.diag * τ.offDiag) hp0 hp1 g := by
  have hτ := τ.diag_ne_zero
  have hg := g.diag_ne_zero
  have hgp : 0 < g.diag := g.diag_pos
  have hp1' : p + 1 ≠ 0 := by intro h; exact hp1 (by linarith)
  apply Aff2D.ext_coords
  · simp only [Aff2D.diag_mul, Aff2D.diag_inv, aff2DGamma3_diag]
    field_simp
  · simp only [Aff2D.offDiag_mul, Aff2D.diag_mul, Aff2D.diag_inv, Aff2D.offDiag_inv,
      aff2DGamma3_diag, aff2DGamma3_offDiag, inv_inv]
    have hpow1 : g.diag ^ (1 + p) = g.diag ^ p * g.diag := by
      rw [add_comm, Real.rpow_add hgp, Real.rpow_one]
    have hpow2 : g.diag ^ (2 + p) = g.diag ^ p * g.diag ^ 2 := by
      rw [add_comm, Real.rpow_add hgp, Real.rpow_two]
    have hpowm : g.diag ^ (-p) = (g.diag ^ p)⁻¹ := Real.rpow_neg hgp.le p
    have hgpowne : g.diag ^ p ≠ 0 := (Real.rpow_pos_of_pos hgp p).ne'
    rw [hpow1, hpow2, hpowm]
    field_simp
    ring

/-! ### 7. Smooth `sinch` function and the bridge deformation across `Γ₁, Γ₂, Γ₃` -/

/-- The smooth hyperbolic sinc function `sinch u = (1 / 2) * ∫_{-1}^{1} exp(t * u) dt`,
satisfying `sinch 0 = 1` and `sinch u = (exp u - exp (-u)) / (2 * u)` for `u ≠ 0`. -/
@[expose] def sinch (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, Real.exp (t * u)

/-- `sinch` is `C^∞` on `ℝ`. -/
theorem contDiff_sinch : ContDiff ℝ ∞ sinch := by
  have hintegrand : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ Real.exp (p.2 * p.1)) :=
    (contDiff_snd.mul contDiff_fst).exp
  have hint : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ ∫ t in (-1 : ℝ)..1, Real.exp (t * u)) :=
    hintegrand.parametric_intervalIntegral
  have hmul : ContDiff ℝ (⊤ : ℕ∞) sinch := contDiff_const.mul hint
  simpa using hmul

@[simp, grind =]
theorem sinch_zero : sinch 0 = 1 := by
  simp [sinch]
  norm_num

/-- Closed-form evaluation `sinch u = (exp u - exp (-u)) / (2 * u)` for `u ≠ 0`. -/
theorem sinch_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    sinch u = (Real.exp u - Real.exp (-u)) / (2 * u) := by
  have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ Real.exp (x * u) / u) (Real.exp (t * u)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ x * u) u t := by
      simpa using (hasDerivAt_id t).mul_const u
    have h2 := (Real.hasDerivAt_exp (t * u)).comp t h1
    have h3 := h2.div_const u
    simpa [mul_div_cancel_right₀ _ hu] using h3
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp (t * u)) MeasureTheory.volume (-1) 1 :=
    (Real.continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _
  have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [sinch, heval]
  simp only [one_mul, neg_mul]
  field_simp

/-- The smooth bridge family `aff2DBridge q : Aff2D → ℝ → Aff2D` interpolating smoothly between
`aff2DGamma1 q` at `s = 0`, `aff2DGamma2 (-1) q` at `s = 1`, and `aff2DGamma3 (s - 1) q` for
all `s ∉ {0, 1}`. -/
@[expose] def aff2DBridge (q : ℝ) (g : Aff2D) (s : ℝ) : Aff2D :=
  Aff2D.mk (g.diag ^ (s - 1)) (Real.rpow_pos_of_pos g.diag_pos (s - 1))
    (q * g.diag * Real.log g.diag * sinch (s * Real.log g.diag) - g.offDiag * g.diag ^ s)

@[simp, grind =]
theorem aff2DBridge_diag (q : ℝ) (g : Aff2D) (s : ℝ) :
    (aff2DBridge q g s).diag = g.diag ^ (s - 1) := rfl

@[simp, grind =]
theorem aff2DBridge_offDiag (q : ℝ) (g : Aff2D) (s : ℝ) :
    (aff2DBridge q g s).offDiag =
      q * g.diag * Real.log g.diag * sinch (s * Real.log g.diag) - g.offDiag * g.diag ^ s := rfl

/-- Joint smoothness of `(g, s) ↦ aff2DBridge q g s` on `Aff2D × ℝ`. -/
theorem contMDiff_aff2DBridge (q : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (Function.uncurry (aff2DBridge q)) := by
  let Φ : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun p ↦
    ((p.2 - 1) * p.1.1,
      q * Real.exp p.1.1 * p.1.1 * sinch (p.2 * p.1.1) - p.1.2 * Real.exp (p.2 * p.1.1))
  have hΦ : ContDiff ℝ ∞ Φ := by
    have hx : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 := contDiff_fst.comp contDiff_fst
    have hy : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ ↦ p.1.2 := contDiff_snd.comp contDiff_fst
    have hs : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ ↦ p.2 := contDiff_snd
    exact ((hs.sub contDiff_const).mul hx).prodMk
      (((((contDiff_const.mul hx.exp).mul hx).mul (contDiff_sinch.comp (hs.mul hx)))).sub
        (hy.mul (hs.mul hx).exp))
  have hpair : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞
      (fun p : Aff2D × ℝ ↦ (Aff2D.toCoordDiffeomorph p.1, p.2)) :=
    (Aff2D.toCoordDiffeomorph.contMDiff.comp contMDiff_fst).prodMk_space contMDiff_snd
  have hcomp : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p : Aff2D × ℝ ↦ Aff2D.toCoordDiffeomorph.symm
        (Φ (Aff2D.toCoordDiffeomorph p.1, p.2))) :=
    Aff2D.toCoordDiffeomorph.symm.contMDiff.comp (hΦ.contMDiff.comp hpair)
  have heq : (fun p : Aff2D × ℝ ↦ Aff2D.toCoordDiffeomorph.symm
      (Φ (Aff2D.toCoordDiffeomorph p.1, p.2))) = Function.uncurry (aff2DBridge q) := by
    funext ⟨g, s⟩
    apply Aff2D.toCoord.injective
    simp only [Aff2D.toCoordDiffeomorph_apply, Aff2D.toCoordDiffeomorph_symm_apply,
      Homeomorph.apply_symm_apply, Function.uncurry_apply_pair, Φ]
    ext
    · simp only [Aff2D.toCoord_apply, aff2DBridge_diag, Real.rpow_def_of_pos g.diag_pos,
        Real.log_exp]
      ring
    · simp only [Aff2D.toCoord_apply, aff2DBridge_offDiag, Real.exp_log g.diag_pos,
        Real.rpow_def_of_pos g.diag_pos]
      ring_nf
  rwa [heq] at hcomp

/-- At `s = 0`, the bridge family evaluates to `aff2DGamma1 q ∈ Γ₁`. -/
@[simp]
theorem aff2DBridge_zero (q : ℝ) (g : Aff2D) : aff2DBridge q g 0 = aff2DGamma1 q g := by
  apply Aff2D.ext_coords
  · simp [Real.rpow_neg_one]
  · simp only [aff2DBridge_offDiag, aff2DGamma1_offDiag, zero_mul, sinch_zero, mul_one,
      Real.rpow_zero]
    ring

/-- At `s = 1`, the bridge family evaluates to `aff2DGamma2 (-1) q ∈ Γ₂`. -/
@[simp]
theorem aff2DBridge_one (q : ℝ) (g : Aff2D) : aff2DBridge q g 1 = aff2DGamma2 (-1) q g := by
  apply Aff2D.ext_coords
  · simp
  · simp only [aff2DBridge_offDiag, aff2DGamma2_offDiag, one_mul, Real.rpow_one]
    by_cases hlog : Real.log g.diag = 0
    · have hg1 : g.diag = 1 := by
        have h := congrArg Real.exp hlog
        rwa [Real.exp_log g.diag_pos, Real.exp_zero] at h
      simp [hg1]
    · rw [sinch_of_ne_zero hlog, Real.exp_log g.diag_pos, Real.exp_neg, Real.exp_log g.diag_pos]
      have hne := g.diag_ne_zero
      field_simp
      ring

/-- For `s ≠ 0` and `s ≠ 1`, the bridge family evaluates to `aff2DGamma3 (s - 1) q ∈ Γ₃`. -/
theorem aff2DBridge_of_ne (q : ℝ) {s : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (g : Aff2D) :
    aff2DBridge q g s =
      aff2DGamma3 (s - 1) q (sub_ne_zero.mpr hs1) (fun h ↦ hs0 (by linarith)) g := by
  apply Aff2D.ext_coords
  · rfl
  · simp only [aff2DBridge_offDiag, aff2DGamma3_offDiag]
    by_cases hlog : Real.log g.diag = 0
    · have hg1 : g.diag = 1 := by
        have h := congrArg Real.exp hlog
        rwa [Real.exp_log g.diag_pos, Real.exp_zero] at h
      simp [hg1]
    · have hsu : s * Real.log g.diag ≠ 0 := mul_ne_zero hs0 hlog
      rw [sinch_of_ne_zero hsu]
      have hpos : 0 < g.diag := g.diag_pos
      have hexp_pos : Real.exp (s * Real.log g.diag) = g.diag ^ s := by
        rw [Real.rpow_def_of_pos hpos, mul_comm]
      have hexp_neg : Real.exp (-(s * Real.log g.diag)) = g.diag ^ (-s) := by
        rw [Real.rpow_def_of_pos hpos]
        congr 1
        ring
      rw [hexp_pos, hexp_neg]
      have hpow1 : g.diag ^ (2 + (s - 1)) = g.diag ^ s * g.diag := by
        rw [show (2 + (s - 1) : ℝ) = s + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
      have hpow2 : g.diag ^ (-(s - 1)) = g.diag ^ (-s) * g.diag := by
        rw [show (-(s - 1) : ℝ) = -s + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
      have hpow3 : g.diag ^ (1 + (s - 1)) = g.diag ^ s := by
        congr 1
        ring
      have hlin : s - 1 + 1 = s := by ring
      rw [hpow1, hpow2, hpow3, hlin]
      field_simp

/-- Every time slice `g ↦ aff2DBridge q g s` is a smooth crossed homomorphism on `Aff2D` for
the conjugation action. -/
theorem isSmoothCrossedHom_aff2DBridge (q s : ℝ) :
    IsSmoothCrossedHom (SmoothAutHom.conj (I := 𝓘(ℝ, ℝ × ℝ)) (G := Aff2D))
      (fun g ↦ aff2DBridge q g s) := by
  by_cases hs0 : s = 0
  · subst hs0
    have heq : (fun g ↦ aff2DBridge q g 0) = (aff2DGamma1 q) := funext (aff2DBridge_zero q)
    rw [heq]
    exact isSmoothCrossedHom_toFun (aff2DGamma1 q)
  · by_cases hs1 : s = 1
    · subst hs1
      have heq : (fun g ↦ aff2DBridge q g 1) = (aff2DGamma2 (-1) q) := funext (aff2DBridge_one q)
      rw [heq]
      exact isSmoothCrossedHom_toFun (aff2DGamma2 (-1) q)
    · have hs1' : s - 1 ≠ -1 := fun h ↦ hs0 (by linarith)
      have heq : (fun g ↦ aff2DBridge q g s) =
          (aff2DGamma3 (s - 1) q (sub_ne_zero.mpr hs1) hs1') :=
        funext (aff2DBridge_of_ne q hs0 hs1)
      rw [heq]
      exact isSmoothCrossedHom_toFun (aff2DGamma3 (s - 1) q (sub_ne_zero.mpr hs1) hs1')

end Papers.arxiv_2512_12973
