module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hussein Nassar and Andrew Weber, "How periodic surfaces bend without stretching",
arXiv:2511.00223 (v1), https://arxiv.org/abs/2511.00223v1 (DOI: 10.3929/ethz-b-000728788;
Proceedings of the IASS 2024 Symposium). Copyright (c) 2024 by Hussein NASSAR and Andrew WEBER;
published in the Proceedings of the IASS Annual Symposium 2024 with permission; licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2511_00223.PiecewiseTiling

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Local Darboux Calculus and Global Shift Constancy on Piecewise-$C^2$ Tilings

Strip-local derivatives of the Darboux rotation scalar `darbouxRot` and quadratic-subtracted
potential `darbouxRotSubQuad`, 1D tangential trace formulas along curved and horizontal creases,
and global shift constancy across misaligned curvilinear tilings `PeriodicTiling`.

## Main declarations

- `darbouxRotSubQuad`, `TileWitness`, `getTile`.
- `curve_darbouxRot_eq`, `horiz_darbouxRot_eq`, `shiftVals_global_const`.

## Source correspondence

Supports the extension of Theorem 1 of `arXiv:2511.00223v1` (Section 1, lines 94 and 141–149)
to piecewise-smooth curved-crease and piecewise-linear origami periodic surfaces.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_00223

open MinimalSurface Matrix
open scoped ContDiff InnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Local `C²` Darboux Calculus on Curvilinear Strips -/

lemma contDiffAt_darbouxRot {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} {p : ℝ²}
    (hf : ContDiffAt ℝ 2 f p) (hdx : ContDiffAt ℝ 2 dx p) :
    ContDiffAt ℝ 1 (darbouxRot f dx) p := by
  rw [show darbouxRot f dx =
      fun q ↦ partialY (dispU dx) q + partialX f q * partialY (dispW dx) q from
    funext (darbouxRot_def f dx)]
  exact (contDiffAt_partialY (contDiffAt_dispU hdx) (by norm_num)).add
    ((contDiffAt_partialX hf (by norm_num)).mul
      (contDiffAt_partialY (contDiffAt_dispW hdx) (by norm_num)))

lemma darbouxRot_eq_neg_on_strip {S : CurvedHStrip} {U : Set ℝ²}
    {fLoc : ℝ² → ℝ} {dxLoc : ℝ² → ℝ³}
    (hU : IsOpen U) (hSU : { p | S.mem p } ⊆ U)
    (hf : ContDiffOn ℝ 2 fLoc U) (hdx : ContDiffOn ℝ 2 dxLoc U)
    (hiso : ∀ p, S.mem p →
      infStrain11 fLoc dxLoc p = 0 ∧ infStrain22 fLoc dxLoc p = 0 ∧
        infStrain12 fLoc dxLoc p = 0)
    {p : ℝ²} (hp : S.mem p) :
    darbouxRot fLoc dxLoc p =
      -(partialX (dispV dxLoc) p + partialY fLoc p * partialX (dispW dxLoc) p) := by
  have hf_at := (hf.contDiffAt (hU.mem_nhds (hSU hp))).differentiableAt (by norm_num)
  have hdx_at := (hdx.contDiffAt (hU.mem_nhds (hSU hp))).differentiableAt (by norm_num)
  have h12 := (hiso p hp).2.2
  rw [infStrain12_eq_partials hf_at hdx_at] at h12
  rw [darbouxRot_def]
  linarith

lemma partialX_darbouxRot_on_strip {S : CurvedHStrip} {U : Set ℝ²}
    {fLoc : ℝ² → ℝ} {dxLoc : ℝ² → ℝ³}
    (hU : IsOpen U) (hSU : { p | S.mem p } ⊆ U)
    (hf : ContDiffOn ℝ 2 fLoc U) (hdx : ContDiffOn ℝ 2 dxLoc U)
    (hiso : ∀ p, S.mem p →
      infStrain11 fLoc dxLoc p = 0 ∧ infStrain22 fLoc dxLoc p = 0 ∧
        infStrain12 fLoc dxLoc p = 0)
    {p : ℝ²} (hp : S.mem p) :
    partialX (darbouxRot fLoc dxLoc) p =
      partialXX fLoc p * partialY (dispW dxLoc) p -
        partialXY fLoc p * partialX (dispW dxLoc) p := by
  have hPx_cont : ContinuousAt (partialX (darbouxRot fLoc dxLoc)) p :=
    (contDiffAt_partialX (m := 0) (n := 1)
      (contDiffAt_darbouxRot (hf.contDiffAt (hU.mem_nhds (hSU hp)))
        (hdx.contDiffAt (hU.mem_nhds (hSU hp)))) le_rfl).continuousAt
  have hrhs_cont : ContinuousAt
      (fun q ↦ partialXX fLoc q * partialY (dispW dxLoc) q -
        partialXY fLoc q * partialX (dispW dxLoc) q) p := by
    have hfat := hf.contDiffAt (hU.mem_nhds (hSU hp))
    have hwat := contDiffAt_dispW (hdx.contDiffAt (hU.mem_nhds (hSU hp)))
    have hfxx := (contDiffAt_partialX (m := 0) (n := 1)
      (contDiffAt_partialX (m := 1) (n := 2) hfat (by norm_num)) le_rfl).continuousAt
    have hfxy := (contDiffAt_partialY (m := 0) (n := 1)
      (contDiffAt_partialX (m := 1) (n := 2) hfat (by norm_num)) le_rfl).continuousAt
    have hwx := (contDiffAt_partialX (m := 1) (n := 2) hwat (by norm_num)).continuousAt
    have hwy := (contDiffAt_partialY (m := 1) (n := 2) hwat (by norm_num)).continuousAt
    rw [show (fun q ↦ partialXX fLoc q * partialY (dispW dxLoc) q -
          partialXY fLoc q * partialX (dispW dxLoc) q) =
        fun q ↦ partialX (partialX fLoc) q * partialY (dispW dxLoc) q -
          partialY (partialX fLoc) q * partialX (dispW dxLoc) q from
      funext fun q ↦ by rw [partialXX_def, partialXY_def]]
    exact (hfxx.mul hwy).sub (hfxy.mul hwx)
  refine eq_of_continuousAt_of_interior hp hPx_cont hrhs_cont fun q hq ↦ ?_
  have hqS : S.mem q := S.interior_subset hq
  have hfat := hf.contDiffAt (hU.mem_nhds (hSU hqS))
  have hdxat := hdx.contDiffAt (hU.mem_nhds (hSU hqS))
  have hfx : DifferentiableAt ℝ (partialX fLoc) q :=
    (contDiffAt_partialX (m := 1) (n := 2) hfat (by norm_num)).differentiableAt one_ne_zero
  have hwx : DifferentiableAt ℝ (partialX (dispW dxLoc)) q :=
    (contDiffAt_partialX (m := 1) (n := 2)
      (contDiffAt_dispW hdxat) (by norm_num)).differentiableAt one_ne_zero
  have hwy : DifferentiableAt ℝ (partialY (dispW dxLoc)) q :=
    (contDiffAt_partialY (m := 1) (n := 2)
      (contDiffAt_dispW hdxat) (by norm_num)).differentiableAt one_ne_zero
  have huy : DifferentiableAt ℝ (partialY (dispU dxLoc)) q :=
    (contDiffAt_partialY (m := 1) (n := 2)
      (contDiffAt_dispU hdxat) (by norm_num)).differentiableAt one_ne_zero
  have hux_ev : partialX (dispU dxLoc) =ᶠ[𝓝 q]
      fun r ↦ -(partialX fLoc r * partialX (dispW dxLoc) r) := by
    filter_upwards [S.isOpen_interior.mem_nhds hq] with r hr
    have hrS := S.interior_subset hr
    have h1 := (hiso r hrS).1
    rw [infStrain11_eq_partials
      ((hf.contDiffAt (hU.mem_nhds (hSU hrS))).differentiableAt (by norm_num))
      ((hdx.contDiffAt (hU.mem_nhds (hSU hrS))).differentiableAt (by norm_num))] at h1
    linarith
  have huyx : partialX (partialY (dispU dxLoc)) q =
      -(partialXY fLoc q * partialX (dispW dxLoc) q +
        partialX fLoc q * partialXY (dispW dxLoc) q) := by
    rw [partialX_partialY_eq_partialXY (contDiffAt_dispU hdxat), partialXY_def,
      partialY_eq_of_eventuallyEq hux_ev]
    change partialY (-fun r ↦ partialX fLoc r * partialX (dispW dxLoc) r) q = _
    rw [partialY_neg, partialY_mul_at hfx hwx, partialXY_def, partialXY_def]
  rw [show darbouxRot fLoc dxLoc =
      fun r ↦ partialY (dispU dxLoc) r + partialX fLoc r * partialY (dispW dxLoc) r from
    funext (darbouxRot_def fLoc dxLoc)]
  rw [partialX_add huy (hfx.fun_mul hwy), partialX_mul_at hfx hwy, huyx,
    partialX_partialY_eq_partialXY (contDiffAt_dispW hdxat), ← partialXX_def]
  ring

lemma partialY_darbouxRot_on_strip {S : CurvedHStrip} {U : Set ℝ²}
    {fLoc : ℝ² → ℝ} {dxLoc : ℝ² → ℝ³}
    (hU : IsOpen U) (hSU : { p | S.mem p } ⊆ U)
    (hf : ContDiffOn ℝ 2 fLoc U) (hdx : ContDiffOn ℝ 2 dxLoc U)
    (hiso : ∀ p, S.mem p →
      infStrain11 fLoc dxLoc p = 0 ∧ infStrain22 fLoc dxLoc p = 0 ∧
        infStrain12 fLoc dxLoc p = 0)
    {p : ℝ²} (hp : S.mem p) :
    partialY (darbouxRot fLoc dxLoc) p =
      partialXY fLoc p * partialY (dispW dxLoc) p -
        partialYY fLoc p * partialX (dispW dxLoc) p := by
  have hPy_cont : ContinuousAt (partialY (darbouxRot fLoc dxLoc)) p :=
    (contDiffAt_partialY (m := 0) (n := 1)
      (contDiffAt_darbouxRot (hf.contDiffAt (hU.mem_nhds (hSU hp)))
        (hdx.contDiffAt (hU.mem_nhds (hSU hp)))) le_rfl).continuousAt
  have hrhs_cont : ContinuousAt
      (fun q ↦ partialXY fLoc q * partialY (dispW dxLoc) q -
        partialYY fLoc q * partialX (dispW dxLoc) q) p := by
    have hfat := hf.contDiffAt (hU.mem_nhds (hSU hp))
    have hwat := contDiffAt_dispW (hdx.contDiffAt (hU.mem_nhds (hSU hp)))
    have hfxy := (contDiffAt_partialY (m := 0) (n := 1)
      (contDiffAt_partialX (m := 1) (n := 2) hfat (by norm_num)) le_rfl).continuousAt
    have hfyy := (contDiffAt_partialY (m := 0) (n := 1)
      (contDiffAt_partialY (m := 1) (n := 2) hfat (by norm_num)) le_rfl).continuousAt
    have hwx := (contDiffAt_partialX (m := 1) (n := 2) hwat (by norm_num)).continuousAt
    have hwy := (contDiffAt_partialY (m := 1) (n := 2) hwat (by norm_num)).continuousAt
    rw [show (fun q ↦ partialXY fLoc q * partialY (dispW dxLoc) q -
          partialYY fLoc q * partialX (dispW dxLoc) q) =
        fun q ↦ partialY (partialX fLoc) q * partialY (dispW dxLoc) q -
          partialY (partialY fLoc) q * partialX (dispW dxLoc) q from
      funext fun q ↦ by rw [partialXY_def, partialYY_def]]
    exact (hfxy.mul hwy).sub (hfyy.mul hwx)
  refine eq_of_continuousAt_of_interior hp hPy_cont hrhs_cont fun q hq ↦ ?_
  have hqS : S.mem q := S.interior_subset hq
  have hfat := hf.contDiffAt (hU.mem_nhds (hSU hqS))
  have hdxat := hdx.contDiffAt (hU.mem_nhds (hSU hqS))
  have hfy : DifferentiableAt ℝ (partialY fLoc) q :=
    (contDiffAt_partialY (m := 1) (n := 2) hfat (by norm_num)).differentiableAt one_ne_zero
  have hwx : DifferentiableAt ℝ (partialX (dispW dxLoc)) q :=
    (contDiffAt_partialX (m := 1) (n := 2)
      (contDiffAt_dispW hdxat) (by norm_num)).differentiableAt one_ne_zero
  have hwy : DifferentiableAt ℝ (partialY (dispW dxLoc)) q :=
    (contDiffAt_partialY (m := 1) (n := 2)
      (contDiffAt_dispW hdxat) (by norm_num)).differentiableAt one_ne_zero
  have hvx : DifferentiableAt ℝ (partialX (dispV dxLoc)) q :=
    (contDiffAt_partialX (m := 1) (n := 2)
      (contDiffAt_dispV hdxat) (by norm_num)).differentiableAt one_ne_zero
  have hvy_ev : partialY (dispV dxLoc) =ᶠ[𝓝 q]
      fun r ↦ -(partialY fLoc r * partialY (dispW dxLoc) r) := by
    filter_upwards [S.isOpen_interior.mem_nhds hq] with r hr
    have hrS := S.interior_subset hr
    have h2 := (hiso r hrS).2.1
    rw [infStrain22_eq_partials
      ((hf.contDiffAt (hU.mem_nhds (hSU hrS))).differentiableAt (by norm_num))
      ((hdx.contDiffAt (hU.mem_nhds (hSU hrS))).differentiableAt (by norm_num))] at h2
    linarith
  have hvxy : partialY (partialX (dispV dxLoc)) q =
      -(partialXY fLoc q * partialY (dispW dxLoc) q +
        partialY fLoc q * partialX (partialY (dispW dxLoc)) q) := by
    rw [← partialXY_def, ← partialX_partialY_eq_partialXY (contDiffAt_dispV hdxat),
      partialX_eq_of_eventuallyEq hvy_ev]
    change partialX (-fun r ↦ partialY fLoc r * partialY (dispW dxLoc) r) q = _
    rw [partialX_neg, partialX_mul_at hfy hwy, partialX_partialY_eq_partialXY hfat]
  have hP_ev : darbouxRot fLoc dxLoc =ᶠ[𝓝 q]
      fun r ↦ -(partialX (dispV dxLoc) r + partialY fLoc r * partialX (dispW dxLoc) r) := by
    filter_upwards [S.isOpen_interior.mem_nhds hq] with r hr
    exact darbouxRot_eq_neg_on_strip hU hSU hf hdx hiso (S.interior_subset hr)
  rw [partialY_eq_of_eventuallyEq hP_ev]
  change partialY (-fun r ↦ partialX (dispV dxLoc) r +
    partialY fLoc r * partialX (dispW dxLoc) r) q = _
  rw [partialY_neg, partialY_add hvx (hfy.fun_mul hwx), partialY_mul_at hfy hwx, hvxy,
    ← partialYY_def, ← partialXY_def, ← partialX_partialY_eq_partialXY (contDiffAt_dispW hdxat)]
  ring

/-- Darboux rotation potential minus the quadratic-flexure cofactor correction. -/
@[nolint defsWithUnderscore] def darbouxRotSubQuad (f : ℝ² → ℝ) (dx : ℝ² → ℝ³)
    (χ₁₁ χ₂₂ χ₁₂ : ℝ) (p : ℝ²) : ℝ :=
  darbouxRot f dx p -
    (partialX f p * partialY (quadraticDisplacement χ₁₁ χ₂₂ χ₁₂) p -
      partialY f p * partialX (quadraticDisplacement χ₁₁ χ₂₂ χ₁₂) p)

lemma darbouxRotSubQuad_def (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (χ₁₁ χ₂₂ χ₁₂ : ℝ) (p : ℝ²) :
    darbouxRotSubQuad f dx χ₁₁ χ₂₂ χ₁₂ p = darbouxRot f dx p -
      (partialX f p * partialY (quadraticDisplacement χ₁₁ χ₂₂ χ₁₂) p -
        partialY f p * partialX (quadraticDisplacement χ₁₁ χ₂₂ χ₁₂) p) := by rfl

lemma contDiffAt_darbouxRotSubQuad {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} {p : ℝ²}
    (χ₁₁ χ₂₂ χ₁₂ : ℝ) (hf : ContDiffAt ℝ 2 f p) (hdx : ContDiffAt ℝ 2 dx p) :
    ContDiffAt ℝ 1 (darbouxRotSubQuad f dx χ₁₁ χ₂₂ χ₁₂) p := by
  let q := quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
  have hq : ContDiffAt ℝ 2 q p := (contDiff_quadraticDisplacement χ₁₁ χ₂₂ χ₁₂).contDiffAt
  exact (contDiffAt_darbouxRot hf hdx).sub
    (((contDiffAt_partialX (m := 1) (n := 2) hf (by norm_num)).mul
        (contDiffAt_partialY (m := 1) (n := 2) hq (by norm_num))).sub
      ((contDiffAt_partialY (m := 1) (n := 2) hf (by norm_num)).mul
        (contDiffAt_partialX (m := 1) (n := 2) hq (by norm_num))))

lemma partialX_darbouxRotSubQuad_on_strip {S : CurvedHStrip} {U : Set ℝ²}
    {fLoc : ℝ² → ℝ} {dxLoc : ℝ² → ℝ³} (χ₁₁ χ₂₂ χ₁₂ : ℝ)
    (hU : IsOpen U) (hSU : { p | S.mem p } ⊆ U)
    (hf : ContDiffOn ℝ 2 fLoc U) (hdx : ContDiffOn ℝ 2 dxLoc U)
    (hiso : ∀ p, S.mem p →
      infStrain11 fLoc dxLoc p = 0 ∧ infStrain22 fLoc dxLoc p = 0 ∧
        infStrain12 fLoc dxLoc p = 0)
    {p : ℝ²} (hp : S.mem p) :
    let q := quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
    let wt := fun r ↦ dispW dxLoc r - q r
    partialX (darbouxRotSubQuad fLoc dxLoc χ₁₁ χ₂₂ χ₁₂) p =
      partialXX fLoc p * partialY wt p - partialXY fLoc p * partialX wt p -
        (partialX fLoc p * χ₁₂ - partialY fLoc p * χ₁₁) := by
  let q := quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
  let wt := fun r ↦ dispW dxLoc r - q r
  have hfat := hf.contDiffAt (hU.mem_nhds (hSU hp))
  have hdxat := hdx.contDiffAt (hU.mem_nhds (hSU hp))
  have hqat : ContDiffAt ℝ 2 q p := (contDiff_quadraticDisplacement χ₁₁ χ₂₂ χ₁₂).contDiffAt
  have hPat : DifferentiableAt ℝ (darbouxRot fLoc dxLoc) p :=
    (contDiffAt_darbouxRot hfat hdxat).differentiableAt one_ne_zero
  have hfx : DifferentiableAt ℝ (partialX fLoc) p :=
    (contDiffAt_partialX (m := 1) (n := 2) hfat (by norm_num)).differentiableAt one_ne_zero
  have hfy : DifferentiableAt ℝ (partialY fLoc) p :=
    (contDiffAt_partialY (m := 1) (n := 2) hfat (by norm_num)).differentiableAt one_ne_zero
  have hqx : DifferentiableAt ℝ (partialX q) p :=
    (contDiffAt_partialX (m := 1) (n := 2) hqat (by norm_num)).differentiableAt one_ne_zero
  have hqy : DifferentiableAt ℝ (partialY q) p :=
    (contDiffAt_partialY (m := 1) (n := 2) hqat (by norm_num)).differentiableAt one_ne_zero
  have hPatX := partialX_darbouxRot_on_strip hU hSU hf hdx hiso hp
  have hwt_x : partialX wt p = partialX (dispW dxLoc) p - partialX q p :=
    partialX_sub ((contDiffAt_dispW hdxat).differentiableAt (by norm_num))
      (hqat.differentiableAt (by norm_num))
  have hwt_y : partialY wt p = partialY (dispW dxLoc) p - partialY q p :=
    partialY_sub ((contDiffAt_dispW hdxat).differentiableAt (by norm_num))
      (hqat.differentiableAt (by norm_num))
  have hqyx : partialX (partialY q) p = χ₁₂ := by
    rw [partialX_partialY_eq_partialXY hqat, partialXY_quadraticDisplacement]
  have hqxx : partialX (partialX q) p = χ₁₁ := by
    rw [← partialXX_def, partialXX_quadraticDisplacement]
  rw [show darbouxRotSubQuad fLoc dxLoc χ₁₁ χ₂₂ χ₁₂ =
      fun r ↦ darbouxRot fLoc dxLoc r -
        (partialX fLoc r * partialY q r - partialY fLoc r * partialX q r) from rfl]
  rw [partialX_sub hPat ((hfx.fun_mul hqy).fun_sub (hfy.fun_mul hqx)),
    partialX_sub (hfx.fun_mul hqy) (hfy.fun_mul hqx),
    partialX_mul_at hfx hqy, partialX_mul_at hfy hqx, hPatX, hqyx, hqxx,
    partialX_partialY_eq_partialXY hfat, ← partialXX_def]
  dsimp only
  rw [hwt_x, hwt_y]
  ring

lemma partialY_darbouxRotSubQuad_on_strip {S : CurvedHStrip} {U : Set ℝ²}
    {fLoc : ℝ² → ℝ} {dxLoc : ℝ² → ℝ³} (χ₁₁ χ₂₂ χ₁₂ : ℝ)
    (hU : IsOpen U) (hSU : { p | S.mem p } ⊆ U)
    (hf : ContDiffOn ℝ 2 fLoc U) (hdx : ContDiffOn ℝ 2 dxLoc U)
    (hiso : ∀ p, S.mem p →
      infStrain11 fLoc dxLoc p = 0 ∧ infStrain22 fLoc dxLoc p = 0 ∧
        infStrain12 fLoc dxLoc p = 0)
    {p : ℝ²} (hp : S.mem p) :
    let q := quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
    let wt := fun r ↦ dispW dxLoc r - q r
    partialY (darbouxRotSubQuad fLoc dxLoc χ₁₁ χ₂₂ χ₁₂) p =
      partialXY fLoc p * partialY wt p - partialYY fLoc p * partialX wt p -
        (partialX fLoc p * χ₂₂ - partialY fLoc p * χ₁₂) := by
  let q := quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
  let wt := fun r ↦ dispW dxLoc r - q r
  have hfat := hf.contDiffAt (hU.mem_nhds (hSU hp))
  have hdxat := hdx.contDiffAt (hU.mem_nhds (hSU hp))
  have hqat : ContDiffAt ℝ 2 q p := (contDiff_quadraticDisplacement χ₁₁ χ₂₂ χ₁₂).contDiffAt
  have hPat : DifferentiableAt ℝ (darbouxRot fLoc dxLoc) p :=
    (contDiffAt_darbouxRot hfat hdxat).differentiableAt one_ne_zero
  have hfx : DifferentiableAt ℝ (partialX fLoc) p :=
    (contDiffAt_partialX (m := 1) (n := 2) hfat (by norm_num)).differentiableAt one_ne_zero
  have hfy : DifferentiableAt ℝ (partialY fLoc) p :=
    (contDiffAt_partialY (m := 1) (n := 2) hfat (by norm_num)).differentiableAt one_ne_zero
  have hqx : DifferentiableAt ℝ (partialX q) p :=
    (contDiffAt_partialX (m := 1) (n := 2) hqat (by norm_num)).differentiableAt one_ne_zero
  have hqy : DifferentiableAt ℝ (partialY q) p :=
    (contDiffAt_partialY (m := 1) (n := 2) hqat (by norm_num)).differentiableAt one_ne_zero
  have hPatY := partialY_darbouxRot_on_strip hU hSU hf hdx hiso hp
  have hwt_x : partialX wt p = partialX (dispW dxLoc) p - partialX q p :=
    partialX_sub ((contDiffAt_dispW hdxat).differentiableAt (by norm_num))
      (hqat.differentiableAt (by norm_num))
  have hwt_y : partialY wt p = partialY (dispW dxLoc) p - partialY q p :=
    partialY_sub ((contDiffAt_dispW hdxat).differentiableAt (by norm_num))
      (hqat.differentiableAt (by norm_num))
  have hqyy : partialY (partialY q) p = χ₂₂ := by
    rw [← partialYY_def, partialYY_quadraticDisplacement]
  have hqxy : partialY (partialX q) p = χ₁₂ := by
    rw [← partialXY_def, partialXY_quadraticDisplacement]
  rw [show darbouxRotSubQuad fLoc dxLoc χ₁₁ χ₂₂ χ₁₂ =
      fun r ↦ darbouxRot fLoc dxLoc r -
        (partialX fLoc r * partialY q r - partialY fLoc r * partialX q r) from rfl]
  rw [partialY_sub hPat ((hfx.fun_mul hqy).fun_sub (hfy.fun_mul hqx)),
    partialY_sub (hfx.fun_mul hqy) (hfy.fun_mul hqx),
    partialY_mul_at hfx hqy, partialY_mul_at hfy hqx, hPatY, hqyy, hqxy,
    ← partialXY_def, ← partialYY_def]
  dsimp only
  rw [hwt_x, hwt_y]
  ring

/-! ### Translation Helpers and 1D Tangential Traces -/

lemma pt_add_L1_e0 (p : ℝ²) (L₁ : ℝ) : p + L₁ • e0 = pt (p 0 + L₁) (p 1) := by
  ext k; fin_cases k <;> simp [pt_apply_zero, pt_apply_one]

lemma pt_add_L2_e1 (p : ℝ²) (L₂ : ℝ) : p + L₂ • e1 = pt (p 0) (p 1 + L₂) := by
  ext k; fin_cases k <;> simp [pt_apply_zero, pt_apply_one]

private lemma dispU_comp_shift (dx : ℝ² → ℝ³) (a : ℝ²) :
    dispU (fun q ↦ dx (q + a)) = fun q ↦ dispU dx (q + a) :=
  funext fun q ↦ by rw [dispU_def, dispU_def]
private lemma dispV_comp_shift (dx : ℝ² → ℝ³) (a : ℝ²) :
    dispV (fun q ↦ dx (q + a)) = fun q ↦ dispV dx (q + a) :=
  funext fun q ↦ by rw [dispV_def, dispV_def]
private lemma dispW_comp_shift (dx : ℝ² → ℝ³) (a : ℝ²) :
    dispW (fun q ↦ dx (q + a)) = fun q ↦ dispW dx (q + a) :=
  funext fun q ↦ by rw [dispW_def, dispW_def]
lemma periodic_add_e0 {L₁ L₂ : ℝ} {g : ℝ² → ℝ}
    (hg : IsDoublyPeriodic L₁ L₂ g) (p : ℝ²) : g (p + L₁ • e0) = g p :=
  ((isDoublyPeriodic_iff L₁ L₂ g).mp hg).1 p
lemma periodic_add_e1 {L₁ L₂ : ℝ} {g : ℝ² → ℝ}
    (hg : IsDoublyPeriodic L₁ L₂ g) (p : ℝ²) : g (p + L₂ • e1) = g p :=
  ((isDoublyPeriodic_iff L₁ L₂ g).mp hg).2 p
private lemma partialX_comp_shift {g : ℝ² → ℝ} {a p : ℝ²} :
    partialX (fun q ↦ g (q + a)) p = partialX g (p + a) := by
  rw [partialX_def, partialX_def, fderiv_comp_add_right]
private lemma partialY_comp_shift {g : ℝ² → ℝ} {a p : ℝ²} :
    partialY (fun q ↦ g (q + a)) p = partialY g (p + a) := by
  rw [partialY_def, partialY_def, fderiv_comp_add_right]

lemma contDiffOn_comp_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ² → E} {U : Set ℝ²} {a : ℝ²} {k : WithTop ℕ∞}
    (hg : ContDiffOn ℝ k g U) :
    ContDiffOn ℝ k (fun q ↦ g (q + a)) ((fun q ↦ q + a) ⁻¹' U) :=
  hg.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ hx ↦ hx)

lemma infStrain_comp_shift {fLoc : ℝ² → ℝ} {dxLoc : ℝ² → ℝ³} {a p : ℝ²}
    (hf : DifferentiableAt ℝ fLoc (p + a)) (hdx : DifferentiableAt ℝ dxLoc (p + a)) :
    infStrain11 (fun q ↦ fLoc (q + a)) (fun q ↦ dxLoc (q + a)) p =
        infStrain11 fLoc dxLoc (p + a) ∧
      infStrain22 (fun q ↦ fLoc (q + a)) (fun q ↦ dxLoc (q + a)) p =
        infStrain22 fLoc dxLoc (p + a) ∧
      infStrain12 (fun q ↦ fLoc (q + a)) (fun q ↦ dxLoc (q + a)) p =
        infStrain12 fLoc dxLoc (p + a) := by
  have hf_s : DifferentiableAt ℝ (fun q ↦ fLoc (q + a)) p :=
    hf.comp p (differentiableAt_id.add (differentiableAt_const a))
  have hdx_s : DifferentiableAt ℝ (fun q ↦ dxLoc (q + a)) p :=
    hdx.comp p (differentiableAt_id.add (differentiableAt_const a))
  rw [infStrain11_eq_partials hf_s hdx_s, infStrain11_eq_partials hf hdx,
    infStrain22_eq_partials hf_s hdx_s, infStrain22_eq_partials hf hdx,
    infStrain12_eq_partials hf_s hdx_s, infStrain12_eq_partials hf hdx,
    dispU_comp_shift, dispV_comp_shift, dispW_comp_shift,
    partialX_comp_shift, partialY_comp_shift, partialX_comp_shift, partialY_comp_shift,
    partialX_comp_shift, partialY_comp_shift, partialX_comp_shift, partialY_comp_shift]
  exact ⟨rfl, rfl, rfl⟩

lemma shift_partials_match_on_strip {S : CurvedHStrip}
    {U U' : Set ℝ²} {f fLoc fLoc' : ℝ² → ℝ} {dx dxLoc dxLoc' : ℝ² → ℝ³}
    {χ₁₁ χ₂₂ χ₁₂ : ℝ} (a : ℝ²)
    (hper_f : ∀ p, f (p + a) = f p)
    (hper_wt : ∀ p, (dispW dx (p + a) - quadraticDisplacement χ₁₁ χ₂₂ χ₁₂ (p + a)) =
      (dispW dx p - quadraticDisplacement χ₁₁ χ₂₂ χ₁₂ p))
    (hU : IsOpen U) (hSU : { p | S.mem p } ⊆ U)
    (hU' : IsOpen U') (hSU' : ∀ p, S.mem p → p + a ∈ U')
    (hf : ContDiffOn ℝ 2 fLoc U) (hf' : ContDiffOn ℝ 2 fLoc' U')
    (hdx : ContDiffOn ℝ 2 dxLoc U) (hdx' : ContDiffOn ℝ 2 dxLoc' U')
    (heq : ∀ p, S.mem p → f p = fLoc p ∧ dx p = dxLoc p)
    (heq' : ∀ p, S.mem p → f (p + a) = fLoc' (p + a) ∧ dx (p + a) = dxLoc' (p + a))
    {p : ℝ²} (hp : S.mem p) :
    let q := quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
    let wt := fun r ↦ dispW dxLoc r - q r
    let wt' := fun r ↦ dispW dxLoc' r - q r
    partialX fLoc' (p + a) = partialX fLoc p ∧
      partialY fLoc' (p + a) = partialY fLoc p ∧
      partialXX fLoc' (p + a) = partialXX fLoc p ∧
      partialXY fLoc' (p + a) = partialXY fLoc p ∧
      partialYY fLoc' (p + a) = partialYY fLoc p ∧
      partialX wt' (p + a) = partialX wt p ∧
      partialY wt' (p + a) = partialY wt p := by
  let q := quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
  let wt := fun r ↦ dispW dxLoc r - q r
  let wt' := fun r ↦ dispW dxLoc' r - q r
  let V : Set ℝ² := (fun r ↦ r + a) ⁻¹' U'
  have hV : IsOpen V := hU'.preimage (continuous_id.add continuous_const)
  have hSV : { r | S.mem r } ⊆ V := fun r hr ↦ hSU' r hr
  have hf_shift : ContDiffOn ℝ 2 (fun r ↦ fLoc' (r + a)) V := contDiffOn_comp_shift hf'
  have heq_f : ∀ r, S.mem r → fLoc' (r + a) = fLoc r := fun r hr ↦ by
    rw [← (heq' r hr).1, hper_f r, (heq r hr).1]
  have hpf := eq_partials_of_eq_on_strip hV hSV hf_shift hU hSU hf heq_f hp
  have hf1 : partialX fLoc' (p + a) = partialX fLoc p := by
    rw [← partialX_comp_shift]; exact hpf.1
  have hf2 : partialY fLoc' (p + a) = partialY fLoc p := by
    rw [← partialY_comp_shift]; exact hpf.2.1
  have hf3 : partialXX fLoc' (p + a) = partialXX fLoc p := by
    rw [partialXX_def, partialXX_def]
    have hpx : partialX (fun r ↦ fLoc' (r + a)) = fun r ↦ partialX fLoc' (r + a) :=
      funext fun _ ↦ partialX_comp_shift
    simpa [partialXX_def, hpx, partialX_comp_shift] using hpf.2.2.1
  have hf4 : partialXY fLoc' (p + a) = partialXY fLoc p := by
    have hpx : partialX (fun r ↦ fLoc' (r + a)) = fun r ↦ partialX fLoc' (r + a) :=
      funext fun _ ↦ partialX_comp_shift
    simpa [partialXY_def, hpx, partialY_comp_shift] using hpf.2.2.2.1
  have hf5 : partialYY fLoc' (p + a) = partialYY fLoc p := by
    have hpy : partialY (fun r ↦ fLoc' (r + a)) = fun r ↦ partialY fLoc' (r + a) :=
      funext fun _ ↦ partialY_comp_shift
    simpa [partialYY_def, hpy, partialY_comp_shift] using hpf.2.2.2.2
  have hq2 : ContDiff ℝ 2 q := contDiff_quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
  have hwt_c2 : ContDiffOn ℝ 2 wt U := by
    rw [show wt = fun r ↦ (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (dxLoc r) - q r from
      funext fun r ↦ by dsimp only [wt]; rw [dispW_def]; rfl]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn hdx).sub
      hq2.contDiffOn
  have hwt'_c2 : ContDiffOn ℝ 2 wt' U' := by
    rw [show wt' = fun r ↦ (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (dxLoc' r) - q r from
      funext fun r ↦ by dsimp only [wt']; rw [dispW_def]; rfl]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn hdx').sub
      hq2.contDiffOn
  have hwt'_shift : ContDiffOn ℝ 2 (fun r ↦ wt' (r + a)) V := contDiffOn_comp_shift hwt'_c2
  have heq_wt : ∀ r, S.mem r → wt' (r + a) = wt r := fun r hr ↦ by
    dsimp only [wt', wt]
    have hw1 : dispW dxLoc' (r + a) = dispW dx (r + a) := by
      rw [dispW_def, dispW_def, (heq' r hr).2]
    have hw2 : dispW dxLoc r = dispW dx r := by
      rw [dispW_def, dispW_def, (heq r hr).2]
    rw [hw1, hw2]
    exact hper_wt r
  have hpwt := eq_partials_of_eq_on_strip hV hSV hwt'_shift hU hSU hwt_c2 heq_wt hp
  have hwt1 : partialX wt' (p + a) = partialX wt p := by
    rw [← partialX_comp_shift]; exact hpwt.1
  have hwt2 : partialY wt' (p + a) = partialY wt p := by
    rw [← partialY_comp_shift]; exact hpwt.2.1
  exact ⟨hf1, hf2, hf3, hf4, hf5, hwt1, hwt2⟩

lemma shift_darbouxRotSubQuad_const_on_strip {S : CurvedHStrip}
    {U U' : Set ℝ²} {f fLoc fLoc' : ℝ² → ℝ} {dx dxLoc dxLoc' : ℝ² → ℝ³}
    {χ₁₁ χ₂₂ χ₁₂ : ℝ} (a : ℝ²)
    (hper_f : ∀ p, f (p + a) = f p)
    (hper_wt : ∀ p, (dispW dx (p + a) - quadraticDisplacement χ₁₁ χ₂₂ χ₁₂ (p + a)) =
      (dispW dx p - quadraticDisplacement χ₁₁ χ₂₂ χ₁₂ p))
    (hU : IsOpen U) (hSU : { p | S.mem p } ⊆ U)
    (hU' : IsOpen U') (hSU' : ∀ p, S.mem p → p + a ∈ U')
    (hf : ContDiffOn ℝ 2 fLoc U) (hf' : ContDiffOn ℝ 2 fLoc' U')
    (hdx : ContDiffOn ℝ 2 dxLoc U) (hdx' : ContDiffOn ℝ 2 dxLoc' U')
    (heq : ∀ p, S.mem p → f p = fLoc p ∧ dx p = dxLoc p)
    (heq' : ∀ p, S.mem p → f (p + a) = fLoc' (p + a) ∧ dx (p + a) = dxLoc' (p + a))
    (hiso : ∀ p, S.mem p →
      infStrain11 fLoc dxLoc p = 0 ∧ infStrain22 fLoc dxLoc p = 0 ∧
        infStrain12 fLoc dxLoc p = 0)
    (hiso' : ∀ p, S.mem p →
      infStrain11 fLoc' dxLoc' (p + a) = 0 ∧ infStrain22 fLoc' dxLoc' (p + a) = 0 ∧
        infStrain12 fLoc' dxLoc' (p + a) = 0) :
    ∀ p q, S.mem p → S.mem q →
      darbouxRotSubQuad fLoc' dxLoc' χ₁₁ χ₂₂ χ₁₂ (p + a) -
          darbouxRotSubQuad fLoc dxLoc χ₁₁ χ₂₂ χ₁₂ p =
        darbouxRotSubQuad fLoc' dxLoc' χ₁₁ χ₂₂ χ₁₂ (q + a) -
          darbouxRotSubQuad fLoc dxLoc χ₁₁ χ₂₂ χ₁₂ q := by
  let S' := S.translate (a 0) (a 1)
  have hS'_mem : ∀ r : ℝ², S'.mem r ↔ S.mem (r - a) := fun r ↦ by
    dsimp only [S']
    rw [CurvedHStrip.mem_translate, show pt (r 0 - a 0) (r 1 - a 1) = r - a from by
      ext k; fin_cases k <;> simp]
  have hSU'_S' : { r | S'.mem r } ⊆ U' := fun r hr ↦ by
    have hrm := (hS'_mem r).mp hr
    have hr' : r = (r - a) + a := by abel
    rw [hr']
    exact hSU' (r - a) hrm
  have hiso_S' : ∀ r, S'.mem r →
      infStrain11 fLoc' dxLoc' r = 0 ∧ infStrain22 fLoc' dxLoc' r = 0 ∧
        infStrain12 fLoc' dxLoc' r = 0 := fun r hr ↦ by
    have hrm := (hS'_mem r).mp hr
    have hr' : r = (r - a) + a := by abel
    rw [hr']
    exact hiso' (r - a) hrm
  let W : Set ℝ² := U ∩ (fun r ↦ r + a) ⁻¹' U'
  have hW : IsOpen W := hU.inter (hU'.preimage (continuous_id.add continuous_const))
  have hSW : { r | S.mem r } ⊆ W := fun r hr ↦ ⟨hSU hr, hSU' r hr⟩
  let g : ℝ² → ℝ := fun r ↦
    darbouxRotSubQuad fLoc' dxLoc' χ₁₁ χ₂₂ χ₁₂ (r + a) -
      darbouxRotSubQuad fLoc dxLoc χ₁₁ χ₂₂ χ₁₂ r
  have hg_diff : DifferentiableOn ℝ g W := fun r hr ↦ by
    have h1 := ((contDiffAt_darbouxRotSubQuad χ₁₁ χ₂₂ χ₁₂
      (hf'.contDiffAt (hU'.mem_nhds hr.2))
      (hdx'.contDiffAt (hU'.mem_nhds hr.2))).differentiableAt one_ne_zero).comp r
        (differentiableAt_id.add (differentiableAt_const a))
    have h0 := (contDiffAt_darbouxRotSubQuad χ₁₁ χ₂₂ χ₁₂
      (hf.contDiffAt (hU.mem_nhds hr.1))
      (hdx.contDiffAt (hU.mem_nhds hr.1))).differentiableAt one_ne_zero
    exact (h1.sub h0).differentiableWithinAt
  have hx0 : ∀ r, S.mem r → partialX g r = 0 := fun r hr ↦ by
    have h1 : DifferentiableAt ℝ (fun s ↦ darbouxRotSubQuad fLoc' dxLoc' χ₁₁ χ₂₂ χ₁₂ (s + a)) r :=
      ((contDiffAt_darbouxRotSubQuad χ₁₁ χ₂₂ χ₁₂
        (hf'.contDiffAt (hU'.mem_nhds (hSU' r hr)))
        (hdx'.contDiffAt (hU'.mem_nhds (hSU' r hr)))).differentiableAt one_ne_zero).comp r
          (differentiableAt_id.add (differentiableAt_const a))
    have h0 : DifferentiableAt ℝ (darbouxRotSubQuad fLoc dxLoc χ₁₁ χ₂₂ χ₁₂) r :=
      (contDiffAt_darbouxRotSubQuad χ₁₁ χ₂₂ χ₁₂
        (hf.contDiffAt (hU.mem_nhds (hSU hr)))
        (hdx.contDiffAt (hU.mem_nhds (hSU hr)))).differentiableAt one_ne_zero
    rw [show g = fun s ↦ darbouxRotSubQuad fLoc' dxLoc' χ₁₁ χ₂₂ χ₁₂ (s + a) -
        darbouxRotSubQuad fLoc dxLoc χ₁₁ χ₂₂ χ₁₂ s from rfl,
      partialX_sub h1 h0, partialX_comp_shift]
    have hr' : S'.mem (r + a) := (hS'_mem (r + a)).mpr (by simpa using hr)
    have hpx1 := partialX_darbouxRotSubQuad_on_strip (S := S') χ₁₁ χ₂₂ χ₁₂ hU' hSU'_S'
      hf' hdx' hiso_S' hr'
    have hpx0 := partialX_darbouxRotSubQuad_on_strip (S := S) χ₁₁ χ₂₂ χ₁₂ hU hSU
      hf hdx hiso hr
    have hm := shift_partials_match_on_strip a hper_f hper_wt hU hSU hU' hSU' hf hf' hdx hdx'
      heq heq' hr
    dsimp only at hpx1 hpx0 hm
    rw [hpx1, hpx0, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2]
    ring
  have hy0 : ∀ r, S.mem r → partialY g r = 0 := fun r hr ↦ by
    have h1 : DifferentiableAt ℝ (fun s ↦ darbouxRotSubQuad fLoc' dxLoc' χ₁₁ χ₂₂ χ₁₂ (s + a)) r :=
      ((contDiffAt_darbouxRotSubQuad χ₁₁ χ₂₂ χ₁₂
        (hf'.contDiffAt (hU'.mem_nhds (hSU' r hr)))
        (hdx'.contDiffAt (hU'.mem_nhds (hSU' r hr)))).differentiableAt one_ne_zero).comp r
          (differentiableAt_id.add (differentiableAt_const a))
    have h0 : DifferentiableAt ℝ (darbouxRotSubQuad fLoc dxLoc χ₁₁ χ₂₂ χ₁₂) r :=
      (contDiffAt_darbouxRotSubQuad χ₁₁ χ₂₂ χ₁₂
        (hf.contDiffAt (hU.mem_nhds (hSU hr)))
        (hdx.contDiffAt (hU.mem_nhds (hSU hr)))).differentiableAt one_ne_zero
    rw [show g = fun s ↦ darbouxRotSubQuad fLoc' dxLoc' χ₁₁ χ₂₂ χ₁₂ (s + a) -
        darbouxRotSubQuad fLoc dxLoc χ₁₁ χ₂₂ χ₁₂ s from rfl,
      partialY_sub h1 h0, partialY_comp_shift]
    have hr' : S'.mem (r + a) := (hS'_mem (r + a)).mpr (by simpa using hr)
    have hpy1 := partialY_darbouxRotSubQuad_on_strip (S := S') χ₁₁ χ₂₂ χ₁₂ hU' hSU'_S'
      hf' hdx' hiso_S' hr'
    have hpy0 := partialY_darbouxRotSubQuad_on_strip (S := S) χ₁₁ χ₂₂ χ₁₂ hU hSU
      hf hdx hiso hr
    have hm := shift_partials_match_on_strip a hper_f hper_wt hU hSU hU' hSU' hf hf' hdx hdx'
      heq heq' hr
    dsimp only at hpy1 hpy0 hm
    rw [hpy1, hpy0, hm.1, hm.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2]
    ring
  exact const_on_strip_of_partials_zero hW hSW hg_diff hx0 hy0

lemma curve_deriv_of_strip {S : CurvedHStrip} {U : Set ℝ²}
    {g gLoc : ℝ² → ℝ} (hU : IsOpen U) (hSU : { p | S.mem p } ⊆ U)
    (hg : DifferentiableOn ℝ gLoc U) (heq : ∀ p, S.mem p → g p = gLoc p)
    {η : ℝ → ℝ} {y : ℝ} (hS : ∀ᶠ t in 𝓝 y, S.mem (pt (η t) t))
    (hη : DifferentiableAt ℝ η y) :
    HasDerivAt (fun t ↦ g (pt (η t) t))
      (deriv η y * partialX gLoc (pt (η y) y) + partialY gLoc (pt (η y) y)) y := by
  have hyS : S.mem (pt (η y) y) := hS.self_of_nhds
  have hγ : HasDerivAt (fun t ↦ pt (η t) t) (deriv η y • e0 + (1 : ℝ) • e1) y := by
    have heq0 : (fun t ↦ pt (η t) t) = fun t ↦ η t • e0 + t • e1 :=
      funext fun t ↦ by ext k; fin_cases k <;> simp
    rw [heq0]
    exact (hη.hasDerivAt.smul_const e0).fun_add ((hasDerivAt_id' y).smul_const e1)
  have hloc := (hg.differentiableAt (hU.mem_nhds (hSU hyS))).hasFDerivAt.comp_hasDerivAt
    (f := fun t ↦ pt (η t) t) y hγ
  have hval : fderiv ℝ gLoc (pt (η y) y) (deriv η y • e0 + (1 : ℝ) • e1) =
      deriv η y * partialX gLoc (pt (η y) y) + partialY gLoc (pt (η y) y) := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, e0_def, e1_def,
      ← partialX_def, ← partialY_def]
    ring
  rw [hval] at hloc
  exact hloc.congr_of_eventuallyEq (by filter_upwards [hS] with t ht; exact heq _ ht)

lemma horiz_deriv_of_strip {S : CurvedHStrip} {U : Set ℝ²}
    {g gLoc : ℝ² → ℝ} (hU : IsOpen U) (hSU : { p | S.mem p } ⊆ U)
    (hg : DifferentiableOn ℝ gLoc U) (heq : ∀ p, S.mem p → g p = gLoc p)
    {x y₀ : ℝ} (hS : ∀ᶠ t in 𝓝 x, S.mem (pt t y₀)) :
    HasDerivAt (fun t ↦ g (pt t y₀)) (partialX gLoc (pt x y₀)) x := by
  have hxS : S.mem (pt x y₀) := hS.self_of_nhds
  have hloc := slice_pt_x_hasDerivAt_at (hg.differentiableAt (hU.mem_nhds (hSU hxS)))
  exact hloc.congr_of_eventuallyEq (by filter_upwards [hS] with t ht; exact heq _ ht)

lemma curve_darbouxRot_eq {S : CurvedHStrip} {U : Set ℝ²}
    {fLoc : ℝ² → ℝ} {dx dxLoc : ℝ² → ℝ³}
    (hU : IsOpen U) (hSU : { p | S.mem p } ⊆ U)
    (hf : ContDiffOn ℝ 2 fLoc U) (hdx : ContDiffOn ℝ 2 dxLoc U)
    (heq : ∀ p, S.mem p → dx p = dxLoc p)
    (hiso : ∀ p, S.mem p →
      infStrain11 fLoc dxLoc p = 0 ∧ infStrain22 fLoc dxLoc p = 0 ∧
        infStrain12 fLoc dxLoc p = 0)
    {η : ℝ → ℝ} {y : ℝ} (hS : ∀ᶠ t in 𝓝 y, S.mem (pt (η t) t))
    (hη : DifferentiableAt ℝ η y) :
    darbouxRot fLoc dxLoc (pt (η y) y) =
      deriv (fun t ↦ dispU dx (pt (η t) t)) y +
        partialX fLoc (pt (η y) y) * deriv (fun t ↦ dispW dx (pt (η t) t)) y := by
  let p := pt (η y) y
  have hyS : S.mem p := hS.self_of_nhds
  have hfat := hf.contDiffAt (hU.mem_nhds (hSU hyS))
  have hdxat := hdx.contDiffAt (hU.mem_nhds (hSU hyS))
  have h11 := (hiso p hyS).1
  rw [infStrain11_eq_partials (hfat.differentiableAt (by norm_num))
    (hdxat.differentiableAt (by norm_num))] at h11
  have hdu := curve_deriv_of_strip (g := dispU dx) (gLoc := dispU dxLoc) hU hSU
    (fun r hr ↦ ((contDiffAt_dispU (hdx.contDiffAt (hU.mem_nhds hr))).differentiableAt
      (by norm_num)).differentiableWithinAt)
    (fun r hr ↦ by rw [dispU_def, dispU_def, heq r hr]) hS hη
  have hdw := curve_deriv_of_strip (g := dispW dx) (gLoc := dispW dxLoc) hU hSU
    (fun r hr ↦ ((contDiffAt_dispW (hdx.contDiffAt (hU.mem_nhds hr))).differentiableAt
      (by norm_num)).differentiableWithinAt)
    (fun r hr ↦ by rw [dispW_def, dispW_def, heq r hr]) hS hη
  rw [hdu.deriv, hdw.deriv, darbouxRot_def]
  have hmul := congrArg (deriv η y * ·) h11
  linarith

lemma horiz_darbouxRot_eq {S : CurvedHStrip} {U : Set ℝ²}
    {fLoc : ℝ² → ℝ} {dx dxLoc : ℝ² → ℝ³}
    (hU : IsOpen U) (hSU : { p | S.mem p } ⊆ U)
    (hf : ContDiffOn ℝ 2 fLoc U) (hdx : ContDiffOn ℝ 2 dxLoc U)
    (heq : ∀ p, S.mem p → dx p = dxLoc p)
    (hiso : ∀ p, S.mem p →
      infStrain11 fLoc dxLoc p = 0 ∧ infStrain22 fLoc dxLoc p = 0 ∧
        infStrain12 fLoc dxLoc p = 0)
    {x y₀ : ℝ} (hS : ∀ᶠ t in 𝓝 x, S.mem (pt t y₀)) :
    darbouxRot fLoc dxLoc (pt x y₀) =
      -deriv (fun t ↦ dispV dx (pt t y₀)) x -
        partialY fLoc (pt x y₀) * deriv (fun t ↦ dispW dx (pt t y₀)) x := by
  let p := pt x y₀
  have hxS : S.mem p := hS.self_of_nhds
  have hdv := horiz_deriv_of_strip (g := dispV dx) (gLoc := dispV dxLoc) hU hSU
    (fun r hr ↦ ((contDiffAt_dispV (hdx.contDiffAt (hU.mem_nhds hr))).differentiableAt
      (by norm_num)).differentiableWithinAt)
    (fun r hr ↦ by rw [dispV_def, dispV_def, heq r hr]) hS
  have hdw := horiz_deriv_of_strip (g := dispW dx) (gLoc := dispW dxLoc) hU hSU
    (fun r hr ↦ ((contDiffAt_dispW (hdx.contDiffAt (hU.mem_nhds hr))).differentiableAt
      (by norm_num)).differentiableWithinAt)
    (fun r hr ↦ by rw [dispW_def, dispW_def, heq r hr]) hS
  rw [hdv.deriv, hdw.deriv, darbouxRot_eq_neg_on_strip hU hSU hf hdx hiso hxS]
  ring

lemma curve_darbouxRotSubQuad_shift_eq {S : CurvedHStrip}
    {U U' : Set ℝ²} {f fLoc fLoc' : ℝ² → ℝ} {dx dxLoc dxLoc' : ℝ² → ℝ³}
    {χ₁₁ χ₂₂ χ₁₂ : ℝ} (a : ℝ²)
    (hper_f : ∀ p, f (p + a) = f p)
    (hper_wt : ∀ p, (dispW dx (p + a) - quadraticDisplacement χ₁₁ χ₂₂ χ₁₂ (p + a)) =
      (dispW dx p - quadraticDisplacement χ₁₁ χ₂₂ χ₁₂ p))
    (hU : IsOpen U) (hSU : { p | S.mem p } ⊆ U)
    (hU' : IsOpen U') (hSU' : ∀ p, S.mem p → p + a ∈ U')
    (hf : ContDiffOn ℝ 2 fLoc U) (hf' : ContDiffOn ℝ 2 fLoc' U')
    (hdx : ContDiffOn ℝ 2 dxLoc U) (hdx' : ContDiffOn ℝ 2 dxLoc' U')
    (heq : ∀ p, S.mem p → f p = fLoc p ∧ dx p = dxLoc p)
    (heq' : ∀ p, S.mem p → f (p + a) = fLoc' (p + a) ∧ dx (p + a) = dxLoc' (p + a))
    (hiso : ∀ p, S.mem p →
      infStrain11 fLoc dxLoc p = 0 ∧ infStrain22 fLoc dxLoc p = 0 ∧
        infStrain12 fLoc dxLoc p = 0)
    (hiso' : ∀ p, S.mem p →
      infStrain11 fLoc' dxLoc' (p + a) = 0 ∧ infStrain22 fLoc' dxLoc' (p + a) = 0 ∧
        infStrain12 fLoc' dxLoc' (p + a) = 0)
    {η : ℝ → ℝ} {y : ℝ} (hS : ∀ᶠ t in 𝓝 y, S.mem (pt (η t) t))
    (hη : DifferentiableAt ℝ η y) :
    let q := quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
    darbouxRotSubQuad fLoc' dxLoc' χ₁₁ χ₂₂ χ₁₂ (pt (η y) y + a) -
        darbouxRotSubQuad fLoc dxLoc χ₁₁ χ₂₂ χ₁₂ (pt (η y) y) =
      deriv (fun t ↦ dispU dx (pt (η t) t + a)) y - deriv (fun t ↦ dispU dx (pt (η t) t)) y +
        (partialX q (pt (η y) y + a) - partialX q (pt (η y) y)) *
          deriv (fun t ↦ f (pt (η t) t)) y := by
  let q := quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
  let p := pt (η y) y
  have hyS : S.mem p := hS.self_of_nhds
  have hP0 := curve_darbouxRot_eq hU hSU hf hdx (fun r hr ↦ (heq r hr).2) hiso hS hη
  let V : Set ℝ² := (fun r ↦ r + a) ⁻¹' U'
  have hV : IsOpen V := hU'.preimage (continuous_id.add continuous_const)
  have hSV : { r | S.mem r } ⊆ V := fun r hr ↦ hSU' r hr
  have hfS : ContDiffOn ℝ 2 (fun r ↦ fLoc' (r + a)) V := contDiffOn_comp_shift hf'
  have hdxS : ContDiffOn ℝ 2 (fun r ↦ dxLoc' (r + a)) V := contDiffOn_comp_shift hdx'
  have hisoS : ∀ r, S.mem r →
      infStrain11 (fun s ↦ fLoc' (s + a)) (fun s ↦ dxLoc' (s + a)) r = 0 ∧
      infStrain22 (fun s ↦ fLoc' (s + a)) (fun s ↦ dxLoc' (s + a)) r = 0 ∧
      infStrain12 (fun s ↦ fLoc' (s + a)) (fun s ↦ dxLoc' (s + a)) r = 0 := fun r hr ↦ by
    have hcs := infStrain_comp_shift (a := a) (p := r)
      ((hf'.contDiffAt (hU'.mem_nhds (hSU' r hr))).differentiableAt (by norm_num))
      ((hdx'.contDiffAt (hU'.mem_nhds (hSU' r hr))).differentiableAt (by norm_num))
    rw [hcs.1, hcs.2.1, hcs.2.2]
    exact hiso' r hr
  have hP1_raw := curve_darbouxRot_eq (dx := fun r ↦ dx (r + a)) hV hSV hfS hdxS
    (fun r hr ↦ (heq' r hr).2) hisoS hS hη
  have hm := shift_partials_match_on_strip a hper_f hper_wt hU hSU hU' hSU' hf hf' hdx hdx'
    heq heq' hyS
  have hP1 : darbouxRot fLoc' dxLoc' (p + a) =
      deriv (fun t ↦ dispU dx (pt (η t) t + a)) y +
        partialX fLoc p * deriv (fun t ↦ dispW dx (pt (η t) t + a)) y := by
    have hdarb : darbouxRot (fun s ↦ fLoc' (s + a)) (fun s ↦ dxLoc' (s + a)) p =
        darbouxRot fLoc' dxLoc' (p + a) := by
      rw [darbouxRot_def, darbouxRot_def, dispU_comp_shift, dispW_comp_shift,
        partialX_comp_shift, partialY_comp_shift, partialY_comp_shift]
    rw [← hdarb, hP1_raw, partialX_comp_shift, hm.1, dispU_comp_shift, dispW_comp_shift]
  have hdf := curve_deriv_of_strip hU hSU (hf.differentiableOn (by norm_num))
    (fun r hr ↦ (heq r hr).1) hS hη
  have hdw0 : HasDerivAt (fun t ↦ dispW dx (pt (η t) t))
      (deriv η y * partialX (dispW dxLoc) p + partialY (dispW dxLoc) p) y :=
    curve_deriv_of_strip (g := dispW dx) (gLoc := dispW dxLoc) hU hSU
      (fun r hr ↦ ((contDiffAt_dispW (hdx.contDiffAt (hU.mem_nhds hr))).differentiableAt
        (by norm_num)).differentiableWithinAt)
      (fun r hr ↦ by rw [dispW_def, dispW_def, (heq r hr).2]) hS hη
  have hdq_diff : DifferentiableOn ℝ (fun r ↦ q (r + a) - q r) U :=
    ((contDiff_quadraticDisplacement (k := 2) χ₁₁ χ₂₂ χ₁₂).comp
      (contDiff_id.add contDiff_const) |>.sub
      (contDiff_quadraticDisplacement (k := 2) χ₁₁ χ₂₂ χ₁₂)).differentiable
      (by norm_num) |>.differentiableOn
  have hdq := curve_deriv_of_strip (g := fun r ↦ q (r + a) - q r)
    (gLoc := fun r ↦ q (r + a) - q r) hU hSU hdq_diff (fun _ _ ↦ rfl) hS hη
  have hdq_eq : deriv (fun t ↦ dispW dx (pt (η t) t + a)) y -
      deriv (fun t ↦ dispW dx (pt (η t) t)) y =
      deriv η y * (partialX q (p + a) - partialX q p) + (partialY q (p + a) - partialY q p) := by
    have hfun : (fun t ↦ dispW dx (pt (η t) t + a)) =
        fun t ↦ dispW dx (pt (η t) t) + (q (pt (η t) t + a) - q (pt (η t) t)) := funext fun t ↦ by
      have hper := hper_wt (pt (η t) t)
      dsimp only [q] at hper ⊢
      linarith
    have hsum : HasDerivAt
        (fun t ↦ dispW dx (pt (η t) t) + (q (pt (η t) t + a) - q (pt (η t) t)))
        ((deriv η y * partialX (dispW dxLoc) p + partialY (dispW dxLoc) p) +
          (deriv η y * partialX (fun r ↦ q (r + a) - q r) (pt (η y) y) +
            partialY (fun r ↦ q (r + a) - q r) (pt (η y) y))) y :=
      hdw0.add hdq
    rw [← hfun] at hsum
    rw [hsum.deriv, hdw0.deriv]
    have hqd : Differentiable ℝ q :=
      (contDiff_quadraticDisplacement (k := 2) χ₁₁ χ₂₂ χ₁₂).differentiable (by norm_num)
    have hqs : DifferentiableAt ℝ (fun r ↦ q (r + a)) p :=
      (hqd _).comp p (differentiableAt_id.add (differentiableAt_const a))
    have hpx : partialX (fun r ↦ q (r + a) - q r) p = partialX q (p + a) - partialX q p :=
      (partialX_sub hqs (hqd p)).trans (by rw [partialX_comp_shift])
    have hpy : partialY (fun r ↦ q (r + a) - q r) p = partialY q (p + a) - partialY q p :=
      (partialY_sub hqs (hqd p)).trans (by rw [partialY_comp_shift])
    rw [hpx, hpy]
    ring
  rw [darbouxRotSubQuad, darbouxRotSubQuad, hP1, hP0, hm.1, hm.2.1, hdf.deriv]
  change (deriv (fun t ↦ dispU dx (pt (η t) t + a)) y +
      partialX fLoc p * deriv (fun t ↦ dispW dx (pt (η t) t + a)) y -
      (partialX fLoc p * partialY q (p + a) - partialY fLoc p * partialX q (p + a))) -
      (deriv (fun t ↦ dispU dx (pt (η t) t)) y +
        partialX fLoc p * deriv (fun t ↦ dispW dx (pt (η t) t)) y -
        (partialX fLoc p * partialY q p - partialY fLoc p * partialX q p)) = _
  have hmul := congrArg (partialX fLoc p * ·) hdq_eq
  linarith

lemma horiz_darbouxRotSubQuad_shift_eq {S : CurvedHStrip}
    {U U' : Set ℝ²} {f fLoc fLoc' : ℝ² → ℝ} {dx dxLoc dxLoc' : ℝ² → ℝ³}
    {χ₁₁ χ₂₂ χ₁₂ : ℝ} (a : ℝ²)
    (hper_f : ∀ p, f (p + a) = f p)
    (hper_wt : ∀ p, (dispW dx (p + a) - quadraticDisplacement χ₁₁ χ₂₂ χ₁₂ (p + a)) =
      (dispW dx p - quadraticDisplacement χ₁₁ χ₂₂ χ₁₂ p))
    (hU : IsOpen U) (hSU : { p | S.mem p } ⊆ U)
    (hU' : IsOpen U') (hSU' : ∀ p, S.mem p → p + a ∈ U')
    (hf : ContDiffOn ℝ 2 fLoc U) (hf' : ContDiffOn ℝ 2 fLoc' U')
    (hdx : ContDiffOn ℝ 2 dxLoc U) (hdx' : ContDiffOn ℝ 2 dxLoc' U')
    (heq : ∀ p, S.mem p → f p = fLoc p ∧ dx p = dxLoc p)
    (heq' : ∀ p, S.mem p → f (p + a) = fLoc' (p + a) ∧ dx (p + a) = dxLoc' (p + a))
    (hiso : ∀ p, S.mem p →
      infStrain11 fLoc dxLoc p = 0 ∧ infStrain22 fLoc dxLoc p = 0 ∧
        infStrain12 fLoc dxLoc p = 0)
    (hiso' : ∀ p, S.mem p →
      infStrain11 fLoc' dxLoc' (p + a) = 0 ∧ infStrain22 fLoc' dxLoc' (p + a) = 0 ∧
        infStrain12 fLoc' dxLoc' (p + a) = 0)
    {x y₀ : ℝ} (hS : ∀ᶠ t in 𝓝 x, S.mem (pt t y₀)) :
    let q := quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
    darbouxRotSubQuad fLoc' dxLoc' χ₁₁ χ₂₂ χ₁₂ (pt x y₀ + a) -
        darbouxRotSubQuad fLoc dxLoc χ₁₁ χ₂₂ χ₁₂ (pt x y₀) =
      -(deriv (fun t ↦ dispV dx (pt t y₀ + a)) x - deriv (fun t ↦ dispV dx (pt t y₀)) x) -
        (partialY q (pt x y₀ + a) - partialY q (pt x y₀)) *
          deriv (fun t ↦ f (pt t y₀)) x := by
  let q := quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
  let p := pt x y₀
  have hxS : S.mem p := hS.self_of_nhds
  have hP0 := horiz_darbouxRot_eq hU hSU hf hdx (fun r hr ↦ (heq r hr).2) hiso hS
  let V : Set ℝ² := (fun r ↦ r + a) ⁻¹' U'
  have hV : IsOpen V := hU'.preimage (continuous_id.add continuous_const)
  have hSV : { r | S.mem r } ⊆ V := fun r hr ↦ hSU' r hr
  have hfS : ContDiffOn ℝ 2 (fun r ↦ fLoc' (r + a)) V := contDiffOn_comp_shift hf'
  have hdxS : ContDiffOn ℝ 2 (fun r ↦ dxLoc' (r + a)) V := contDiffOn_comp_shift hdx'
  have hisoS : ∀ r, S.mem r →
      infStrain11 (fun s ↦ fLoc' (s + a)) (fun s ↦ dxLoc' (s + a)) r = 0 ∧
      infStrain22 (fun s ↦ fLoc' (s + a)) (fun s ↦ dxLoc' (s + a)) r = 0 ∧
      infStrain12 (fun s ↦ fLoc' (s + a)) (fun s ↦ dxLoc' (s + a)) r = 0 := fun r hr ↦ by
    have hcs := infStrain_comp_shift (a := a) (p := r)
      ((hf'.contDiffAt (hU'.mem_nhds (hSU' r hr))).differentiableAt (by norm_num))
      ((hdx'.contDiffAt (hU'.mem_nhds (hSU' r hr))).differentiableAt (by norm_num))
    rw [hcs.1, hcs.2.1, hcs.2.2]
    exact hiso' r hr
  have hP1_raw := horiz_darbouxRot_eq (dx := fun r ↦ dx (r + a)) hV hSV hfS hdxS
    (fun r hr ↦ (heq' r hr).2) hisoS hS
  have hm := shift_partials_match_on_strip a hper_f hper_wt hU hSU hU' hSU' hf hf' hdx hdx'
    heq heq' hxS
  have hP1 : darbouxRot fLoc' dxLoc' (p + a) =
      -deriv (fun t ↦ dispV dx (pt t y₀ + a)) x -
        partialY fLoc p * deriv (fun t ↦ dispW dx (pt t y₀ + a)) x := by
    have hdarb : darbouxRot (fun s ↦ fLoc' (s + a)) (fun s ↦ dxLoc' (s + a)) p =
        darbouxRot fLoc' dxLoc' (p + a) := by
      rw [darbouxRot_def, darbouxRot_def, dispU_comp_shift, dispW_comp_shift,
        partialX_comp_shift, partialY_comp_shift, partialY_comp_shift]
    rw [← hdarb, hP1_raw, partialY_comp_shift, hm.2.1, dispV_comp_shift, dispW_comp_shift]
  have hdf := horiz_deriv_of_strip hU hSU (hf.differentiableOn (by norm_num))
    (fun r hr ↦ (heq r hr).1) hS
  have hdw0 : HasDerivAt (fun t ↦ dispW dx (pt t y₀)) (partialX (dispW dxLoc) p) x :=
    horiz_deriv_of_strip (g := dispW dx) (gLoc := dispW dxLoc) hU hSU
      (fun r hr ↦ ((contDiffAt_dispW (hdx.contDiffAt (hU.mem_nhds hr))).differentiableAt
        (by norm_num)).differentiableWithinAt)
      (fun r hr ↦ by rw [dispW_def, dispW_def, (heq r hr).2]) hS
  have hdq_diff : DifferentiableOn ℝ (fun r ↦ q (r + a) - q r) U :=
    ((contDiff_quadraticDisplacement (k := 2) χ₁₁ χ₂₂ χ₁₂).comp
      (contDiff_id.add contDiff_const) |>.sub
      (contDiff_quadraticDisplacement (k := 2) χ₁₁ χ₂₂ χ₁₂)).differentiable
      (by norm_num) |>.differentiableOn
  have hdq := horiz_deriv_of_strip (g := fun r ↦ q (r + a) - q r)
    (gLoc := fun r ↦ q (r + a) - q r) hU hSU hdq_diff (fun _ _ ↦ rfl) hS
  have hdq_eq : deriv (fun t ↦ dispW dx (pt t y₀ + a)) x -
      deriv (fun t ↦ dispW dx (pt t y₀)) x = partialX q (p + a) - partialX q p := by
    have hfun : (fun t ↦ dispW dx (pt t y₀ + a)) =
        fun t ↦ dispW dx (pt t y₀) + (q (pt t y₀ + a) - q (pt t y₀)) := funext fun t ↦ by
      have hper := hper_wt (pt t y₀)
      dsimp only [q] at hper ⊢
      linarith
    have hsum : HasDerivAt
        (fun t ↦ dispW dx (pt t y₀) + (q (pt t y₀ + a) - q (pt t y₀)))
        (partialX (dispW dxLoc) p + partialX (fun r ↦ q (r + a) - q r) (pt x y₀)) x :=
      hdw0.add hdq
    rw [← hfun] at hsum
    rw [hsum.deriv, hdw0.deriv]
    have hqd : Differentiable ℝ q :=
      (contDiff_quadraticDisplacement (k := 2) χ₁₁ χ₂₂ χ₁₂).differentiable (by norm_num)
    have hqs : DifferentiableAt ℝ (fun r ↦ q (r + a)) p :=
      (hqd _).comp p (differentiableAt_id.add (differentiableAt_const a))
    have hpx : partialX (fun r ↦ q (r + a) - q r) p = partialX q (p + a) - partialX q p :=
      (partialX_sub hqs (hqd p)).trans (by rw [partialX_comp_shift])
    rw [hpx]
    ring
  rw [darbouxRotSubQuad, darbouxRotSubQuad, hP1, hP0, hm.1, hm.2.1, hdf.deriv]
  change (-deriv (fun t ↦ dispV dx (pt t y₀ + a)) x -
      partialY fLoc p * deriv (fun t ↦ dispW dx (pt t y₀ + a)) x -
      (partialX fLoc p * partialY q (p + a) - partialY fLoc p * partialX q (p + a))) -
      (-deriv (fun t ↦ dispV dx (pt t y₀)) x -
        partialY fLoc p * deriv (fun t ↦ dispW dx (pt t y₀)) x -
        (partialX fLoc p * partialY q p - partialY fLoc p * partialX q p)) = _
  have hmul := congrArg (partialY fLoc p * ·) hdq_eq
  linarith

/-! ### Global Constancy of `darbouxRotSubQuad` Shifts Across Tilings -/

/-- Local `C²` witness on the `(j, i, n₁, n₂)`-tile of a piecewise-`C²` isometric
deflection `(f, dx)` over `T`. -/
structure TileWitness {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ) where
  /-- Open neighborhood containing the tile. -/
  U : Set ℝ²
  /-- Local `C²` surface extension. -/
  fLoc : ℝ² → ℝ
  /-- Local `C²` displacement extension. -/
  dxLoc : ℝ² → ℝ³
  /-- Openness of `U`. -/
  hU : IsOpen U
  /-- Tile containment in `U`. -/
  hSU : { p | (T.shiftedStrip j i n₁ n₂).mem p } ⊆ U
  /-- `C²` regularity of `fLoc` on `U`. -/
  hf : ContDiffOn ℝ 2 fLoc U
  /-- `C²` regularity of `dxLoc` on `U`. -/
  hdx : ContDiffOn ℝ 2 dxLoc U
  /-- Agreement with global `(f, dx)` on the tile. -/
  heq : ∀ p, (T.shiftedStrip j i n₁ n₂).mem p → f p = fLoc p ∧ dx p = dxLoc p
  /-- Vanishing of infinitesimal strains on the tile. -/
  hiso : ∀ p, (T.shiftedStrip j i n₁ n₂).mem p →
    infStrain11 fLoc dxLoc p = 0 ∧ infStrain22 fLoc dxLoc p = 0 ∧
      infStrain12 fLoc dxLoc p = 0

attribute [nolint defsWithUnderscore] TileWitness.U TileWitness.fLoc TileWitness.dxLoc
/-- Extracts a `C²` local tile witness from `IsPiecewiseC2Isometric`. -/
@[nolint defsWithUnderscore] noncomputable def getTile {L₁ L₂ : ℝ} {T : PeriodicTiling L₁ L₂}
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} (hiso : IsPiecewiseC2Isometric T f dx)
    (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ) :
    TileWitness T f dx j i n₁ n₂ :=
  let h1 := ((isPiecewiseC2Isometric_iff T f dx).mp hiso).2 j i n₁ n₂
  let h2 := Classical.choose_spec h1
  let h3 := Classical.choose_spec h2
  let hspec := Classical.choose_spec h3
  ⟨Classical.choose h1, Classical.choose h2, Classical.choose h3,
    hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2⟩

lemma mem_shiftedStrip_add_x {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ) (p : ℝ²) :
    (T.shiftedStrip j i n₁ n₂).mem p ↔
      (T.shiftedStrip j i (n₁ + 1) n₂).mem (p + L₁ • e0) := by
  rw [PeriodicTiling.shiftedStrip_def, PeriodicTiling.shiftedStrip_def,
    CurvedHStrip.mem_translate, CurvedHStrip.mem_translate]
  have hp0 : (p + L₁ • e0) 0 - ((n₁ + 1 : ℤ) : ℝ) * L₁ = p 0 - (n₁ : ℝ) * L₁ := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0_apply_zero, mul_one]
    push_cast; ring
  have hp1 : (p + L₁ • e0) 1 - (n₂ : ℝ) * L₂ = p 1 - (n₂ : ℝ) * L₂ := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0_apply_one, mul_zero, add_zero]
  rw [show pt ((p + L₁ • e0) 0 - ((n₁ + 1 : ℤ) : ℝ) * L₁) ((p + L₁ • e0) 1 - (n₂ : ℝ) * L₂) =
      pt (p 0 - (n₁ : ℝ) * L₁) (p 1 - (n₂ : ℝ) * L₂) by rw [hp0, hp1]]
lemma mem_shiftedStrip_add_y {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ) (p : ℝ²) :
    (T.shiftedStrip j i n₁ n₂).mem p ↔
      (T.shiftedStrip j i n₁ (n₂ + 1)).mem (p + L₂ • e1) := by
  rw [PeriodicTiling.shiftedStrip_def, PeriodicTiling.shiftedStrip_def,
    CurvedHStrip.mem_translate, CurvedHStrip.mem_translate]
  have hp0 : (p + L₂ • e1) 0 - (n₁ : ℝ) * L₁ = p 0 - (n₁ : ℝ) * L₁ := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e1_apply_zero, mul_zero, add_zero]
  have hp1 : (p + L₂ • e1) 1 - ((n₂ + 1 : ℤ) : ℝ) * L₂ = p 1 - (n₂ : ℝ) * L₂ := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e1_apply_one, mul_one]
    push_cast; ring
  rw [show pt ((p + L₂ • e1) 0 - (n₁ : ℝ) * L₁) ((p + L₂ • e1) 1 - ((n₂ + 1 : ℤ) : ℝ) * L₂) =
      pt (p 0 - (n₁ : ℝ) * L₁) (p 1 - (n₂ : ℝ) * L₂) by rw [hp0, hp1]]
/-- Canonical bottom-left anchor point inside `T.shiftedStrip j i n₁ n₂`. -/
@[nolint defsWithUnderscore] noncomputable def tileAnchor {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ) : ℝ² :=
  let S := T.shiftedStrip j i n₁ n₂; pt (S.α S.y₀) S.y₀
lemma tileAnchor_mem {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ) :
    (T.shiftedStrip j i n₁ n₂).mem (tileAnchor T j i n₁ n₂) := by
  let S := T.shiftedStrip j i n₁ n₂
  exact S.mem_pt_of_mem ⟨le_rfl, S.hy.le⟩ ⟨le_rfl, S.hαβ S.y₀ ⟨le_rfl, S.hy.le⟩⟩
/-- `L₁ • e0` shift difference of `darbouxRotSubQuad` across adjacent tiles. -/
@[nolint defsWithUnderscore] noncomputable def shiftXDiff {L₁ L₂ : ℝ} {T : PeriodicTiling L₁ L₂}
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} (hiso : IsPiecewiseC2Isometric T f dx)
    (χ₁₁ χ₂₂ χ₁₂ : ℝ) (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ) (p : ℝ²) : ℝ :=
  let W0 := getTile hiso j i n₁ n₂; let W1 := getTile hiso j i (n₁ + 1) n₂
  darbouxRotSubQuad W1.fLoc W1.dxLoc χ₁₁ χ₂₂ χ₁₂ (p + L₁ • e0) -
    darbouxRotSubQuad W0.fLoc W0.dxLoc χ₁₁ χ₂₂ χ₁₂ p
lemma shiftXDiff_def {L₁ L₂ : ℝ} {T : PeriodicTiling L₁ L₂}
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} (hiso : IsPiecewiseC2Isometric T f dx)
    (χ₁₁ χ₂₂ χ₁₂ : ℝ) (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ) (p : ℝ²) :
    shiftXDiff hiso χ₁₁ χ₂₂ χ₁₂ j i n₁ n₂ p =
      darbouxRotSubQuad (getTile hiso j i (n₁ + 1) n₂).fLoc
        (getTile hiso j i (n₁ + 1) n₂).dxLoc χ₁₁ χ₂₂ χ₁₂ (p + L₁ • e0) -
      darbouxRotSubQuad (getTile hiso j i n₁ n₂).fLoc
        (getTile hiso j i n₁ n₂).dxLoc χ₁₁ χ₂₂ χ₁₂ p := by rfl
/-- `L₂ • e1` shift difference of `darbouxRotSubQuad` across adjacent tiles. -/
@[nolint defsWithUnderscore] noncomputable def shiftYDiff {L₁ L₂ : ℝ} {T : PeriodicTiling L₁ L₂}
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} (hiso : IsPiecewiseC2Isometric T f dx)
    (χ₁₁ χ₂₂ χ₁₂ : ℝ) (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ) (p : ℝ²) : ℝ :=
  let W0 := getTile hiso j i n₁ n₂; let W1 := getTile hiso j i n₁ (n₂ + 1)
  darbouxRotSubQuad W1.fLoc W1.dxLoc χ₁₁ χ₂₂ χ₁₂ (p + L₂ • e1) -
    darbouxRotSubQuad W0.fLoc W0.dxLoc χ₁₁ χ₂₂ χ₁₂ p
lemma shiftYDiff_def {L₁ L₂ : ℝ} {T : PeriodicTiling L₁ L₂}
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} (hiso : IsPiecewiseC2Isometric T f dx)
    (χ₁₁ χ₂₂ χ₁₂ : ℝ) (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ) (p : ℝ²) :
    shiftYDiff hiso χ₁₁ χ₂₂ χ₁₂ j i n₁ n₂ p =
      darbouxRotSubQuad (getTile hiso j i n₁ (n₂ + 1)).fLoc
        (getTile hiso j i n₁ (n₂ + 1)).dxLoc χ₁₁ χ₂₂ χ₁₂ (p + L₂ • e1) -
      darbouxRotSubQuad (getTile hiso j i n₁ n₂).fLoc
        (getTile hiso j i n₁ n₂).dxLoc χ₁₁ χ₂₂ χ₁₂ p := by rfl

private lemma shiftX_strip_props {L₁ L₂ : ℝ} {T : PeriodicTiling L₁ L₂}
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} (hiso : IsPiecewiseC2Isometric T f dx)
    (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ) :
    let W1 := getTile hiso j i (n₁ + 1) n₂
    (∀ r, (T.shiftedStrip j i n₁ n₂).mem r → r + L₁ • e0 ∈ W1.U) ∧
    (∀ r, (T.shiftedStrip j i n₁ n₂).mem r →
      f (r + L₁ • e0) = W1.fLoc (r + L₁ • e0) ∧
        dx (r + L₁ • e0) = W1.dxLoc (r + L₁ • e0)) ∧
    (∀ r, (T.shiftedStrip j i n₁ n₂).mem r →
      infStrain11 W1.fLoc W1.dxLoc (r + L₁ • e0) = 0 ∧
        infStrain22 W1.fLoc W1.dxLoc (r + L₁ • e0) = 0 ∧
        infStrain12 W1.fLoc W1.dxLoc (r + L₁ • e0) = 0) :=
  ⟨fun _ hr ↦ (getTile hiso j i (n₁ + 1) n₂).hSU ((mem_shiftedStrip_add_x T j i n₁ n₂ _).mp hr),
   fun _ hr ↦ (getTile hiso j i (n₁ + 1) n₂).heq _ ((mem_shiftedStrip_add_x T j i n₁ n₂ _).mp hr),
   fun _ hr ↦ (getTile hiso j i (n₁ + 1) n₂).hiso _ ((mem_shiftedStrip_add_x T j i n₁ n₂ _).mp hr)⟩

private lemma shiftY_strip_props {L₁ L₂ : ℝ} {T : PeriodicTiling L₁ L₂}
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} (hiso : IsPiecewiseC2Isometric T f dx)
    (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ) :
    let W1 := getTile hiso j i n₁ (n₂ + 1)
    (∀ r, (T.shiftedStrip j i n₁ n₂).mem r → r + L₂ • e1 ∈ W1.U) ∧
    (∀ r, (T.shiftedStrip j i n₁ n₂).mem r →
      f (r + L₂ • e1) = W1.fLoc (r + L₂ • e1) ∧
        dx (r + L₂ • e1) = W1.dxLoc (r + L₂ • e1)) ∧
    (∀ r, (T.shiftedStrip j i n₁ n₂).mem r →
      infStrain11 W1.fLoc W1.dxLoc (r + L₂ • e1) = 0 ∧
        infStrain22 W1.fLoc W1.dxLoc (r + L₂ • e1) = 0 ∧
        infStrain12 W1.fLoc W1.dxLoc (r + L₂ • e1) = 0) :=
  ⟨fun _ hr ↦ (getTile hiso j i n₁ (n₂ + 1)).hSU ((mem_shiftedStrip_add_y T j i n₁ n₂ _).mp hr),
   fun _ hr ↦ (getTile hiso j i n₁ (n₂ + 1)).heq _ ((mem_shiftedStrip_add_y T j i n₁ n₂ _).mp hr),
   fun _ hr ↦ (getTile hiso j i n₁ (n₂ + 1)).hiso _ ((mem_shiftedStrip_add_y T j i n₁ n₂ _).mp hr)⟩

lemma shiftXDiff_const_on_tile {L₁ L₂ : ℝ} {T : PeriodicTiling L₁ L₂}
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hcurv : HasEffectiveCurvature L₁ L₂ dx χ₁₁ χ₂₂ χ₁₂)
    (hiso : IsPiecewiseC2Isometric T f dx)
    (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ)
    {p q : ℝ²} (hp : (T.shiftedStrip j i n₁ n₂).mem p)
    (hq : (T.shiftedStrip j i n₁ n₂).mem q) :
    shiftXDiff hiso χ₁₁ χ₂₂ χ₁₂ j i n₁ n₂ p = shiftXDiff hiso χ₁₁ χ₂₂ χ₁₂ j i n₁ n₂ q := by
  rw [hasEffectiveCurvature_iff] at hcurv
  let W0 := getTile hiso j i n₁ n₂; let W1 := getTile hiso j i (n₁ + 1) n₂
  obtain ⟨hSU1, heq1, hiso1⟩ := shiftX_strip_props hiso j i n₁ n₂
  exact shift_darbouxRotSubQuad_const_on_strip (L₁ • e0) (periodic_add_e0 hper_f)
    (periodic_add_e0 hcurv) W0.hU W0.hSU W1.hU hSU1 W0.hf W1.hf W0.hdx W1.hdx
    W0.heq heq1 W0.hiso hiso1 p q hp hq

lemma shiftYDiff_const_on_tile {L₁ L₂ : ℝ} {T : PeriodicTiling L₁ L₂}
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hcurv : HasEffectiveCurvature L₁ L₂ dx χ₁₁ χ₂₂ χ₁₂)
    (hiso : IsPiecewiseC2Isometric T f dx)
    (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ)
    {p q : ℝ²} (hp : (T.shiftedStrip j i n₁ n₂).mem p)
    (hq : (T.shiftedStrip j i n₁ n₂).mem q) :
    shiftYDiff hiso χ₁₁ χ₂₂ χ₁₂ j i n₁ n₂ p = shiftYDiff hiso χ₁₁ χ₂₂ χ₁₂ j i n₁ n₂ q := by
  rw [hasEffectiveCurvature_iff] at hcurv
  let W0 := getTile hiso j i n₁ n₂; let W1 := getTile hiso j i n₁ (n₂ + 1)
  obtain ⟨hSU1, heq1, hiso1⟩ := shiftY_strip_props hiso j i n₁ n₂
  exact shift_darbouxRotSubQuad_const_on_strip (L₂ • e1) (periodic_add_e1 hper_f)
    (periodic_add_e1 hcurv) W0.hU W0.hSU W1.hU hSU1 W0.hf W1.hf W0.hdx W1.hdx
    W0.heq heq1 W0.hiso hiso1 p q hp hq

lemma shiftXDiff_eq_curve_trace {L₁ L₂ : ℝ} {T : PeriodicTiling L₁ L₂}
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hcurv : HasEffectiveCurvature L₁ L₂ dx χ₁₁ χ₂₂ χ₁₂)
    (hiso : IsPiecewiseC2Isometric T f dx)
    (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ)
    {η : ℝ → ℝ} {y : ℝ}
    (hS : ∀ᶠ t in 𝓝 y, (T.shiftedStrip j i n₁ n₂).mem (pt (η t) t))
    (hη : DifferentiableAt ℝ η y) :
    let q := quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
    shiftXDiff hiso χ₁₁ χ₂₂ χ₁₂ j i n₁ n₂ (pt (η y) y) =
      deriv (fun t ↦ dispU dx (pt (η t) t + L₁ • e0)) y - deriv (fun t ↦ dispU dx (pt (η t) t)) y +
        (partialX q (pt (η y) y + L₁ • e0) - partialX q (pt (η y) y)) *
          deriv (fun t ↦ f (pt (η t) t)) y := by
  rw [hasEffectiveCurvature_iff] at hcurv
  let W0 := getTile hiso j i n₁ n₂; let W1 := getTile hiso j i (n₁ + 1) n₂
  obtain ⟨hSU1, heq1, hiso1⟩ := shiftX_strip_props hiso j i n₁ n₂
  exact curve_darbouxRotSubQuad_shift_eq (L₁ • e0) (periodic_add_e0 hper_f)
    (periodic_add_e0 hcurv) W0.hU W0.hSU W1.hU hSU1 W0.hf W1.hf W0.hdx W1.hdx
    W0.heq heq1 W0.hiso hiso1 hS hη

lemma shiftYDiff_eq_curve_trace {L₁ L₂ : ℝ} {T : PeriodicTiling L₁ L₂}
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hcurv : HasEffectiveCurvature L₁ L₂ dx χ₁₁ χ₂₂ χ₁₂)
    (hiso : IsPiecewiseC2Isometric T f dx)
    (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ)
    {η : ℝ → ℝ} {y : ℝ}
    (hS : ∀ᶠ t in 𝓝 y, (T.shiftedStrip j i n₁ n₂).mem (pt (η t) t))
    (hη : DifferentiableAt ℝ η y) :
    let q := quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
    shiftYDiff hiso χ₁₁ χ₂₂ χ₁₂ j i n₁ n₂ (pt (η y) y) =
      deriv (fun t ↦ dispU dx (pt (η t) t + L₂ • e1)) y - deriv (fun t ↦ dispU dx (pt (η t) t)) y +
        (partialX q (pt (η y) y + L₂ • e1) - partialX q (pt (η y) y)) *
          deriv (fun t ↦ f (pt (η t) t)) y := by
  rw [hasEffectiveCurvature_iff] at hcurv
  let W0 := getTile hiso j i n₁ n₂; let W1 := getTile hiso j i n₁ (n₂ + 1)
  obtain ⟨hSU1, heq1, hiso1⟩ := shiftY_strip_props hiso j i n₁ n₂
  exact curve_darbouxRotSubQuad_shift_eq (L₂ • e1) (periodic_add_e1 hper_f)
    (periodic_add_e1 hcurv) W0.hU W0.hSU W1.hU hSU1 W0.hf W1.hf W0.hdx W1.hdx
    W0.heq heq1 W0.hiso hiso1 hS hη

lemma shiftXDiff_eq_horiz_trace {L₁ L₂ : ℝ} {T : PeriodicTiling L₁ L₂}
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hcurv : HasEffectiveCurvature L₁ L₂ dx χ₁₁ χ₂₂ χ₁₂)
    (hiso : IsPiecewiseC2Isometric T f dx)
    (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ)
    {x y₀ : ℝ} (hS : ∀ᶠ t in 𝓝 x, (T.shiftedStrip j i n₁ n₂).mem (pt t y₀)) :
    let q := quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
    shiftXDiff hiso χ₁₁ χ₂₂ χ₁₂ j i n₁ n₂ (pt x y₀) =
      -(deriv (fun t ↦ dispV dx (pt t y₀ + L₁ • e0)) x - deriv (fun t ↦ dispV dx (pt t y₀)) x) -
        (partialY q (pt x y₀ + L₁ • e0) - partialY q (pt x y₀)) *
          deriv (fun t ↦ f (pt t y₀)) x := by
  rw [hasEffectiveCurvature_iff] at hcurv
  let W0 := getTile hiso j i n₁ n₂; let W1 := getTile hiso j i (n₁ + 1) n₂
  obtain ⟨hSU1, heq1, hiso1⟩ := shiftX_strip_props hiso j i n₁ n₂
  exact horiz_darbouxRotSubQuad_shift_eq (L₁ • e0) (periodic_add_e0 hper_f)
    (periodic_add_e0 hcurv) W0.hU W0.hSU W1.hU hSU1 W0.hf W1.hf W0.hdx W1.hdx
    W0.heq heq1 W0.hiso hiso1 hS

lemma shiftYDiff_eq_horiz_trace {L₁ L₂ : ℝ} {T : PeriodicTiling L₁ L₂}
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hcurv : HasEffectiveCurvature L₁ L₂ dx χ₁₁ χ₂₂ χ₁₂)
    (hiso : IsPiecewiseC2Isometric T f dx)
    (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ)
    {x y₀ : ℝ} (hS : ∀ᶠ t in 𝓝 x, (T.shiftedStrip j i n₁ n₂).mem (pt t y₀)) :
    let q := quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
    shiftYDiff hiso χ₁₁ χ₂₂ χ₁₂ j i n₁ n₂ (pt x y₀) =
      -(deriv (fun t ↦ dispV dx (pt t y₀ + L₂ • e1)) x - deriv (fun t ↦ dispV dx (pt t y₀)) x) -
        (partialY q (pt x y₀ + L₂ • e1) - partialY q (pt x y₀)) *
          deriv (fun t ↦ f (pt t y₀)) x := by
  rw [hasEffectiveCurvature_iff] at hcurv
  let W0 := getTile hiso j i n₁ n₂; let W1 := getTile hiso j i n₁ (n₂ + 1)
  obtain ⟨hSU1, heq1, hiso1⟩ := shiftY_strip_props hiso j i n₁ n₂
  exact horiz_darbouxRotSubQuad_shift_eq (L₂ • e1) (periodic_add_e1 hper_f)
    (periodic_add_e1 hcurv) W0.hU W0.hSU W1.hU hSU1 W0.hf W1.hf W0.hdx W1.hdx
    W0.heq heq1 W0.hiso hiso1 hS

/-- Tile-constant `L₁ • e0` shift value of `darbouxRotSubQuad`. -/
@[nolint defsWithUnderscore] noncomputable def shiftXVal {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} (hiso : IsPiecewiseC2Isometric T f dx)
    (χ₁₁ χ₂₂ χ₁₂ : ℝ) (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ) : ℝ :=
  shiftXDiff hiso χ₁₁ χ₂₂ χ₁₂ j i n₁ n₂ (tileAnchor T j i n₁ n₂)

/-- Tile-constant `L₂ • e1` shift value of `darbouxRotSubQuad`. -/
@[nolint defsWithUnderscore] noncomputable def shiftYVal {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} (hiso : IsPiecewiseC2Isometric T f dx)
    (χ₁₁ χ₂₂ χ₁₂ : ℝ) (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ) : ℝ :=
  shiftYDiff hiso χ₁₁ χ₂₂ χ₁₂ j i n₁ n₂ (tileAnchor T j i n₁ n₂)

lemma shiftXVal_eq_of_mem {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hcurv : HasEffectiveCurvature L₁ L₂ dx χ₁₁ χ₂₂ χ₁₂)
    (hiso : IsPiecewiseC2Isometric T f dx)
    (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ)
    {p : ℝ²} (hp : (T.shiftedStrip j i n₁ n₂).mem p) :
    shiftXDiff hiso χ₁₁ χ₂₂ χ₁₂ j i n₁ n₂ p = shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ j i n₁ n₂ :=
  shiftXDiff_const_on_tile hper_f hcurv hiso j i n₁ n₂ hp (tileAnchor_mem T j i n₁ n₂)

lemma shiftYVal_eq_of_mem {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hcurv : HasEffectiveCurvature L₁ L₂ dx χ₁₁ χ₂₂ χ₁₂)
    (hiso : IsPiecewiseC2Isometric T f dx)
    (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ)
    {p : ℝ²} (hp : (T.shiftedStrip j i n₁ n₂).mem p) :
    shiftYDiff hiso χ₁₁ χ₂₂ χ₁₂ j i n₁ n₂ p = shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ j i n₁ n₂ :=
  shiftYDiff_const_on_tile hper_f hcurv hiso j i n₁ n₂ hp (tileAnchor_mem T j i n₁ n₂)

lemma exists_col_strict_at_upper {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    (j : Fin T.rows) :
    ∃ i : Fin (T.cols j), T.η j i.castSucc (T.y j.succ) < T.η j i.succ (T.y j.succ) := by
  by_contra h
  push Not at h
  have hsum_le : ∑ i : Fin (T.cols j),
      (T.η j i.succ (T.y j.succ) - T.η j i.castSucc (T.y j.succ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ sub_nonpos.mpr (h i)
  have htel : (∑ i : Fin (T.cols j),
      (T.η j i.succ (T.y j.succ) - T.η j i.castSucc (T.y j.succ))) =
      T.η j ⟨T.cols j, Nat.lt_succ_self (T.cols j)⟩ (T.y j.succ) - T.η j 0 (T.y j.succ) := by
    have hgen : ∀ (N : ℕ) (g : Fin (N + 1) → ℝ),
        (∑ k : Fin N, (g k.succ - g k.castSucc)) = g ⟨N, Nat.lt_succ_self N⟩ - g 0 := by
      intro N g
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Fin.sum_univ_castSucc]
        have hih := ih (fun k ↦ g k.castSucc)
        have hsum_eq : (∑ k : Fin N, (g k.castSucc.succ - g k.castSucc.castSucc)) =
            ∑ k : Fin N, (g k.succ.castSucc - g k.castSucc.castSucc) :=
          Finset.sum_congr rfl fun k _ ↦ by congr 2
        rw [hsum_eq, hih]
        change (g (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)).castSucc -
            g (0 : Fin (N + 1)).castSucc) +
          (g (Fin.last N).succ - g (Fin.last N).castSucc) =
          g ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ - g 0
        have ha : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)).castSucc = (Fin.last N).castSucc := by
          ext; simp
        have hb : (0 : Fin (N + 1)).castSucc = (0 : Fin (N + 2)) := by ext; simp
        have hc : (Fin.last N).succ = ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ := by ext; simp
        rw [ha, hb, hc]
        ring
    exact hgen (T.cols j) (fun k ↦ T.η j k (T.y j.succ))
  rw [htel, T.hη_period j (T.y j.succ)] at hsum_le
  linarith [T.hL₁]

lemma exists_point_avoiding_finset_open_row {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    {a b : ℝ} (hab : a < b) (j : Fin T.rows) (y' : ℝ)
    (hy' : y' ∈ Set.Icc (T.y j.castSucc) (T.y j.succ)) :
    ∃ (i : Fin (T.cols j)) (m₁ : ℤ) (x₀ : ℝ),
      x₀ ∈ Set.Ioo a b ∧
      x₀ ∈ Set.Ioo (T.η j i.castSucc y' + (m₁ : ℝ) * L₁)
        (T.η j i.succ y' + (m₁ : ℝ) * L₁) := by
  let mmin : ℤ := Int.floor ((a - T.η j 0 y') / L₁) - 1
  let mmax : ℤ := Int.ceil ((b - T.η j 0 y') / L₁) + 1
  let bad : Finset ℝ := (Finset.Icc mmin mmax).biUnion fun m ↦
    Finset.univ.image fun k : Fin (T.cols j + 1) ↦ T.η j k y' + (m : ℝ) * L₁
  have hinf : (Set.Ioo a b \ (bad : Set ℝ)).Infinite :=
    (Set.Ioo_infinite hab).sdiff bad.finite_toSet
  obtain ⟨x₀, hx₀_Ioo, hx₀_nbad⟩ := hinf.nonempty
  let m₁ : ℤ := Int.floor ((x₀ - T.η j 0 y') / L₁)
  have hx₀_ge : T.η j 0 y' ≤ x₀ - (m₁ : ℝ) * L₁ := by
    have hfl : (m₁ : ℝ) ≤ (x₀ - T.η j 0 y') / L₁ := Int.floor_le _
    nlinarith [(le_div_iff₀ T.hL₁).mp hfl]
  have hx₀_le : x₀ - (m₁ : ℝ) * L₁ ≤ T.η j ⟨T.cols j, Nat.lt_succ_self (T.cols j)⟩ y' := by
    rw [T.hη_period j y']
    have hfl : (x₀ - T.η j 0 y') / L₁ < (m₁ : ℝ) + 1 := Int.lt_floor_add_one _
    nlinarith [(div_lt_iff₀ T.hL₁).mp hfl]
  obtain ⟨i, hi⟩ := exists_fin_mem_Icc_of_mono (T.cols j) (T.hcols j) (fun k ↦ T.η j k y')
    (fun k ↦ T.hη_le j k y' hy') (x := x₀ - (m₁ : ℝ) * L₁) hx₀_ge hx₀_le
  have hm_ge : mmin ≤ m₁ := by
    have h1 : (a - T.η j 0 y') / L₁ ≤ (x₀ - T.η j 0 y') / L₁ :=
      div_le_div_of_nonneg_right (by linarith [hx₀_Ioo.1]) T.hL₁.le
    have h2 : Int.floor ((a - T.η j 0 y') / L₁) ≤ m₁ := Int.floor_mono h1
    omega
  have hm_le : m₁ ≤ mmax := by
    have h1 : (x₀ - T.η j 0 y') / L₁ ≤ (b - T.η j 0 y') / L₁ :=
      div_le_div_of_nonneg_right (by linarith [hx₀_Ioo.2]) T.hL₁.le
    have h2 : (m₁ : ℝ) ≤ (x₀ - T.η j 0 y') / L₁ := Int.floor_le _
    have h3 : (b - T.η j 0 y') / L₁ ≤ Int.ceil ((b - T.η j 0 y') / L₁) := Int.le_ceil _
    have h4 : (m₁ : ℝ) ≤ (Int.ceil ((b - T.η j 0 y') / L₁) : ℤ) := le_trans h2 (le_trans h1 h3)
    exact le_trans (Int.cast_le.mp h4) (by omega)
  have hm_mem : m₁ ∈ Finset.Icc mmin mmax := Finset.mem_Icc.mpr ⟨hm_ge, hm_le⟩
  have hne1 : x₀ ≠ T.η j i.castSucc y' + (m₁ : ℝ) * L₁ := fun heq ↦ hx₀_nbad (by
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨m₁, hm_mem, Finset.mem_image.mpr
      ⟨i.castSucc, Finset.mem_univ _, heq.symm⟩⟩))
  have hne2 : x₀ ≠ T.η j i.succ y' + (m₁ : ℝ) * L₁ := fun heq ↦ hx₀_nbad (by
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨m₁, hm_mem, Finset.mem_image.mpr
      ⟨i.succ, Finset.mem_univ _, heq.symm⟩⟩))
  refine ⟨i, m₁, x₀, hx₀_Ioo, ?_⟩
  exact ⟨lt_of_le_of_ne (by linarith [hi.1]) hne1.symm, lt_of_le_of_ne (by linarith [hi.2]) hne2⟩

private lemma mem_shiftedStrip_pt {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    (j : Fin T.rows) (i : Fin (T.cols j)) (n₁ n₂ : ℤ) (x y : ℝ)
    (hy : y - (n₂ : ℝ) * L₂ ∈ Set.Icc (T.y j.castSucc) (T.y j.succ))
    (hx : x - (n₁ : ℝ) * L₁ ∈
      Set.Icc (T.η j i.castSucc (y - (n₂ : ℝ) * L₂)) (T.η j i.succ (y - (n₂ : ℝ) * L₂))) :
    (T.shiftedStrip j i n₁ n₂).mem (pt x y) := by
  rw [PeriodicTiling.shiftedStrip_def, CurvedHStrip.mem_translate, CurvedHStrip.mem_iff,
    (T.strip_def j i).1, (T.strip_def j i).2.1, (T.strip_def j i).2.2.1,
    (T.strip_def j i).2.2.2]
  simp only [pt_apply_zero, pt_apply_one]
  exact ⟨hy, hx⟩

lemma shiftVals_global_const {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hcurv : HasEffectiveCurvature L₁ L₂ dx χ₁₁ χ₂₂ χ₁₂)
    (hiso : IsPiecewiseC2Isometric T f dx) :
    (∀ j i n₁ n₂, shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ j i n₁ n₂ =
      shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ ⟨0, T.hrows⟩ ⟨0, T.hcols _⟩ 0 0) ∧
    (∀ j i n₁ n₂, shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ j i n₁ n₂ =
      shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ ⟨0, T.hrows⟩ ⟨0, T.hcols _⟩ 0 0) := by
  have hcol : ∀ (j : Fin T.rows) (n₁ n₂ : ℤ) (i : Fin (T.cols j)),
      shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ j i n₁ n₂ =
        shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ j ⟨0, T.hcols j⟩ n₁ n₂ ∧
      shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ j i n₁ n₂ =
        shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ j ⟨0, T.hcols j⟩ n₁ n₂ := by
    intro j n₁ n₂ i
    have hstep_col : ∀ (k : ℕ) (hk : k + 1 < T.cols j),
        shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ j ⟨k + 1, hk⟩ n₁ n₂ =
          shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ j ⟨k, Nat.lt_of_succ_lt hk⟩ n₁ n₂ ∧
        shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ j ⟨k + 1, hk⟩ n₁ n₂ =
          shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ j ⟨k, Nat.lt_of_succ_lt hk⟩ n₁ n₂ := by
      intro k hk
      let iPrev : Fin (T.cols j) := ⟨k, Nat.lt_of_succ_lt hk⟩
      let iCurr : Fin (T.cols j) := ⟨k + 1, hk⟩
      let ym : ℝ := (T.y j.castSucc + T.y j.succ) / 2 + (n₂ : ℝ) * L₂
      have hy_lo := T.hy_strict (show j.castSucc < j.succ from Nat.lt_succ_self j)
      have hym_oo : ym - (n₂ : ℝ) * L₂ ∈ Set.Ioo (T.y j.castSucc) (T.y j.succ) := by
        dsimp only [ym]; exact ⟨by linarith, by linarith⟩
      let η : ℝ → ℝ := fun y ↦ T.η j ⟨k + 1, by omega⟩ (y - (n₂ : ℝ) * L₂) + (n₁ : ℝ) * L₁
      have hη_diff : DifferentiableAt ℝ η ym :=
        ((T.hη_diff j ⟨k + 1, by omega⟩ (ym - (n₂ : ℝ) * L₂)
          (Set.Ioo_subset_Icc_self hym_oo)).comp ym
          (differentiableAt_id.sub (differentiableAt_const _))).add (differentiableAt_const _)
      have hopen : IsOpen { t : ℝ | t - (n₂ : ℝ) * L₂ ∈ Set.Ioo (T.y j.castSucc) (T.y j.succ) } :=
        isOpen_Ioo.preimage (continuous_id.sub continuous_const)
      have hS_prev : ∀ᶠ t in 𝓝 ym, (T.shiftedStrip j iPrev n₁ n₂).mem (pt (η t) t) := by
        filter_upwards [hopen.mem_nhds hym_oo] with t ht
        have htcc := Set.Ioo_subset_Icc_self ht
        refine mem_shiftedStrip_pt T j iPrev n₁ n₂ (η t) t htcc ⟨?_, ?_⟩
        · dsimp only [η, iPrev]
          simpa [add_sub_cancel_right] using
            T.hη_le j ⟨k, Nat.lt_of_succ_lt hk⟩ (t - (n₂ : ℝ) * L₂) htcc
        · dsimp only [η, iPrev]
          rw [show (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin (T.cols j)).succ =
            ⟨k + 1, by omega⟩ from Fin.ext rfl]
          simp [add_sub_cancel_right]
      have hS_curr : ∀ᶠ t in 𝓝 ym, (T.shiftedStrip j iCurr n₁ n₂).mem (pt (η t) t) := by
        filter_upwards [hopen.mem_nhds hym_oo] with t ht
        have htcc := Set.Ioo_subset_Icc_self ht
        refine mem_shiftedStrip_pt T j iCurr n₁ n₂ (η t) t htcc ⟨?_, ?_⟩
        · dsimp only [η, iCurr]; simp [add_sub_cancel_right]
        · dsimp only [η]
          have hle := T.hη_le j iCurr (t - (n₂ : ℝ) * L₂) htcc
          change T.η j ⟨k + 1, by omega⟩ (t - (n₂ : ℝ) * L₂) ≤ _ at hle
          linarith
      have hx_eq : shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ j iCurr n₁ n₂ =
          shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ j iPrev n₁ n₂ := by
        rw [← shiftXVal_eq_of_mem T hper_f hcurv hiso j iCurr n₁ n₂ hS_curr.self_of_nhds,
          ← shiftXVal_eq_of_mem T hper_f hcurv hiso j iPrev n₁ n₂ hS_prev.self_of_nhds,
          shiftXDiff_eq_curve_trace hper_f hcurv hiso j iCurr n₁ n₂ hS_curr hη_diff,
          shiftXDiff_eq_curve_trace hper_f hcurv hiso j iPrev n₁ n₂ hS_prev hη_diff]
      have hy_eq : shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ j iCurr n₁ n₂ =
          shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ j iPrev n₁ n₂ := by
        rw [← shiftYVal_eq_of_mem T hper_f hcurv hiso j iCurr n₁ n₂ hS_curr.self_of_nhds,
          ← shiftYVal_eq_of_mem T hper_f hcurv hiso j iPrev n₁ n₂ hS_prev.self_of_nhds,
          shiftYDiff_eq_curve_trace hper_f hcurv hiso j iCurr n₁ n₂ hS_curr hη_diff,
          shiftYDiff_eq_curve_trace hper_f hcurv hiso j iPrev n₁ n₂ hS_prev hη_diff]
      exact ⟨hx_eq, hy_eq⟩
    have hnat : ∀ (k : ℕ) (hk : k < T.cols j),
        shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ j ⟨k, hk⟩ n₁ n₂ =
          shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ j ⟨0, T.hcols j⟩ n₁ n₂ ∧
        shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ j ⟨k, hk⟩ n₁ n₂ =
          shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ j ⟨0, T.hcols j⟩ n₁ n₂ := by
      intro k
      induction k with
      | zero => intro _; exact ⟨rfl, rfl⟩
      | succ k ih =>
        intro hk
        have hs := hstep_col k hk; have hp := ih (Nat.lt_of_succ_lt hk)
        exact ⟨hs.1.trans hp.1, hs.2.trans hp.2⟩
    exact hnat i.1 i.isLt
  have hn1 : ∀ (j : Fin T.rows) (n₂ : ℤ) (n₁ : ℤ),
      shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ j ⟨0, T.hcols j⟩ n₁ n₂ =
        shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ j ⟨0, T.hcols j⟩ 0 n₂ ∧
      shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ j ⟨0, T.hcols j⟩ n₁ n₂ =
        shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ j ⟨0, T.hcols j⟩ 0 n₂ := by
    intro j n₂
    have hstep : ∀ m₁ : ℤ,
        shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ j ⟨0, T.hcols j⟩ (m₁ + 1) n₂ =
          shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ j ⟨0, T.hcols j⟩ m₁ n₂ ∧
        shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ j ⟨0, T.hcols j⟩ (m₁ + 1) n₂ =
          shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ j ⟨0, T.hcols j⟩ m₁ n₂ := by
      intro m₁
      let iLast : Fin (T.cols j) := ⟨T.cols j - 1, Nat.sub_lt (T.hcols j) Nat.one_pos⟩
      let ym : ℝ := (T.y j.castSucc + T.y j.succ) / 2 + (n₂ : ℝ) * L₂
      have hy_lo := T.hy_strict (show j.castSucc < j.succ from Nat.lt_succ_self j)
      have hym_oo : ym - (n₂ : ℝ) * L₂ ∈ Set.Ioo (T.y j.castSucc) (T.y j.succ) := by
        dsimp only [ym]; exact ⟨by linarith, by linarith⟩
      let η : ℝ → ℝ := fun y ↦ T.η j 0 (y - (n₂ : ℝ) * L₂) + ((m₁ + 1 : ℤ) : ℝ) * L₁
      have hη_diff : DifferentiableAt ℝ η ym :=
        ((T.hη_diff j 0 (ym - (n₂ : ℝ) * L₂) (Set.Ioo_subset_Icc_self hym_oo)).comp ym
          (differentiableAt_id.sub (differentiableAt_const _))).add (differentiableAt_const _)
      have hopen : IsOpen { t : ℝ | t - (n₂ : ℝ) * L₂ ∈ Set.Ioo (T.y j.castSucc) (T.y j.succ) } :=
        isOpen_Ioo.preimage (continuous_id.sub continuous_const)
      have hS_last : ∀ᶠ t in 𝓝 ym, (T.shiftedStrip j iLast m₁ n₂).mem (pt (η t) t) := by
        filter_upwards [hopen.mem_nhds hym_oo] with t ht
        have htcc := Set.Ioo_subset_Icc_self ht
        have hsucc : iLast.succ = ⟨T.cols j, Nat.lt_succ_self (T.cols j)⟩ :=
          Fin.ext (Nat.sub_add_cancel (T.hcols j))
        refine mem_shiftedStrip_pt T j iLast m₁ n₂ (η t) t htcc ⟨?_, ?_⟩
        · dsimp only [η]; have hle := T.hη_le j iLast (t - (n₂ : ℝ) * L₂) htcc
          rw [hsucc, T.hη_period] at hle; simp only [Int.cast_add, Int.cast_one]; linarith
        · dsimp only [η]; rw [hsucc, T.hη_period]; simp only [Int.cast_add, Int.cast_one]; linarith
      have hS_zero : ∀ᶠ t in 𝓝 ym,
          (T.shiftedStrip j ⟨0, T.hcols j⟩ (m₁ + 1) n₂).mem (pt (η t) t) := by
        filter_upwards [hopen.mem_nhds hym_oo] with t ht
        have htcc := Set.Ioo_subset_Icc_self ht
        refine mem_shiftedStrip_pt T j ⟨0, T.hcols j⟩ (m₁ + 1) n₂ (η t) t htcc ⟨?_, ?_⟩
        · dsimp only [η]; simp
        · dsimp only [η]; have hle := T.hη_le j ⟨0, T.hcols j⟩ (t - (n₂ : ℝ) * L₂) htcc
          rw [show (⟨0, T.hcols j⟩ : Fin (T.cols j)).succ =
            ⟨1, Nat.succ_lt_succ (T.hcols j)⟩ from Fin.ext rfl]
          change T.η j 0 (t - (n₂ : ℝ) * L₂) ≤
            T.η j ⟨1, Nat.succ_lt_succ (T.hcols j)⟩ (t - (n₂ : ℝ) * L₂) at hle
          linarith
      have hx_step : shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ j ⟨0, T.hcols j⟩ (m₁ + 1) n₂ =
          shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ j iLast m₁ n₂ := by
        rw [← shiftXVal_eq_of_mem T hper_f hcurv hiso j ⟨0, T.hcols j⟩ (m₁ + 1) n₂
            hS_zero.self_of_nhds,
          ← shiftXVal_eq_of_mem T hper_f hcurv hiso j iLast m₁ n₂ hS_last.self_of_nhds,
          shiftXDiff_eq_curve_trace hper_f hcurv hiso j ⟨0, T.hcols j⟩ (m₁ + 1) n₂
            hS_zero hη_diff,
          shiftXDiff_eq_curve_trace hper_f hcurv hiso j iLast m₁ n₂ hS_last hη_diff]
      have hy_step : shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ j ⟨0, T.hcols j⟩ (m₁ + 1) n₂ =
          shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ j iLast m₁ n₂ := by
        rw [← shiftYVal_eq_of_mem T hper_f hcurv hiso j ⟨0, T.hcols j⟩ (m₁ + 1) n₂
            hS_zero.self_of_nhds,
          ← shiftYVal_eq_of_mem T hper_f hcurv hiso j iLast m₁ n₂ hS_last.self_of_nhds,
          shiftYDiff_eq_curve_trace hper_f hcurv hiso j ⟨0, T.hcols j⟩ (m₁ + 1) n₂
            hS_zero hη_diff,
          shiftYDiff_eq_curve_trace hper_f hcurv hiso j iLast m₁ n₂ hS_last hη_diff]
      have hc := hcol j m₁ n₂ iLast
      exact ⟨hx_step.trans hc.1, hy_step.trans hc.2⟩
    intro n₁; refine Int.induction_on n₁ ⟨rfl, rfl⟩
      (fun k ih ↦ ⟨(hstep k).1.trans ih.1, (hstep k).2.trans ih.2⟩) (fun k ih ↦ by
        have hs := hstep (-k - 1); rw [show (-k - 1 : ℤ) + 1 = -k by omega] at hs
        exact ⟨hs.1.symm.trans ih.1, hs.2.symm.trans ih.2⟩)
  have hrow_step : ∀ (j₁ j₂ : Fin T.rows) (n₂₁ n₂₂ : ℤ),
      T.y j₁.succ + (n₂₁ : ℝ) * L₂ = T.y j₂.castSucc + (n₂₂ : ℝ) * L₂ →
      shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ j₁ ⟨0, T.hcols j₁⟩ 0 n₂₁ =
        shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ j₂ ⟨0, T.hcols j₂⟩ 0 n₂₂ ∧
      shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ j₁ ⟨0, T.hcols j₁⟩ 0 n₂₁ =
        shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ j₂ ⟨0, T.hcols j₂⟩ 0 n₂₂ := by
    intro j₁ j₂ n₂₁ n₂₂ hy_eq
    obtain ⟨i₁, hi₁⟩ := exists_col_strict_at_upper T j₁
    let y0 : ℝ := T.y j₁.succ + (n₂₁ : ℝ) * L₂
    obtain ⟨i₂, m₁, x₀, hx₀_1, hx₀_2⟩ := exists_point_avoiding_finset_open_row T hi₁ j₂
      (T.y j₂.castSucc) ⟨le_rfl, (T.hy_strict (show j₂.castSucc < j₂.succ from
        Nat.lt_succ_self j₂)).le⟩
    have hS1 : ∀ᶠ t in 𝓝 x₀, (T.shiftedStrip j₁ i₁ 0 n₂₁).mem (pt t y0) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx₀_1] with t ht
      have hsuby : y0 - (n₂₁ : ℝ) * L₂ = T.y j₁.succ := by dsimp only [y0]; ring
      refine mem_shiftedStrip_pt T j₁ i₁ 0 n₂₁ t y0
        (by rw [hsuby]; exact ⟨(T.hy_strict (show j₁.castSucc < j₁.succ from
          Nat.lt_succ_self j₁)).le, le_rfl⟩)
        (by rw [hsuby]; simp only [Int.cast_zero, zero_mul, sub_zero]; exact ⟨ht.1.le, ht.2.le⟩)
    have hS2 : ∀ᶠ t in 𝓝 x₀, (T.shiftedStrip j₂ i₂ m₁ n₂₂).mem (pt t y0) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx₀_2] with t ht
      have hsuby : y0 - (n₂₂ : ℝ) * L₂ = T.y j₂.castSucc := by dsimp only [y0]; linarith
      refine mem_shiftedStrip_pt T j₂ i₂ m₁ n₂₂ t y0
        (by rw [hsuby]; exact ⟨le_rfl, (T.hy_strict (show j₂.castSucc < j₂.succ from
          Nat.lt_succ_self j₂)).le⟩)
        (by rw [hsuby]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hx_eq : shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ j₁ i₁ 0 n₂₁ =
        shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ j₂ i₂ m₁ n₂₂ := by
      rw [← shiftXVal_eq_of_mem T hper_f hcurv hiso j₁ i₁ 0 n₂₁ hS1.self_of_nhds,
        ← shiftXVal_eq_of_mem T hper_f hcurv hiso j₂ i₂ m₁ n₂₂ hS2.self_of_nhds,
        shiftXDiff_eq_horiz_trace hper_f hcurv hiso j₁ i₁ 0 n₂₁ hS1,
        shiftXDiff_eq_horiz_trace hper_f hcurv hiso j₂ i₂ m₁ n₂₂ hS2]
    have hy_eq_val : shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ j₁ i₁ 0 n₂₁ =
        shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ j₂ i₂ m₁ n₂₂ := by
      rw [← shiftYVal_eq_of_mem T hper_f hcurv hiso j₁ i₁ 0 n₂₁ hS1.self_of_nhds,
        ← shiftYVal_eq_of_mem T hper_f hcurv hiso j₂ i₂ m₁ n₂₂ hS2.self_of_nhds,
        shiftYDiff_eq_horiz_trace hper_f hcurv hiso j₁ i₁ 0 n₂₁ hS1,
        shiftYDiff_eq_horiz_trace hper_f hcurv hiso j₂ i₂ m₁ n₂₂ hS2]
    have hc1 := hcol j₁ 0 n₂₁ i₁; have hc2 := hcol j₂ m₁ n₂₂ i₂; have hn := hn1 j₂ n₂₂ m₁
    exact ⟨hc1.1.symm.trans (hx_eq.trans (hc2.1.trans hn.1)),
      hc1.2.symm.trans (hy_eq_val.trans (hc2.2.trans hn.2))⟩
  have hrow : ∀ (n₂ : ℤ) (j : Fin T.rows),
      shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ j ⟨0, T.hcols j⟩ 0 n₂ =
        shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ ⟨0, T.hrows⟩ ⟨0, T.hcols _⟩ 0 n₂ ∧
      shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ j ⟨0, T.hcols j⟩ 0 n₂ =
        shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ ⟨0, T.hrows⟩ ⟨0, T.hcols _⟩ 0 n₂ := by
    intro n₂ j
    have hnat_row : ∀ (k : ℕ) (hk : k < T.rows),
        shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ ⟨k, hk⟩ ⟨0, T.hcols _⟩ 0 n₂ =
          shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ ⟨0, T.hrows⟩ ⟨0, T.hcols _⟩ 0 n₂ ∧
        shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ ⟨k, hk⟩ ⟨0, T.hcols _⟩ 0 n₂ =
          shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ ⟨0, T.hrows⟩ ⟨0, T.hcols _⟩ 0 n₂ := by
      intro k; induction k with
      | zero => intro _; exact ⟨rfl, rfl⟩
      | succ k ih =>
        intro hk
        let jPrev : Fin T.rows := ⟨k, Nat.lt_of_succ_lt hk⟩
        let jCurr : Fin T.rows := ⟨k + 1, hk⟩
        have hs := hrow_step jPrev jCurr n₂ n₂ (by rw [show jPrev.succ = jCurr.castSucc from
          Fin.ext rfl])
        have hp := ih (Nat.lt_of_succ_lt hk)
        exact ⟨hs.1.symm.trans hp.1, hs.2.symm.trans hp.2⟩
    exact hnat_row j.1 j.isLt
  have hn2 : ∀ n₂ : ℤ,
      shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ ⟨0, T.hrows⟩ ⟨0, T.hcols _⟩ 0 n₂ =
        shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ ⟨0, T.hrows⟩ ⟨0, T.hcols _⟩ 0 0 ∧
      shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ ⟨0, T.hrows⟩ ⟨0, T.hcols _⟩ 0 n₂ =
        shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ ⟨0, T.hrows⟩ ⟨0, T.hcols _⟩ 0 0 := by
    have hstep : ∀ m₂ : ℤ,
        shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ ⟨0, T.hrows⟩ ⟨0, T.hcols _⟩ 0 (m₂ + 1) =
          shiftXVal T hiso χ₁₁ χ₂₂ χ₁₂ ⟨0, T.hrows⟩ ⟨0, T.hcols _⟩ 0 m₂ ∧
        shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ ⟨0, T.hrows⟩ ⟨0, T.hcols _⟩ 0 (m₂ + 1) =
          shiftYVal T hiso χ₁₁ χ₂₂ χ₁₂ ⟨0, T.hrows⟩ ⟨0, T.hcols _⟩ 0 m₂ := by
      intro m₂
      let jLast : Fin T.rows := ⟨T.rows - 1, Nat.sub_lt T.hrows Nat.one_pos⟩
      have hs := hrow_step jLast ⟨0, T.hrows⟩ m₂ (m₂ + 1) (by
        rw [show jLast.succ = ⟨T.rows, Nat.lt_succ_self T.rows⟩ from
          Fin.ext (Nat.sub_add_cancel T.hrows), T.hyR,
          show (⟨0, T.hrows⟩ : Fin T.rows).castSucc = 0 from Fin.ext rfl, T.hy₀]
        simp only [Int.cast_add, Int.cast_one]; ring)
      have hr := hrow m₂ jLast; exact ⟨hs.1.symm.trans hr.1, hs.2.symm.trans hr.2⟩
    intro n₂; refine Int.induction_on n₂ ⟨rfl, rfl⟩
      (fun k ih ↦ ⟨(hstep k).1.trans ih.1, (hstep k).2.trans ih.2⟩) (fun k ih ↦ by
        have hs := hstep (-k - 1); rw [show (-k - 1 : ℤ) + 1 = -k by omega] at hs
        exact ⟨hs.1.symm.trans ih.1, hs.2.symm.trans ih.2⟩)
  exact ⟨fun j i n₁ n₂ ↦
      (hcol j n₁ n₂ i).1.trans ((hn1 j n₂ n₁).1.trans ((hrow n₂ j).1.trans (hn2 n₂).1)),
    fun j i n₁ n₂ ↦
      (hcol j n₁ n₂ i).2.trans ((hn1 j n₂ n₁).2.trans ((hrow n₂ j).2.trans (hn2 n₂).2))⟩
end
end Papers.arxiv_2511_00223
