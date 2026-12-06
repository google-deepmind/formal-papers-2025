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

public import Papers.arxiv_2511_00223.ExplicitModes
public import Papers.arxiv_2511_00223.MainTheorem

/-!
# Use Cases of Strain-Curvature Duality for Periodic Surfaces

Applications of the global strain-curvature duality constraint to concrete classes of doubly
periodic surfaces and origami tessellations: rigidity of the flat plane, orthogonality of
stretching and bending on the simply corrugated plane, shear resistance of doubly corrugated
translation surfaces and twisting shells, anticlastic Miura-ori bending, and principal-axis
duality with nonzero shear for auxetic and anauxetic responses.

## Main declarations

- **Flat plane rigidity**: `Papers.arxiv_2511_00223.flatPlaneSurf_effectiveStrains_eq_zero`,
  `Papers.arxiv_2511_00223.flatPlaneSurf_no_effectiveMembraneMode`.
- **Simply corrugated plane**: `Papers.arxiv_2511_00223.corrugatedSurf_effectiveStrain22_eq_zero`,
  `Papers.arxiv_2511_00223.corrugatedSurf_effectiveStrain12_eq_zero`,
  `Papers.arxiv_2511_00223.corrugatedSurf_effectiveCurvature22_eq_zero`,
  `Papers.arxiv_2511_00223.witness_corrugatedSurf_duality`.
- **Doubly corrugated translation surfaces**:
  `Papers.arxiv_2511_00223.translationGraphFun_shearless_of_isometric`,
  `Papers.arxiv_2511_00223.translationGraphFun_effectiveStrain12_eq_zero`.
- **Shear resistance from pure twisting flexure and Miura-ori duality**:
  `Papers.arxiv_2511_00223.effectiveStrain12_eq_zero_of_pure_twisting_flexure`,
  `Papers.arxiv_2511_00223.shearless_of_twisting_curvature`,
  `Papers.arxiv_2511_00223.MiuraOri.witness_miuraOri_anticlastic_duality`,
  `Papers.arxiv_2511_00223.MiuraOri.witness_miuraOri_twisting_theorem1`.
- **Nonzero-shear principal-axis duality and auxetic/anauxetic witnesses**:
  `Papers.arxiv_2511_00223.witness_obliqueSurf_nonzero_shear_duality`,
  `Papers.arxiv_2511_00223.witness_cosCosSurf_anauxetic_duality`,
  `Papers.arxiv_2511_00223.witness_auxetic_nonzero_shear_anticlastic`,
  `Papers.arxiv_2511_00223.witness_anauxetic_nonzero_shear_synclastic`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2511.00223v1`, Section 3):
- Section 3, Example 1 (`main.tex` lines 178–188):
  `Papers.arxiv_2511_00223.flatPlaneSurf_effectiveStrains_eq_zero`,
  `Papers.arxiv_2511_00223.flatPlaneSurf_no_effectiveMembraneMode`.
- Section 3, Example 2 (`main.tex` lines 190–192):
  `Papers.arxiv_2511_00223.corrugatedSurf_effectiveStrain22_eq_zero`,
  `Papers.arxiv_2511_00223.corrugatedSurf_effectiveStrain12_eq_zero`,
  `Papers.arxiv_2511_00223.corrugatedSurf_effectiveCurvature22_eq_zero`,
  `Papers.arxiv_2511_00223.witness_corrugatedSurf_duality`.
- Section 3, Example 3 (`main.tex` lines 194–200):
  `Papers.arxiv_2511_00223.translationGraphFun_shearless_of_isometric`,
  `Papers.arxiv_2511_00223.translationGraphFun_effectiveStrain12_eq_zero`.
- Section 3, Example 4 (`main.tex` lines 202–204):
  `Papers.arxiv_2511_00223.effectiveStrain12_eq_zero_of_pure_twisting_flexure`,
  `Papers.arxiv_2511_00223.shearless_of_twisting_curvature`,
  `Papers.arxiv_2511_00223.MiuraOri.witness_miuraOri_anticlastic_duality`,
  `Papers.arxiv_2511_00223.MiuraOri.witness_miuraOri_twisting_theorem1`.
- Section 3, Example 5 (`main.tex` lines 206–212):
  `Papers.arxiv_2511_00223.witness_obliqueSurf_nonzero_shear_duality`,
  `Papers.arxiv_2511_00223.witness_cosCosSurf_anauxetic_duality`,
  `Papers.arxiv_2511_00223.witness_auxetic_nonzero_shear_anticlastic`,
  `Papers.arxiv_2511_00223.witness_anauxetic_nonzero_shear_synclastic`.

## Formalization Notes

None (source discrepancies in the twisting flexure ansatz and raw effective-strain normalization
are documented in `Papers/arxiv_2511_00223/ExplicitModes.lean` and under
`## Formalization Notes` in `Papers/arxiv_2511_00223/README.md`).
-/

public section

namespace Papers.arxiv_2511_00223

open Matrix
open scoped ContDiff Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Flat Plane Rigidity -/

/-- Every `C²` infinitesimal isometric deflection of the flat plane with `(L₁, L₂)`-doubly periodic
vertical component (`0 < L₁, 0 < L₂`) has vanishing normalized effective strains
`E₁₁ = E₂₂ = E₁₂ = 0`. -/
theorem flatPlaneSurf_effectiveStrains_eq_zero {L₁ L₂ : ℝ} {dx : ℝ² → ℝ³}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hdx : ContDiff ℝ 2 dx)
    (hiso : IsIsometricDeflection flatPlaneSurf dx)
    (hper_w : IsDoublyPeriodic L₁ L₂ (dispW dx)) :
    effectiveStrain11 flatPlaneSurf dx L₁ = 0 ∧
      effectiveStrain22 flatPlaneSurf dx L₂ = 0 ∧
      effectiveStrain12 flatPlaneSurf dx L₁ L₂ = 0 := by
  have hf : ContDiff ℝ 2 flatPlaneSurf := contDiff_flatPlaneSurf.of_le (by simp)
  have hper_f : IsDoublyPeriodic L₁ L₂ flatPlaneSurf := isDoublyPeriodic_flatPlaneSurf L₁ L₂
  obtain ⟨hiso_x, hcurv_x, _⟩ :=
    (isEffectiveFlexureMode_iff _ _ _ _ _ _ _).mp (isEffectiveFlexureMode_flatFlexureX L₁ L₂)
  obtain ⟨hiso_y, hcurv_y, _⟩ :=
    (isEffectiveFlexureMode_iff _ _ _ _ _ _ _).mp (isEffectiveFlexureMode_flatFlexureY L₁ L₂)
  obtain ⟨hiso_xy, hcurv_xy, _⟩ :=
    (isEffectiveFlexureMode_iff _ _ _ _ _ _ _).mp (isEffectiveFlexureMode_flatFlexureXY L₁ L₂)
  have h11 := strainCurvatureForm_eq_zero_of_isometric hL₁ hL₂ hf hper_f hdx hiso hper_w
    (contDiff_flatFlexureY.of_le (by simp)) hiso_y hcurv_y
  have h22 := strainCurvatureForm_eq_zero_of_isometric hL₁ hL₂ hf hper_f hdx hiso hper_w
    (contDiff_flatFlexureX.of_le (by simp)) hiso_x hcurv_x
  have h12 := strainCurvatureForm_eq_zero_of_isometric hL₁ hL₂ hf hper_f hdx hiso hper_w
    (contDiff_flatFlexureXY.of_le (by simp)) hiso_xy hcurv_xy
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The flat plane admits no `C²` effective membrane mode on `[0, L₁] × [0, L₂]` (`0 < L₁, 0 < L₂`);
moreover, for every `C²` isometric deflection with doubly periodic vertical component, all raw
effective strains also vanish. -/
theorem flatPlaneSurf_no_effectiveMembraneMode {L₁ L₂ : ℝ} {dx : ℝ² → ℝ³}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hdx : ContDiff ℝ 2 dx) :
    ¬ IsEffectiveMembraneMode flatPlaneSurf L₁ L₂ dx ∧
      (IsIsometricDeflection flatPlaneSurf dx →
        IsDoublyPeriodic L₁ L₂ (dispW dx) →
        rawEffectiveStrain11 flatPlaneSurf dx L₁ = 0 ∧
          rawEffectiveStrain22 flatPlaneSurf dx L₂ = 0 ∧
          rawEffectiveStrain12 flatPlaneSurf dx L₁ L₂ = 0) := by
  have hper_f := isDoublyPeriodic_flatPlaneSurf L₁ L₂
  refine ⟨fun hmem ↦ ?_, fun hiso hper_w ↦ ?_⟩
  · obtain ⟨hiso, hper_w, hne⟩ := (isEffectiveMembraneMode_iff _ _ _ _).mp hmem
    obtain ⟨h11, h22, h12⟩ := flatPlaneSurf_effectiveStrains_eq_zero hL₁ hL₂ hdx hiso hper_w
    rcases hne with h | h | h <;> [exact h h11; exact h h22; exact h h12]
  · obtain ⟨h11, h22, h12⟩ := flatPlaneSurf_effectiveStrains_eq_zero hL₁ hL₂ hdx hiso hper_w
    rw [rawEffectiveStrain11_eq_mul hper_f hL₁, rawEffectiveStrain22_eq_mul hper_f hL₂,
      rawEffectiveStrain12_eq_mul hper_f hL₁ hL₂, h11, h22, h12]
    exact ⟨by ring, by ring, by ring⟩

/-! ### 2. Simply Corrugated Plane -/

/-- Every `C²` effective membrane mode of the simply corrugated plane `(x, y) ↦ (x, y, cos x)` on
`[0, 2π] × [0, L₂]` (`0 < L₂`) has vanishing normalized and raw `y`-axial effective strain. -/
theorem corrugatedSurf_effectiveStrain22_eq_zero {L₂ : ℝ} {dx : ℝ² → ℝ³}
    (hL₂ : 0 < L₂) (hdx : ContDiff ℝ 2 dx)
    (hmem : IsEffectiveMembraneMode corrugatedSurf (2 * Real.pi) L₂ dx) :
    effectiveStrain22 corrugatedSurf dx L₂ = 0 ∧
      rawEffectiveStrain22 corrugatedSurf dx L₂ = 0 := by
  have hper_f := isDoublyPeriodic_corrugatedSurf L₂
  have hdual := effective_strain_curvature_orthogonality Real.two_pi_pos hL₂
    (contDiff_corrugatedSurf.of_le (by simp)) hper_f hdx hmem
    (contDiff_corrugatedFlexureDisp.of_le (by simp))
    (isEffectiveFlexureMode_corrugatedFlexureDisp L₂)
  have h22 : effectiveStrain22 corrugatedSurf dx L₂ = 0 := by linarith
  exact ⟨h22, by rw [rawEffectiveStrain22_eq_mul hper_f hL₂, h22, mul_zero]⟩

/-- Every `C²` effective membrane mode of the simply corrugated plane `(x, y) ↦ (x, y, cos x)` on
`[0, 2π] × [0, L₂]` (`0 < L₂`) has vanishing normalized and raw effective shear strain. -/
theorem corrugatedSurf_effectiveStrain12_eq_zero {L₂ : ℝ} {dx : ℝ² → ℝ³}
    (hL₂ : 0 < L₂) (hdx : ContDiff ℝ 2 dx)
    (hmem : IsEffectiveMembraneMode corrugatedSurf (2 * Real.pi) L₂ dx) :
    effectiveStrain12 corrugatedSurf dx (2 * Real.pi) L₂ = 0 ∧
      rawEffectiveStrain12 corrugatedSurf dx (2 * Real.pi) L₂ = 0 := by
  have hsurf : corrugatedSurf = TauCeti.translationGraphFun Real.cos (fun _ ↦ 0) :=
    funext fun p ↦ by rw [corrugatedSurf_apply, TauCeti.translationGraphFun_apply, add_zero]
  have hper_f := isDoublyPeriodic_corrugatedSurf L₂
  have hflex : IsEffectiveFlexureMode corrugatedSurf (2 * Real.pi) L₂
      (twistingFlexureDisp Real.cos (fun _ ↦ 0)) 0 0 1 := by
    rw [hsurf]
    exact isEffectiveFlexureMode_twistingFlexureDisp
      (Real.contDiff_cos (n := 1)) contDiff_const (2 * Real.pi) L₂
  have hdual := effective_strain_curvature_orthogonality Real.two_pi_pos hL₂
    (contDiff_corrugatedSurf.of_le (by simp)) hper_f hdx hmem
    (contDiff_twistingFlexureDisp (Real.contDiff_cos (n := 2)) contDiff_const) hflex
  have h12 : effectiveStrain12 corrugatedSurf dx (2 * Real.pi) L₂ = 0 := by linarith
  exact ⟨h12, by rw [rawEffectiveStrain12_eq_mul hper_f Real.two_pi_pos hL₂, h12, mul_zero]⟩

/-- Every `C²` effective flexure mode of the simply corrugated plane `(x, y) ↦ (x, y, cos x)` on
`[0, 2π] × [0, L₂]` (`0 < L₂`) has vanishing `y`-curvature `χ₂₂ = 0`. -/
theorem corrugatedSurf_effectiveCurvature22_eq_zero {L₂ : ℝ} {dx_b : ℝ² → ℝ³}
    {χ₁₁ χ₂₂ χ₁₂ : ℝ} (hL₂ : 0 < L₂) (hdx_b : ContDiff ℝ 2 dx_b)
    (hflex : IsEffectiveFlexureMode corrugatedSurf (2 * Real.pi) L₂ dx_b χ₁₁ χ₂₂ χ₁₂) :
    χ₂₂ = 0 := by
  have hdual := effective_strain_curvature_orthogonality Real.two_pi_pos hL₂
    (contDiff_corrugatedSurf.of_le (by simp)) (isDoublyPeriodic_corrugatedSurf L₂)
    (contDiff_corrugatedMembraneDisp.of_le (by simp))
    (isEffectiveMembraneMode_corrugatedMembraneDisp L₂) hdx_b hflex
  rw [effectiveStrain11_corrugatedMembraneDisp, effectiveStrain22_corrugatedMembraneDisp hL₂,
    effectiveStrain12_corrugatedMembraneDisp hL₂] at hdual
  linarith

/-- Concrete joint non-vacuity witness for strain-curvature duality on the simply corrugated plane
`corrugatedSurf` over the square unit cell `[0, 2π] × [0, 2π]`, verifying all hypotheses and
conclusions of both normalized and raw strain-curvature duality simultaneously with
`effectiveStrain11 = -1 / 2 ≠ 0` and `χ₁₁ = 1 ≠ 0`. -/
theorem witness_corrugatedSurf_duality :
    0 < 2 * Real.pi ∧ ContDiff ℝ 2 corrugatedSurf ∧
      IsDoublyPeriodic (2 * Real.pi) (2 * Real.pi) corrugatedSurf ∧
      ContDiff ℝ 2 corrugatedMembraneDisp ∧
      IsEffectiveMembraneMode corrugatedSurf (2 * Real.pi) (2 * Real.pi) corrugatedMembraneDisp ∧
      ContDiff ℝ 2 corrugatedFlexureDisp ∧
      IsEffectiveFlexureMode corrugatedSurf (2 * Real.pi) (2 * Real.pi)
        corrugatedFlexureDisp 1 0 0 ∧
      effectiveStrain11 corrugatedSurf corrugatedMembraneDisp (2 * Real.pi) = -1 / 2 ∧
      effectiveStrain11 corrugatedSurf corrugatedMembraneDisp (2 * Real.pi) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧
      (effectiveStrain11 corrugatedSurf corrugatedMembraneDisp (2 * Real.pi) * 0 -
        2 * effectiveStrain12 corrugatedSurf corrugatedMembraneDisp
            (2 * Real.pi) (2 * Real.pi) * 0 +
        effectiveStrain22 corrugatedSurf corrugatedMembraneDisp (2 * Real.pi) * 1 = 0) ∧
      (rawEffectiveStrain11 corrugatedSurf corrugatedMembraneDisp (2 * Real.pi) * 0 -
        2 * rawEffectiveStrain12 corrugatedSurf corrugatedMembraneDisp
            (2 * Real.pi) (2 * Real.pi) * 0 +
        rawEffectiveStrain22 corrugatedSurf corrugatedMembraneDisp (2 * Real.pi) * 1 = 0) := by
  have hL := Real.two_pi_pos
  have hf : ContDiff ℝ 2 corrugatedSurf := contDiff_corrugatedSurf.of_le (by simp)
  have hper := isDoublyPeriodic_corrugatedSurf (2 * Real.pi)
  have hdm : ContDiff ℝ 2 corrugatedMembraneDisp := contDiff_corrugatedMembraneDisp.of_le (by simp)
  have hmem := isEffectiveMembraneMode_corrugatedMembraneDisp (2 * Real.pi)
  have hdb : ContDiff ℝ 2 corrugatedFlexureDisp := contDiff_corrugatedFlexureDisp.of_le (by simp)
  have hflex := isEffectiveFlexureMode_corrugatedFlexureDisp (2 * Real.pi)
  refine ⟨hL, hf, hper, hdm, hmem, hdb, hflex,
    effectiveStrain11_corrugatedMembraneDisp,
    by rw [effectiveStrain11_corrugatedMembraneDisp]; norm_num, one_ne_zero,
    effective_strain_curvature_orthogonality hL hL hf hper hdm hmem hdb hflex,
    rawEffective_strain_curvature_orthogonality_of_eq_periods hL hf hper hdm hmem hdb hflex⟩

/-! ### 3. Doubly Corrugated Translation Surfaces -/

/-- Every `C²` infinitesimal isometric deflection with `(L₁, L₂)`-doubly periodic vertical
component on a `C²` doubly periodic translation surface `(x, y) ↦ (x, y, f₁(x) + f₂(y))`
(`0 < L₁, 0 < L₂`) is shearless: both normalized and raw effective shear strains vanish. -/
theorem translationGraphFun_shearless_of_isometric {L₁ L₂ : ℝ} {f₁ f₂ : ℝ → ℝ} {dx : ℝ² → ℝ³}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hper₁ : Function.Periodic f₁ L₁) (hper₂ : Function.Periodic f₂ L₂)
    (hdx : ContDiff ℝ 2 dx)
    (hiso : IsIsometricDeflection (TauCeti.translationGraphFun f₁ f₂) dx)
    (hper_w : IsDoublyPeriodic L₁ L₂ (dispW dx)) :
    effectiveStrain12 (TauCeti.translationGraphFun f₁ f₂) dx L₁ L₂ = 0 ∧
      rawEffectiveStrain12 (TauCeti.translationGraphFun f₁ f₂) dx L₁ L₂ = 0 := by
  have hf : ContDiff ℝ 2 (TauCeti.translationGraphFun f₁ f₂) := hf₁.translationGraphFun hf₂
  have hper_f := isDoublyPeriodic_translationGraphFun hper₁ hper₂
  obtain ⟨hiso_t, hcurv_t, _⟩ := (isEffectiveFlexureMode_iff _ _ _ _ _ _ _).mp
    (isEffectiveFlexureMode_twistingFlexureDisp
      (hf₁.of_le (by norm_num)) (hf₂.of_le (by norm_num)) L₁ L₂)
  have hdual := strainCurvatureForm_eq_zero_of_isometric hL₁ hL₂ hf hper_f hdx hiso hper_w
    (contDiff_twistingFlexureDisp hf₁ hf₂) hiso_t hcurv_t
  have h12 : effectiveStrain12 (TauCeti.translationGraphFun f₁ f₂) dx L₁ L₂ = 0 := by linarith
  exact ⟨h12, by rw [rawEffectiveStrain12_eq_mul hper_f hL₁ hL₂, h12, mul_zero]⟩

/-- Every `C²` effective membrane mode of a `C²` doubly periodic translation surface
`(x, y) ↦ (x, y, f₁(x) + f₂(y))` (`0 < L₁, 0 < L₂`) has vanishing normalized and raw effective
shear strain. -/
theorem translationGraphFun_effectiveStrain12_eq_zero {L₁ L₂ : ℝ} {f₁ f₂ : ℝ → ℝ} {dx : ℝ² → ℝ³}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hper₁ : Function.Periodic f₁ L₁) (hper₂ : Function.Periodic f₂ L₂)
    (hdx : ContDiff ℝ 2 dx)
    (hmem : IsEffectiveMembraneMode (TauCeti.translationGraphFun f₁ f₂) L₁ L₂ dx) :
    effectiveStrain12 (TauCeti.translationGraphFun f₁ f₂) dx L₁ L₂ = 0 ∧
      rawEffectiveStrain12 (TauCeti.translationGraphFun f₁ f₂) dx L₁ L₂ = 0 := by
  obtain ⟨hiso, hper_w, _⟩ := (isEffectiveMembraneMode_iff _ _ _ _).mp hmem
  exact translationGraphFun_shearless_of_isometric hL₁ hL₂ hf₁ hf₂ hper₁ hper₂ hdx hiso hper_w

/-! ### 4. Shear Resistance from Pure Twisting Flexure -/

/-- If a `C²` doubly periodic surface `(f, L₁, L₂)` (`0 < L₁, 0 < L₂`) admits a `C²` effective
flexure mode with pure twisting curvatures `(0, 0, χ₁₂)` (`χ₁₂ ≠ 0`), then every `C²` effective
membrane mode has vanishing normalized and raw effective shear strain. -/
theorem effectiveStrain12_eq_zero_of_pure_twisting_flexure {f : ℝ² → ℝ} {L₁ L₂ : ℝ}
    {dx_m dx_b : ℝ² → ℝ³} {χ₁₂ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hf : ContDiff ℝ 2 f) (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hdx_b : ContDiff ℝ 2 dx_b) (hflex : IsEffectiveFlexureMode f L₁ L₂ dx_b 0 0 χ₁₂)
    (hχ₁₂ : χ₁₂ ≠ 0) (hdx_m : ContDiff ℝ 2 dx_m) (hmem : IsEffectiveMembraneMode f L₁ L₂ dx_m) :
    effectiveStrain12 f dx_m L₁ L₂ = 0 ∧ rawEffectiveStrain12 f dx_m L₁ L₂ = 0 := by
  have hdual := effective_strain_curvature_orthogonality hL₁ hL₂ hf hper_f hdx_m hmem hdx_b hflex
  have h12 : effectiveStrain12 f dx_m L₁ L₂ = 0 :=
    (mul_eq_zero.mp (by linarith : effectiveStrain12 f dx_m L₁ L₂ * χ₁₂ = 0)).resolve_right hχ₁₂
  exact ⟨h12, by rw [rawEffectiveStrain12_eq_mul hper_f hL₁ hL₂, h12, mul_zero]⟩

/-- Matrix-level shear resistance from pure twisting curvature: if a symmetric `2 × 2` strain
tensor `E` is orthogonal under `strainCurvatureForm` to a pure twisting curvature tensor
`symm2x2 0 0 χ₁₂` with `χ₁₂ ≠ 0`, then both shear entries `E 0 1` and `E 1 0` vanish. -/
theorem shearless_of_twisting_curvature {E : Matrix (Fin 2) (Fin 2) ℝ} {χ₁₂ : ℝ}
    (hE : E.IsSymm) (hχ₁₂ : χ₁₂ ≠ 0)
    (hdual : strainCurvatureForm E (symm2x2 0 0 χ₁₂) = 0) :
    E 0 1 = 0 ∧ E 1 0 = 0 := by
  rw [strainCurvatureForm_def, symm2x2_zero_zero, symm2x2_zero_one, symm2x2_one_one] at hdual
  have h01 : E 0 1 = 0 :=
    (mul_eq_zero.mp (by linarith : E 0 1 * χ₁₂ = 0)).resolve_right hχ₁₂
  exact ⟨h01, by rw [show E 1 0 = E 0 1 by simpa using congrArg (fun M ↦ M 0 1) hE.eq, h01]⟩

/-! ### 5. Nonzero-Shear Principal-Axis Duality and Auxetic/Anauxetic Witnesses -/

/-- Joint nonzero-shear strain-curvature duality witness on the obliquely corrugated surface
`obliqueSurf` (`(x, y) ↦ (x, y, cos(x + y))`) over the square unit cell `[0, 2π] × [0, 2π]`:
`obliqueMembraneDisp` and `obliqueFlexureDisp` are valid `C²` effective modes with nonzero shear
`effectiveStrain12 = -1 / 2`, satisfy both normalized and raw strain-curvature duality, and admit
a principal-axis rotation `rotMat θ` diagonalizing `effectiveStrainMatrix` in which
`E' 0 0 * χ' 1 1 + E' 1 1 * χ' 0 0 = 0`. -/
theorem witness_obliqueSurf_nonzero_shear_duality :
    IsEffectiveMembraneMode obliqueSurf (2 * Real.pi) (2 * Real.pi) obliqueMembraneDisp ∧
      IsEffectiveFlexureMode obliqueSurf (2 * Real.pi) (2 * Real.pi)
        obliqueFlexureDisp 1 1 1 ∧
      effectiveStrain12 obliqueSurf obliqueMembraneDisp (2 * Real.pi) (2 * Real.pi) = -1 / 2 ∧
      effectiveStrain12 obliqueSurf obliqueMembraneDisp (2 * Real.pi) (2 * Real.pi) ≠ 0 ∧
      (effectiveStrain11 obliqueSurf obliqueMembraneDisp (2 * Real.pi) * 1 -
        2 * effectiveStrain12 obliqueSurf obliqueMembraneDisp
            (2 * Real.pi) (2 * Real.pi) * 1 +
        effectiveStrain22 obliqueSurf obliqueMembraneDisp (2 * Real.pi) * 1 = 0) ∧
      (rawEffectiveStrain11 obliqueSurf obliqueMembraneDisp (2 * Real.pi) * 1 -
        2 * rawEffectiveStrain12 obliqueSurf obliqueMembraneDisp
            (2 * Real.pi) (2 * Real.pi) * 1 +
        rawEffectiveStrain22 obliqueSurf obliqueMembraneDisp (2 * Real.pi) * 1 = 0) ∧
      ∃ θ : ℝ,
        let E' := (rotMat θ)ᵀ *
          effectiveStrainMatrix obliqueSurf obliqueMembraneDisp (2 * Real.pi) (2 * Real.pi) *
          rotMat θ
        let χ' := (rotMat θ)ᵀ * curvatureMatrix 1 1 1 * rotMat θ
        (E' 0 1 = 0 ∧ E' 1 0 = 0) ∧ E' 0 0 * χ' 1 1 + E' 1 1 * χ' 0 0 = 0 := by
  have hL := Real.two_pi_pos
  have hf : ContDiff ℝ 2 obliqueSurf := contDiff_obliqueSurf.of_le (by simp)
  have hper := isDoublyPeriodic_obliqueSurf_two_pi
  have hdm : ContDiff ℝ 2 obliqueMembraneDisp := contDiff_obliqueMembraneDisp.of_le (by simp)
  have hmem := isEffectiveMembraneMode_obliqueMembraneDisp_two_pi
  have hdb : ContDiff ℝ 2 obliqueFlexureDisp := contDiff_obliqueFlexureDisp.of_le (by simp)
  have hflex := isEffectiveFlexureMode_obliqueFlexureDisp (2 * Real.pi) (2 * Real.pi)
  obtain ⟨θ, hdiag, hsum, _⟩ :=
    surface_principal_strain_duality hL hL hf hper hdm hmem hdb hflex
  refine ⟨hmem, hflex, effectiveStrain12_obliqueMembraneDisp_two_pi,
    by rw [effectiveStrain12_obliqueMembraneDisp_two_pi]; norm_num,
    effective_strain_curvature_orthogonality hL hL hf hper hdm hmem hdb hflex,
    rawEffective_strain_curvature_orthogonality_of_eq_periods hL hf hper hdm hmem hdb hflex,
    ⟨θ, hdiag, hsum⟩⟩

/-- Concrete surface-level anauxetic-to-synclastic principal-axis duality witness on the smooth
doubly periodic translation surface `cosCosSurf` (`(x, y) ↦ (x, y, cos x + cos y)`) over the square
unit cell `[0, 2π] × [0, 2π]`: `cosCosMembraneDisp` is a `C²` anauxetic effective membrane mode
(`E₁₁ = -1 / 2`, `E₂₂ = 1 / 2`, `E₁₂ = 0`, `det E = -1 / 4 < 0`) and
`twistingFlexureDisp Real.cos Real.cos` is a `C²` pure-twisting effective flexure mode
(`χ₁₁ = 0, χ₂₂ = 0, χ₁₂ = 1`), instantiating `surface_anauxetic_principal_curvatures_pos` to
yield principal strain axes `rotMat θ` with `E' 0 0 * E' 1 1 < 0`, `0 ≤ χ' 0 0 * χ' 1 1`, and
`0 < χ' 0 0 * χ' 1 1` whenever `χ' 0 0 ≠ 0 ∨ χ' 1 1 ≠ 0`. -/
theorem witness_cosCosSurf_anauxetic_duality :
    ContDiff ℝ 2 cosCosSurf ∧
      IsDoublyPeriodic (2 * Real.pi) (2 * Real.pi) cosCosSurf ∧
      ContDiff ℝ 2 cosCosMembraneDisp ∧
      IsEffectiveMembraneMode cosCosSurf (2 * Real.pi) (2 * Real.pi) cosCosMembraneDisp ∧
      ContDiff ℝ 2 (twistingFlexureDisp Real.cos Real.cos) ∧
      IsEffectiveFlexureMode cosCosSurf (2 * Real.pi) (2 * Real.pi)
        (twistingFlexureDisp Real.cos Real.cos) 0 0 1 ∧
      (effectiveStrainMatrix cosCosSurf cosCosMembraneDisp (2 * Real.pi) (2 * Real.pi)).det =
        -1 / 4 ∧
      (effectiveStrainMatrix cosCosSurf cosCosMembraneDisp (2 * Real.pi) (2 * Real.pi)).det < 0 ∧
      ∃ θ : ℝ,
        let E' := (rotMat θ)ᵀ *
          effectiveStrainMatrix cosCosSurf cosCosMembraneDisp (2 * Real.pi) (2 * Real.pi) *
          rotMat θ
        let χ' := (rotMat θ)ᵀ * curvatureMatrix 0 0 1 * rotMat θ
        (E' 0 1 = 0 ∧ E' 1 0 = 0) ∧ E' 0 0 * E' 1 1 < 0 ∧ 0 ≤ χ' 0 0 * χ' 1 1 ∧
          ((χ' 0 0 ≠ 0 ∨ χ' 1 1 ≠ 0) → 0 < χ' 0 0 * χ' 1 1) := by
  have hf : ContDiff ℝ 2 cosCosSurf := contDiff_cosCosSurf.of_le (by simp)
  have hper := isDoublyPeriodic_cosCosSurf
  have hdm : ContDiff ℝ 2 cosCosMembraneDisp := contDiff_cosCosMembraneDisp.of_le (by simp)
  have hmem := isEffectiveMembraneMode_cosCosMembraneDisp
  have hdb : ContDiff ℝ 2 (twistingFlexureDisp Real.cos Real.cos) :=
    contDiff_twistingFlexureDisp (Real.contDiff_cos (n := 2)) (Real.contDiff_cos (n := 2))
  have hflex : IsEffectiveFlexureMode cosCosSurf (2 * Real.pi) (2 * Real.pi)
      (twistingFlexureDisp Real.cos Real.cos) 0 0 1 := by
    rw [cosCosSurf_def]
    exact isEffectiveFlexureMode_twistingFlexureDisp
      (Real.contDiff_cos (n := 1)) (Real.contDiff_cos (n := 1)) (2 * Real.pi) (2 * Real.pi)
  have hdet_eq :
      (effectiveStrainMatrix cosCosSurf cosCosMembraneDisp (2 * Real.pi) (2 * Real.pi)).det =
        -1 / 4 := by
    rw [effectiveStrainMatrix_def, symm2x2_det, effectiveStrain11_cosCosMembraneDisp,
      effectiveStrain22_cosCosMembraneDisp, effectiveStrain12_cosCosMembraneDisp]
    norm_num
  have hdet_neg :
      (effectiveStrainMatrix cosCosSurf cosCosMembraneDisp (2 * Real.pi) (2 * Real.pi)).det <
        0 := by
    rw [hdet_eq]; norm_num
  exact ⟨hf, hper, hdm, hmem, hdb, hflex, hdet_eq, hdet_neg,
    surface_anauxetic_principal_curvatures_pos Real.two_pi_pos Real.two_pi_pos
      hf hper hdm hmem hdb hflex hdet_neg⟩

private lemma conj_rotMat_pi_div_four_symm2x2_entries (a b : ℝ) :
    let M := (rotMat (Real.pi / 4))ᵀ * symm2x2 a a b * rotMat (Real.pi / 4)
    M 0 1 = 0 ∧ M 0 0 = a + b ∧ M 1 1 = a - b := by
  have hc := Real.cos_pi_div_four
  have hs := Real.sin_pi_div_four
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, rotMat_zero_zero,
      rotMat_zero_one, rotMat_one_zero, rotMat_one_one, symm2x2_zero_zero, symm2x2_zero_one,
      symm2x2_one_zero, symm2x2_one_one, hc, hs]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, rotMat_zero_zero,
      rotMat_one_zero, symm2x2_zero_zero, symm2x2_zero_one, symm2x2_one_zero, symm2x2_one_one,
      hc, hs]; ring_nf; rw [hsq]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, rotMat_zero_one,
      rotMat_one_one, symm2x2_zero_zero, symm2x2_zero_one, symm2x2_one_zero, symm2x2_one_one,
      hc, hs]; ring_nf; rw [hsq]; ring

/-- Concrete nonzero-shear auxetic-to-anticlastic witness: for `E = symm2x2 2 2 1` and
`χ = symm2x2 1 1 2`, we have nonzero shear `E 0 1 ≠ 0`, `0 < E.det`, `χ ≠ 0`,
`strainCurvatureForm E χ = 0`, `χ.det < 0`, and a principal-axis rotation `θ` in which
`E' 0 1 = 0`, `E' 0 0 ≠ 0`, `χ' 0 0 ≠ 0`, and `E' 1 1 / E' 0 0 = -(χ' 1 1 / χ' 0 0)`. -/
theorem witness_auxetic_nonzero_shear_anticlastic :
    let E : Matrix (Fin 2) (Fin 2) ℝ := symm2x2 2 2 1
    let χ : Matrix (Fin 2) (Fin 2) ℝ := symm2x2 1 1 2
    E 0 1 ≠ 0 ∧ 0 < E.det ∧ χ ≠ 0 ∧ strainCurvatureForm E χ = 0 ∧ χ.det < 0 ∧
      ∃ θ : ℝ,
        let E' := (rotMat θ)ᵀ * E * rotMat θ
        let χ' := (rotMat θ)ᵀ * χ * rotMat θ
        E' 0 1 = 0 ∧ E' 0 0 ≠ 0 ∧ χ' 0 0 ≠ 0 ∧ E' 1 1 / E' 0 0 = -(χ' 1 1 / χ' 0 0) := by
  let E : Matrix (Fin 2) (Fin 2) ℝ := symm2x2 2 2 1
  let χ : Matrix (Fin 2) (Fin 2) ℝ := symm2x2 1 1 2
  have hE01 : E 0 1 ≠ 0 := by dsimp only [E]; simp
  have hE_det : 0 < E.det := by dsimp only [E]; rw [symm2x2_det]; norm_num
  have hχ_ne : χ ≠ 0 := fun hzero ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hzero
    dsimp only [χ] at h00; simp at h00
  have hdual : strainCurvatureForm E χ = 0 := by
    dsimp only [E, χ]; rw [strainCurvatureForm_symm2x2]; norm_num
  have hχ_det : χ.det < 0 :=
    auxetic_det_curvature_neg (symm2x2_isSymm 2 2 1) (symm2x2_isSymm 1 1 2) hdual hE_det hχ_ne
  obtain ⟨hE01', hE00', hE11'⟩ := conj_rotMat_pi_div_four_symm2x2_entries 2 1
  obtain ⟨_, hχ00', hχ11'⟩ := conj_rotMat_pi_div_four_symm2x2_entries 1 2
  refine ⟨hE01, hE_det, hχ_ne, hdual, hχ_det, Real.pi / 4, ?_⟩
  dsimp only; rw [hE01', hE00', hE11', hχ00', hχ11']
  exact ⟨rfl, by norm_num, by norm_num, by norm_num⟩

/-- Concrete nonzero-shear anauxetic-to-synclastic witness: for `E = symm2x2 1 1 2` and
`χ = symm2x2 2 2 1`, we have nonzero shear `E 0 1 ≠ 0`, `E.det < 0`,
`strainCurvatureForm E χ = 0`, and a principal-axis rotation `θ` in which `E' 0 1 = 0`,
`E' 0 0 * E' 1 1 < 0`, `0 < χ' 0 0 * χ' 1 1`, and `E' 1 1 / E' 0 0 = -(χ' 1 1 / χ' 0 0)`. -/
theorem witness_anauxetic_nonzero_shear_synclastic :
    let E : Matrix (Fin 2) (Fin 2) ℝ := symm2x2 1 1 2
    let χ : Matrix (Fin 2) (Fin 2) ℝ := symm2x2 2 2 1
    E 0 1 ≠ 0 ∧ E.det < 0 ∧ strainCurvatureForm E χ = 0 ∧
      ∃ θ : ℝ,
        let E' := (rotMat θ)ᵀ * E * rotMat θ
        let χ' := (rotMat θ)ᵀ * χ * rotMat θ
        E' 0 1 = 0 ∧ E' 0 0 * E' 1 1 < 0 ∧ 0 < χ' 0 0 * χ' 1 1 ∧
          E' 1 1 / E' 0 0 = -(χ' 1 1 / χ' 0 0) := by
  let E : Matrix (Fin 2) (Fin 2) ℝ := symm2x2 1 1 2
  let χ : Matrix (Fin 2) (Fin 2) ℝ := symm2x2 2 2 1
  have hE01 : E 0 1 ≠ 0 := by dsimp only [E]; simp
  have hE_det : E.det < 0 := by dsimp only [E]; rw [symm2x2_det]; norm_num
  have hdual : strainCurvatureForm E χ = 0 := by
    dsimp only [E, χ]; rw [strainCurvatureForm_symm2x2]; norm_num
  obtain ⟨hE01', hE00', hE11'⟩ := conj_rotMat_pi_div_four_symm2x2_entries 1 2
  obtain ⟨_, hχ00', hχ11'⟩ := conj_rotMat_pi_div_four_symm2x2_entries 2 1
  refine ⟨hE01, hE_det, hdual, Real.pi / 4, ?_⟩
  dsimp only; rw [hE01', hE00', hE11', hχ00', hχ11']
  exact ⟨rfl, by norm_num, by norm_num, by norm_num⟩

end

end Papers.arxiv_2511_00223

/-! ### 6. Concrete Miura-ori Anticlastic Duality Witness -/

namespace Papers.arxiv_2511_00223.MiuraOri

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Concrete non-vacuity witness instantiating `miuraOri_anticlastic_curvature_of_duality` at
`a = 1`, `b = 1`, `γ = π / 3`, and `t₀ = π / 4` (`witnessPhi`, `witnessPsi`) with the saddle
curvature tensor `χ = Papers.arxiv_2511_00223.symm2x2 1 (-1) 0`: all hypotheses hold
simultaneously, yielding `strainCurvatureForm (effectiveStrainMatrix ...) χ = 0`, `χ.det = -1 < 0`,
and `outOfPlanePoissonRatio (χ 0 0) (χ 1 1) = 1`. -/
theorem witness_miuraOri_anticlastic_duality :
    let χ : Matrix (Fin 2) (Fin 2) ℝ := Papers.arxiv_2511_00223.symm2x2 1 (-1) 0
    ∃ (p₁' p₂' : ℝ³),
      HasDerivAt (fun t ↦ periodVec1 1 (witnessPhi t)) p₁' (Real.pi / 4) ∧
      HasDerivAt (fun t ↦ periodVec2 1 (witnessPsi t)) p₂' (Real.pi / 4) ∧
      Papers.arxiv_2511_00223.strainCurvatureForm
        (effectiveStrainMatrix (periodVec1 1 (witnessPhi (Real.pi / 4)))
          (periodVec2 1 (witnessPsi (Real.pi / 4))) p₁' p₂') χ = 0 ∧
      χ.det = -1 ∧ χ.det < 0 ∧
      Papers.arxiv_2511_00223.outOfPlanePoissonRatio (χ 0 0) (χ 1 1) = 1 := by
  let χ : Matrix (Fin 2) (Fin 2) ℝ := Papers.arxiv_2511_00223.symm2x2 1 (-1) 0
  obtain ⟨p₁', p₂', ha, ⟨hφ₀, hφ₁⟩, ⟨hψ₀, hψ₁⟩, _, _, hφ, hφ', hψ, hfold, hp₁', hp₂',
    h12, h11, h22, _, _⟩ := witness_miuraOri_kinematics
  have hχ_ne : χ ≠ 0 := fun hzero ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hzero
    dsimp only [χ] at h00; simp at h00
  have hdual : Papers.arxiv_2511_00223.strainCurvatureForm
      (effectiveStrainMatrix (periodVec1 1 (witnessPhi (Real.pi / 4)))
        (periodVec2 1 (witnessPsi (Real.pi / 4))) p₁' p₂') χ = 0 := by
    dsimp only [χ]
    rw [effectiveStrainMatrix_def, Papers.arxiv_2511_00223.strainCurvatureForm_symm2x2,
      h11, h22, h12]
    norm_num
  obtain ⟨hdet_neg, hpoiss⟩ :=
    miuraOri_anticlastic_curvature_of_duality ha ha hφ₀ hφ₁ hψ₀ hψ₁ hφ hψ hφ' hfold hp₁' hp₂'
      (Papers.arxiv_2511_00223.symm2x2_isSymm 1 (-1) 0) hχ_ne hdual
  have hpoiss_eq : Papers.arxiv_2511_00223.outOfPlanePoissonRatio (χ 0 0) (χ 1 1) = 1 := by
    rw [hpoiss (show χ 0 0 ≠ 0 by simp [χ]), witnessPsi_at_pi_div_four, Real.tan_pi_div_four]
    norm_num
  have hdet_eq : χ.det = -1 := by
    dsimp only [χ]; rw [Papers.arxiv_2511_00223.symm2x2_det]; norm_num
  exact ⟨p₁', p₂', hp₁', hp₂', hdual, hdet_eq, hdet_neg, hpoiss_eq⟩

/-- Concrete non-vacuity witness instantiating the piecewise-`C²` Theorem 1 Miura-ori derivation
at `a = 1`, `b = 1`, `γ = π / 3`, and `t₀ = π / 4` (`witnessPhi`, `witnessPsi`): `miuraOriSurf` is
a continuous, piecewise-`C²` doubly periodic surface over `miuraOriTiling`, `miuraOriTwistingDisp`
is an explicit continuous piecewise-`C²` twisting flexure mode (`χ₁₁ = 0, χ₂₂ = 0, χ₁₂ = 1`),
`miuraOriMembraneDisp` is a continuous piecewise-`C²` effective membrane mode with
`effectiveStrain11 = -1 ≠ 0`, and applying `rigidStrain12_eq_zero_of_theorem1` and
`miuraOri_anticlastic_curvature_of_theorem1` yields `rigidStrain12 = 0` and
`(curvatureMatrix 0 0 1).det = -1 < 0` directly from Theorem 1 without assuming `hdual`. -/
theorem witness_miuraOri_twisting_theorem1 :
    ∃ (p₁' p₂' : ℝ³) (ha : (0 : ℝ) < 1) (hφ₀ : 0 < witnessPhi (Real.pi / 4))
      (hφ₁ : witnessPhi (Real.pi / 4) < Real.pi / 2)
      (hψ₀ : 0 < witnessPsi (Real.pi / 4))
      (hψ₁ : witnessPsi (Real.pi / 4) < Real.pi / 2),
      let φ₀ := witnessPhi (Real.pi / 4)
      let ψ₀ := witnessPsi (Real.pi / 4)
      let T := miuraOriTiling 1 1 φ₀ ψ₀ ha ha hφ₀ hφ₁ hψ₀ hψ₁
      let f := miuraOriSurf 1 1 φ₀ ψ₀
      let dx_b := miuraOriTwistingDisp 1 1 φ₀ ψ₀ ha ha hφ₀ hφ₁ hψ₀ hψ₁
      let dx_m := miuraOriMembraneDisp 1 1 φ₀ ψ₀ 1 (-1)
      let χ : Matrix (Fin 2) (Fin 2) ℝ := Papers.arxiv_2511_00223.curvatureMatrix 0 0 1
      HasDerivAt (fun t ↦ periodVec1 1 (witnessPhi t)) p₁' (Real.pi / 4) ∧
      HasDerivAt (fun t ↦ periodVec2 1 (witnessPsi t)) p₂' (Real.pi / 4) ∧
      Papers.arxiv_2511_00223.IsPiecewiseC2Surface T f ∧
      Papers.arxiv_2511_00223.IsPiecewiseC2FlexureMode T f dx_b 0 0 1 ∧
      Papers.arxiv_2511_00223.IsPiecewiseC2MembraneMode T f dx_m ∧
      Papers.arxiv_2511_00223.effectiveStrain11 f dx_m (miuraL1 1 φ₀) = -1 ∧
      Papers.arxiv_2511_00223.effectiveStrain11 f dx_m (miuraL1 1 φ₀) ≠ 0 ∧
      rigidStrain12 (periodVec1 1 φ₀) (periodVec2 1 ψ₀) p₁' p₂' = 0 ∧
      χ.det = -1 ∧ χ.det < 0 := by
  obtain ⟨p₁', p₂', ha, ⟨hφ₀, hφ₁⟩, ⟨hψ₀, hψ₁⟩, _, _, hφ, _, hψ, hfold, hp₁', hp₂',
    _, hR11, _, _, _⟩ := witness_miuraOri_kinematics
  obtain ⟨hiso_m, hper_wm⟩ := isPiecewiseC2Isometric_miuraOriMembraneDisp ha ha hφ₀ hφ₁ hψ₀ hψ₁
    (rigidFold_deriv_relation hφ hψ hfold)
  have hE := miuraOriMembraneDisp_effectiveStrains ha ha hφ₀ hφ₁ hψ₀ hψ₁ hφ hψ hp₁' hp₂'
  have hE11 : Papers.arxiv_2511_00223.effectiveStrain11
      (miuraOriSurf 1 1 (witnessPhi (Real.pi / 4)) (witnessPsi (Real.pi / 4)))
      (miuraOriMembraneDisp 1 1 (witnessPhi (Real.pi / 4)) (witnessPsi (Real.pi / 4)) 1 (-1))
      (miuraL1 1 (witnessPhi (Real.pi / 4))) = -1 := hE.1.trans hR11
  have hE11_ne : Papers.arxiv_2511_00223.effectiveStrain11
      (miuraOriSurf 1 1 (witnessPhi (Real.pi / 4)) (witnessPsi (Real.pi / 4)))
      (miuraOriMembraneDisp 1 1 (witnessPhi (Real.pi / 4)) (witnessPsi (Real.pi / 4)) 1 (-1))
      (miuraL1 1 (witnessPhi (Real.pi / 4))) ≠ 0 := by
    rw [hE11]; norm_num
  have hmem : Papers.arxiv_2511_00223.IsPiecewiseC2MembraneMode
      (miuraOriTiling 1 1 (witnessPhi (Real.pi / 4)) (witnessPsi (Real.pi / 4))
        ha ha hφ₀ hφ₁ hψ₀ hψ₁)
      (miuraOriSurf 1 1 (witnessPhi (Real.pi / 4)) (witnessPsi (Real.pi / 4)))
      (miuraOriMembraneDisp 1 1 (witnessPhi (Real.pi / 4)) (witnessPsi (Real.pi / 4)) 1 (-1)) :=
    (Papers.arxiv_2511_00223.isPiecewiseC2MembraneMode_iff _ _ _).mpr
      ⟨hiso_m, hper_wm, Or.inl hE11_ne⟩
  refine ⟨p₁', p₂', ha, hφ₀, hφ₁, hψ₀, hψ₁, hp₁', hp₂',
    isPiecewiseC2Surface_miuraOri ha ha hφ₀ hφ₁ hψ₀ hψ₁,
    isPiecewiseC2FlexureMode_miuraOriTwistingDisp ha ha hφ₀ hφ₁ hψ₀ hψ₁,
    hmem, hE11, hE11_ne,
    rigidStrain12_eq_zero_of_theorem1 ha ha hφ₀ hφ₁ hψ₀ hψ₁ hφ hψ hfold hp₁' hp₂',
    ?_, (miuraOri_anticlastic_curvature_of_theorem1 ha ha hφ₀ hφ₁ hψ₀ hψ₁ hφ hψ one_ne_zero
      hfold hp₁' hp₂' (isPiecewiseC2FlexureMode_miuraOriTwistingDisp ha ha hφ₀ hφ₁ hψ₀ hψ₁)).1⟩
  rw [Papers.arxiv_2511_00223.curvatureMatrix_def, Papers.arxiv_2511_00223.symm2x2_det]
  norm_num
end
end Papers.arxiv_2511_00223.MiuraOri
end
