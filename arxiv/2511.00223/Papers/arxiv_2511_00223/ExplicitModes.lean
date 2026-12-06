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

public import Papers.arxiv_2511_00223.Defs
public import Papers.arxiv_2511_00223.MiuraOri
public import Papers.arxiv_2511_00223.MiuraOriModes

/-!
# Explicit Flexure and Membrane Modes, Counterexamples, and Miura-ori Duality

Explicit 3D infinitesimal isometric flexure and membrane deformation fields for periodic surfaces,
counterexamples documenting statement discrepancies in the source text, and the strain-curvature
duality bridge for rigid Miura-ori folding.

## Main declarations

- **Flat plane**: `Papers.arxiv_2511_00223.flatPlaneSurf`,
  `Papers.arxiv_2511_00223.flatFlexureX`, `Papers.arxiv_2511_00223.flatFlexureY`,
  `Papers.arxiv_2511_00223.flatFlexureXY`, and their `C^∞` regularity and effective flexure
  proofs.
- **Simply corrugated plane**: `Papers.arxiv_2511_00223.corrugatedSurf`,
  `Papers.arxiv_2511_00223.corrugatedFlexureDisp`,
  `Papers.arxiv_2511_00223.corrugatedMembraneDisp`, exact effective strains, and effective mode
  verifications.
- **Doubly corrugated translation surfaces**:
  `Papers.arxiv_2511_00223.isDoublyPeriodic_translationGraphFun`,
  `Papers.arxiv_2511_00223.hessian_twisting_translationGraphFun`,
  `Papers.arxiv_2511_00223.hessian_twisting_translationGraphFun_deriv`,
  `Papers.arxiv_2511_00223.twistingFlexureDisp`,
  `Papers.arxiv_2511_00223.contDiff_twistingFlexureDisp`,
  `Papers.arxiv_2511_00223.isEffectiveFlexureMode_twistingFlexureDisp`,
  `Papers.arxiv_2511_00223.cosCosSurf`, `Papers.arxiv_2511_00223.cosCosMembraneDisp`,
  `Papers.arxiv_2511_00223.isEffectiveMembraneMode_cosCosMembraneDisp`, and concrete
  counterexamples for the vertical-only twisting ansatz and Gauss curvature denominator.
- **Obliquely corrugated surface**: `Papers.arxiv_2511_00223.obliqueSurf`,
  `Papers.arxiv_2511_00223.obliqueMembraneDisp`, `Papers.arxiv_2511_00223.obliqueFlexureDisp`,
  nonzero-shear effective strains, and the unequal-period raw-vs-normalized effective strain
  counterexample.
- **Miura-ori duality bridge and piecewise-$C^2$ Theorem 1 derivation (via `MiuraOriModes`)**:
  `Papers.arxiv_2511_00223.MiuraOri.effectiveStrainMatrix`,
  `Papers.arxiv_2511_00223.MiuraOri.det_effectiveStrainMatrix_pos`,
  `Papers.arxiv_2511_00223.MiuraOri.miuraOri_anticlastic_curvature_of_duality`,
  `Papers.arxiv_2511_00223.MiuraOri.miuraOriSurf`,
  `Papers.arxiv_2511_00223.MiuraOri.miuraOriTwistingDisp`,
  `Papers.arxiv_2511_00223.MiuraOri.miuraOriMembraneDisp`,
  `Papers.arxiv_2511_00223.MiuraOri.rigidStrain12_eq_zero_of_theorem1`, and
  `Papers.arxiv_2511_00223.MiuraOri.miuraOri_anticlastic_curvature_of_theorem1`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2511.00223v1`):
- Section 1 (`main.tex` lines 118–120 & 141–145): `obliqueSurf`, `obliqueMembraneDisp`,
  `obliqueFlexureDisp`, `counterexample_rawEffective_strain_curvature_unequal_periods`.
- Section 2 (`main.tex` line 168): `gaussCurvature_cosCosSurf_pi_div_four`,
  `sqrt_denom_curvature_cosCosSurf_pi_div_four`, `gaussCurvature_cosCosSurf_ne_sqrt_denom`.
- Section 3, Example 1 (`main.tex` lines 178–188): `flatPlaneSurf`, `flatFlexureX`, `flatFlexureY`,
  `flatFlexureXY`.
- Section 3, Example 2 (`main.tex` lines 190–192): `corrugatedSurf`, `corrugatedFlexureDisp`,
  `corrugatedMembraneDisp`.
- Section 3, Example 3 (`main.tex` lines 194–200): `isDoublyPeriodic_translationGraphFun`,
  `hessian_twisting_translationGraphFun`, `twistingFlexureDisp`, `cosCosSurf`,
  `cosCosMembraneDisp`, `infStrain11_vertical_xy_cosCosSurf`,
  `not_isIsometricDeflection_vertical_xy_cosCosSurf`.
- Section 3, Examples 4–5 (`main.tex` lines 202–204 & 206–212):
  `MiuraOri.effectiveStrainMatrix`, `MiuraOri.det_effectiveStrainMatrix_pos`,
  `MiuraOri.miuraOri_anticlastic_curvature_of_duality`,
  `MiuraOri.miuraOriSurf`, `MiuraOri.miuraOriTwistingDisp`, `MiuraOri.miuraOriMembraneDisp`,
  `MiuraOri.rigidStrain12_eq_zero_of_theorem1`,
  `MiuraOri.miuraOri_anticlastic_curvature_of_theorem1`.

## Formalization Notes

1. In `main.tex` line 195 (`arXiv:2511.00223v1`), the twisting flexure mode of a doubly corrugated
   translation surface `(x, y) ↦ (x, y, f₁(x) + f₂(y))` is written as `(x, y) ↦ (0, 0, x y)`.
   With zero horizontal displacements `u = v = 0`, the axial strain `ε₁₁ = f₁'(x) y` fails to
   vanish whenever `f₁' ≠ 0` (explicitly `ε₁₁(π/2, 1) = -1` for `cos x + cos y`). Supplying the
   explicit horizontal displacements in `twistingFlexureDisp` yields an exact 3D isometric
   deflection with vertical component `x y`.
2. In `main.tex` line 168 (`arXiv:2511.00223v1`), the Gauss curvature of a graph is written with
   `√(1 + f_x² + f_y²)` in the denominator rather than `(1 + f_x² + f_y²)²`; on `cos x + cos y` at
   `(π/4, π/4)` the true Gauss curvature is `1/8` whereas the square-root formula gives `√2/4`.
3. In `main.tex` lines 118–120 & 141–145 (`arXiv:2511.00223v1`), the unnormalized inner products
   `rawEffectiveStrain{11,22,12}` violate the duality identity on rectangular unit cells with
   `L₁ ≠ L₂`, as witnessed by `obliqueSurf` on `[0, 2π] × [0, 4π]`, while the normalized strains
   `effectiveStrain{11,22,12}` satisfy it.
-/

public section

namespace Papers.arxiv_2511_00223

open MinimalSurface
open scoped ContDiff InnerProductSpace Interval Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Private Calculus and Periodicity Helpers -/

private lemma contDiff_proj0 {k : WithTop ℕ∞} : ContDiff ℝ k (fun p : ℝ² ↦ p 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
private lemma contDiff_proj1 {k : WithTop ℕ∞} : ContDiff ℝ k (fun p : ℝ² ↦ p 1) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
private lemma hasFDerivAt_proj0 (p : ℝ²) :
    HasFDerivAt (fun q : ℝ² ↦ q 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
private lemma hasFDerivAt_proj1 (p : ℝ²) :
    HasFDerivAt (fun q : ℝ² ↦ q 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
private lemma dispU_mkDisp_fun (u v w : ℝ² → ℝ) : dispU (mkDisp u v w) = u :=
  funext (dispU_mkDisp u v w)
private lemma dispV_mkDisp_fun (u v w : ℝ² → ℝ) : dispV (mkDisp u v w) = v :=
  funext (dispV_mkDisp u v w)
private lemma dispW_mkDisp_fun (u v w : ℝ² → ℝ) : dispW (mkDisp u v w) = w :=
  funext (dispW_mkDisp u v w)
private lemma partialX_of_hasFDerivAt {u : ℝ² → ℝ} {L : ℝ² →L[ℝ] ℝ} {p : ℝ²}
    (hu : HasFDerivAt u L p) : partialX u p = L (EuclideanSpace.single 0 1) := by
  rw [partialX_def, hu.fderiv]
private lemma partialY_of_hasFDerivAt {u : ℝ² → ℝ} {L : ℝ² →L[ℝ] ℝ} {p : ℝ²}
    (hu : HasFDerivAt u L p) : partialY u p = L (EuclideanSpace.single 1 1) := by
  rw [partialY_def, hu.fderiv]
private lemma partialX_comp_proj0 {g : ℝ → ℝ} {g' : ℝ} {p : ℝ²}
    (hg : HasDerivAt g g' (p 0)) : partialX (fun q : ℝ² ↦ g (q 0)) p = g' :=
  (partialX_of_hasFDerivAt (hg.comp_hasFDerivAt p (hasFDerivAt_proj0 p))).trans (by simp)
private lemma partialY_comp_proj0 {g : ℝ → ℝ} {g' : ℝ} {p : ℝ²}
    (hg : HasDerivAt g g' (p 0)) : partialY (fun q : ℝ² ↦ g (q 0)) p = 0 :=
  (partialY_of_hasFDerivAt (hg.comp_hasFDerivAt p (hasFDerivAt_proj0 p))).trans (by simp)
private lemma partialX_comp_proj1 {g : ℝ → ℝ} {g' : ℝ} {p : ℝ²}
    (hg : HasDerivAt g g' (p 1)) : partialX (fun q : ℝ² ↦ g (q 1)) p = 0 :=
  (partialX_of_hasFDerivAt (hg.comp_hasFDerivAt p (hasFDerivAt_proj1 p))).trans (by simp)
private lemma partialY_comp_proj1 {g : ℝ → ℝ} {g' : ℝ} {p : ℝ²}
    (hg : HasDerivAt g g' (p 1)) : partialY (fun q : ℝ² ↦ g (q 1)) p = g' :=
  (partialY_of_hasFDerivAt (hg.comp_hasFDerivAt p (hasFDerivAt_proj1 p))).trans (by simp)
private lemma partialX_comp_add {g : ℝ → ℝ} {g' : ℝ} {p : ℝ²}
    (hg : HasDerivAt g g' (p 0 + p 1)) : partialX (fun q : ℝ² ↦ g (q 0 + q 1)) p = g' :=
  (partialX_of_hasFDerivAt
    (hg.comp_hasFDerivAt p ((hasFDerivAt_proj0 p).fun_add (hasFDerivAt_proj1 p)))).trans
    (by simp)
private lemma partialY_comp_add {g : ℝ → ℝ} {g' : ℝ} {p : ℝ²}
    (hg : HasDerivAt g g' (p 0 + p 1)) : partialY (fun q : ℝ² ↦ g (q 0 + q 1)) p = g' :=
  (partialY_of_hasFDerivAt
    (hg.comp_hasFDerivAt p ((hasFDerivAt_proj0 p).fun_add (hasFDerivAt_proj1 p)))).trans
    (by simp)
private lemma isIsometricDeflection_of_partials {f : ℝ² → ℝ} {dx : ℝ² → ℝ³}
    (hf : Differentiable ℝ f) (hdx : Differentiable ℝ dx)
    (h11 : ∀ p, partialX (dispU dx) p + partialX f p * partialX (dispW dx) p = 0)
    (h22 : ∀ p, partialY (dispV dx) p + partialY f p * partialY (dispW dx) p = 0)
    (h12 : ∀ p, partialY (dispU dx) p + partialX (dispV dx) p +
      partialX f p * partialY (dispW dx) p + partialY f p * partialX (dispW dx) p = 0) :
    IsIsometricDeflection f dx :=
  (isIsometricDeflection_iff_partials hf hdx).mpr fun p ↦ ⟨h11 p, h22 p, h12 p⟩
private lemma hasEffectiveCurvature_of_dispW_eq {L₁ L₂ : ℝ} {dx : ℝ² → ℝ³}
    {χ₁₁ χ₂₂ χ₁₂ : ℝ} (hw : ∀ p : ℝ², dispW dx p = quadraticDisplacement χ₁₁ χ₂₂ χ₁₂ p) :
    HasEffectiveCurvature L₁ L₂ dx χ₁₁ χ₂₂ χ₁₂ := by
  rw [hasEffectiveCurvature_iff]; simp_rw [hw, sub_self]; exact IsDoublyPeriodic.const L₁ L₂ 0
private lemma contDiff_integral_zero {k : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ k g) :
    ContDiff ℝ (k + 1 : ℕ) (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, g t) := by
  have hc : Continuous g := hg.continuous
  have hd (s : ℝ) : HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, g t) (g s) s :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  rw [Nat.cast_succ, contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (hd s).differentiableAt, fun hω ↦ absurd hω (by simp), ?_⟩
  simpa [show deriv (fun u ↦ ∫ t in (0 : ℝ)..u, g t) = g from funext fun s ↦ (hd s).deriv] using hg
private lemma hasDerivAt_sub_mul_cos (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin t - t * Real.cos t) (x * Real.sin x) x := by
  have hprod := (hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)
  convert (Real.hasDerivAt_sin x).fun_sub hprod using 1; ring
private lemma hasDerivAt_neg_half_add_sin_two_mul (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(t / 2) + Real.sin (2 * t) / 4) (-(Real.sin x ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t / 2)) (-(1 / 2)) x :=
    ((hasDerivAt_id' x).div_const 2).neg
  have harg : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by simpa using (hasDerivAt_id' x).const_mul 2
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t) / 4) (Real.cos (2 * x) * 2 / 4) x :=
    ((Real.hasDerivAt_sin (2 * x)).comp x harg).div_const 4
  convert h1.fun_add h2 using 1
  nlinarith [Real.cos_two_mul x, Real.sin_sq_add_cos_sq x]
private lemma hasDerivAt_sq_div_two (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
  convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring

/-! ### 1. Flat Plane Flexure Modes -/

/-- Height function `f(x, y) = 0` of the flat planar surface. -/
@[nolint defsWithUnderscore]
def flatPlaneSurf : ℝ² → ℝ := fun _ ↦ 0
/-- Definitional unfolding of `flatPlaneSurf`. -/
theorem flatPlaneSurf_def : flatPlaneSurf = fun _ ↦ 0 := by rfl
/-- Pointwise evaluation of `flatPlaneSurf`. -/
@[simp] theorem flatPlaneSurf_apply (p : ℝ²) : flatPlaneSurf p = 0 := by rfl
/-- Smoothness `ContDiff ℝ ⊤` of `flatPlaneSurf`. -/
theorem contDiff_flatPlaneSurf : ContDiff ℝ ⊤ flatPlaneSurf := contDiff_const
/-- Double periodicity of `flatPlaneSurf` for every pair of periods `L₁, L₂ : ℝ`. -/
theorem isDoublyPeriodic_flatPlaneSurf (L₁ L₂ : ℝ) : IsDoublyPeriodic L₁ L₂ flatPlaneSurf :=
  IsDoublyPeriodic.const L₁ L₂ 0
/-- Pure `x`-bending flexure displacement `(x, y) ↦ (0, 0, x² / 2)` of the flat plane. -/
@[nolint defsWithUnderscore]
def flatFlexureX : ℝ² → ℝ³ := mkDisp (fun _ ↦ 0) (fun _ ↦ 0) (fun p ↦ p 0 ^ 2 / 2)
/-- Pure `y`-bending flexure displacement `(x, y) ↦ (0, 0, y² / 2)` of the flat plane. -/
@[nolint defsWithUnderscore]
def flatFlexureY : ℝ² → ℝ³ := mkDisp (fun _ ↦ 0) (fun _ ↦ 0) (fun p ↦ p 1 ^ 2 / 2)
/-- Pure twisting flexure displacement `(x, y) ↦ (0, 0, x y)` of the flat plane. -/
@[nolint defsWithUnderscore]
def flatFlexureXY : ℝ² → ℝ³ := mkDisp (fun _ ↦ 0) (fun _ ↦ 0) (fun p ↦ p 0 * p 1)
/-- Definitional unfolding of `flatFlexureX`. -/
theorem flatFlexureX_def :
    flatFlexureX = mkDisp (fun _ ↦ 0) (fun _ ↦ 0) (fun p ↦ p 0 ^ 2 / 2) := by rfl
/-- Definitional unfolding of `flatFlexureY`. -/
theorem flatFlexureY_def :
    flatFlexureY = mkDisp (fun _ ↦ 0) (fun _ ↦ 0) (fun p ↦ p 1 ^ 2 / 2) := by rfl
/-- Definitional unfolding of `flatFlexureXY`. -/
theorem flatFlexureXY_def :
    flatFlexureXY = mkDisp (fun _ ↦ 0) (fun _ ↦ 0) (fun p ↦ p 0 * p 1) := by rfl
/-- Smoothness `ContDiff ℝ ⊤` of `flatFlexureX`. -/
theorem contDiff_flatFlexureX : ContDiff ℝ ⊤ flatFlexureX :=
  contDiff_mkDisp contDiff_const contDiff_const ((contDiff_proj0.pow 2).div_const 2)
/-- Smoothness `ContDiff ℝ ⊤` of `flatFlexureY`. -/
theorem contDiff_flatFlexureY : ContDiff ℝ ⊤ flatFlexureY :=
  contDiff_mkDisp contDiff_const contDiff_const ((contDiff_proj1.pow 2).div_const 2)
/-- Smoothness `ContDiff ℝ ⊤` of `flatFlexureXY`. -/
theorem contDiff_flatFlexureXY : ContDiff ℝ ⊤ flatFlexureXY :=
  contDiff_mkDisp contDiff_const contDiff_const (contDiff_proj0.mul contDiff_proj1)

private lemma isEffectiveFlexureMode_flat {L₁ L₂ χ₁₁ χ₂₂ χ₁₂ : ℝ} {dx : ℝ² → ℝ³} {w : ℝ² → ℝ}
    (hdx_eq : dx = mkDisp (fun _ ↦ 0) (fun _ ↦ 0) w) (hdx_cd : ContDiff ℝ ⊤ dx)
    (hw : ∀ p : ℝ², w p = quadraticDisplacement χ₁₁ χ₂₂ χ₁₂ p)
    (hne : χ₁₁ ≠ 0 ∨ χ₂₂ ≠ 0 ∨ χ₁₂ ≠ 0) :
    IsEffectiveFlexureMode flatPlaneSurf L₁ L₂ dx χ₁₁ χ₂₂ χ₁₂ := by
  subst hdx_eq
  have hiso : IsIsometricDeflection flatPlaneSurf (mkDisp (fun _ ↦ 0) (fun _ ↦ 0) w) := by
    refine isIsometricDeflection_of_partials (contDiff_flatPlaneSurf.differentiable (by simp))
      (hdx_cd.differentiable (by simp)) ?_ ?_ ?_
    · intro p; rw [dispU_mkDisp_fun, flatPlaneSurf_def]; simp
    · intro p; rw [dispV_mkDisp_fun, flatPlaneSurf_def]; simp
    · intro p; rw [dispU_mkDisp_fun, dispV_mkDisp_fun, flatPlaneSurf_def]; simp
  rw [isEffectiveFlexureMode_iff]
  exact ⟨hiso, hasEffectiveCurvature_of_dispW_eq fun p ↦ by rw [dispW_mkDisp, hw], hne⟩

/-- `flatFlexureX` is an effective flexure mode of `flatPlaneSurf` with curvatures `(1, 0, 0)`
for every pair of periods `(L₁, L₂)`. -/
theorem isEffectiveFlexureMode_flatFlexureX (L₁ L₂ : ℝ) :
    IsEffectiveFlexureMode flatPlaneSurf L₁ L₂ flatFlexureX 1 0 0 :=
  isEffectiveFlexureMode_flat flatFlexureX_def contDiff_flatFlexureX
    (fun p ↦ by rw [quadraticDisplacement_def]; ring) (Or.inl one_ne_zero)
/-- `flatFlexureY` is an effective flexure mode of `flatPlaneSurf` with curvatures `(0, 1, 0)`
for every pair of periods `(L₁, L₂)`. -/
theorem isEffectiveFlexureMode_flatFlexureY (L₁ L₂ : ℝ) :
    IsEffectiveFlexureMode flatPlaneSurf L₁ L₂ flatFlexureY 0 1 0 :=
  isEffectiveFlexureMode_flat flatFlexureY_def contDiff_flatFlexureY
    (fun p ↦ by rw [quadraticDisplacement_def]; ring) (Or.inr (Or.inl one_ne_zero))
/-- `flatFlexureXY` is an effective flexure mode of `flatPlaneSurf` with curvatures `(0, 0, 1)`
for every pair of periods `(L₁, L₂)`. -/
theorem isEffectiveFlexureMode_flatFlexureXY (L₁ L₂ : ℝ) :
    IsEffectiveFlexureMode flatPlaneSurf L₁ L₂ flatFlexureXY 0 0 1 :=
  isEffectiveFlexureMode_flat flatFlexureXY_def contDiff_flatFlexureXY
    (fun p ↦ by rw [quadraticDisplacement_def]; ring) (Or.inr (Or.inr one_ne_zero))

/-! ### 2. Simply Corrugated Plane -/

/-- Height function `f(x, y) = cos x` of the simply corrugated plane. -/
@[nolint defsWithUnderscore]
def corrugatedSurf : ℝ² → ℝ := fun p ↦ Real.cos (p 0)
/-- Definitional unfolding of `corrugatedSurf`. -/
theorem corrugatedSurf_def : corrugatedSurf = fun p ↦ Real.cos (p 0) := by rfl
/-- Pointwise evaluation of `corrugatedSurf`. -/
@[simp] theorem corrugatedSurf_apply (p : ℝ²) : corrugatedSurf p = Real.cos (p 0) := by rfl
/-- Smoothness `ContDiff ℝ ⊤` of `corrugatedSurf`. -/
theorem contDiff_corrugatedSurf : ContDiff ℝ ⊤ corrugatedSurf :=
  Real.contDiff_cos.comp contDiff_proj0
/-- Double periodicity of `corrugatedSurf` with periods `(2π, L₂)` for any `L₂ : ℝ`. -/
theorem isDoublyPeriodic_corrugatedSurf (L₂ : ℝ) :
    IsDoublyPeriodic (2 * Real.pi) L₂ corrugatedSurf := by
  rw [isDoublyPeriodic_iff]
  exact ⟨fun p ↦ by simp [corrugatedSurf_apply, Real.cos_add_two_pi],
    fun p ↦ by simp [corrugatedSurf_apply]⟩

/-- Explicit `x`-bending flexure displacement `(x, y) ↦ (sin x - x cos x, 0, x² / 2)` for the
simply corrugated plane `cos x`. -/
@[nolint defsWithUnderscore]
def corrugatedFlexureDisp : ℝ² → ℝ³ :=
  mkDisp (fun p ↦ Real.sin (p 0) - p 0 * Real.cos (p 0)) (fun _ ↦ 0) (fun p ↦ p 0 ^ 2 / 2)
/-- Definitional unfolding of `corrugatedFlexureDisp`. -/
theorem corrugatedFlexureDisp_def :
    corrugatedFlexureDisp =
      mkDisp (fun p ↦ Real.sin (p 0) - p 0 * Real.cos (p 0)) (fun _ ↦ 0) (fun p ↦ p 0 ^ 2 / 2) :=
  by rfl
/-- Smoothness `ContDiff ℝ ⊤` of `corrugatedFlexureDisp`. -/
theorem contDiff_corrugatedFlexureDisp : ContDiff ℝ ⊤ corrugatedFlexureDisp :=
  contDiff_mkDisp
    ((Real.contDiff_sin.comp contDiff_proj0).sub
      (contDiff_proj0.mul (Real.contDiff_cos.comp contDiff_proj0)))
    contDiff_const ((contDiff_proj0.pow 2).div_const 2)

private lemma isIsometricDeflection_corrugated_of_proj0 {dx : ℝ² → ℝ³} {g w : ℝ → ℝ}
    (hdx_eq : dx = mkDisp (fun p ↦ g (p 0)) (fun _ ↦ 0) (fun p ↦ w (p 0)))
    (hdx_cd : ContDiff ℝ ⊤ dx) {g' w' : ℝ → ℝ}
    (hg : ∀ x : ℝ, HasDerivAt g (g' x) x) (hw : ∀ x : ℝ, HasDerivAt w (w' x) x)
    (hid : ∀ x : ℝ, g' x - Real.sin x * w' x = 0) :
    IsIsometricDeflection corrugatedSurf dx := by
  subst hdx_eq
  refine isIsometricDeflection_of_partials (contDiff_corrugatedSurf.differentiable (by simp))
    (hdx_cd.differentiable (by simp)) (fun p ↦ ?_) (fun p ↦ ?_) (fun p ↦ ?_)
  · rw [dispU_mkDisp_fun, dispW_mkDisp_fun, corrugatedSurf_def,
      partialX_comp_proj0 (hg (p 0)), partialX_comp_proj0 (Real.hasDerivAt_cos (p 0)),
      partialX_comp_proj0 (hw (p 0))]
    linarith [hid (p 0)]
  · rw [dispV_mkDisp_fun, dispW_mkDisp_fun, corrugatedSurf_def, partialY_const,
      partialY_comp_proj0 (Real.hasDerivAt_cos (p 0)), partialY_comp_proj0 (hw (p 0))]
    ring
  · rw [dispU_mkDisp_fun, dispV_mkDisp_fun, dispW_mkDisp_fun, corrugatedSurf_def,
      partialY_comp_proj0 (hg (p 0)), partialX_const,
      partialX_comp_proj0 (Real.hasDerivAt_cos (p 0)),
      partialY_comp_proj0 (Real.hasDerivAt_cos (p 0)),
      partialY_comp_proj0 (hw (p 0)), partialX_comp_proj0 (hw (p 0))]
    ring

/-- `corrugatedFlexureDisp` is an effective flexure mode of `corrugatedSurf` with curvatures
`(1, 0, 0)` on `[0, 2π] × [0, L₂]` for every `L₂ : ℝ`. -/
theorem isEffectiveFlexureMode_corrugatedFlexureDisp (L₂ : ℝ) :
    IsEffectiveFlexureMode corrugatedSurf (2 * Real.pi) L₂ corrugatedFlexureDisp 1 0 0 := by
  have hiso : IsIsometricDeflection corrugatedSurf corrugatedFlexureDisp :=
    isIsometricDeflection_corrugated_of_proj0 corrugatedFlexureDisp_def
      contDiff_corrugatedFlexureDisp hasDerivAt_sub_mul_cos hasDerivAt_sq_div_two fun _ ↦ by ring
  rw [isEffectiveFlexureMode_iff]
  refine ⟨hiso, hasEffectiveCurvature_of_dispW_eq fun p ↦ ?_, Or.inl one_ne_zero⟩
  rw [corrugatedFlexureDisp_def, dispW_mkDisp, quadraticDisplacement_def]; ring
/-- Explicit `x`-stretching membrane displacement
`(x, y) ↦ (-x / 2 + sin(2x) / 4, 0, cos x)` for the simply corrugated plane `cos x`. -/
@[nolint defsWithUnderscore]
def corrugatedMembraneDisp : ℝ² → ℝ³ :=
  mkDisp (fun p ↦ -(p 0 / 2) + Real.sin (2 * p 0) / 4) (fun _ ↦ 0) (fun p ↦ Real.cos (p 0))
/-- Definitional unfolding of `corrugatedMembraneDisp`. -/
theorem corrugatedMembraneDisp_def :
    corrugatedMembraneDisp =
      mkDisp (fun p ↦ -(p 0 / 2) + Real.sin (2 * p 0) / 4) (fun _ ↦ 0) (fun p ↦ Real.cos (p 0)) :=
  by rfl
/-- Smoothness `ContDiff ℝ ⊤` of `corrugatedMembraneDisp`. -/
theorem contDiff_corrugatedMembraneDisp : ContDiff ℝ ⊤ corrugatedMembraneDisp :=
  contDiff_mkDisp
    (((contDiff_proj0.div_const 2).neg).add
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_proj0)).div_const 4))
    contDiff_const (Real.contDiff_cos.comp contDiff_proj0)
private lemma isIsometricDeflection_corrugatedMembraneDisp :
    IsIsometricDeflection corrugatedSurf corrugatedMembraneDisp :=
  isIsometricDeflection_corrugated_of_proj0 corrugatedMembraneDisp_def
    contDiff_corrugatedMembraneDisp hasDerivAt_neg_half_add_sin_two_mul Real.hasDerivAt_cos
    fun _ ↦ by ring
private lemma trig_half_eval_mul_two_pi (n : ℕ) :
    -(↑n * (2 * Real.pi) / 2) + Real.sin (2 * (↑n * (2 * Real.pi))) / 4 -
      (-((0 : ℝ) / 2) + Real.sin (2 * 0) / 4) = -(↑n * Real.pi) := by
  have hsin : Real.sin (2 * (↑n * (2 * Real.pi))) = 0 := by
    rw [show 2 * (↑n * (2 * Real.pi)) = ↑(4 * n) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
  rw [hsin]; simp only [zero_div, neg_zero, mul_zero, Real.sin_zero, add_zero, sub_zero]; ring
/-- Normalized `x`-axial effective strain of `corrugatedMembraneDisp` on `[0, 2π]` equals
`-1 / 2`. -/
theorem effectiveStrain11_corrugatedMembraneDisp :
    effectiveStrain11 corrugatedSurf corrugatedMembraneDisp (2 * Real.pi) = -1 / 2 := by
  rw [effectiveStrain11_eq (isDoublyPeriodic_corrugatedSurf 1) Real.two_pi_pos,
    corrugatedMembraneDisp_def, dispU_mkDisp, dispU_mkDisp]
  simp only [pt_apply_zero, PiLp.zero_apply]
  have h1 := trig_half_eval_mul_two_pi 1
  simp only [Nat.cast_one, one_mul] at h1
  rw [h1]; field_simp [Real.pi_ne_zero]
/-- Normalized `y`-axial effective strain of `corrugatedMembraneDisp` vanishes for `0 < L₂`. -/
theorem effectiveStrain22_corrugatedMembraneDisp {L₂ : ℝ} (hL₂ : 0 < L₂) :
    effectiveStrain22 corrugatedSurf corrugatedMembraneDisp L₂ = 0 := by
  rw [effectiveStrain22_eq (isDoublyPeriodic_corrugatedSurf L₂) hL₂,
    corrugatedMembraneDisp_def, dispV_mkDisp, dispV_mkDisp]; simp
/-- Normalized effective shear strain of `corrugatedMembraneDisp` vanishes for `0 < L₂`. -/
theorem effectiveStrain12_corrugatedMembraneDisp {L₂ : ℝ} (hL₂ : 0 < L₂) :
    effectiveStrain12 corrugatedSurf corrugatedMembraneDisp (2 * Real.pi) L₂ = 0 := by
  rw [effectiveStrain12_eq (isDoublyPeriodic_corrugatedSurf L₂) Real.two_pi_pos hL₂,
    corrugatedMembraneDisp_def, dispU_mkDisp, dispU_mkDisp, dispV_mkDisp, dispV_mkDisp]; simp
/-- `corrugatedMembraneDisp` is an effective membrane mode of `corrugatedSurf` on
`[0, 2π] × [0, L₂]` for every `L₂ : ℝ`. -/
theorem isEffectiveMembraneMode_corrugatedMembraneDisp (L₂ : ℝ) :
    IsEffectiveMembraneMode corrugatedSurf (2 * Real.pi) L₂ corrugatedMembraneDisp := by
  rw [isEffectiveMembraneMode_iff]
  refine ⟨isIsometricDeflection_corrugatedMembraneDisp, ?_, Or.inl ?_⟩
  · have hw : dispW corrugatedMembraneDisp = corrugatedSurf :=
      funext fun p ↦ by rw [corrugatedMembraneDisp_def, dispW_mkDisp, corrugatedSurf_apply]
    rw [hw]; exact isDoublyPeriodic_corrugatedSurf L₂
  · rw [effectiveStrain11_corrugatedMembraneDisp]; norm_num

/-! ### 3. Doubly Corrugated Translation Surfaces & Counterexamples -/

/-- Double periodicity of `TauCeti.translationGraphFun f₁ f₂` when `f₁` is `L₁`-periodic and `f₂`
is `L₂`-periodic. -/
theorem isDoublyPeriodic_translationGraphFun {L₁ L₂ : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : Function.Periodic f₁ L₁) (hf₂ : Function.Periodic f₂ L₂) :
    IsDoublyPeriodic L₁ L₂ (TauCeti.translationGraphFun f₁ f₂) := by
  rw [isDoublyPeriodic_iff]
  refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
  · simp only [TauCeti.translationGraphFun_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      e0_apply_zero, e0_apply_one, mul_one, mul_zero, add_zero]; rw [hf₁ (p 0)]
  · simp only [TauCeti.translationGraphFun_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      e1_apply_zero, e1_apply_one, mul_zero, mul_one, add_zero]; rw [hf₂ (p 1)]
private lemma partialXX_translationGraphFun {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (p : ℝ²) :
    partialXX (TauCeti.translationGraphFun f₁ f₂) p = deriv (deriv f₁) (p 0) := by
  rw [partialXX_eq_fderiv_fderiv (hf₁.contDiffAt.translationGraphFun hf₂.contDiffAt),
    TauCeti.fderiv_fderiv_translationGraphFun_zero_zero hf₁.contDiffAt hf₂.contDiffAt]
private lemma partialXY_translationGraphFun {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (p : ℝ²) :
    partialXY (TauCeti.translationGraphFun f₁ f₂) p = 0 := by
  rw [partialXY_eq_fderiv_fderiv (hf₁.contDiffAt.translationGraphFun hf₂.contDiffAt),
    TauCeti.fderiv_fderiv_translationGraphFun_zero_one hf₁.contDiffAt hf₂.contDiffAt]
private lemma partialYY_translationGraphFun {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (p : ℝ²) :
    partialYY (TauCeti.translationGraphFun f₁ f₂) p = deriv (deriv f₂) (p 1) := by
  rw [partialYY_eq_fderiv_fderiv (hf₁.contDiffAt.translationGraphFun hf₂.contDiffAt),
    TauCeti.fderiv_fderiv_translationGraphFun_one_one hf₁.contDiffAt hf₂.contDiffAt]
private lemma mul_coords_eq_quadraticDisplacement :
    (fun q : ℝ² ↦ q 0 * q 1) = quadraticDisplacement 0 0 1 := by
  funext q; rw [quadraticDisplacement_def]; ring

/-- The twisting vertical profile `w(x, y) = x y` annihilates the linearized Gauss-curvature
operator `f_{yy} w_{xx} - 2 f_{xy} w_{xy} + f_{xx} w_{yy}` on every `C²` translation surface
`f(x, y) = f₁(x) + f₂(y)`. -/
theorem hessian_twisting_translationGraphFun {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (p : ℝ²) :
    partialYY (TauCeti.translationGraphFun f₁ f₂) p * partialXX (fun q : ℝ² ↦ q 0 * q 1) p -
        2 * partialXY (TauCeti.translationGraphFun f₁ f₂) p *
          partialXY (fun q : ℝ² ↦ q 0 * q 1) p +
        partialXX (TauCeti.translationGraphFun f₁ f₂) p * partialYY (fun q : ℝ² ↦ q 0 * q 1) p =
      0 := by
  rw [partialXY_translationGraphFun hf₁ hf₂ p, mul_coords_eq_quadraticDisplacement,
    partialXX_quadraticDisplacement, partialYY_quadraticDisplacement]; ring
/-- Reduced derivative form `f₁''(x) w_{yy} + f₂''(y) w_{xx} = 0` of the linearized Gauss-curvature
equation for `w(x, y) = x y` on a `C²` translation surface. -/
theorem hessian_twisting_translationGraphFun_deriv {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂) (p : ℝ²) :
    deriv (deriv f₁) (p 0) * partialYY (fun q : ℝ² ↦ q 0 * q 1) p +
      deriv (deriv f₂) (p 1) * partialXX (fun q : ℝ² ↦ q 0 * q 1) p = 0 := by
  have h := hessian_twisting_translationGraphFun hf₁ hf₂ p
  rw [partialXX_translationGraphFun hf₁ hf₂ p, partialXY_translationGraphFun hf₁ hf₂ p,
    partialYY_translationGraphFun hf₁ hf₂ p] at h
  linarith
/-- Explicit 3D twisting flexure displacement field with vertical component `w(x, y) = x y` on
the translation surface `f₁(x) + f₂(y)`. -/
@[nolint defsWithUnderscore]
def twistingFlexureDisp (f₁ f₂ : ℝ → ℝ) : ℝ² → ℝ³ :=
  mkDisp
    (fun p ↦ -(p 1 * f₁ (p 0)) + 2 * (∫ t in (0 : ℝ)..p 1, f₂ t) - p 1 * f₂ (p 1))
    (fun p ↦ -(p 0 * f₂ (p 1)) + 2 * (∫ t in (0 : ℝ)..p 0, f₁ t) - p 0 * f₁ (p 0))
    (fun p ↦ p 0 * p 1)
/-- Definitional unfolding of `twistingFlexureDisp`. -/
theorem twistingFlexureDisp_def (f₁ f₂ : ℝ → ℝ) :
    twistingFlexureDisp f₁ f₂ =
      mkDisp
        (fun p ↦ -(p 1 * f₁ (p 0)) + 2 * (∫ t in (0 : ℝ)..p 1, f₂ t) - p 1 * f₂ (p 1))
        (fun p ↦ -(p 0 * f₂ (p 1)) + 2 * (∫ t in (0 : ℝ)..p 0, f₁ t) - p 0 * f₁ (p 0))
        (fun p ↦ p 0 * p 1) := by rfl
/-- Vertical component `dispW` of `twistingFlexureDisp f₁ f₂` equals `p ↦ p 0 * p 1`. -/
@[simp] theorem dispW_twistingFlexureDisp (f₁ f₂ : ℝ → ℝ) (p : ℝ²) :
    dispW (twistingFlexureDisp f₁ f₂) p = p 0 * p 1 := by
  rw [twistingFlexureDisp_def, dispW_mkDisp]
/-- `C^k` regularity of `twistingFlexureDisp f₁ f₂` whenever `f₁` and `f₂` are `C^k` (`k : ℕ`). -/
theorem contDiff_twistingFlexureDisp {k : ℕ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ k f₁) (hf₂ : ContDiff ℝ k f₂) :
    ContDiff ℝ k (twistingFlexureDisp f₁ f₂) := by
  have hint₁ : ContDiff ℝ k (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, f₁ t) :=
    (contDiff_integral_zero hf₁).of_le (by simp)
  have hint₂ : ContDiff ℝ k (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, f₂ t) :=
    (contDiff_integral_zero hf₂).of_le (by simp)
  have hu : ContDiff ℝ k
      (fun p : ℝ² ↦ -(p 1 * f₁ (p 0)) + 2 * (∫ t in (0 : ℝ)..p 1, f₂ t) - p 1 * f₂ (p 1)) :=
    ((contDiff_proj1.mul (hf₁.comp contDiff_proj0)).neg.add
      (contDiff_const.mul (hint₂.comp contDiff_proj1))).sub
      (contDiff_proj1.mul (hf₂.comp contDiff_proj1))
  have hv : ContDiff ℝ k
      (fun p : ℝ² ↦ -(p 0 * f₂ (p 1)) + 2 * (∫ t in (0 : ℝ)..p 0, f₁ t) - p 0 * f₁ (p 0)) :=
    ((contDiff_proj0.mul (hf₂.comp contDiff_proj1)).neg.add
      (contDiff_const.mul (hint₁.comp contDiff_proj0))).sub
      (contDiff_proj0.mul (hf₁.comp contDiff_proj0))
  rw [twistingFlexureDisp_def]; exact contDiff_mkDisp hu hv (contDiff_proj0.mul contDiff_proj1)
private lemma hasFDerivAt_twisting_horiz {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContDiff ℝ 1 g₁) (hg₂ : ContDiff ℝ 1 g₂) (π₁ π₂ : ℝ² →L[ℝ] ℝ) (p : ℝ²) :
    HasFDerivAt
      (fun q : ℝ² ↦ -(π₂ q * g₁ (π₁ q)) + 2 * (∫ t in (0 : ℝ)..π₂ q, g₂ t) - π₂ q * g₂ (π₂ q))
      (-(π₂ p • (deriv g₁ (π₁ p) • π₁) + g₁ (π₁ p) • π₂) +
          (2 : ℝ) • (g₂ (π₂ p) • π₂) -
          (π₂ p • (deriv g₂ (π₂ p) • π₂) + g₂ (π₂ p) • π₂)) p := by
  have hd₁ := ((hg₁.differentiable one_ne_zero) (π₁ p)).hasDerivAt
  have hd₂ := ((hg₂.differentiable one_ne_zero) (π₂ p)).hasDerivAt
  have hint := (intervalIntegral.integral_hasDerivAt_right (hg₂.continuous.intervalIntegrable 0
    (π₂ p)) hg₂.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    hg₂.continuous.continuousAt).comp_hasFDerivAt p π₂.hasFDerivAt
  exact ((π₂.hasFDerivAt.fun_mul (hd₁.comp_hasFDerivAt p π₁.hasFDerivAt)).fun_neg.fun_add
    (hint.const_mul 2)).fun_sub
    (π₂.hasFDerivAt.fun_mul (hd₂.comp_hasFDerivAt p π₂.hasFDerivAt))
/-- `twistingFlexureDisp f₁ f₂` is an effective flexure mode of `TauCeti.translationGraphFun f₁ f₂`
with effective curvatures `(0, 0, 1)` on `[0, L₁] × [0, L₂]` for all `C¹` profiles `f₁, f₂` and all
`L₁, L₂ : ℝ`. -/
theorem isEffectiveFlexureMode_twistingFlexureDisp {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ 1 f₁) (hf₂ : ContDiff ℝ 1 f₂) (L₁ L₂ : ℝ) :
    IsEffectiveFlexureMode (TauCeti.translationGraphFun f₁ f₂) L₁ L₂
      (twistingFlexureDisp f₁ f₂) 0 0 1 := by
  let π₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
  let π₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hu_eq : dispU (twistingFlexureDisp f₁ f₂) =
      fun q : ℝ² ↦ -(π₁ q * f₁ (π₀ q)) + 2 * (∫ t in (0 : ℝ)..π₁ q, f₂ t) - π₁ q * f₂ (π₁ q) := by
    rw [twistingFlexureDisp_def, dispU_mkDisp_fun]; rfl
  have hv_eq : dispV (twistingFlexureDisp f₁ f₂) =
      fun q : ℝ² ↦ -(π₀ q * f₂ (π₁ q)) + 2 * (∫ t in (0 : ℝ)..π₀ q, f₁ t) - π₀ q * f₁ (π₀ q) := by
    rw [twistingFlexureDisp_def, dispV_mkDisp_fun]; rfl
  have hw_eq : dispW (twistingFlexureDisp f₁ f₂) = fun q : ℝ² ↦ q 0 * q 1 :=
    funext (dispW_twistingFlexureDisp f₁ f₂)
  have hiso : IsIsometricDeflection (TauCeti.translationGraphFun f₁ f₂)
      (twistingFlexureDisp f₁ f₂) := by
    refine isIsometricDeflection_of_partials ((hf₁.translationGraphFun hf₂).differentiable
      one_ne_zero) ((contDiff_twistingFlexureDisp hf₁ hf₂).differentiable one_ne_zero) ?_ ?_ ?_
    all_goals
      intro p
      have hdu := hasFDerivAt_twisting_horiz hf₁ hf₂ π₀ π₁ p
      have hdv := hasFDerivAt_twisting_horiz hf₂ hf₁ π₁ π₀ p
      have hdw := (hasFDerivAt_proj0 p).fun_mul (hasFDerivAt_proj1 p)
      have hdf₁ := ((hf₁.differentiable one_ne_zero) (p 0)).hasDerivAt
      have hdf₂ := ((hf₂.differentiable one_ne_zero) (p 1)).hasDerivAt
    · rw [hu_eq, hw_eq, TauCeti.translationGraphFun_def, partialX_of_hasFDerivAt hdu,
        partialX_of_hasFDerivAt hdw, partialX_separable hdf₁ hdf₂]; simp [π₀, π₁]; ring
    · rw [hv_eq, hw_eq, TauCeti.translationGraphFun_def, partialY_of_hasFDerivAt hdv,
        partialY_of_hasFDerivAt hdw, partialY_separable hdf₁ hdf₂]; simp [π₀, π₁]; ring
    · rw [hu_eq, hv_eq, hw_eq, TauCeti.translationGraphFun_def, partialY_of_hasFDerivAt hdu,
        partialX_of_hasFDerivAt hdv, partialY_of_hasFDerivAt hdw, partialX_of_hasFDerivAt hdw,
        partialX_separable hdf₁ hdf₂, partialY_separable hdf₁ hdf₂]
      simp [add_apply, sub_apply, neg_apply, smul_apply, π₀, π₁]; ring
  rw [isEffectiveFlexureMode_iff]
  refine ⟨hiso, hasEffectiveCurvature_of_dispW_eq fun p ↦ ?_, Or.inr (Or.inr one_ne_zero)⟩
  rw [dispW_twistingFlexureDisp, quadraticDisplacement_def]; ring
/-- Smooth doubly corrugated translation surface `f(x, y) = cos x + cos y`. -/
@[nolint defsWithUnderscore]
def cosCosSurf : ℝ² → ℝ := TauCeti.translationGraphFun Real.cos Real.cos
/-- Definitional unfolding of `cosCosSurf`. -/
theorem cosCosSurf_def : cosCosSurf = TauCeti.translationGraphFun Real.cos Real.cos := by rfl
/-- Pointwise evaluation of `cosCosSurf`. -/
@[simp] theorem cosCosSurf_apply (p : ℝ²) :
    cosCosSurf p = Real.cos (p 0) + Real.cos (p 1) := by
  rw [cosCosSurf_def, TauCeti.translationGraphFun_apply]
/-- Smoothness `ContDiff ℝ ⊤` of `cosCosSurf`. -/
theorem contDiff_cosCosSurf : ContDiff ℝ ⊤ cosCosSurf :=
  Real.contDiff_cos.translationGraphFun Real.contDiff_cos
/-- Double periodicity of `cosCosSurf` with periods `(2π, 2π)`. -/
theorem isDoublyPeriodic_cosCosSurf : IsDoublyPeriodic (2 * Real.pi) (2 * Real.pi) cosCosSurf :=
  isDoublyPeriodic_translationGraphFun Real.cos_periodic Real.cos_periodic
/-- Explicit `C^∞` anauxetic effective membrane displacement field on `cosCosSurf` with
`u(x, y) = -x / 2 + sin(2x) / 4`, `v(x, y) = y / 2 - sin(2y) / 4`, and
`w(x, y) = cos x - cos y`. -/
@[nolint defsWithUnderscore]
def cosCosMembraneDisp : ℝ² → ℝ³ :=
  mkDisp
    (fun p ↦ -(p 0 / 2) + Real.sin (2 * p 0) / 4)
    (fun p ↦ p 1 / 2 - Real.sin (2 * p 1) / 4)
    (fun p ↦ Real.cos (p 0) - Real.cos (p 1))
/-- Definitional unfolding of `cosCosMembraneDisp`. -/
theorem cosCosMembraneDisp_def :
    cosCosMembraneDisp =
      mkDisp
        (fun p ↦ -(p 0 / 2) + Real.sin (2 * p 0) / 4)
        (fun p ↦ p 1 / 2 - Real.sin (2 * p 1) / 4)
        (fun p ↦ Real.cos (p 0) - Real.cos (p 1)) := by rfl
/-- Smoothness `ContDiff ℝ ⊤` of `cosCosMembraneDisp`. -/
theorem contDiff_cosCosMembraneDisp : ContDiff ℝ ⊤ cosCosMembraneDisp := by
  have hu : ContDiff ℝ ⊤ (fun p : ℝ² ↦ -(p 0 / 2) + Real.sin (2 * p 0) / 4) :=
    ((contDiff_proj0.div_const 2).neg).add
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_proj0)).div_const 4)
  have hv : ContDiff ℝ ⊤ (fun p : ℝ² ↦ p 1 / 2 - Real.sin (2 * p 1) / 4) :=
    (contDiff_proj1.div_const 2).sub
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_proj1)).div_const 4)
  have hw : ContDiff ℝ ⊤ (fun p : ℝ² ↦ Real.cos (p 0) - Real.cos (p 1)) :=
    (Real.contDiff_cos.comp contDiff_proj0).sub (Real.contDiff_cos.comp contDiff_proj1)
  exact contDiff_mkDisp hu hv hw
private lemma hasDerivAt_half_sub_sin_two_mul (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t / 2 - Real.sin (2 * t) / 4) (Real.sin y ^ 2) y := by
  convert (hasDerivAt_neg_half_add_sin_two_mul y).neg using 1
  · ext t; simp only [Pi.neg_apply]; ring
  · ring
/-- `cosCosMembraneDisp` is an infinitesimal isometric deflection of `cosCosSurf`. -/
theorem isIsometricDeflection_cosCosMembraneDisp :
    IsIsometricDeflection cosCosSurf cosCosMembraneDisp := by
  have hdiff := contDiff_cosCosMembraneDisp.differentiable (by simp)
  have hw_eq : (fun p : ℝ² ↦ Real.cos (p 0) - Real.cos (p 1)) =
      fun p : ℝ² ↦ Real.cos (p 0) + (-Real.cos) (p 1) :=
    funext fun _ ↦ sub_eq_add_neg _ _
  rw [cosCosMembraneDisp_def] at hdiff ⊢
  refine isIsometricDeflection_of_partials (contDiff_cosCosSurf.differentiable (by simp))
    hdiff (fun p ↦ ?_) (fun p ↦ ?_) (fun p ↦ ?_)
  · rw [dispU_mkDisp_fun, dispW_mkDisp_fun, cosCosSurf_def, TauCeti.translationGraphFun_def,
      hw_eq, partialX_comp_proj0 (hasDerivAt_neg_half_add_sin_two_mul (p 0)),
      partialX_separable (Real.hasDerivAt_cos (p 0)) (Real.hasDerivAt_cos (p 1)),
      partialX_separable (Real.hasDerivAt_cos (p 0)) (Real.hasDerivAt_cos (p 1)).neg]
    ring
  · rw [dispV_mkDisp_fun, dispW_mkDisp_fun, cosCosSurf_def, TauCeti.translationGraphFun_def,
      hw_eq, partialY_comp_proj1 (hasDerivAt_half_sub_sin_two_mul (p 1)),
      partialY_separable (Real.hasDerivAt_cos (p 0)) (Real.hasDerivAt_cos (p 1)),
      partialY_separable (Real.hasDerivAt_cos (p 0)) (Real.hasDerivAt_cos (p 1)).neg]
    ring
  · rw [dispU_mkDisp_fun, dispV_mkDisp_fun, dispW_mkDisp_fun, cosCosSurf_def,
      TauCeti.translationGraphFun_def, hw_eq,
      partialY_comp_proj0 (hasDerivAt_neg_half_add_sin_two_mul (p 0)),
      partialX_comp_proj1 (hasDerivAt_half_sub_sin_two_mul (p 1)),
      partialX_separable (Real.hasDerivAt_cos (p 0)) (Real.hasDerivAt_cos (p 1)),
      partialY_separable (Real.hasDerivAt_cos (p 0)) (Real.hasDerivAt_cos (p 1)),
      partialX_separable (Real.hasDerivAt_cos (p 0)) (Real.hasDerivAt_cos (p 1)).neg,
      partialY_separable (Real.hasDerivAt_cos (p 0)) (Real.hasDerivAt_cos (p 1)).neg]
    ring
/-- Normalized `x`-axial effective strain of `cosCosMembraneDisp` on `[0, 2π]` equals `-1 / 2`. -/
theorem effectiveStrain11_cosCosMembraneDisp :
    effectiveStrain11 cosCosSurf cosCosMembraneDisp (2 * Real.pi) = -1 / 2 := by
  rw [effectiveStrain11_eq isDoublyPeriodic_cosCosSurf Real.two_pi_pos,
    cosCosMembraneDisp_def, dispU_mkDisp, dispU_mkDisp]
  simp only [pt_apply_zero, PiLp.zero_apply]
  have h1 := trig_half_eval_mul_two_pi 1
  simp only [Nat.cast_one, one_mul] at h1
  rw [h1]; field_simp [Real.pi_ne_zero]
/-- Normalized `y`-axial effective strain of `cosCosMembraneDisp` on `[0, 2π]` equals `1 / 2`. -/
theorem effectiveStrain22_cosCosMembraneDisp :
    effectiveStrain22 cosCosSurf cosCosMembraneDisp (2 * Real.pi) = 1 / 2 := by
  rw [effectiveStrain22_eq isDoublyPeriodic_cosCosSurf Real.two_pi_pos,
    cosCosMembraneDisp_def, dispV_mkDisp, dispV_mkDisp]
  simp only [pt_apply_one, PiLp.zero_apply]
  have h1 := trig_half_eval_mul_two_pi 1
  simp only [Nat.cast_one, one_mul] at h1
  have h2 :
      2 * Real.pi / 2 - Real.sin (2 * (2 * Real.pi)) / 4 -
        ((0 : ℝ) / 2 - Real.sin (2 * 0) / 4) = Real.pi := by linarith
  rw [h2]; field_simp [Real.pi_ne_zero]
/-- Normalized effective shear strain of `cosCosMembraneDisp` on `[0, 2π] × [0, 2π]` vanishes. -/
theorem effectiveStrain12_cosCosMembraneDisp :
    effectiveStrain12 cosCosSurf cosCosMembraneDisp (2 * Real.pi) (2 * Real.pi) = 0 := by
  rw [effectiveStrain12_eq isDoublyPeriodic_cosCosSurf Real.two_pi_pos Real.two_pi_pos,
    cosCosMembraneDisp_def, dispU_mkDisp, dispU_mkDisp, dispV_mkDisp, dispV_mkDisp]; simp
/-- `cosCosMembraneDisp` is an effective membrane mode of `cosCosSurf` on `[0, 2π] × [0, 2π]`. -/
theorem isEffectiveMembraneMode_cosCosMembraneDisp :
    IsEffectiveMembraneMode cosCosSurf (2 * Real.pi) (2 * Real.pi) cosCosMembraneDisp := by
  rw [isEffectiveMembraneMode_iff]
  refine ⟨isIsometricDeflection_cosCosMembraneDisp, ?_, Or.inl ?_⟩
  · rw [isDoublyPeriodic_iff]
    refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩ <;>
      simp [cosCosMembraneDisp_def, dispW_mkDisp, Real.cos_add_two_pi]
  · rw [effectiveStrain11_cosCosMembraneDisp]; norm_num
/-- Counterexample showing that the vertical-only ansatz `(x, y) ↦ (0, 0, x y)` has nonzero
axial strain `ε₁₁ = -1` on `cos x + cos y` at `(π/2, 1)`. -/
theorem infStrain11_vertical_xy_cosCosSurf :
    infStrain11 cosCosSurf (mkDisp (fun _ ↦ 0) (fun _ ↦ 0) (fun p ↦ p 0 * p 1))
      (pt (Real.pi / 2) 1) = -1 := by
  let dx : ℝ² → ℝ³ := mkDisp (fun _ ↦ 0) (fun _ ↦ 0) (fun p ↦ p 0 * p 1)
  let p : ℝ² := pt (Real.pi / 2) 1
  have hdx_cd : ContDiff ℝ ⊤ dx :=
    contDiff_mkDisp contDiff_const contDiff_const (contDiff_proj0.mul contDiff_proj1)
  have hdw := (hasFDerivAt_proj0 p).fun_mul (hasFDerivAt_proj1 p)
  rw [infStrain11_eq_partials ((contDiff_cosCosSurf.differentiable (by simp)) p)
      ((hdx_cd.differentiable (by simp)) p), dispU_mkDisp_fun, dispW_mkDisp_fun, cosCosSurf_def,
    TauCeti.translationGraphFun_def, partialX_const,
    partialX_separable (Real.hasDerivAt_cos (p 0)) (Real.hasDerivAt_cos (p 1)),
    partialX_of_hasFDerivAt hdw]
  simp [p]
/-- The vertical-only displacement `(x, y) ↦ (0, 0, x y)` is not an infinitesimal isometric
deflection of `cos x + cos y`. -/
theorem not_isIsometricDeflection_vertical_xy_cosCosSurf :
    ¬ IsIsometricDeflection cosCosSurf (mkDisp (fun _ ↦ 0) (fun _ ↦ 0) (fun p ↦ p 0 * p 1)) := by
  rw [isIsometricDeflection_iff]
  intro h; have hzero := (h (pt (Real.pi / 2) 1)).1
  rw [infStrain11_vertical_xy_cosCosSurf] at hzero; norm_num at hzero
private lemma cosCosSurf_partials_pi_div_four :
    let p := pt (Real.pi / 4) (Real.pi / 4)
    partialX cosCosSurf p = -√2 / 2 ∧ partialY cosCosSurf p = -√2 / 2 ∧
      partialXX cosCosSurf p = -√2 / 2 ∧ partialXY cosCosSurf p = 0 ∧
      partialYY cosCosSurf p = -√2 / 2 := by
  dsimp only; let p := pt (Real.pi / 4) (Real.pi / 4)
  have hcos2 : ContDiff ℝ 2 Real.cos := Real.contDiff_cos (n := 2)
  have hdd_cos (t : ℝ) : deriv (deriv Real.cos) t = -Real.cos t := by
    rw [show deriv Real.cos = fun s ↦ -Real.sin s from funext fun s ↦ (Real.hasDerivAt_cos s).deriv]
    exact (Real.hasDerivAt_sin t).neg.deriv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cosCosSurf_def, TauCeti.translationGraphFun_def,
      partialX_separable (Real.hasDerivAt_cos (p 0)) (Real.hasDerivAt_cos (p 1))]
    simp only [p, pt_apply_zero, Real.sin_pi_div_four]; ring
  · rw [cosCosSurf_def, TauCeti.translationGraphFun_def,
      partialY_separable (Real.hasDerivAt_cos (p 0)) (Real.hasDerivAt_cos (p 1))]
    simp only [p, pt_apply_one, Real.sin_pi_div_four]; ring
  · rw [cosCosSurf_def, partialXX_translationGraphFun hcos2 hcos2 p, hdd_cos]
    simp only [p, pt_apply_zero, Real.cos_pi_div_four]; ring
  · rw [cosCosSurf_def, partialXY_translationGraphFun hcos2 hcos2 p]
  · rw [cosCosSurf_def, partialYY_translationGraphFun hcos2 hcos2 p, hdd_cos]
    simp only [p, pt_apply_one, Real.cos_pi_div_four]; ring
/-- Exact extrinsic Gaussian curvature of `cos x + cos y` at `(π/4, π/4)` equals `1 / 8`. -/
theorem gaussCurvature_cosCosSurf_pi_div_four :
    ParametricSurface.gaussCurvature (TauCeti.graphImmersion cosCosSurf)
      (pt (Real.pi / 4) (Real.pi / 4)) = 1 / 8 := by
  obtain ⟨hx, hy, hxx, hxy, hyy⟩ := cosCosSurf_partials_pi_div_four
  rw [gaussCurvature_graphImmersion_eq_partials (contDiff_cosCosSurf.of_le (by simp)).contDiffAt,
    graphGradSq_def, hx, hy, hxx, hxy, hyy]
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h4 : (√2 : ℝ) ^ 4 = 4 := by
    rw [show (√2 : ℝ) ^ 4 = ((√2 : ℝ) ^ 2) ^ 2 by ring, hsq]; norm_num
  ring_nf; rw [hsq, h4]; norm_num
/-- Evaluation of the square-root denominator expression `(f_{xx} f_{yy} - f_{xy}²) / √(1 + |∇f|²)`
on `cos x + cos y` at `(π/4, π/4)` equals `√2 / 4`. -/
theorem sqrt_denom_curvature_cosCosSurf_pi_div_four :
    (partialXX cosCosSurf (pt (Real.pi / 4) (Real.pi / 4)) *
        partialYY cosCosSurf (pt (Real.pi / 4) (Real.pi / 4)) -
      partialXY cosCosSurf (pt (Real.pi / 4) (Real.pi / 4)) ^ 2) /
        √(1 + graphGradSq cosCosSurf (pt (Real.pi / 4) (Real.pi / 4))) = √2 / 4 := by
  obtain ⟨hx, hy, hxx, hxy, hyy⟩ := cosCosSurf_partials_pi_div_four
  rw [graphGradSq_def, hx, hy, hxx, hxy, hyy]
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnum : (-√2 / 2) * (-√2 / 2) - 0 ^ 2 = (1 / 2 : ℝ) := by ring_nf; rw [hsq]; norm_num
  have hden : 1 + ((-√2 / 2) ^ 2 + (-√2 / 2) ^ 2) = (2 : ℝ) := by ring_nf; rw [hsq]; norm_num
  rw [hnum, hden]; have hsqrt : (√2 : ℝ) ≠ 0 := by positivity
  field_simp [hsqrt]; rw [hsq]; norm_num
/-- Discrepancy witness showing that the extrinsic Gaussian curvature of `cos x + cos y` at
`(π/4, π/4)` differs from the square-root-denominator formula `(f_{xx} f_{yy} - f_{xy}²) /
√(1 + |∇f|²)`. -/
theorem gaussCurvature_cosCosSurf_ne_sqrt_denom :
    ParametricSurface.gaussCurvature (TauCeti.graphImmersion cosCosSurf)
        (pt (Real.pi / 4) (Real.pi / 4)) ≠
      (partialXX cosCosSurf (pt (Real.pi / 4) (Real.pi / 4)) *
          partialYY cosCosSurf (pt (Real.pi / 4) (Real.pi / 4)) -
        partialXY cosCosSurf (pt (Real.pi / 4) (Real.pi / 4)) ^ 2) /
          √(1 + graphGradSq cosCosSurf (pt (Real.pi / 4) (Real.pi / 4))) := by
  rw [gaussCurvature_cosCosSurf_pi_div_four, sqrt_denom_curvature_cosCosSurf_pi_div_four]
  intro heq
  have h1 : (1 / 8 : ℝ) ^ 2 = (√2 / 4 : ℝ) ^ 2 := congrArg (· ^ 2) heq
  ring_nf at h1; rw [Real.sq_sqrt (by norm_num)] at h1; norm_num at h1

/-! ### 4. Obliquely Corrugated Surface & Unequal-Period Counterexample -/

/-- Height function `f(x, y) = cos(x + y)` of the obliquely corrugated surface. -/
@[nolint defsWithUnderscore]
def obliqueSurf : ℝ² → ℝ := fun p ↦ Real.cos (p 0 + p 1)
/-- Definitional unfolding of `obliqueSurf`. -/
theorem obliqueSurf_def : obliqueSurf = fun p ↦ Real.cos (p 0 + p 1) := by rfl
/-- Pointwise evaluation of `obliqueSurf`. -/
@[simp] theorem obliqueSurf_apply (p : ℝ²) : obliqueSurf p = Real.cos (p 0 + p 1) := by rfl
/-- Smoothness `ContDiff ℝ ⊤` of `obliqueSurf`. -/
theorem contDiff_obliqueSurf : ContDiff ℝ ⊤ obliqueSurf :=
  Real.contDiff_cos.comp (contDiff_proj0.add contDiff_proj1)
/-- Double periodicity of `obliqueSurf` on the square cell `(2π, 2π)`. -/
theorem isDoublyPeriodic_obliqueSurf_two_pi :
    IsDoublyPeriodic (2 * Real.pi) (2 * Real.pi) obliqueSurf := by
  rw [isDoublyPeriodic_iff]; refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
  · simp [obliqueSurf_apply, show p 0 + 2 * Real.pi + p 1 = p 0 + p 1 + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  · simp [obliqueSurf_apply, show p 0 + (p 1 + 2 * Real.pi) = p 0 + p 1 + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
/-- Double periodicity of `obliqueSurf` on the rectangular cell `(2π, 4π)`. -/
theorem isDoublyPeriodic_obliqueSurf_two_pi_four_pi :
    IsDoublyPeriodic (2 * Real.pi) (4 * Real.pi) obliqueSurf := by
  rw [isDoublyPeriodic_iff]; refine ⟨isDoublyPeriodic_obliqueSurf_two_pi.shift_x, fun p ↦ ?_⟩
  simp only [obliqueSurf_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e1_apply_zero,
    e1_apply_one, mul_zero, mul_one, add_zero]
  rw [show p 0 + (p 1 + 4 * Real.pi) = (p 0 + p 1 + 2 * Real.pi) + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.cos_add_two_pi]
/-- Nonzero-shear effective membrane displacement field on `obliqueSurf` with
`u(x, y) = v(x, y) = -(x + y)/2 + sin(2(x + y))/4` and `w(x, y) = cos(x + y)`. -/
@[nolint defsWithUnderscore]
def obliqueMembraneDisp : ℝ² → ℝ³ :=
  mkDisp (fun p ↦ -((p 0 + p 1) / 2) + Real.sin (2 * (p 0 + p 1)) / 4)
    (fun p ↦ -((p 0 + p 1) / 2) + Real.sin (2 * (p 0 + p 1)) / 4) (fun p ↦ Real.cos (p 0 + p 1))
/-- Explicit flexure displacement field on `obliqueSurf` with effective curvatures `(1, 1, 1)`. -/
@[nolint defsWithUnderscore]
def obliqueFlexureDisp : ℝ² → ℝ³ :=
  mkDisp (fun p ↦ Real.sin (p 0 + p 1) - (p 0 + p 1) * Real.cos (p 0 + p 1))
    (fun p ↦ Real.sin (p 0 + p 1) - (p 0 + p 1) * Real.cos (p 0 + p 1))
    (fun p ↦ (p 0 + p 1) ^ 2 / 2)
/-- Definitional unfolding of `obliqueMembraneDisp`. -/
theorem obliqueMembraneDisp_def :
    obliqueMembraneDisp =
      mkDisp (fun p ↦ -((p 0 + p 1) / 2) + Real.sin (2 * (p 0 + p 1)) / 4)
        (fun p ↦ -((p 0 + p 1) / 2) + Real.sin (2 * (p 0 + p 1)) / 4)
        (fun p ↦ Real.cos (p 0 + p 1)) := by rfl
/-- Definitional unfolding of `obliqueFlexureDisp`. -/
theorem obliqueFlexureDisp_def :
    obliqueFlexureDisp =
      mkDisp (fun p ↦ Real.sin (p 0 + p 1) - (p 0 + p 1) * Real.cos (p 0 + p 1))
        (fun p ↦ Real.sin (p 0 + p 1) - (p 0 + p 1) * Real.cos (p 0 + p 1))
        (fun p ↦ (p 0 + p 1) ^ 2 / 2) := by rfl
/-- Smoothness `ContDiff ℝ ⊤` of `obliqueMembraneDisp`. -/
theorem contDiff_obliqueMembraneDisp : ContDiff ℝ ⊤ obliqueMembraneDisp := by
  have hs : ContDiff ℝ ⊤ (fun p : ℝ² ↦ p 0 + p 1) := contDiff_proj0.add contDiff_proj1
  have hu : ContDiff ℝ ⊤ (fun p : ℝ² ↦ -((p 0 + p 1) / 2) + Real.sin (2 * (p 0 + p 1)) / 4) :=
    ((hs.div_const 2).neg).add ((Real.contDiff_sin.comp (contDiff_const.mul hs)).div_const 4)
  exact contDiff_mkDisp hu hu (Real.contDiff_cos.comp hs)
/-- Smoothness `ContDiff ℝ ⊤` of `obliqueFlexureDisp`. -/
theorem contDiff_obliqueFlexureDisp : ContDiff ℝ ⊤ obliqueFlexureDisp := by
  have hs : ContDiff ℝ ⊤ (fun p : ℝ² ↦ p 0 + p 1) := contDiff_proj0.add contDiff_proj1
  have hu : ContDiff ℝ ⊤ (fun p : ℝ² ↦ Real.sin (p 0 + p 1) - (p 0 + p 1) * Real.cos (p 0 + p 1)) :=
    (Real.contDiff_sin.comp hs).sub (hs.mul (Real.contDiff_cos.comp hs))
  exact contDiff_mkDisp hu hu ((hs.pow 2).div_const 2)
private lemma isIsometricDeflection_oblique_of_add {dx : ℝ² → ℝ³} {g w : ℝ → ℝ}
    (hdx_eq : dx = mkDisp (fun p ↦ g (p 0 + p 1)) (fun p ↦ g (p 0 + p 1)) (fun p ↦ w (p 0 + p 1)))
    (hdx : Differentiable ℝ dx) {g' w' : ℝ → ℝ}
    (hg : ∀ s : ℝ, HasDerivAt g (g' s) s) (hw : ∀ s : ℝ, HasDerivAt w (w' s) s)
    (hid : ∀ s : ℝ, g' s - Real.sin s * w' s = 0) :
    IsIsometricDeflection obliqueSurf dx := by
  have hf_diff : Differentiable ℝ obliqueSurf := contDiff_obliqueSurf.differentiable (by simp)
  rw [hdx_eq] at hdx ⊢
  refine isIsometricDeflection_of_partials hf_diff hdx (fun p ↦ ?_) (fun p ↦ ?_) (fun p ↦ ?_)
  · rw [dispU_mkDisp_fun, dispW_mkDisp_fun, obliqueSurf_def,
      partialX_comp_add (hg (p 0 + p 1)), partialX_comp_add (Real.hasDerivAt_cos (p 0 + p 1)),
      partialX_comp_add (hw (p 0 + p 1))]; linarith [hid (p 0 + p 1)]
  · rw [dispV_mkDisp_fun, dispW_mkDisp_fun, obliqueSurf_def,
      partialY_comp_add (hg (p 0 + p 1)), partialY_comp_add (Real.hasDerivAt_cos (p 0 + p 1)),
      partialY_comp_add (hw (p 0 + p 1))]; linarith [hid (p 0 + p 1)]
  · rw [dispU_mkDisp_fun, dispV_mkDisp_fun, dispW_mkDisp_fun, obliqueSurf_def,
      partialY_comp_add (hg (p 0 + p 1)), partialX_comp_add (hg (p 0 + p 1)),
      partialX_comp_add (Real.hasDerivAt_cos (p 0 + p 1)),
      partialY_comp_add (Real.hasDerivAt_cos (p 0 + p 1)),
      partialY_comp_add (hw (p 0 + p 1)), partialX_comp_add (hw (p 0 + p 1))]
    linarith [hid (p 0 + p 1)]
/-- `obliqueFlexureDisp` is an effective flexure mode of `obliqueSurf` with curvatures `(1, 1, 1)`
on `[0, L₁] × [0, L₂]` for all `L₁, L₂ : ℝ`. -/
theorem isEffectiveFlexureMode_obliqueFlexureDisp (L₁ L₂ : ℝ) :
    IsEffectiveFlexureMode obliqueSurf L₁ L₂ obliqueFlexureDisp 1 1 1 := by
  have hiso : IsIsometricDeflection obliqueSurf obliqueFlexureDisp :=
    isIsometricDeflection_oblique_of_add obliqueFlexureDisp_def
      (contDiff_obliqueFlexureDisp.differentiable (by simp))
      hasDerivAt_sub_mul_cos hasDerivAt_sq_div_two fun s ↦ by ring
  rw [isEffectiveFlexureMode_iff]
  refine ⟨hiso, hasEffectiveCurvature_of_dispW_eq fun p ↦ ?_, Or.inl one_ne_zero⟩
  rw [obliqueFlexureDisp_def, dispW_mkDisp, quadraticDisplacement_def]; ring
private lemma isIsometricDeflection_obliqueMembraneDisp :
    IsIsometricDeflection obliqueSurf obliqueMembraneDisp :=
  isIsometricDeflection_oblique_of_add obliqueMembraneDisp_def
    (contDiff_obliqueMembraneDisp.differentiable (by simp))
    hasDerivAt_neg_half_add_sin_two_mul Real.hasDerivAt_cos fun s ↦ by ring
private lemma oblique_diff_one :
    -(2 * Real.pi / 2) + Real.sin (2 * (2 * Real.pi)) / 4 -
      (-((0 : ℝ) / 2) + Real.sin (2 * 0) / 4) = -Real.pi := by
  simpa using trig_half_eval_mul_two_pi 1
private lemma oblique_diff_two :
    -(4 * Real.pi / 2) + Real.sin (2 * (4 * Real.pi)) / 4 -
      (-((0 : ℝ) / 2) + Real.sin (2 * 0) / 4) = -(2 * Real.pi) := by
  have h := trig_half_eval_mul_two_pi 2
  rw [show (2 : ℕ) * (2 * Real.pi) = 4 * Real.pi by push_cast; ring] at h
  simpa [show (2 : ℝ) * Real.pi = 2 * Real.pi by rfl] using h
/-- Normalized `x`-axial effective strain of `obliqueMembraneDisp` on `[0, 2π]` equals `-1 / 2`. -/
theorem effectiveStrain11_obliqueMembraneDisp :
    effectiveStrain11 obliqueSurf obliqueMembraneDisp (2 * Real.pi) = -1 / 2 := by
  rw [effectiveStrain11_eq isDoublyPeriodic_obliqueSurf_two_pi Real.two_pi_pos,
    obliqueMembraneDisp_def, dispU_mkDisp, dispU_mkDisp]
  simp only [pt_apply_zero, pt_apply_one, PiLp.zero_apply, add_zero, oblique_diff_one]
  field_simp [Real.pi_ne_zero]
/-- Normalized `y`-axial effective strain of `obliqueMembraneDisp` on `[0, 2π]` equals `-1 / 2`. -/
theorem effectiveStrain22_obliqueMembraneDisp_two_pi :
    effectiveStrain22 obliqueSurf obliqueMembraneDisp (2 * Real.pi) = -1 / 2 := by
  rw [effectiveStrain22_eq isDoublyPeriodic_obliqueSurf_two_pi Real.two_pi_pos,
    obliqueMembraneDisp_def, dispV_mkDisp, dispV_mkDisp]
  simp only [pt_apply_zero, pt_apply_one, PiLp.zero_apply, zero_add, oblique_diff_one]
  field_simp [Real.pi_ne_zero]
/-- Normalized `y`-axial effective strain of `obliqueMembraneDisp` on `[0, 4π]` equals `-1 / 2`. -/
theorem effectiveStrain22_obliqueMembraneDisp_four_pi :
    effectiveStrain22 obliqueSurf obliqueMembraneDisp (4 * Real.pi) = -1 / 2 := by
  have h4 : (0 : ℝ) < 4 * Real.pi := by linarith [Real.pi_pos]
  rw [effectiveStrain22_eq isDoublyPeriodic_obliqueSurf_two_pi_four_pi h4,
    obliqueMembraneDisp_def, dispV_mkDisp, dispV_mkDisp]
  simp only [pt_apply_zero, pt_apply_one, PiLp.zero_apply, zero_add, oblique_diff_two]
  field_simp [Real.pi_ne_zero]; norm_num
/-- Normalized effective shear strain of `obliqueMembraneDisp` on `[0, 2π] × [0, 2π]` equals
`-1 / 2`. -/
theorem effectiveStrain12_obliqueMembraneDisp_two_pi :
    effectiveStrain12 obliqueSurf obliqueMembraneDisp (2 * Real.pi) (2 * Real.pi) = -1 / 2 := by
  rw [effectiveStrain12_eq isDoublyPeriodic_obliqueSurf_two_pi Real.two_pi_pos Real.two_pi_pos,
    obliqueMembraneDisp_def, dispU_mkDisp, dispU_mkDisp, dispV_mkDisp, dispV_mkDisp]
  simp only [pt_apply_zero, pt_apply_one, PiLp.zero_apply, zero_add, add_zero, oblique_diff_one]
  field_simp [Real.pi_ne_zero]; ring
/-- Normalized effective shear strain of `obliqueMembraneDisp` on `[0, 2π] × [0, 4π]` equals
`-1 / 2`. -/
theorem effectiveStrain12_obliqueMembraneDisp_two_pi_four_pi :
    effectiveStrain12 obliqueSurf obliqueMembraneDisp (2 * Real.pi) (4 * Real.pi) = -1 / 2 := by
  have h4 : (0 : ℝ) < 4 * Real.pi := by linarith [Real.pi_pos]
  rw [effectiveStrain12_eq isDoublyPeriodic_obliqueSurf_two_pi_four_pi Real.two_pi_pos h4,
    obliqueMembraneDisp_def, dispU_mkDisp, dispU_mkDisp, dispV_mkDisp, dispV_mkDisp]
  simp only [pt_apply_zero, pt_apply_one, PiLp.zero_apply, zero_add, add_zero,
    oblique_diff_one, oblique_diff_two]
  field_simp [Real.pi_ne_zero]; ring
private lemma dispW_obliqueMembraneDisp_eq : dispW obliqueMembraneDisp = obliqueSurf :=
  funext fun p ↦ by rw [obliqueMembraneDisp_def, dispW_mkDisp, obliqueSurf_apply]
/-- `obliqueMembraneDisp` is an effective membrane mode of `obliqueSurf` on `[0, 2π] × [0, 2π]`. -/
theorem isEffectiveMembraneMode_obliqueMembraneDisp_two_pi :
    IsEffectiveMembraneMode obliqueSurf (2 * Real.pi) (2 * Real.pi) obliqueMembraneDisp := by
  rw [isEffectiveMembraneMode_iff]
  exact ⟨isIsometricDeflection_obliqueMembraneDisp,
    by rw [dispW_obliqueMembraneDisp_eq]; exact isDoublyPeriodic_obliqueSurf_two_pi,
    Or.inl (by rw [effectiveStrain11_obliqueMembraneDisp]; norm_num)⟩
/-- `obliqueMembraneDisp` is an effective membrane mode of `obliqueSurf` on `[0, 2π] × [0, 4π]`. -/
theorem isEffectiveMembraneMode_obliqueMembraneDisp_two_pi_four_pi :
    IsEffectiveMembraneMode obliqueSurf (2 * Real.pi) (4 * Real.pi) obliqueMembraneDisp := by
  rw [isEffectiveMembraneMode_iff]
  exact ⟨isIsometricDeflection_obliqueMembraneDisp,
    by rw [dispW_obliqueMembraneDisp_eq]; exact isDoublyPeriodic_obliqueSurf_two_pi_four_pi,
    Or.inl (by rw [effectiveStrain11_obliqueMembraneDisp]; norm_num)⟩
/-- Raw `x`-axial effective strain of `obliqueMembraneDisp` on `[0, 2π]` equals `-2π²`. -/
theorem rawEffectiveStrain11_obliqueMembraneDisp :
    rawEffectiveStrain11 obliqueSurf obliqueMembraneDisp (2 * Real.pi) = -2 * Real.pi ^ 2 := by
  rw [rawEffectiveStrain11_eq_mul isDoublyPeriodic_obliqueSurf_two_pi Real.two_pi_pos,
    effectiveStrain11_obliqueMembraneDisp]; ring
/-- Raw `y`-axial effective strain of `obliqueMembraneDisp` on `[0, 4π]` equals `-8π²`. -/
theorem rawEffectiveStrain22_obliqueMembraneDisp_four_pi :
    rawEffectiveStrain22 obliqueSurf obliqueMembraneDisp (4 * Real.pi) = -8 * Real.pi ^ 2 := by
  have h4 : (0 : ℝ) < 4 * Real.pi := by linarith [Real.pi_pos]
  rw [rawEffectiveStrain22_eq_mul isDoublyPeriodic_obliqueSurf_two_pi_four_pi h4,
    effectiveStrain22_obliqueMembraneDisp_four_pi]; ring
/-- Raw effective shear strain of `obliqueMembraneDisp` on `[0, 2π] × [0, 4π]` equals `-4π²`. -/
theorem rawEffectiveStrain12_obliqueMembraneDisp_two_pi_four_pi :
    rawEffectiveStrain12 obliqueSurf obliqueMembraneDisp (2 * Real.pi) (4 * Real.pi) =
      -4 * Real.pi ^ 2 := by
  have h4 : (0 : ℝ) < 4 * Real.pi := by linarith [Real.pi_pos]
  rw [rawEffectiveStrain12_eq_mul isDoublyPeriodic_obliqueSurf_two_pi_four_pi Real.two_pi_pos h4,
    effectiveStrain12_obliqueMembraneDisp_two_pi_four_pi]; ring

/-- Counterexample showing that on the rectangular unit cell `[0, 2π] × [0, 4π]` of `obliqueSurf`,
the unnormalized raw inner products `rawEffectiveStrain{11,22,12}` violate the strain-curvature
duality identity (`-2π² ≠ 0`) for the valid effective membrane mode `obliqueMembraneDisp` and
effective flexure mode `obliqueFlexureDisp`. -/
theorem counterexample_rawEffective_strain_curvature_unequal_periods :
    0 < 2 * Real.pi ∧ 0 < 4 * Real.pi ∧
      ContDiff ℝ 2 obliqueSurf ∧
      ContDiff ℝ 2 obliqueMembraneDisp ∧
      ContDiff ℝ 2 obliqueFlexureDisp ∧
      IsDoublyPeriodic (2 * Real.pi) (4 * Real.pi) obliqueSurf ∧
      IsEffectiveMembraneMode obliqueSurf (2 * Real.pi) (4 * Real.pi) obliqueMembraneDisp ∧
      IsEffectiveFlexureMode obliqueSurf (2 * Real.pi) (4 * Real.pi) obliqueFlexureDisp 1 1 1 ∧
      rawEffectiveStrain11 obliqueSurf obliqueMembraneDisp (2 * Real.pi) * 1 -
        2 * rawEffectiveStrain12 obliqueSurf obliqueMembraneDisp (2 * Real.pi) (4 * Real.pi) * 1 +
        rawEffectiveStrain22 obliqueSurf obliqueMembraneDisp (4 * Real.pi) * 1 = -2 * Real.pi ^ 2 ∧
      rawEffectiveStrain11 obliqueSurf obliqueMembraneDisp (2 * Real.pi) * 1 -
        2 * rawEffectiveStrain12 obliqueSurf obliqueMembraneDisp (2 * Real.pi) (4 * Real.pi) * 1 +
        rawEffectiveStrain22 obliqueSurf obliqueMembraneDisp (4 * Real.pi) * 1 ≠ 0 := by
  have hval :
      rawEffectiveStrain11 obliqueSurf obliqueMembraneDisp (2 * Real.pi) * 1 -
        2 * rawEffectiveStrain12 obliqueSurf obliqueMembraneDisp (2 * Real.pi) (4 * Real.pi) * 1 +
        rawEffectiveStrain22 obliqueSurf obliqueMembraneDisp (4 * Real.pi) * 1 =
          -2 * Real.pi ^ 2 := by
    rw [rawEffectiveStrain11_obliqueMembraneDisp,
      rawEffectiveStrain12_obliqueMembraneDisp_two_pi_four_pi,
      rawEffectiveStrain22_obliqueMembraneDisp_four_pi]; ring
  refine ⟨Real.two_pi_pos, by linarith [Real.pi_pos],
    contDiff_obliqueSurf.of_le (by simp),
    contDiff_obliqueMembraneDisp.of_le (by simp),
    contDiff_obliqueFlexureDisp.of_le (by simp),
    isDoublyPeriodic_obliqueSurf_two_pi_four_pi,
    isEffectiveMembraneMode_obliqueMembraneDisp_two_pi_four_pi,
    isEffectiveFlexureMode_obliqueFlexureDisp (2 * Real.pi) (4 * Real.pi), hval, ?_⟩
  rw [hval]; have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_ne_zero Real.pi_ne_zero; linarith

end

end Papers.arxiv_2511_00223

/-! ### 5. Miura-ori Strain-Curvature Duality Bridge -/

namespace Papers.arxiv_2511_00223.MiuraOri

open scoped Topology

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Symmetric `2 × 2` normalized effective strain tensor of a Miura-ori unit cell with period
vectors `p₁, p₂` and infinitesimal deflections `p₁', p₂'`. -/
@[nolint defsWithUnderscore]
def effectiveStrainMatrix (p₁ p₂ p₁' p₂' : ℝ³) : Matrix (Fin 2) (Fin 2) ℝ :=
  Papers.arxiv_2511_00223.symm2x2 (rigidStrain11 p₁ p₁') (rigidStrain22 p₂ p₂')
    (rigidStrain12 p₁ p₂ p₁' p₂')
/-- Definitional unfolding of `effectiveStrainMatrix`. -/
theorem effectiveStrainMatrix_def (p₁ p₂ p₁' p₂' : ℝ³) :
    effectiveStrainMatrix p₁ p₂ p₁' p₂' =
      Papers.arxiv_2511_00223.symm2x2 (rigidStrain11 p₁ p₁') (rigidStrain22 p₂ p₂')
        (rigidStrain12 p₁ p₂ p₁' p₂') := by rfl
/-- Symmetry of `effectiveStrainMatrix`. -/
theorem effectiveStrainMatrix_isSymm (p₁ p₂ p₁' p₂' : ℝ³) :
    (effectiveStrainMatrix p₁ p₂ p₁' p₂').IsSymm :=
  Papers.arxiv_2511_00223.symm2x2_isSymm _ _ _
private lemma tan_pos_of_Ioo {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < Real.pi / 2) : 0 < Real.tan θ := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi h₀ (by linarith [Real.pi_pos]))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h₁⟩)
/-- Along any nontrivial (`φ' ≠ 0`) rigid folding of a Miura-ori unit cell with `0 < a, b` and
`φ t₀, ψ t₀ ∈ (0, π / 2)`, the determinant of `effectiveStrainMatrix` is strictly positive,
confirming auxetic effective response. -/
theorem det_effectiveStrainMatrix_pos {a b γ : ℝ} {φ ψ : ℝ → ℝ} {φ' ψ' t₀ : ℝ} {p₁' p₂' : ℝ³}
    (ha : 0 < a) (hb : 0 < b) (hφ₀ : 0 < φ t₀) (hφ₁ : φ t₀ < Real.pi / 2)
    (hψ₀ : 0 < ψ t₀) (hψ₁ : ψ t₀ < Real.pi / 2)
    (hφ : HasDerivAt φ φ' t₀) (hψ : HasDerivAt ψ ψ' t₀) (hφ' : φ' ≠ 0)
    (hfold : ∀ᶠ t in 𝓝 t₀, Real.cos (φ t) * Real.cos (ψ t) = Real.cos γ)
    (hp₁' : HasDerivAt (fun t ↦ periodVec1 a (φ t)) p₁' t₀)
    (hp₂' : HasDerivAt (fun t ↦ periodVec2 b (ψ t)) p₂' t₀) :
    0 < (effectiveStrainMatrix (periodVec1 a (φ t₀)) (periodVec2 b (ψ t₀)) p₁' p₂').det := by
  rw [effectiveStrainMatrix_def, Papers.arxiv_2511_00223.symm2x2_det,
    rigidStrain11_eq ha hφ₀ hφ₁ hφ hp₁',
    rigidStrain22_eq hb hφ₀ hφ₁ hψ₀ hψ₁ hφ hψ hfold hp₂',
    rigidStrain12_eq_zero hφ hψ hp₁' hp₂']
  have htanφ : 0 < Real.tan (φ t₀) := tan_pos_of_Ioo hφ₀ hφ₁
  have htanψ : 0 < Real.tan (ψ t₀) := tan_pos_of_Ioo hψ₀ hψ₁
  rw [show (-Real.tan (φ t₀) * φ') * (-(Real.tan (φ t₀) / Real.tan (ψ t₀) ^ 2) * φ') -
      0 ^ 2 = (Real.tan (φ t₀) * φ') ^ 2 / Real.tan (ψ t₀) ^ 2 by ring]
  exact div_pos (sq_pos_of_ne_zero (mul_ne_zero htanφ.ne' hφ')) (sq_pos_of_ne_zero htanψ.ne')
/-- Along any nontrivial (`φ' ≠ 0`) rigid folding of a Miura-ori unit cell with `0 < a, b` and
`φ t₀, ψ t₀ ∈ (0, π / 2)`, every nonzero symmetric curvature tensor `χ` satisfying the
strain-curvature duality equation is strictly anticlastic (`χ.det < 0`), and when `χ 0 0 ≠ 0` its
out-of-plane Poisson's ratio equals `1 / tan (ψ t₀) ^ 2`. -/
theorem miuraOri_anticlastic_curvature_of_duality
    {a b γ : ℝ} {φ ψ : ℝ → ℝ} {φ' ψ' t₀ : ℝ} {p₁' p₂' : ℝ³}
    (ha : 0 < a) (hb : 0 < b) (hφ₀ : 0 < φ t₀) (hφ₁ : φ t₀ < Real.pi / 2)
    (hψ₀ : 0 < ψ t₀) (hψ₁ : ψ t₀ < Real.pi / 2)
    (hφ : HasDerivAt φ φ' t₀) (hψ : HasDerivAt ψ ψ' t₀) (hφ' : φ' ≠ 0)
    (hfold : ∀ᶠ t in 𝓝 t₀, Real.cos (φ t) * Real.cos (ψ t) = Real.cos γ)
    (hp₁' : HasDerivAt (fun t ↦ periodVec1 a (φ t)) p₁' t₀)
    (hp₂' : HasDerivAt (fun t ↦ periodVec2 b (ψ t)) p₂' t₀)
    {χ : Matrix (Fin 2) (Fin 2) ℝ} (hχ : χ.IsSymm) (hχ_ne : χ ≠ 0)
    (hdual : Papers.arxiv_2511_00223.strainCurvatureForm
      (effectiveStrainMatrix (periodVec1 a (φ t₀)) (periodVec2 b (ψ t₀)) p₁' p₂') χ = 0) :
    χ.det < 0 ∧
      (χ 0 0 ≠ 0 →
        Papers.arxiv_2511_00223.outOfPlanePoissonRatio (χ 0 0) (χ 1 1) =
          1 / Real.tan (ψ t₀) ^ 2) := by
  have hdet_pos :=
    det_effectiveStrainMatrix_pos ha hb hφ₀ hφ₁ hψ₀ hψ₁ hφ hψ hφ' hfold hp₁' hp₂'
  refine ⟨Papers.arxiv_2511_00223.auxetic_det_curvature_neg (effectiveStrainMatrix_isSymm _ _ _ _)
    hχ hdual hdet_pos hχ_ne, fun hχ00 ↦ ?_⟩
  rw [Papers.arxiv_2511_00223.strainCurvatureForm_def, effectiveStrainMatrix_def] at hdual
  simp only [Papers.arxiv_2511_00223.symm2x2_zero_zero,
    Papers.arxiv_2511_00223.symm2x2_zero_one,
    Papers.arxiv_2511_00223.symm2x2_one_one] at hdual
  have hE12 := rigidStrain12_eq_zero hφ hψ hp₁' hp₂'
  have hE11 : rigidStrain11 (periodVec1 a (φ t₀)) p₁' ≠ 0 := by
    rw [rigidStrain11_eq ha hφ₀ hφ₁ hφ hp₁']
    exact mul_ne_zero (neg_ne_zero.mpr (tan_pos_of_Ioo hφ₀ hφ₁).ne') hφ'
  have hpoiss := Papers.arxiv_2511_00223.poissonRatio_duality_of_shearless hdual hE12 hE11 hχ00
  have hin : Papers.arxiv_2511_00223.inPlanePoissonRatio
      (rigidStrain11 (periodVec1 a (φ t₀)) p₁') (rigidStrain22 (periodVec2 b (ψ t₀)) p₂') =
      -(1 / Real.tan (ψ t₀) ^ 2) := by
    rw [Papers.arxiv_2511_00223.inPlanePoissonRatio_def, ← inPlanePoissonRatio_def]
    exact inPlanePoissonRatio_eq ha hb hφ₀ hφ₁ hψ₀ hψ₁ hφ hψ hφ' hfold hp₁' hp₂'
  linarith [hpoiss.2, hin]

end

end Papers.arxiv_2511_00223.MiuraOri
