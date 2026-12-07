module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael López,
   "Extension of a problem of Euler in Lorentz-Minkowski plane", arXiv:2508.17314
   (arXiv:2508.17314v1), https://arxiv.org/abs/2508.17314,
   DOI: https://doi.org/10.1016/j.exmath.2026.125811. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17314.MovingFrame

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Lightlike-Cone Reflection and Hyperbolic Polar Coordinates

Lightlike-cone reflection duality and hyperbolic polar coordinate calculus for $\alpha$-stationary
curves in the Lorentz--Minkowski plane $\mathbb{L}^2$ for `arXiv:2508.17314v1` under standard Lean
axioms:

- Duality of causal character, moving frames, geodesic curvature, and $\alpha$-stationarity under
  the lightlike-cone reflection $\Phi(x, y) = (y, x)$ (`coneSymmetry`);
- Existence of hyperbolic polar coordinates on $\mathcal{C}^-$ and $\mathcal{C}^+$, polar curve
  parametrizations `polarNegCurve` and `polarPosCurve`, moving frames, geodesic curvatures, and
  exact second-order ODE characterizations of $\alpha$-stationarity in all four causal/cone
  regimes.

## Main declarations

- `Papers.arxiv_2508_17314.isTimelikeCurveOn_coneSymmetry_comp_iff`,
  `Papers.arxiv_2508_17314.isSpacelikeCurveOn_coneSymmetry_comp_iff`,
  `Papers.arxiv_2508_17314.lorentzCurvature_coneSymmetry_comp`,
  `Papers.arxiv_2508_17314.isAlphaStationaryOn_coneSymmetry_comp_iff`
- `Papers.arxiv_2508_17314.exists_hyperbolicPolar_of_mem_negLorentzCone`,
  `Papers.arxiv_2508_17314.exists_hyperbolicPolar_of_mem_posLorentzCone`,
  `Papers.arxiv_2508_17314.polarNegCurve`, `Papers.arxiv_2508_17314.polarPosCurve`,
  `Papers.arxiv_2508_17314.isAlphaStationaryOn_polarNegCurve_spacelike_iff`,
  `Papers.arxiv_2508_17314.isAlphaStationaryOn_polarPosCurve_timelike_iff`,
  `Papers.arxiv_2508_17314.isAlphaStationaryOn_polarPosCurve_spacelike_iff`,
  `Papers.arxiv_2508_17314.isAlphaStationaryOn_polarNegCurve_timelike_iff`

## Source correspondence

- `stationary-curves-minkowski-v5.tex` (`arXiv:2508.17314v1`):
  - Section 3 (`\label{t31}`, lines 274--295): `isTimelikeCurveOn_coneSymmetry_comp_iff`,
    `isSpacelikeCurveOn_coneSymmetry_comp_iff`, `lorentzCurvature_coneSymmetry_comp`,
    `isAlphaStationaryOn_coneSymmetry_comp_iff`,
    `isAlphaStationaryOn_coneSymmetry_spacelike_negLorentzCone`,
    `isAlphaStationaryOn_coneSymmetry_spacelike_posLorentzCone`.
  - Section 3 (`\eqref{k1}`, `\eqref{k2}`, lines 304--328):
    `exists_hyperbolicPolar_of_mem_negLorentzCone`,
    `exists_hyperbolicPolar_of_mem_posLorentzCone`, `polarNegCurve`, `polarPosCurve`,
    `lorentzCurvature_polarNegCurve`, `lorentzCurvature_polarPosCurve`,
    `isAlphaStationaryOn_polarNegCurve_spacelike_iff`,
    `isAlphaStationaryOn_polarPosCurve_timelike_iff`,
    `isAlphaStationaryOn_polarPosCurve_spacelike_iff`,
    `isAlphaStationaryOn_polarNegCurve_timelike_iff`.

## Formalization Notes

None in this module (lightlike-cone inversion and its timelike exponent shift live in
`Papers.arxiv_2508_17314.ConeInversion`).
-/

public section
noncomputable section

namespace Papers.arxiv_2508_17314

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Duality Under Lightlike-Cone Reflection $\Phi(x, y) = (y, x)$ -/

section ConeSymmetryDuality

private def coneSymmetryCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  coneSymmetry.toLinearMap.toContinuousLinearMap

private theorem contDiffOn_coneSymmetry_comp_iff {I : Set ℝ} {γ : ℝ → ℝ × ℝ} :
    ContDiffOn ℝ 2 (coneSymmetry ∘ γ) I ↔ ContDiffOn ℝ 2 γ I := by
  refine ⟨fun h ↦ ?_, fun h ↦ coneSymmetryCLM.contDiff.comp_contDiffOn h⟩
  have hcomp : γ = coneSymmetry ∘ (coneSymmetry ∘ γ) :=
    funext fun t ↦ (coneSymmetry_coneSymmetry (γ t)).symm
  rw [hcomp]
  exact coneSymmetryCLM.contDiff.comp_contDiffOn h

/-- Derivative of `coneSymmetry ∘ γ` along a $C^2$ curve on an open set `I`. -/
theorem deriv_coneSymmetry_comp {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) {t : ℝ} (ht : t ∈ I) :
    deriv (coneSymmetry ∘ γ) t = coneSymmetry (deriv γ t) :=
  (coneSymmetryCLM.hasFDerivAt.comp_hasDerivAt t
    (differentiableAt_of_contDiffOn_two hI hγ ht).hasDerivAt).deriv

/-- Second derivative of `coneSymmetry ∘ γ` along a $C^2$ curve on an open set `I`. -/
theorem deriv_deriv_coneSymmetry_comp {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) {t : ℝ} (ht : t ∈ I) :
    deriv (deriv (coneSymmetry ∘ γ)) t = coneSymmetry (deriv (deriv γ) t) := by
  have hd_ev : deriv (coneSymmetry ∘ γ) =ᶠ[𝓝 t] fun s ↦ coneSymmetry (deriv γ s) := by
    filter_upwards [hI.mem_nhds ht] with s hs using deriv_coneSymmetry_comp hI hγ hs
  exact (hd_ev.hasDerivAt_iff.mpr (coneSymmetryCLM.hasFDerivAt.comp_hasDerivAt t
    (differentiableAt_deriv_of_contDiffOn_two hI hγ ht).hasDerivAt)).deriv

/-- `coneSymmetry ∘ γ` is timelike on an open set `I` if and only if `γ` is spacelike on `I`. -/
theorem isTimelikeCurveOn_coneSymmetry_comp_iff {I : Set ℝ} {γ : ℝ → ℝ × ℝ} (hI : IsOpen I) :
    IsTimelikeCurveOn I (coneSymmetry ∘ γ) ↔ IsSpacelikeCurveOn I γ := by
  rw [isTimelikeCurveOn_iff, isSpacelikeCurveOn_iff, contDiffOn_coneSymmetry_comp_iff]
  refine and_congr_right fun hγ ↦ forall₂_congr fun t ht ↦ ?_
  rw [deriv_coneSymmetry_comp hI hγ ht, lorentzPlaneQuad_coneSymmetry, neg_lt_zero]

/-- `coneSymmetry ∘ γ` is spacelike on an open set `I` if and only if `γ` is timelike on `I`. -/
theorem isSpacelikeCurveOn_coneSymmetry_comp_iff {I : Set ℝ} {γ : ℝ → ℝ × ℝ} (hI : IsOpen I) :
    IsSpacelikeCurveOn I (coneSymmetry ∘ γ) ↔ IsTimelikeCurveOn I γ := by
  rw [isSpacelikeCurveOn_iff, isTimelikeCurveOn_iff, contDiffOn_coneSymmetry_comp_iff]
  refine and_congr_right fun hγ ↦ forall₂_congr fun t ht ↦ ?_
  rw [deriv_coneSymmetry_comp hI hγ ht, lorentzPlaneQuad_coneSymmetry, lt_neg, neg_zero]

/-- `coneSymmetry` preserves non-degeneracy of $C^2$ curves on open sets. -/
theorem isNonDegenerateCurveOn_coneSymmetry_comp_iff {I : Set ℝ} {γ : ℝ → ℝ × ℝ} (hI : IsOpen I) :
    IsNonDegenerateCurveOn I (coneSymmetry ∘ γ) ↔ IsNonDegenerateCurveOn I γ := by
  rw [isNonDegenerateCurveOn_iff, isNonDegenerateCurveOn_iff,
    isSpacelikeCurveOn_coneSymmetry_comp_iff hI, isTimelikeCurveOn_coneSymmetry_comp_iff hI,
    or_comm]

/-- Lorentzian speed is invariant under `coneSymmetry`. -/
theorem lorentzSpeed_coneSymmetry_comp {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) {t : ℝ} (ht : t ∈ I) :
    lorentzSpeed (coneSymmetry ∘ γ) t = lorentzSpeed γ t := by
  rw [lorentzSpeed_apply, lorentzSpeed_apply, deriv_coneSymmetry_comp hI hγ ht,
    abs_lorentzPlaneQuad_coneSymmetry]

/-- Unit tangent of `coneSymmetry ∘ γ` equals `coneSymmetry (lorentzUnitTangent γ t)`. -/
theorem lorentzUnitTangent_coneSymmetry_comp {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) {t : ℝ} (ht : t ∈ I) :
    lorentzUnitTangent (coneSymmetry ∘ γ) t = coneSymmetry (lorentzUnitTangent γ t) := by
  rw [lorentzUnitTangent_apply, lorentzUnitTangent_apply, lorentzSpeed_coneSymmetry_comp hI hγ ht,
    deriv_coneSymmetry_comp hI hγ ht, map_smul]

/-- Unit normal of `coneSymmetry ∘ γ` equals `coneSymmetry (lorentzUnitNormal γ t)`, which is
`lorentzUnitTangent γ t`. -/
theorem lorentzUnitNormal_coneSymmetry_comp {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) {t : ℝ} (ht : t ∈ I) :
    lorentzUnitNormal (coneSymmetry ∘ γ) t = coneSymmetry (lorentzUnitNormal γ t) := by
  rw [lorentzUnitNormal_apply, lorentzUnitTangent_coneSymmetry_comp hI hγ ht,
    lorentzUnitNormal_apply]

/-- Unit normal of `coneSymmetry ∘ γ` simplified to `lorentzUnitTangent γ t`. -/
theorem lorentzUnitNormal_coneSymmetry_comp_eq_unitTangent {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) {t : ℝ} (ht : t ∈ I) :
    lorentzUnitNormal (coneSymmetry ∘ γ) t = lorentzUnitTangent γ t := by
  rw [lorentzUnitNormal_coneSymmetry_comp hI hγ ht, lorentzUnitNormal_apply,
    coneSymmetry_coneSymmetry]

/-- Geodesic curvature reverses sign under `coneSymmetry`. -/
theorem lorentzCurvature_coneSymmetry_comp {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hγ : ContDiffOn ℝ 2 γ I) {t : ℝ} (ht : t ∈ I) :
    lorentzCurvature (coneSymmetry ∘ γ) t = -lorentzCurvature γ t := by
  rw [lorentzCurvature_apply, lorentzCurvature_apply,
    lorentzUnitNormal_coneSymmetry_comp hI hγ ht, deriv_coneSymmetry_comp hI hγ ht,
    deriv_deriv_coneSymmetry_comp hI hγ ht, lorentzPlaneBilin_coneSymmetry,
    abs_lorentzPlaneQuad_coneSymmetry]
  ring

/-- `coneSymmetry` preserves $\alpha$-stationarity on any open set `I`. -/
theorem isAlphaStationaryOn_coneSymmetry_comp_iff {α : ℝ} {I : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) :
    IsAlphaStationaryOn α I (coneSymmetry ∘ γ) ↔ IsAlphaStationaryOn α I γ := by
  rw [isAlphaStationaryOn_iff, isAlphaStationaryOn_iff,
    isNonDegenerateCurveOn_coneSymmetry_comp_iff hI]
  refine and_congr_right fun hnd ↦ and_congr ?_ ?_
  · refine forall₂_congr fun t _ ↦ ?_
    rw [Function.comp_apply, coneSymmetry_mem_lightlikeCone_iff]
  · refine forall₂_congr fun t ht ↦ ?_
    have hc2 := hnd.contDiffOn
    rw [isAlphaStationaryEqAt_iff, isAlphaStationaryEqAt_iff,
      lorentzCurvature_coneSymmetry_comp hI hc2 ht,
      lorentzUnitNormal_coneSymmetry_comp hI hc2 ht, Function.comp_apply,
      lorentzPlaneBilin_coneSymmetry, abs_lorentzPlaneQuad_coneSymmetry]
    constructor <;> intro h <;> [linear_combination -h; linear_combination -h]

/-- `coneSymmetry` maps $\alpha$-stationary spacelike curves in $\mathcal{C}^-$ to
$\alpha$-stationary timelike curves in $\mathcal{C}^+$, and conversely. -/
theorem isAlphaStationaryOn_coneSymmetry_spacelike_negLorentzCone {α : ℝ} {I : Set ℝ}
    {γ : ℝ → ℝ × ℝ} (hI : IsOpen I) :
    (IsAlphaStationaryOn α I γ ∧ IsSpacelikeCurveOn I γ ∧ MapsTo γ I negLorentzCone) ↔
      (IsAlphaStationaryOn α I (coneSymmetry ∘ γ) ∧ IsTimelikeCurveOn I (coneSymmetry ∘ γ) ∧
        MapsTo (coneSymmetry ∘ γ) I posLorentzCone) := by
  rw [isAlphaStationaryOn_coneSymmetry_comp_iff hI, isTimelikeCurveOn_coneSymmetry_comp_iff hI]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [MapsTo, Function.comp_apply, coneSymmetry_mem_posLorentzCone_iff]

/-- `coneSymmetry` maps $\alpha$-stationary spacelike curves in $\mathcal{C}^+$ to
$\alpha$-stationary timelike curves in $\mathcal{C}^-$, and conversely. -/
theorem isAlphaStationaryOn_coneSymmetry_spacelike_posLorentzCone {α : ℝ} {I : Set ℝ}
    {γ : ℝ → ℝ × ℝ} (hI : IsOpen I) :
    (IsAlphaStationaryOn α I γ ∧ IsSpacelikeCurveOn I γ ∧ MapsTo γ I posLorentzCone) ↔
      (IsAlphaStationaryOn α I (coneSymmetry ∘ γ) ∧ IsTimelikeCurveOn I (coneSymmetry ∘ γ) ∧
        MapsTo (coneSymmetry ∘ γ) I negLorentzCone) := by
  rw [isAlphaStationaryOn_coneSymmetry_comp_iff hI, isTimelikeCurveOn_coneSymmetry_comp_iff hI]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [MapsTo, Function.comp_apply, coneSymmetry_mem_negLorentzCone_iff]

end ConeSymmetryDuality

/-! ### 2. Hyperbolic Polar Coordinates and Curvature ODEs -/

section HyperbolicPolarCoordinates

/-- Every point of $\mathcal{C}^+$ admits hyperbolic polar coordinates
$p = (\sigma \rho \cosh \varphi, \rho \sinh \varphi)$ with $\rho > 0$ and $\sigma^2 = 1$. -/
theorem exists_hyperbolicPolar_of_mem_posLorentzCone {p : ℝ × ℝ} (hp : p ∈ posLorentzCone) :
    ∃ ρ φ σ : ℝ, 0 < ρ ∧ σ ^ 2 = 1 ∧ p = (σ * ρ * Real.cosh φ, ρ * Real.sinh φ) := by
  have hq : 0 < p.1 ^ 2 - p.2 ^ 2 := by simpa [lorentzPlaneQuad_apply] using hp
  let ρ := Real.sqrt (p.1 ^ 2 - p.2 ^ 2)
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hq
  have hρ_sq : ρ ^ 2 = p.1 ^ 2 - p.2 ^ 2 := Real.sq_sqrt hq.le
  let σ : ℝ := if 0 ≤ p.1 then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hprod : (σ * p.1 + p.2) * (σ * p.1 - p.2) = ρ ^ 2 := by
    linear_combination (p.1 ^ 2) * hσ_sq - hρ_sq
  have hsum_pos : 0 < σ * p.1 + p.2 := by
    have hσp1 : 0 < σ * p.1 := by
      have hp1_sq : 0 < p.1 ^ 2 := by nlinarith [sq_nonneg p.2]
      have hp1_ne : p.1 ≠ 0 := fun h0 ↦ by simp [h0] at hp1_sq
      dsimp [σ]; split_ifs with h0
      · exact mul_pos zero_lt_one (lt_of_le_of_ne h0 hp1_ne.symm)
      · push Not at h0; linarith
    by_contra hle; push Not at hle
    have hdiff_pos : 0 < σ * p.1 - p.2 := by linarith
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hle hdiff_pos.le, sq_pos_of_pos hρ]
  let r := (σ * p.1 + p.2) / ρ
  have hr_pos : 0 < r := div_pos hsum_pos hρ
  let φ := Real.log r
  have hexp_φ : Real.exp φ = (σ * p.1 + p.2) / ρ := Real.exp_log hr_pos
  have hexp_neg : Real.exp (-φ) = (σ * p.1 - p.2) / ρ := by
    rw [Real.exp_neg, hexp_φ]
    apply inv_eq_of_mul_eq_one_right
    have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ.ne'
    field_simp [hρ.ne']
    exact hprod
  have hcosh : ρ * Real.cosh φ = σ * p.1 := by
    rw [Real.cosh_eq, hexp_φ, hexp_neg]; field_simp [hρ.ne']; ring
  have hsinh : ρ * Real.sinh φ = p.2 := by
    rw [Real.sinh_eq, hexp_φ, hexp_neg]; field_simp [hρ.ne']; ring
  refine ⟨ρ, φ, σ, hρ, hσ_sq, Prod.ext ?_ hsinh.symm⟩
  calc p.1 = σ ^ 2 * p.1 := by rw [hσ_sq, one_mul]
    _ = σ * (σ * p.1) := by ring
    _ = σ * (ρ * Real.cosh φ) := by rw [hcosh]
    _ = σ * ρ * Real.cosh φ := by ring

/-- Every point of $\mathcal{C}^-$ admits hyperbolic polar coordinates
$p = (\rho \sinh \varphi, \sigma \rho \cosh \varphi)$ with $\rho > 0$ and $\sigma^2 = 1$. -/
theorem exists_hyperbolicPolar_of_mem_negLorentzCone {p : ℝ × ℝ} (hp : p ∈ negLorentzCone) :
    ∃ ρ φ σ : ℝ, 0 < ρ ∧ σ ^ 2 = 1 ∧ p = (ρ * Real.sinh φ, σ * ρ * Real.cosh φ) := by
  have hp' : coneSymmetry p ∈ posLorentzCone := coneSymmetry_mem_posLorentzCone_iff.mpr hp
  rcases exists_hyperbolicPolar_of_mem_posLorentzCone hp' with ⟨ρ, φ, σ, hρ, hσ, heq⟩
  refine ⟨ρ, φ, σ, hρ, hσ, ?_⟩
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  simp only [coneSymmetry_apply] at h1 h2
  exact Prod.ext h2 h1

/-- Hyperbolic polar curve $s \mapsto (\rho(s) \sinh s, \rho(s) \cosh s)$ in $\mathcal{C}^-$. -/
def polarNegCurve (ρ : ℝ → ℝ) (s : ℝ) : ℝ × ℝ :=
  (ρ s * Real.sinh s, ρ s * Real.cosh s)

theorem polarNegCurve_def (ρ : ℝ → ℝ) :
    polarNegCurve ρ = fun s ↦ (ρ s * Real.sinh s, ρ s * Real.cosh s) := by rfl

@[simp, grind =] theorem polarNegCurve_apply (ρ : ℝ → ℝ) (s : ℝ) :
    polarNegCurve ρ s = (ρ s * Real.sinh s, ρ s * Real.cosh s) := by rfl

/-- Hyperbolic polar curve $s \mapsto (\rho(s) \cosh s, \rho(s) \sinh s)$ in $\mathcal{C}^+$. -/
def polarPosCurve (ρ : ℝ → ℝ) (s : ℝ) : ℝ × ℝ :=
  (ρ s * Real.cosh s, ρ s * Real.sinh s)

theorem polarPosCurve_def (ρ : ℝ → ℝ) :
    polarPosCurve ρ = fun s ↦ (ρ s * Real.cosh s, ρ s * Real.sinh s) := by rfl

@[simp, grind =] theorem polarPosCurve_apply (ρ : ℝ → ℝ) (s : ℝ) :
    polarPosCurve ρ s = (ρ s * Real.cosh s, ρ s * Real.sinh s) := by rfl

@[simp] theorem coneSymmetry_comp_polarNegCurve (ρ : ℝ → ℝ) :
    coneSymmetry ∘ polarNegCurve ρ = polarPosCurve ρ :=
  funext fun s ↦ by simp

@[simp] theorem coneSymmetry_comp_polarPosCurve (ρ : ℝ → ℝ) :
    coneSymmetry ∘ polarPosCurve ρ = polarNegCurve ρ :=
  funext fun s ↦ by simp

theorem lorentzPlaneQuad_polarNegCurve (ρ : ℝ → ℝ) (s : ℝ) :
    lorentzPlaneQuad (polarNegCurve ρ s) = -(ρ s ^ 2) := by
  rw [polarNegCurve_apply, lorentzPlaneQuad_apply]
  linear_combination -(ρ s ^ 2) * Real.cosh_sq_sub_sinh_sq s

theorem lorentzPlaneQuad_polarPosCurve (ρ : ℝ → ℝ) (s : ℝ) :
    lorentzPlaneQuad (polarPosCurve ρ s) = ρ s ^ 2 := by
  rw [polarPosCurve_apply, lorentzPlaneQuad_apply]
  linear_combination ρ s ^ 2 * Real.cosh_sq_sub_sinh_sq s

theorem polarNegCurve_mem_upperNegCone {ρ : ℝ → ℝ} {s : ℝ} (hρ : 0 < ρ s) :
    polarNegCurve ρ s ∈ upperNegCone := by
  rw [mem_upperNegCone_iff, polarNegCurve_apply, abs_mul, abs_of_pos hρ]
  have hlt : |Real.sinh s| < Real.cosh s := by
    have hsq : Real.sinh s ^ 2 < Real.cosh s ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq s]
    have hc : 0 < Real.cosh s := Real.cosh_pos s
    simpa [abs_of_pos hc] using sq_lt_sq.mp hsq
  exact mul_lt_mul_of_pos_left hlt hρ

theorem polarNegCurve_mem_negLorentzCone {ρ : ℝ → ℝ} {s : ℝ} (hρ : ρ s ≠ 0) :
    polarNegCurve ρ s ∈ negLorentzCone := by
  rw [mem_negLorentzCone_iff, lorentzPlaneQuad_polarNegCurve]
  exact neg_neg_of_pos (sq_pos_of_ne_zero hρ)

theorem polarPosCurve_mem_rightPosCone {ρ : ℝ → ℝ} {s : ℝ} (hρ : 0 < ρ s) :
    polarPosCurve ρ s ∈ rightPosCone := by
  have h := polarNegCurve_mem_upperNegCone hρ
  rw [mem_upperNegCone_iff, polarNegCurve_apply] at h
  rwa [mem_rightPosCone_iff, polarPosCurve_apply]

theorem polarPosCurve_mem_posLorentzCone {ρ : ℝ → ℝ} {s : ℝ} (hρ : ρ s ≠ 0) :
    polarPosCurve ρ s ∈ posLorentzCone := by
  rw [mem_posLorentzCone_iff, lorentzPlaneQuad_polarPosCurve]
  exact sq_pos_of_ne_zero hρ

theorem contDiffOn_polarNegCurve {I : Set ℝ} {ρ : ℝ → ℝ} (hρ : ContDiffOn ℝ 2 ρ I) :
    ContDiffOn ℝ 2 (polarNegCurve ρ) I := by
  rw [polarNegCurve_def]
  exact (hρ.mul Real.contDiff_sinh.contDiffOn).prodMk (hρ.mul Real.contDiff_cosh.contDiffOn)

theorem contDiffOn_polarPosCurve {I : Set ℝ} {ρ : ℝ → ℝ} (hρ : ContDiffOn ℝ 2 ρ I) :
    ContDiffOn ℝ 2 (polarPosCurve ρ) I := by
  rw [← coneSymmetry_comp_polarNegCurve]
  exact contDiffOn_coneSymmetry_comp_iff.mpr (contDiffOn_polarNegCurve hρ)

private theorem hasDerivAt_polarNegCurve {I : Set ℝ} {ρ : ℝ → ℝ}
    (hI : IsOpen I) (hρ : ContDiffOn ℝ 2 ρ I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (polarNegCurve ρ)
      (deriv ρ s * Real.sinh s + ρ s * Real.cosh s,
       deriv ρ s * Real.cosh s + ρ s * Real.sinh s) s := by
  rw [polarNegCurve_def]
  have hdρ := (differentiableAt_of_contDiffOn_two hI hρ hs).hasDerivAt
  exact (hdρ.mul (Real.hasDerivAt_sinh s)).prodMk (hdρ.mul (Real.hasDerivAt_cosh s))

/-- First derivative of `polarNegCurve ρ` on an open set `I`. -/
theorem deriv_polarNegCurve {I : Set ℝ} {ρ : ℝ → ℝ}
    (hI : IsOpen I) (hρ : ContDiffOn ℝ 2 ρ I) {s : ℝ} (hs : s ∈ I) :
    deriv (polarNegCurve ρ) s =
      (deriv ρ s * Real.sinh s + ρ s * Real.cosh s,
       deriv ρ s * Real.cosh s + ρ s * Real.sinh s) :=
  (hasDerivAt_polarNegCurve hI hρ hs).deriv

/-- First derivative of `polarPosCurve ρ` on an open set `I`. -/
theorem deriv_polarPosCurve {I : Set ℝ} {ρ : ℝ → ℝ}
    (hI : IsOpen I) (hρ : ContDiffOn ℝ 2 ρ I) {s : ℝ} (hs : s ∈ I) :
    deriv (polarPosCurve ρ) s =
      (deriv ρ s * Real.cosh s + ρ s * Real.sinh s,
       deriv ρ s * Real.sinh s + ρ s * Real.cosh s) := by
  rw [← coneSymmetry_comp_polarNegCurve,
    deriv_coneSymmetry_comp hI (contDiffOn_polarNegCurve hρ) hs,
    deriv_polarNegCurve hI hρ hs, coneSymmetry_apply]

/-- Second derivative of `polarNegCurve ρ` on an open set `I`. -/
theorem deriv_deriv_polarNegCurve {I : Set ℝ} {ρ : ℝ → ℝ}
    (hI : IsOpen I) (hρ : ContDiffOn ℝ 2 ρ I) {s : ℝ} (hs : s ∈ I) :
    deriv (deriv (polarNegCurve ρ)) s =
      ((deriv (deriv ρ) s + ρ s) * Real.sinh s + 2 * deriv ρ s * Real.cosh s,
       (deriv (deriv ρ) s + ρ s) * Real.cosh s + 2 * deriv ρ s * Real.sinh s) := by
  have hd_ev : deriv (polarNegCurve ρ) =ᶠ[𝓝 s] fun u ↦
      (deriv ρ u * Real.sinh u + ρ u * Real.cosh u,
       deriv ρ u * Real.cosh u + ρ u * Real.sinh u) := by
    filter_upwards [hI.mem_nhds hs] with u hu using deriv_polarNegCurve hI hρ hu
  have hdρ := (differentiableAt_of_contDiffOn_two hI hρ hs).hasDerivAt
  have hddρ := (differentiableAt_deriv_of_contDiffOn_two hI hρ hs).hasDerivAt
  have h1 : HasDerivAt (fun u ↦ deriv ρ u * Real.sinh u + ρ u * Real.cosh u)
      ((deriv (deriv ρ) s + ρ s) * Real.sinh s + 2 * deriv ρ s * Real.cosh s) s :=
    ((hddρ.mul (Real.hasDerivAt_sinh s)).add
      (hdρ.mul (Real.hasDerivAt_cosh s))).congr_deriv (by ring)
  have h2 : HasDerivAt (fun u ↦ deriv ρ u * Real.cosh u + ρ u * Real.sinh u)
      ((deriv (deriv ρ) s + ρ s) * Real.cosh s + 2 * deriv ρ s * Real.sinh s) s :=
    ((hddρ.mul (Real.hasDerivAt_cosh s)).add
      (hdρ.mul (Real.hasDerivAt_sinh s))).congr_deriv (by ring)
  exact (hd_ev.hasDerivAt_iff.mpr (h1.prodMk h2)).deriv

/-- Velocity norm-squared $Q(\gamma'(s)) = \rho(s)^2 - \rho'(s)^2$ along `polarNegCurve ρ`. -/
theorem lorentzPlaneQuad_deriv_polarNegCurve {I : Set ℝ} {ρ : ℝ → ℝ}
    (hI : IsOpen I) (hρ : ContDiffOn ℝ 2 ρ I) {s : ℝ} (hs : s ∈ I) :
    lorentzPlaneQuad (deriv (polarNegCurve ρ) s) = ρ s ^ 2 - deriv ρ s ^ 2 := by
  rw [deriv_polarNegCurve hI hρ hs, lorentzPlaneQuad_apply]
  linear_combination (ρ s ^ 2 - deriv ρ s ^ 2) * Real.cosh_sq_sub_sinh_sq s

/-- Velocity norm-squared $Q(\gamma'(s)) = \rho'(s)^2 - \rho(s)^2$ along `polarPosCurve ρ`. -/
theorem lorentzPlaneQuad_deriv_polarPosCurve {I : Set ℝ} {ρ : ℝ → ℝ}
    (hI : IsOpen I) (hρ : ContDiffOn ℝ 2 ρ I) {s : ℝ} (hs : s ∈ I) :
    lorentzPlaneQuad (deriv (polarPosCurve ρ) s) = deriv ρ s ^ 2 - ρ s ^ 2 := by
  rw [← coneSymmetry_comp_polarNegCurve,
    deriv_coneSymmetry_comp hI (contDiffOn_polarNegCurve hρ) hs,
    lorentzPlaneQuad_coneSymmetry, lorentzPlaneQuad_deriv_polarNegCurve hI hρ hs]
  ring

/-- `polarNegCurve ρ` is spacelike on open `I` iff $\rho'(s)^2 < \rho(s)^2$ on `I`. -/
theorem isSpacelikeCurveOn_polarNegCurve_iff {I : Set ℝ} {ρ : ℝ → ℝ}
    (hI : IsOpen I) (hρ : ContDiffOn ℝ 2 ρ I) :
    IsSpacelikeCurveOn I (polarNegCurve ρ) ↔ ∀ s ∈ I, deriv ρ s ^ 2 < ρ s ^ 2 := by
  rw [isSpacelikeCurveOn_iff]
  refine ⟨fun ⟨_, h⟩ s hs ↦ ?_, fun h ↦ ⟨contDiffOn_polarNegCurve hρ, fun s hs ↦ ?_⟩⟩
  · have hq := h s hs; rw [lorentzPlaneQuad_deriv_polarNegCurve hI hρ hs] at hq; linarith
  · rw [lorentzPlaneQuad_deriv_polarNegCurve hI hρ hs]; linarith [h s hs]

/-- `polarNegCurve ρ` is timelike on open `I` iff $\rho(s)^2 < \rho'(s)^2$ on `I`. -/
theorem isTimelikeCurveOn_polarNegCurve_iff {I : Set ℝ} {ρ : ℝ → ℝ}
    (hI : IsOpen I) (hρ : ContDiffOn ℝ 2 ρ I) :
    IsTimelikeCurveOn I (polarNegCurve ρ) ↔ ∀ s ∈ I, ρ s ^ 2 < deriv ρ s ^ 2 := by
  rw [isTimelikeCurveOn_iff]
  refine ⟨fun ⟨_, h⟩ s hs ↦ ?_, fun h ↦ ⟨contDiffOn_polarNegCurve hρ, fun s hs ↦ ?_⟩⟩
  · have hq := h s hs; rw [lorentzPlaneQuad_deriv_polarNegCurve hI hρ hs] at hq; linarith
  · rw [lorentzPlaneQuad_deriv_polarNegCurve hI hρ hs]; linarith [h s hs]

/-- `polarPosCurve ρ` is spacelike on open `I` iff $\rho(s)^2 < \rho'(s)^2$ on `I`. -/
theorem isSpacelikeCurveOn_polarPosCurve_iff {I : Set ℝ} {ρ : ℝ → ℝ}
    (hI : IsOpen I) (hρ : ContDiffOn ℝ 2 ρ I) :
    IsSpacelikeCurveOn I (polarPosCurve ρ) ↔ ∀ s ∈ I, ρ s ^ 2 < deriv ρ s ^ 2 := by
  rw [← coneSymmetry_comp_polarNegCurve, isSpacelikeCurveOn_coneSymmetry_comp_iff hI,
    isTimelikeCurveOn_polarNegCurve_iff hI hρ]

/-- `polarPosCurve ρ` is timelike on open `I` iff $\rho'(s)^2 < \rho(s)^2$ on `I`. -/
theorem isTimelikeCurveOn_polarPosCurve_iff {I : Set ℝ} {ρ : ℝ → ℝ}
    (hI : IsOpen I) (hρ : ContDiffOn ℝ 2 ρ I) :
    IsTimelikeCurveOn I (polarPosCurve ρ) ↔ ∀ s ∈ I, deriv ρ s ^ 2 < ρ s ^ 2 := by
  rw [← coneSymmetry_comp_polarNegCurve, isTimelikeCurveOn_coneSymmetry_comp_iff hI,
    isSpacelikeCurveOn_polarNegCurve_iff hI hρ]

/-- Unit normal formula along `polarNegCurve ρ`. -/
theorem lorentzUnitNormal_polarNegCurve {I : Set ℝ} {ρ : ℝ → ℝ}
    (hI : IsOpen I) (hρ : ContDiffOn ℝ 2 ρ I) {s : ℝ} (hs : s ∈ I) :
    lorentzUnitNormal (polarNegCurve ρ) s =
      (Real.sqrt |ρ s ^ 2 - deriv ρ s ^ 2|)⁻¹ •
        (ρ s * Real.sinh s + deriv ρ s * Real.cosh s,
         ρ s * Real.cosh s + deriv ρ s * Real.sinh s) := by
  rw [lorentzUnitNormal_apply, lorentzUnitTangent_apply, lorentzSpeed_apply,
    lorentzPlaneQuad_deriv_polarNegCurve hI hρ hs, deriv_polarNegCurve hI hρ hs]
  ext <;> simp only [coneSymmetry_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- Unit normal formula along `polarPosCurve ρ`. -/
theorem lorentzUnitNormal_polarPosCurve {I : Set ℝ} {ρ : ℝ → ℝ}
    (hI : IsOpen I) (hρ : ContDiffOn ℝ 2 ρ I) {s : ℝ} (hs : s ∈ I) :
    lorentzUnitNormal (polarPosCurve ρ) s =
      (Real.sqrt |deriv ρ s ^ 2 - ρ s ^ 2|)⁻¹ •
        (ρ s * Real.cosh s + deriv ρ s * Real.sinh s,
         ρ s * Real.sinh s + deriv ρ s * Real.cosh s) := by
  rw [← coneSymmetry_comp_polarNegCurve,
    lorentzUnitNormal_coneSymmetry_comp hI (contDiffOn_polarNegCurve hρ) hs,
    lorentzUnitNormal_polarNegCurve hI hρ hs, abs_sub_comm]
  ext <;> simp

/-- Geodesic curvature formula along `polarNegCurve ρ` (valid for both spacelike and timelike
branches). -/
theorem lorentzCurvature_polarNegCurve {I : Set ℝ} {ρ : ℝ → ℝ}
    (hI : IsOpen I) (hρ : ContDiffOn ℝ 2 ρ I) {s : ℝ} (hs : s ∈ I) :
    lorentzCurvature (polarNegCurve ρ) s =
      (ρ s * (deriv (deriv ρ) s + ρ s) - 2 * deriv ρ s ^ 2) /
        |ρ s ^ 2 - deriv ρ s ^ 2| ^ ((3 : ℝ) / 2) := by
  rw [lorentzCurvature_eq_det, lorentzPlaneQuad_deriv_polarNegCurve hI hρ hs,
    deriv_polarNegCurve hI hρ hs, deriv_deriv_polarNegCurve hI hρ hs]
  congr 1
  linear_combination (ρ s * (deriv (deriv ρ) s + ρ s) - 2 * deriv ρ s ^ 2) *
    Real.cosh_sq_sub_sinh_sq s

/-- Geodesic curvature formula along `polarPosCurve ρ` (valid for both spacelike and timelike
branches). -/
theorem lorentzCurvature_polarPosCurve {I : Set ℝ} {ρ : ℝ → ℝ}
    (hI : IsOpen I) (hρ : ContDiffOn ℝ 2 ρ I) {s : ℝ} (hs : s ∈ I) :
    lorentzCurvature (polarPosCurve ρ) s =
      -(ρ s * (deriv (deriv ρ) s + ρ s) - 2 * deriv ρ s ^ 2) /
        |deriv ρ s ^ 2 - ρ s ^ 2| ^ ((3 : ℝ) / 2) := by
  rw [← coneSymmetry_comp_polarNegCurve,
    lorentzCurvature_coneSymmetry_comp hI (contDiffOn_polarNegCurve hρ) hs,
    lorentzCurvature_polarNegCurve hI hρ hs, abs_sub_comm, neg_div]

private theorem lorentzPlaneBilin_unitNormal_polarNegCurve {I : Set ℝ} {ρ : ℝ → ℝ}
    (hI : IsOpen I) (hρ : ContDiffOn ℝ 2 ρ I) {s : ℝ} (hs : s ∈ I) :
    lorentzPlaneBilin (lorentzUnitNormal (polarNegCurve ρ) s) (polarNegCurve ρ s) =
      -(ρ s ^ 2) / Real.sqrt |ρ s ^ 2 - deriv ρ s ^ 2| := by
  rw [lorentzUnitNormal_polarNegCurve hI hρ hs, polarNegCurve_apply, LinearMap.map_smul₂,
    smul_eq_mul, lorentzPlaneBilin_apply, inv_mul_eq_div]
  congr 1
  linear_combination -(ρ s ^ 2) * Real.cosh_sq_sub_sinh_sq s

/-- Second-order ODE characterization of $\alpha$-stationarity for spacelike `polarNegCurve ρ`. -/
theorem isAlphaStationaryOn_polarNegCurve_spacelike_iff {α : ℝ} {I : Set ℝ} {ρ : ℝ → ℝ}
    (hI : IsOpen I) (hρ : ContDiffOn ℝ 2 ρ I) (hpos : ∀ s ∈ I, 0 < ρ s)
    (hsp : ∀ s ∈ I, deriv ρ s ^ 2 < ρ s ^ 2) :
    IsAlphaStationaryOn α I (polarNegCurve ρ) ↔
      ∀ s ∈ I, ρ s * deriv (deriv ρ) s + (α - 2) * deriv ρ s ^ 2 + (1 - α) * ρ s ^ 2 = 0 := by
  have hcurve_sp : IsSpacelikeCurveOn I (polarNegCurve ρ) :=
    (isSpacelikeCurveOn_polarNegCurve_iff hI hρ).mpr hsp
  have hnd : IsNonDegenerateCurveOn I (polarNegCurve ρ) :=
    isNonDegenerateCurveOn_iff.mpr (Or.inl hcurve_sp)
  have hcone : ∀ s ∈ I, polarNegCurve ρ s ∉ lightlikeCone := fun s hs ↦
    notMem_lightlikeCone_of_mem_negLorentzCone (polarNegCurve_mem_negLorentzCone (hpos s hs).ne')
  rw [isAlphaStationaryOn_iff, and_iff_right hnd, and_iff_right hcone]
  refine forall₂_congr fun s hs ↦ ?_
  have hq_pos : 0 < ρ s ^ 2 - deriv ρ s ^ 2 := sub_pos.mpr (hsp s hs)
  have hsqrt_pos : 0 < Real.sqrt (ρ s ^ 2 - deriv ρ s ^ 2) := Real.sqrt_pos.mpr hq_pos
  have hrpow : (ρ s ^ 2 - deriv ρ s ^ 2) ^ ((3 : ℝ) / 2) =
      (ρ s ^ 2 - deriv ρ s ^ 2) * Real.sqrt (ρ s ^ 2 - deriv ρ s ^ 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hq_pos.le (by norm_num)]; norm_num
  have hρ_ne : ρ s ≠ 0 := (hpos s hs).ne'
  have hρ2_pos : 0 < ρ s ^ 2 := sq_pos_of_pos (hpos s hs)
  rw [isAlphaStationaryEqAt_iff, lorentzCurvature_polarNegCurve hI hρ hs,
    lorentzPlaneBilin_unitNormal_polarNegCurve hI hρ hs, lorentzPlaneQuad_polarNegCurve,
    abs_of_pos hq_pos, abs_neg, abs_of_pos hρ2_pos, hrpow]
  constructor
  · intro heq
    field_simp [hq_pos.ne', hsqrt_pos.ne', hρ_ne] at heq
    linarith
  · intro hode
    field_simp [hq_pos.ne', hsqrt_pos.ne', hρ_ne]
    linarith

/-- Second-order ODE characterization of $\alpha$-stationarity for timelike `polarPosCurve ρ`. -/
theorem isAlphaStationaryOn_polarPosCurve_timelike_iff {α : ℝ} {I : Set ℝ} {ρ : ℝ → ℝ}
    (hI : IsOpen I) (hρ : ContDiffOn ℝ 2 ρ I) (hpos : ∀ s ∈ I, 0 < ρ s)
    (htl : ∀ s ∈ I, deriv ρ s ^ 2 < ρ s ^ 2) :
    IsAlphaStationaryOn α I (polarPosCurve ρ) ↔
      ∀ s ∈ I, ρ s * deriv (deriv ρ) s + (α - 2) * deriv ρ s ^ 2 + (1 - α) * ρ s ^ 2 = 0 := by
  rw [← coneSymmetry_comp_polarNegCurve, isAlphaStationaryOn_coneSymmetry_comp_iff hI,
    isAlphaStationaryOn_polarNegCurve_spacelike_iff hI hρ hpos htl]

/-- Second-order ODE characterization of $\alpha$-stationarity for timelike `polarNegCurve ρ`. -/
theorem isAlphaStationaryOn_polarNegCurve_timelike_iff {α : ℝ} {I : Set ℝ} {ρ : ℝ → ℝ}
    (hI : IsOpen I) (hρ : ContDiffOn ℝ 2 ρ I) (hpos : ∀ s ∈ I, 0 < ρ s)
    (htl : ∀ s ∈ I, ρ s ^ 2 < deriv ρ s ^ 2) :
    IsAlphaStationaryOn α I (polarNegCurve ρ) ↔
      ∀ s ∈ I, ρ s * deriv (deriv ρ) s - (α + 2) * deriv ρ s ^ 2 + (1 + α) * ρ s ^ 2 = 0 := by
  have hcurve_tl : IsTimelikeCurveOn I (polarNegCurve ρ) :=
    (isTimelikeCurveOn_polarNegCurve_iff hI hρ).mpr htl
  have hnd : IsNonDegenerateCurveOn I (polarNegCurve ρ) :=
    isNonDegenerateCurveOn_iff.mpr (Or.inr hcurve_tl)
  have hcone : ∀ s ∈ I, polarNegCurve ρ s ∉ lightlikeCone := fun s hs ↦
    notMem_lightlikeCone_of_mem_negLorentzCone (polarNegCurve_mem_negLorentzCone (hpos s hs).ne')
  rw [isAlphaStationaryOn_iff, and_iff_right hnd, and_iff_right hcone]
  refine forall₂_congr fun s hs ↦ ?_
  have hq_neg : ρ s ^ 2 - deriv ρ s ^ 2 < 0 := sub_neg.mpr (htl s hs)
  have hq_pos : 0 < deriv ρ s ^ 2 - ρ s ^ 2 := sub_pos.mpr (htl s hs)
  have habs_q : |ρ s ^ 2 - deriv ρ s ^ 2| = deriv ρ s ^ 2 - ρ s ^ 2 := by
    rw [abs_of_neg hq_neg]; ring
  have hsqrt_pos : 0 < Real.sqrt (deriv ρ s ^ 2 - ρ s ^ 2) := Real.sqrt_pos.mpr hq_pos
  have hrpow : (deriv ρ s ^ 2 - ρ s ^ 2) ^ ((3 : ℝ) / 2) =
      (deriv ρ s ^ 2 - ρ s ^ 2) * Real.sqrt (deriv ρ s ^ 2 - ρ s ^ 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hq_pos.le (by norm_num)]; norm_num
  have hρ_ne : ρ s ≠ 0 := (hpos s hs).ne'
  have hρ2_pos : 0 < ρ s ^ 2 := sq_pos_of_pos (hpos s hs)
  rw [isAlphaStationaryEqAt_iff, lorentzCurvature_polarNegCurve hI hρ hs,
    lorentzPlaneBilin_unitNormal_polarNegCurve hI hρ hs, lorentzPlaneQuad_polarNegCurve,
    habs_q, abs_neg, abs_of_pos hρ2_pos, hrpow]
  constructor
  · intro heq
    field_simp [hq_pos.ne', hsqrt_pos.ne', hρ_ne] at heq
    linarith
  · intro hode
    field_simp [hq_pos.ne', hsqrt_pos.ne', hρ_ne]
    linarith

/-- Second-order ODE characterization of $\alpha$-stationarity for spacelike `polarPosCurve ρ`. -/
theorem isAlphaStationaryOn_polarPosCurve_spacelike_iff {α : ℝ} {I : Set ℝ} {ρ : ℝ → ℝ}
    (hI : IsOpen I) (hρ : ContDiffOn ℝ 2 ρ I) (hpos : ∀ s ∈ I, 0 < ρ s)
    (hsp : ∀ s ∈ I, ρ s ^ 2 < deriv ρ s ^ 2) :
    IsAlphaStationaryOn α I (polarPosCurve ρ) ↔
      ∀ s ∈ I, ρ s * deriv (deriv ρ) s - (α + 2) * deriv ρ s ^ 2 + (1 + α) * ρ s ^ 2 = 0 := by
  rw [← coneSymmetry_comp_polarNegCurve, isAlphaStationaryOn_coneSymmetry_comp_iff hI,
    isAlphaStationaryOn_polarNegCurve_timelike_iff hI hρ hpos hsp]

end HyperbolicPolarCoordinates

end Papers.arxiv_2508_17314
end
