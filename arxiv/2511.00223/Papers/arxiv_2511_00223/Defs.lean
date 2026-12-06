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

public import PaperLib.Geometry.MinimalSurface.MinimalGraph
public import Papers.arxiv_2511_00223.PrincipalAxes

/-!
# Periodic Surfaces, Infinitesimal Isometric Deflections, and Effective Modes

Foundational definitions and coordinate/variational bridges for doubly periodic graph surfaces
`x(x, y) = (x, y, f(x, y))` in `ℝ³`, infinitesimal isometric deflections
`dx(x, y) = (u(x, y), v(x, y), w(x, y))`, unit-cell effective membrane strains, and effective
flexure curvatures.

## Main declarations

- Planar coordinates & double periodicity: `e0`, `e1`, `pt`, `IsDoublyPeriodic`,
  `graphImmersion_shift_x`, `graphImmersion_shift_y`.
- Displacement fields & regularity: `dispU`, `dispV`, `dispW`, `mkDisp`,
  `contDiff_disp{U,V,W}`, `contDiff_mkDisp`, `differentiableAt_disp{U,V,W}`,
  `differentiableAt_mkDisp`, `differentiable_disp{U,V,W}`, `differentiable_mkDisp`,
  `paramTangent_zero_eq_partials`, `paramTangent_one_eq_partials`.
- Infinitesimal strains & isometric deflections: `infStrain11`, `infStrain22`, `infStrain12`,
  `infStrainMatrix`, `hasDerivAt_firstFundForm_deflection`, `IsIsometricDeflection`,
  `isIsometricDeflection_iff_partials`, `isIsometricDeflection_swap`.
- Effective strains & membrane modes: `cellVec1`, `cellVec2`, `deflectCellVec1`,
  `deflectCellVec2`, `rawEffectiveStrain{11,22,12}`, `rawEffectiveStrainMatrix`,
  `effectiveStrain{11,22,12}`, `effectiveStrainMatrix`, `IsEffectiveMembraneMode`,
  `isEffectiveMembraneMode_iff_raw`.
- Effective curvatures & flexure modes: `quadraticDisplacement`, `curvatureMatrix`,
  `contDiff_quadraticDisplacement`, `HasEffectiveCurvature`, `HasEffectiveCurvature.unique`,
  `hasEffectiveCurvature_zero_iff`, `IsEffectiveFlexureMode`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2511.00223v1`):
- Section 1 (`main.tex` lines 91–93): `IsDoublyPeriodic`.
- Section 1 (`main.tex` lines 96–104): `infStrain11`, `infStrain22`, `infStrain12`,
  `infStrainMatrix`, `IsIsometricDeflection`.
- Section 1 (`main.tex` lines 115–131): `cellVec1`, `cellVec2`, `deflectCellVec1`,
  `deflectCellVec2`, `rawEffectiveStrain{11,22,12}`, `effectiveStrain{11,22,12}`,
  `IsEffectiveMembraneMode`.
- Section 1 (`main.tex` lines 135–137): `quadraticDisplacement`, `curvatureMatrix`,
  `HasEffectiveCurvature`, `IsEffectiveFlexureMode`.
- Section 2 (`main.tex` lines 173–174): `isIsometricDeflection_swap`.

## Formalization Notes

In `main.tex` lines 118–120 (`arXiv:2511.00223v1`), the unit-cell effective strains are written as
the unnormalized inner products `rawEffectiveStrain{11,22,12}`, which agree up to `L²` with the
dimensionless strains `effectiveStrain{11,22,12}` on square unit cells (`L₁ = L₂ = L`) while
requiring division by `‖cellVec1‖² = L₁²`, `‖cellVec2‖² = L₂²`, and `‖cellVec1‖ * ‖cellVec2‖ =
L₁ * L₂` on rectangular cells with `L₁ ≠ L₂`. Both forms are provided here; see
`## Formalization Notes` in `Papers/arxiv_2511_00223/README.md`.
-/

public section

namespace Papers.arxiv_2511_00223

open MinimalSurface
open scoped ContDiff InnerProductSpace

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Planar coordinates and standard basis vectors -/

/-- First standard basis vector `(1, 0)` of `ℝ²`. -/
@[nolint defsWithUnderscore]
def e0 : ℝ² := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
/-- Second standard basis vector `(0, 1)` of `ℝ²`. -/
@[nolint defsWithUnderscore]
def e1 : ℝ² := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
/-- Construct the planar point `(x, y)` in `ℝ²`. -/
@[nolint defsWithUnderscore]
def pt (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x, y]

theorem e0_def : e0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by rfl
theorem e1_def : e1 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by rfl
theorem pt_def (x y : ℝ) : pt x y = WithLp.toLp 2 ![x, y] := by rfl

@[simp] theorem e0_apply_zero : e0 0 = 1 := by rw [e0_def]; simp
@[simp] theorem e0_apply_one : e0 1 = 0 := by rw [e0_def]; simp
@[simp] theorem e1_apply_zero : e1 0 = 0 := by rw [e1_def]; simp
@[simp] theorem e1_apply_one : e1 1 = 1 := by rw [e1_def]; simp
@[simp] theorem norm_e0 : ‖e0‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [e0_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
@[simp] theorem norm_e1 : ‖e1‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [e1_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
@[simp] theorem pt_apply_zero (x y : ℝ) : pt x y 0 = x := by rfl
@[simp] theorem pt_apply_one (x y : ℝ) : pt x y 1 = y := by rfl
@[simp] theorem pt_zero_zero : pt 0 0 = 0 := by ext i; fin_cases i <;> simp
@[simp] theorem pt_add_smul_e0 (x y c : ℝ) : pt x y + c • e0 = pt (x + c) y := by
  ext i; fin_cases i <;> simp
@[simp] theorem pt_add_smul_e1 (x y c : ℝ) : pt x y + c • e1 = pt x (y + c) := by
  ext i; fin_cases i <;> simp
@[simp] theorem pt_eta (p : ℝ²) : pt (p 0) (p 1) = p := by ext i; fin_cases i <;> simp

/-! ### Doubly periodic functions -/

/-- A function `f : ℝ² → ℝ` is doubly periodic with periods `L₁` and `L₂` if translating by
`L₁ • e0` or `L₂ • e1` leaves `f` invariant everywhere on `ℝ²`. -/
@[nolint defsWithUnderscore]
def IsDoublyPeriodic (L₁ L₂ : ℝ) (f : ℝ² → ℝ) : Prop :=
  (∀ p : ℝ², f (p + L₁ • e0) = f p) ∧ (∀ p : ℝ², f (p + L₂ • e1) = f p)

@[simp] theorem isDoublyPeriodic_iff (L₁ L₂ : ℝ) (f : ℝ² → ℝ) :
    IsDoublyPeriodic L₁ L₂ f ↔
      (∀ p : ℝ², f (p + L₁ • e0) = f p) ∧ (∀ p : ℝ², f (p + L₂ • e1) = f p) := by rfl

/-- Translation invariance along `L₁ • e0`. -/
theorem IsDoublyPeriodic.shift_x {L₁ L₂ : ℝ} {f : ℝ² → ℝ}
    (hf : IsDoublyPeriodic L₁ L₂ f) (p : ℝ²) : f (p + L₁ • e0) = f p := hf.1 p
/-- Translation invariance along `L₂ • e1`. -/
theorem IsDoublyPeriodic.shift_y {L₁ L₂ : ℝ} {f : ℝ² → ℝ}
    (hf : IsDoublyPeriodic L₁ L₂ f) (p : ℝ²) : f (p + L₂ • e1) = f p := hf.2 p
/-- Coordinate-pair form of `IsDoublyPeriodic.shift_x`. -/
theorem IsDoublyPeriodic.shift_x_pt {L₁ L₂ : ℝ} {f : ℝ² → ℝ}
    (hf : IsDoublyPeriodic L₁ L₂ f) (x y : ℝ) : f (pt (x + L₁) y) = f (pt x y) := by
  rw [← pt_add_smul_e0, hf.shift_x]
/-- Coordinate-pair form of `IsDoublyPeriodic.shift_y`. -/
theorem IsDoublyPeriodic.shift_y_pt {L₁ L₂ : ℝ} {f : ℝ² → ℝ}
    (hf : IsDoublyPeriodic L₁ L₂ f) (x y : ℝ) : f (pt x (y + L₂)) = f (pt x y) := by
  rw [← pt_add_smul_e1, hf.shift_y]
/-- Constant functions are doubly periodic. -/
theorem IsDoublyPeriodic.const (L₁ L₂ c : ℝ) : IsDoublyPeriodic L₁ L₂ (fun _ : ℝ² ↦ c) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Sum of doubly periodic functions. -/
theorem IsDoublyPeriodic.add {L₁ L₂ : ℝ} {f g : ℝ² → ℝ} (hf : IsDoublyPeriodic L₁ L₂ f)
    (hg : IsDoublyPeriodic L₁ L₂ g) : IsDoublyPeriodic L₁ L₂ (fun p ↦ f p + g p) :=
  ⟨fun p ↦ by dsimp only; rw [hf.shift_x, hg.shift_x],
    fun p ↦ by dsimp only; rw [hf.shift_y, hg.shift_y]⟩
/-- Difference of doubly periodic functions. -/
theorem IsDoublyPeriodic.sub {L₁ L₂ : ℝ} {f g : ℝ² → ℝ} (hf : IsDoublyPeriodic L₁ L₂ f)
    (hg : IsDoublyPeriodic L₁ L₂ g) : IsDoublyPeriodic L₁ L₂ (fun p ↦ f p - g p) :=
  ⟨fun p ↦ by dsimp only; rw [hf.shift_x, hg.shift_x],
    fun p ↦ by dsimp only; rw [hf.shift_y, hg.shift_y]⟩
/-- Negation of a doubly periodic function. -/
theorem IsDoublyPeriodic.neg {L₁ L₂ : ℝ} {f : ℝ² → ℝ} (hf : IsDoublyPeriodic L₁ L₂ f) :
    IsDoublyPeriodic L₁ L₂ (-f) :=
  ⟨fun p ↦ by change -f (p + L₁ • e0) = -f p; rw [hf.shift_x],
    fun p ↦ by change -f (p + L₂ • e1) = -f p; rw [hf.shift_y]⟩
/-- Pointwise product of doubly periodic functions. -/
theorem IsDoublyPeriodic.mul {L₁ L₂ : ℝ} {f g : ℝ² → ℝ} (hf : IsDoublyPeriodic L₁ L₂ f)
    (hg : IsDoublyPeriodic L₁ L₂ g) : IsDoublyPeriodic L₁ L₂ (fun p ↦ f p * g p) :=
  ⟨fun p ↦ by dsimp only; rw [hf.shift_x, hg.shift_x],
    fun p ↦ by dsimp only; rw [hf.shift_y, hg.shift_y]⟩
/-- Scalar multiple of a doubly periodic function. -/
theorem IsDoublyPeriodic.smul {L₁ L₂ : ℝ} (c : ℝ) {f : ℝ² → ℝ}
    (hf : IsDoublyPeriodic L₁ L₂ f) : IsDoublyPeriodic L₁ L₂ (c • f) :=
  ⟨fun p ↦ by change c • f (p + L₁ • e0) = c • f p; rw [hf.shift_x],
    fun p ↦ by change c • f (p + L₂ • e1) = c • f p; rw [hf.shift_y]⟩
/-- Constant multiple of a doubly periodic function. -/
theorem IsDoublyPeriodic.const_mul {L₁ L₂ : ℝ} (c : ℝ) {f : ℝ² → ℝ}
    (hf : IsDoublyPeriodic L₁ L₂ f) : IsDoublyPeriodic L₁ L₂ (fun p ↦ c * f p) := hf.smul c

private lemma fderiv_shift_of_periodic {f : ℝ² → ℝ} {a : ℝ²}
    (ha : ∀ p : ℝ², f (p + a) = f p) (p : ℝ²) : fderiv ℝ f (p + a) = fderiv ℝ f p := by
  have hfun : (fun q : ℝ² ↦ f (q + a)) = f := funext ha
  rw [← fderiv_comp_add_right a, hfun]

/-- `partialX f` of a doubly periodic function is doubly periodic. -/
theorem IsDoublyPeriodic.partialX {L₁ L₂ : ℝ} {f : ℝ² → ℝ} (hf : IsDoublyPeriodic L₁ L₂ f) :
    IsDoublyPeriodic L₁ L₂ (MinimalSurface.partialX f) :=
  ⟨fun p ↦ by rw [partialX_def, partialX_def, fderiv_shift_of_periodic hf.1],
    fun p ↦ by rw [partialX_def, partialX_def, fderiv_shift_of_periodic hf.2]⟩
/-- `partialY f` of a doubly periodic function is doubly periodic. -/
theorem IsDoublyPeriodic.partialY {L₁ L₂ : ℝ} {f : ℝ² → ℝ} (hf : IsDoublyPeriodic L₁ L₂ f) :
    IsDoublyPeriodic L₁ L₂ (MinimalSurface.partialY f) :=
  ⟨fun p ↦ by rw [partialY_def, partialY_def, fderiv_shift_of_periodic hf.1],
    fun p ↦ by rw [partialY_def, partialY_def, fderiv_shift_of_periodic hf.2]⟩
/-- `partialXX f` of a doubly periodic function is doubly periodic. -/
theorem IsDoublyPeriodic.partialXX {L₁ L₂ : ℝ} {f : ℝ² → ℝ} (hf : IsDoublyPeriodic L₁ L₂ f) :
    IsDoublyPeriodic L₁ L₂ (MinimalSurface.partialXX f) := by
  rw [show MinimalSurface.partialXX f = MinimalSurface.partialX (MinimalSurface.partialX f) from
    funext (partialXX_def f)]
  exact hf.partialX.partialX
/-- `partialXY f` of a doubly periodic function is doubly periodic. -/
theorem IsDoublyPeriodic.partialXY {L₁ L₂ : ℝ} {f : ℝ² → ℝ} (hf : IsDoublyPeriodic L₁ L₂ f) :
    IsDoublyPeriodic L₁ L₂ (MinimalSurface.partialXY f) := by
  rw [show MinimalSurface.partialXY f = MinimalSurface.partialY (MinimalSurface.partialX f) from
    funext (partialXY_def f)]
  exact hf.partialX.partialY
/-- `partialYY f` of a doubly periodic function is doubly periodic. -/
theorem IsDoublyPeriodic.partialYY {L₁ L₂ : ℝ} {f : ℝ² → ℝ} (hf : IsDoublyPeriodic L₁ L₂ f) :
    IsDoublyPeriodic L₁ L₂ (MinimalSurface.partialYY f) := by
  rw [show MinimalSurface.partialYY f = MinimalSurface.partialY (MinimalSurface.partialY f) from
    funext (partialYY_def f)]
  exact hf.partialY.partialY

/-- Translating by `L₁ • e0` shifts `TauCeti.graphImmersion f` by `(L₁, 0, 0)` when `f` is
doubly periodic. -/
theorem graphImmersion_shift_x {L₁ L₂ : ℝ} {f : ℝ² → ℝ}
    (hf : IsDoublyPeriodic L₁ L₂ f) (p : ℝ²) :
    TauCeti.graphImmersion f (p + L₁ • e0) =
      TauCeti.graphImmersion f p + WithLp.toLp 2 ![L₁, 0, 0] := by
  ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp only [PiLp.add_apply, TauCeti.graphImmersion_last, hf.shift_x]
    change f p = f p + 0; ring
  · simp only [PiLp.add_apply, TauCeti.graphImmersion_castSucc]; fin_cases i <;> simp

/-- Translating by `L₂ • e1` shifts `TauCeti.graphImmersion f` by `(0, L₂, 0)` when `f` is
doubly periodic. -/
theorem graphImmersion_shift_y {L₁ L₂ : ℝ} {f : ℝ² → ℝ}
    (hf : IsDoublyPeriodic L₁ L₂ f) (p : ℝ²) :
    TauCeti.graphImmersion f (p + L₂ • e1) =
      TauCeti.graphImmersion f p + WithLp.toLp 2 ![0, L₂, 0] := by
  ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp only [PiLp.add_apply, TauCeti.graphImmersion_last, hf.shift_y]
    change f p = f p + 0; ring
  · simp only [PiLp.add_apply, TauCeti.graphImmersion_castSucc]; fin_cases i <;> simp

/-! ### Displacement fields and coordinate tangent vectors -/

/-- First horizontal component `u(p) = dx(p)₀` of `dx : ℝ² → ℝ³`. -/
@[nolint defsWithUnderscore]
def dispU (dx : ℝ² → ℝ³) (p : ℝ²) : ℝ := dx p 0
/-- Second horizontal component `v(p) = dx(p)₁` of `dx : ℝ² → ℝ³`. -/
@[nolint defsWithUnderscore]
def dispV (dx : ℝ² → ℝ³) (p : ℝ²) : ℝ := dx p 1
/-- Vertical component `w(p) = dx(p)₂` of `dx : ℝ² → ℝ³`. -/
@[nolint defsWithUnderscore]
def dispW (dx : ℝ² → ℝ³) (p : ℝ²) : ℝ := dx p 2
/-- Assemble a displacement field `dx : ℝ² → ℝ³` from three scalar components `u, v, w`. -/
@[nolint defsWithUnderscore]
def mkDisp (u v w : ℝ² → ℝ) (p : ℝ²) : ℝ³ := WithLp.toLp 2 ![u p, v p, w p]

theorem dispU_def (dx : ℝ² → ℝ³) (p : ℝ²) : dispU dx p = dx p 0 := by rfl
theorem dispV_def (dx : ℝ² → ℝ³) (p : ℝ²) : dispV dx p = dx p 1 := by rfl
theorem dispW_def (dx : ℝ² → ℝ³) (p : ℝ²) : dispW dx p = dx p 2 := by rfl
theorem mkDisp_def (u v w : ℝ² → ℝ) (p : ℝ²) :
    mkDisp u v w p = WithLp.toLp 2 ![u p, v p, w p] := by rfl

@[simp] theorem dispU_mkDisp (u v w : ℝ² → ℝ) (p : ℝ²) : dispU (mkDisp u v w) p = u p := by rfl
@[simp] theorem dispV_mkDisp (u v w : ℝ² → ℝ) (p : ℝ²) : dispV (mkDisp u v w) p = v p := by rfl
@[simp] theorem dispW_mkDisp (u v w : ℝ² → ℝ) (p : ℝ²) : dispW (mkDisp u v w) p = w p := by rfl
@[simp] theorem mkDisp_disp (dx : ℝ² → ℝ³) (p : ℝ²) :
    mkDisp (dispU dx) (dispV dx) (dispW dx) p = dx p := by ext k; fin_cases k <;> rfl

private lemma mkDisp_eq_sum (u v w : ℝ² → ℝ) :
    mkDisp u v w = fun p ↦
      u p • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        v p • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        w p • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  funext p; ext k; fin_cases k <;> simp [mkDisp_def]

/-- Extracting `dispU` preserves `C^k` smoothness. -/
theorem contDiff_dispU {k : WithTop ℕ∞} {dx : ℝ² → ℝ³} (hdx : ContDiff ℝ k dx) :
    ContDiff ℝ k (dispU dx) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hdx
/-- Extracting `dispV` preserves `C^k` smoothness. -/
theorem contDiff_dispV {k : WithTop ℕ∞} {dx : ℝ² → ℝ³} (hdx : ContDiff ℝ k dx) :
    ContDiff ℝ k (dispV dx) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hdx
/-- Extracting `dispW` preserves `C^k` smoothness. -/
theorem contDiff_dispW {k : WithTop ℕ∞} {dx : ℝ² → ℝ³} (hdx : ContDiff ℝ k dx) :
    ContDiff ℝ k (dispW dx) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hdx
/-- Assembling `mkDisp u v w` preserves `C^k` smoothness. -/
theorem contDiff_mkDisp {k : WithTop ℕ∞} {u v w : ℝ² → ℝ}
    (hu : ContDiff ℝ k u) (hv : ContDiff ℝ k v) (hw : ContDiff ℝ k w) :
    ContDiff ℝ k (mkDisp u v w) := by
  rw [mkDisp_eq_sum]
  exact ((hu.smul contDiff_const).add (hv.smul contDiff_const)).add (hw.smul contDiff_const)

/-- Extracting `dispU` preserves differentiability at a point. -/
theorem differentiableAt_dispU {dx : ℝ² → ℝ³} {p : ℝ²} (hdx : DifferentiableAt ℝ dx p) :
    DifferentiableAt ℝ (dispU dx) p :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt.comp p hdx
/-- Extracting `dispV` preserves differentiability at a point. -/
theorem differentiableAt_dispV {dx : ℝ² → ℝ³} {p : ℝ²} (hdx : DifferentiableAt ℝ dx p) :
    DifferentiableAt ℝ (dispV dx) p :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt.comp p hdx
/-- Extracting `dispW` preserves differentiability at a point. -/
theorem differentiableAt_dispW {dx : ℝ² → ℝ³} {p : ℝ²} (hdx : DifferentiableAt ℝ dx p) :
    DifferentiableAt ℝ (dispW dx) p :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt.comp p hdx
/-- Assembling `mkDisp u v w` preserves differentiability at a point. -/
theorem differentiableAt_mkDisp {u v w : ℝ² → ℝ} {p : ℝ²}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) (hw : DifferentiableAt ℝ w p) :
    DifferentiableAt ℝ (mkDisp u v w) p := by
  rw [mkDisp_eq_sum]; exact ((hu.smul_const _).add (hv.smul_const _)).add (hw.smul_const _)

/-- Extracting `dispU` preserves global differentiability. -/
theorem differentiable_dispU {dx : ℝ² → ℝ³} (hdx : Differentiable ℝ dx) :
    Differentiable ℝ (dispU dx) := fun p ↦ differentiableAt_dispU (hdx p)
/-- Extracting `dispV` preserves global differentiability. -/
theorem differentiable_dispV {dx : ℝ² → ℝ³} (hdx : Differentiable ℝ dx) :
    Differentiable ℝ (dispV dx) := fun p ↦ differentiableAt_dispV (hdx p)
/-- Extracting `dispW` preserves global differentiability. -/
theorem differentiable_dispW {dx : ℝ² → ℝ³} (hdx : Differentiable ℝ dx) :
    Differentiable ℝ (dispW dx) := fun p ↦ differentiableAt_dispW (hdx p)
/-- Assembling `mkDisp u v w` preserves global differentiability. -/
theorem differentiable_mkDisp {u v w : ℝ² → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (hw : Differentiable ℝ w) :
    Differentiable ℝ (mkDisp u v w) := fun p ↦ differentiableAt_mkDisp (hu p) (hv p) (hw p)

private lemma fderiv_coord_eq {dx : ℝ² → ℝ³} {p : ℝ²} (hdx : DifferentiableAt ℝ dx p)
    (k : Fin 3) (v : ℝ²) : fderiv ℝ dx p v k = fderiv ℝ (fun q ↦ dx q k) p v := by
  have hcomp : HasFDerivAt (fun q ↦ dx q k)
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ dx p)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp p hdx.hasFDerivAt
  rw [hcomp.fderiv]; rfl

/-- Coordinate expression for `ParametricSurface.paramTangent dx p 0` at a differentiable point. -/
theorem paramTangent_zero_eq_partials {dx : ℝ² → ℝ³} {p : ℝ²} (hdx : DifferentiableAt ℝ dx p) :
    ParametricSurface.paramTangent dx p 0 =
      WithLp.toLp 2 ![partialX (dispU dx) p, partialX (dispV dx) p, partialX (dispW dx) p] := by
  rw [ParametricSurface.paramTangent_def, partialX_def, partialX_def, partialX_def]
  ext k; fin_cases k <;> exact fderiv_coord_eq hdx _ (EuclideanSpace.single 0 1)

/-- Coordinate expression for `ParametricSurface.paramTangent dx p 1` at a differentiable point. -/
theorem paramTangent_one_eq_partials {dx : ℝ² → ℝ³} {p : ℝ²} (hdx : DifferentiableAt ℝ dx p) :
    ParametricSurface.paramTangent dx p 1 =
      WithLp.toLp 2 ![partialY (dispU dx) p, partialY (dispV dx) p, partialY (dispW dx) p] := by
  rw [ParametricSurface.paramTangent_def, partialY_def, partialY_def, partialY_def]
  ext k; fin_cases k <;> exact fderiv_coord_eq hdx _ (EuclideanSpace.single 1 1)

/-! ### Infinitesimal strains, isometric deflections, and swap symmetry -/

/-- Infinitesimal axial strain `ε₁₁ = ⟨∂_x x, ∂_x dx⟩` at `p`. -/
@[nolint defsWithUnderscore]
def infStrain11 (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  ⟪ParametricSurface.paramTangent (TauCeti.graphImmersion f) p 0,
    ParametricSurface.paramTangent dx p 0⟫_ℝ
/-- Infinitesimal axial strain `ε₂₂ = ⟨∂_y x, ∂_y dx⟩` at `p`. -/
@[nolint defsWithUnderscore]
def infStrain22 (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  ⟪ParametricSurface.paramTangent (TauCeti.graphImmersion f) p 1,
    ParametricSurface.paramTangent dx p 1⟫_ℝ
/-- Infinitesimal shear strain `ε₁₂ = (⟨∂_x x, ∂_y dx⟩ + ⟨∂_y x, ∂_x dx⟩) / 2` at `p`. -/
@[nolint defsWithUnderscore]
def infStrain12 (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  (⟪ParametricSurface.paramTangent (TauCeti.graphImmersion f) p 0,
      ParametricSurface.paramTangent dx p 1⟫_ℝ +
    ⟪ParametricSurface.paramTangent (TauCeti.graphImmersion f) p 1,
      ParametricSurface.paramTangent dx p 0⟫_ℝ) / 2
/-- Symmetric `2 × 2` infinitesimal strain tensor `ε(p)`. -/
@[nolint defsWithUnderscore]
def infStrainMatrix (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (p : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  symm2x2 (infStrain11 f dx p) (infStrain22 f dx p) (infStrain12 f dx p)

theorem infStrain11_def (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (p : ℝ²) :
    infStrain11 f dx p = ⟪ParametricSurface.paramTangent (TauCeti.graphImmersion f) p 0,
      ParametricSurface.paramTangent dx p 0⟫_ℝ := by rfl
theorem infStrain22_def (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (p : ℝ²) :
    infStrain22 f dx p = ⟪ParametricSurface.paramTangent (TauCeti.graphImmersion f) p 1,
      ParametricSurface.paramTangent dx p 1⟫_ℝ := by rfl
theorem infStrain12_def (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (p : ℝ²) :
    infStrain12 f dx p =
      (⟪ParametricSurface.paramTangent (TauCeti.graphImmersion f) p 0,
          ParametricSurface.paramTangent dx p 1⟫_ℝ +
        ⟪ParametricSurface.paramTangent (TauCeti.graphImmersion f) p 1,
          ParametricSurface.paramTangent dx p 0⟫_ℝ) / 2 := by rfl
theorem infStrainMatrix_def (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (p : ℝ²) :
    infStrainMatrix f dx p =
      symm2x2 (infStrain11 f dx p) (infStrain22 f dx p) (infStrain12 f dx p) := by rfl

/-- Symmetry of `infStrainMatrix f dx p`. -/
theorem infStrainMatrix_isSymm (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (p : ℝ²) :
    (infStrainMatrix f dx p).IsSymm := symm2x2_isSymm _ _ _

private lemma inner_three_eq (a b : ℝ³) :
    ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma inner_toLp_three (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(WithLp.toLp 2 ![a₀, a₁, a₂] : ℝ³), WithLp.toLp 2 ![b₀, b₁, b₂]⟫_ℝ =
      a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [inner_three_eq]; simp

/-- Coordinate formula `ε₁₁ = u_x + f_x w_x` at a differentiable point `p`. -/
theorem infStrain11_eq_partials {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} {p : ℝ²}
    (hf : DifferentiableAt ℝ f p) (hdx : DifferentiableAt ℝ dx p) :
    infStrain11 f dx p = partialX (dispU dx) p + partialX f p * partialX (dispW dx) p := by
  rw [infStrain11_def, paramTangent_graphImmersion_zero hf, paramTangent_zero_eq_partials hdx,
    inner_toLp_three]; ring
/-- Coordinate formula `ε₂₂ = v_y + f_y w_y` at a differentiable point `p`. -/
theorem infStrain22_eq_partials {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} {p : ℝ²}
    (hf : DifferentiableAt ℝ f p) (hdx : DifferentiableAt ℝ dx p) :
    infStrain22 f dx p = partialY (dispV dx) p + partialY f p * partialY (dispW dx) p := by
  rw [infStrain22_def, paramTangent_graphImmersion_one hf, paramTangent_one_eq_partials hdx,
    inner_toLp_three]; ring
/-- Coordinate formula `ε₁₂ = (u_y + v_x + f_x w_y + f_y w_x) / 2` at a differentiable
point `p`. -/
theorem infStrain12_eq_partials {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} {p : ℝ²}
    (hf : DifferentiableAt ℝ f p) (hdx : DifferentiableAt ℝ dx p) :
    infStrain12 f dx p =
      (partialY (dispU dx) p + partialX (dispV dx) p +
        partialX f p * partialY (dispW dx) p + partialY f p * partialX (dispW dx) p) / 2 := by
  rw [infStrain12_def, paramTangent_graphImmersion_zero hf, paramTangent_graphImmersion_one hf,
    paramTangent_zero_eq_partials hdx, paramTangent_one_eq_partials hdx,
    inner_toLp_three, inner_toLp_three]; ring

private lemma differentiableAt_graphImmersion {f : ℝ² → ℝ} {p : ℝ²}
    (hf : DifferentiableAt ℝ f p) : DifferentiableAt ℝ (TauCeti.graphImmersion f) p := by
  rw [show TauCeti.graphImmersion f =
      fun q ↦ horizontalIncl.toContinuousLinearMap q +
        f q • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) from
    funext (graphImmersion_eq_horizontalIncl_add f)]
  exact horizontalIncl.toContinuousLinearMap.differentiableAt.add (hf.smul_const _)

private lemma paramTangent_deflection_add {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} {p : ℝ²}
    (hf : DifferentiableAt ℝ f p) (hdx : DifferentiableAt ℝ dx p) (t : ℝ) (i : Fin 2) :
    ParametricSurface.paramTangent (fun q ↦ TauCeti.graphImmersion f q + t • dx q) p i =
      ParametricSurface.paramTangent (TauCeti.graphImmersion f) p i +
        t • ParametricSurface.paramTangent dx p i := by
  have hsum : HasFDerivAt (fun q ↦ TauCeti.graphImmersion f q + t • dx q)
      (fderiv ℝ (TauCeti.graphImmersion f) p + t • fderiv ℝ dx p) p :=
    (differentiableAt_graphImmersion hf).hasFDerivAt.add (hdx.hasFDerivAt.const_smul t)
  rw [ParametricSurface.paramTangent_def, ParametricSurface.paramTangent_def,
    ParametricSurface.paramTangent_def, hsum.fderiv]; rfl

/-- First-variation bridge: when `f` and `dx` are differentiable at `p`, the derivative at
`t = 0` of the first fundamental form of `q ↦ X_f(q) + t • dx(q)` is
`2 * infStrainMatrix f dx p`. -/
theorem hasDerivAt_firstFundForm_deflection {f : ℝ² → ℝ} {dx : ℝ² → ℝ³} {p : ℝ²}
    (hf : DifferentiableAt ℝ f p) (hdx : DifferentiableAt ℝ dx p) (i j : Fin 2) :
    HasDerivAt
      (fun t : ℝ ↦
        ParametricSurface.firstFundForm (fun q ↦ TauCeti.graphImmersion f q + t • dx q) p i j)
      (2 * infStrainMatrix f dx p i j) 0 := by
  set a := ParametricSurface.paramTangent (TauCeti.graphImmersion f) p i
  set b := ParametricSurface.paramTangent dx p i
  set c := ParametricSurface.paramTangent (TauCeti.graphImmersion f) p j
  set d := ParametricSurface.paramTangent dx p j
  have hcurve :
      (fun t : ℝ ↦
        ParametricSurface.firstFundForm (fun q ↦ TauCeti.graphImmersion f q + t • dx q) p i j) =
      fun t : ℝ ↦ ⟪a, c⟫_ℝ + t * (⟪a, d⟫_ℝ + ⟪b, c⟫_ℝ) + t ^ 2 * ⟪b, d⟫_ℝ := by
    funext t
    rw [ParametricSurface.firstFundForm_apply, paramTangent_deflection_add hf hdx t i,
      paramTangent_deflection_add hf hdx t j, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
    ring
  have hd : HasDerivAt (fun t : ℝ ↦ ⟪a, c⟫_ℝ + t * (⟪a, d⟫_ℝ + ⟪b, c⟫_ℝ) + t ^ 2 * ⟪b, d⟫_ℝ)
      (⟪a, d⟫_ℝ + ⟪b, c⟫_ℝ) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ ⟪a, c⟫_ℝ + t * (⟪a, d⟫_ℝ + ⟪b, c⟫_ℝ))
        (⟪a, d⟫_ℝ + ⟪b, c⟫_ℝ) 0 := by
      convert (((hasDerivAt_id' (0 : ℝ)).mul_const (⟪a, d⟫_ℝ + ⟪b, c⟫_ℝ)).const_add ⟪a, c⟫_ℝ)
        using 1; ring
    have hquad : HasDerivAt (fun t : ℝ ↦ t ^ 2 * ⟪b, d⟫_ℝ) 0 0 := by
      convert (hasDerivAt_pow 2 (0 : ℝ)).mul_const ⟪b, d⟫_ℝ using 1; norm_num
    convert hlin.add hquad using 1; ring
  have hval : ⟪a, d⟫_ℝ + ⟪b, c⟫_ℝ = 2 * infStrainMatrix f dx p i j := by
    fin_cases i <;> fin_cases j <;>
      simp only [a, b, c, d, infStrainMatrix_def, Fin.zero_eta, Fin.mk_one, symm2x2_zero_zero,
        symm2x2_zero_one, symm2x2_one_zero, symm2x2_one_one, infStrain11_def, infStrain22_def,
        infStrain12_def]
    · rw [real_inner_comm (ParametricSurface.paramTangent dx p 0)]; ring
    · rw [real_inner_comm (ParametricSurface.paramTangent dx p 0)]; ring
    · rw [real_inner_comm (ParametricSurface.paramTangent dx p 1)]; ring
    · rw [real_inner_comm (ParametricSurface.paramTangent dx p 1)]; ring
  rw [← hcurve, hval] at hd; exact hd

/-- A displacement field `dx : ℝ² → ℝ³` is an infinitesimal isometric deflection of `f` if
all three infinitesimal strain components `ε₁₁`, `ε₂₂`, `ε₁₂` vanish everywhere. -/
@[nolint defsWithUnderscore]
def IsIsometricDeflection (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) : Prop :=
  ∀ p : ℝ², infStrain11 f dx p = 0 ∧ infStrain22 f dx p = 0 ∧ infStrain12 f dx p = 0

@[simp] theorem isIsometricDeflection_iff (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) :
    IsIsometricDeflection f dx ↔
      ∀ p : ℝ², infStrain11 f dx p = 0 ∧ infStrain22 f dx p = 0 ∧ infStrain12 f dx p = 0 := by rfl

/-- Partial-derivative characterization of `IsIsometricDeflection` for globally differentiable
`f` and `dx`. -/
theorem isIsometricDeflection_iff_partials {f : ℝ² → ℝ} {dx : ℝ² → ℝ³}
    (hf : Differentiable ℝ f) (hdx : Differentiable ℝ dx) :
    IsIsometricDeflection f dx ↔
      ∀ p : ℝ²,
        partialX (dispU dx) p + partialX f p * partialX (dispW dx) p = 0 ∧
          partialY (dispV dx) p + partialY f p * partialY (dispW dx) p = 0 ∧
          partialY (dispU dx) p + partialX (dispV dx) p +
            partialX f p * partialY (dispW dx) p +
            partialY f p * partialX (dispW dx) p = 0 := by
  rw [isIsometricDeflection_iff]; refine forall_congr' fun p ↦ ?_
  rw [infStrain11_eq_partials (hf p) (hdx p), infStrain22_eq_partials (hf p) (hdx p),
    infStrain12_eq_partials (hf p) (hdx p)]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, ?_⟩ <;> linarith

/-- Negating an isometric deflection yields an isometric deflection. -/
theorem IsIsometricDeflection.neg {f : ℝ² → ℝ} {dx : ℝ² → ℝ³}
    (h : IsIsometricDeflection f dx) : IsIsometricDeflection f (-dx) := by
  intro p; obtain ⟨h1, h2, h3⟩ := h p
  have ht (i : Fin 2) :
      ParametricSurface.paramTangent (-dx) p i = -ParametricSurface.paramTangent dx p i := by
    simp only [ParametricSurface.paramTangent_def, fderiv_neg, neg_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [infStrain11_def, ht 0, inner_neg_right, ← infStrain11_def, h1, neg_zero]
  · rw [infStrain22_def, ht 1, inner_neg_right, ← infStrain22_def, h2, neg_zero]
  · rw [infStrain12_def, ht 0, ht 1, inner_neg_right, inner_neg_right]
    rw [infStrain12_def] at h3; linarith

/-- Scalar multiples of an isometric deflection remain isometric deflections. -/
theorem IsIsometricDeflection.smul {f : ℝ² → ℝ} (c : ℝ) {dx : ℝ² → ℝ³}
    (h : IsIsometricDeflection f dx) : IsIsometricDeflection f (c • dx) := by
  intro p; obtain ⟨h1, h2, h3⟩ := h p
  have ht (i : Fin 2) :
      ParametricSurface.paramTangent (c • dx) p i = c • ParametricSurface.paramTangent dx p i := by
    simp only [ParametricSurface.paramTangent_def, fderiv_const_smul_field, Pi.smul_apply,
      smul_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [infStrain11_def, ht 0, real_inner_smul_right, ← infStrain11_def, h1, mul_zero]
  · rw [infStrain22_def, ht 1, real_inner_smul_right, ← infStrain22_def, h2, mul_zero]
  · rw [infStrain12_def, ht 0, ht 1, real_inner_smul_right, real_inner_smul_right,
      show (c * _ + c * _) / 2 = c * infStrain12 f dx p from by rw [infStrain12_def]; ring,
      h3, mul_zero]

/-- Sum of two differentiable isometric deflections of `f`. -/
theorem IsIsometricDeflection.add {f : ℝ² → ℝ} {dx₁ dx₂ : ℝ² → ℝ³}
    (h1 : Differentiable ℝ dx₁) (h2 : Differentiable ℝ dx₂)
    (hi1 : IsIsometricDeflection f dx₁) (hi2 : IsIsometricDeflection f dx₂) :
    IsIsometricDeflection f (dx₁ + dx₂) := by
  intro p; obtain ⟨a1, a2, a3⟩ := hi1 p; obtain ⟨b1, b2, b3⟩ := hi2 p
  have ht (i : Fin 2) :
      ParametricSurface.paramTangent (dx₁ + dx₂) p i =
        ParametricSurface.paramTangent dx₁ p i + ParametricSurface.paramTangent dx₂ p i := by
    simp only [ParametricSurface.paramTangent_def]
    rw [show dx₁ + dx₂ = fun q ↦ dx₁ q + dx₂ q from rfl, fderiv_fun_add (h1 p) (h2 p), add_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [infStrain11_def, ht 0, inner_add_right, ← infStrain11_def, ← infStrain11_def, a1, b1,
      add_zero]
  · rw [infStrain22_def, ht 1, inner_add_right, ← infStrain22_def, ← infStrain22_def, a2, b2,
      add_zero]
  · rw [infStrain12_def, ht 0, ht 1, inner_add_right, inner_add_right,
      show (_ + _ + (_ + _)) / 2 = infStrain12 f dx₁ p + infStrain12 f dx₂ p from by
        rw [infStrain12_def, infStrain12_def]; ring,
      a3, b3, add_zero]

/-- Symmetry between height and vertical deflection: when `f` and `dx` are globally
differentiable, `(u, v, w)` is an isometric deflection of `f` if and only if `(u, v, f)` is an
isometric deflection of `w`. -/
theorem isIsometricDeflection_swap {f : ℝ² → ℝ} {dx : ℝ² → ℝ³}
    (hf : Differentiable ℝ f) (hdx : Differentiable ℝ dx) :
    IsIsometricDeflection f dx ↔
      IsIsometricDeflection (dispW dx) (mkDisp (dispU dx) (dispV dx) f) := by
  have hswap : Differentiable ℝ (mkDisp (dispU dx) (dispV dx) f) :=
    differentiable_mkDisp (differentiable_dispU hdx) (differentiable_dispV hdx) hf
  rw [isIsometricDeflection_iff_partials hf hdx,
    isIsometricDeflection_iff_partials (differentiable_dispW hdx) hswap]
  refine forall_congr' fun p ↦ ?_
  rw [show dispU (mkDisp (dispU dx) (dispV dx) f) = dispU dx from funext (dispU_mkDisp _ _ _),
    show dispV (mkDisp (dispU dx) (dispV dx) f) = dispV dx from funext (dispV_mkDisp _ _ _),
    show dispW (mkDisp (dispU dx) (dispV dx) f) = f from funext (dispW_mkDisp _ _ _)]
  constructor <;> rintro ⟨e1, e2, e3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-! ### Unit-cell vectors, effective strains, and effective membrane modes -/

/-- First unit-cell spanning vector `p₁ = x(L₁, 0) - x(0, 0)`. -/
@[nolint defsWithUnderscore]
def cellVec1 (f : ℝ² → ℝ) (L₁ : ℝ) : ℝ³ :=
  TauCeti.graphImmersion f (pt L₁ 0) - TauCeti.graphImmersion f 0
/-- Second unit-cell spanning vector `p₂ = x(0, L₂) - x(0, 0)`. -/
@[nolint defsWithUnderscore]
def cellVec2 (f : ℝ² → ℝ) (L₂ : ℝ) : ℝ³ :=
  TauCeti.graphImmersion f (pt 0 L₂) - TauCeti.graphImmersion f 0
/-- Deflection `ṗ₁ = dx(L₁, 0) - dx(0, 0)` of the first unit-cell spanning vector. -/
@[nolint defsWithUnderscore]
def deflectCellVec1 (dx : ℝ² → ℝ³) (L₁ : ℝ) : ℝ³ := dx (pt L₁ 0) - dx 0
/-- Deflection `ṗ₂ = dx(0, L₂) - dx(0, 0)` of the second unit-cell spanning vector. -/
@[nolint defsWithUnderscore]
def deflectCellVec2 (dx : ℝ² → ℝ³) (L₂ : ℝ) : ℝ³ := dx (pt 0 L₂) - dx 0
/-- Raw effective axial strain `⟨p₁, ṗ₁⟩`. -/
@[nolint defsWithUnderscore]
def rawEffectiveStrain11 (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (L₁ : ℝ) : ℝ :=
  ⟪cellVec1 f L₁, deflectCellVec1 dx L₁⟫_ℝ
/-- Raw effective axial strain `⟨p₂, ṗ₂⟩`. -/
@[nolint defsWithUnderscore]
def rawEffectiveStrain22 (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (L₂ : ℝ) : ℝ :=
  ⟪cellVec2 f L₂, deflectCellVec2 dx L₂⟫_ℝ
/-- Raw effective shear strain `(⟨p₁, ṗ₂⟩ + ⟨p₂, ṗ₁⟩) / 2`. -/
@[nolint defsWithUnderscore]
def rawEffectiveStrain12 (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (L₁ L₂ : ℝ) : ℝ :=
  (⟪cellVec1 f L₁, deflectCellVec2 dx L₂⟫_ℝ + ⟪cellVec2 f L₂, deflectCellVec1 dx L₁⟫_ℝ) / 2
/-- Symmetric `2 × 2` raw effective strain matrix on `[0, L₁] × [0, L₂]`. -/
@[nolint defsWithUnderscore]
def rawEffectiveStrainMatrix (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (L₁ L₂ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  symm2x2 (rawEffectiveStrain11 f dx L₁) (rawEffectiveStrain22 f dx L₂)
    (rawEffectiveStrain12 f dx L₁ L₂)
/-- Normalized effective axial strain `⟨p₁, ṗ₁⟩ / ‖p₁‖²`. -/
@[nolint defsWithUnderscore]
def effectiveStrain11 (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (L₁ : ℝ) : ℝ :=
  rawEffectiveStrain11 f dx L₁ / ‖cellVec1 f L₁‖ ^ 2
/-- Normalized effective axial strain `⟨p₂, ṗ₂⟩ / ‖p₂‖²`. -/
@[nolint defsWithUnderscore]
def effectiveStrain22 (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (L₂ : ℝ) : ℝ :=
  rawEffectiveStrain22 f dx L₂ / ‖cellVec2 f L₂‖ ^ 2
/-- Normalized effective shear strain `(⟨p₁, ṗ₂⟩ + ⟨p₂, ṗ₁⟩) / (2 ‖p₁‖ ‖p₂‖)`. -/
@[nolint defsWithUnderscore]
def effectiveStrain12 (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (L₁ L₂ : ℝ) : ℝ :=
  rawEffectiveStrain12 f dx L₁ L₂ / (‖cellVec1 f L₁‖ * ‖cellVec2 f L₂‖)
/-- Symmetric `2 × 2` normalized effective strain tensor `E` on `[0, L₁] × [0, L₂]`. -/
@[nolint defsWithUnderscore]
def effectiveStrainMatrix (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (L₁ L₂ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  symm2x2 (effectiveStrain11 f dx L₁) (effectiveStrain22 f dx L₂) (effectiveStrain12 f dx L₁ L₂)

theorem cellVec1_def (f : ℝ² → ℝ) (L₁ : ℝ) :
    cellVec1 f L₁ = TauCeti.graphImmersion f (pt L₁ 0) - TauCeti.graphImmersion f 0 := by rfl
theorem cellVec2_def (f : ℝ² → ℝ) (L₂ : ℝ) :
    cellVec2 f L₂ = TauCeti.graphImmersion f (pt 0 L₂) - TauCeti.graphImmersion f 0 := by rfl
theorem deflectCellVec1_def (dx : ℝ² → ℝ³) (L₁ : ℝ) :
    deflectCellVec1 dx L₁ = dx (pt L₁ 0) - dx 0 := by rfl
theorem deflectCellVec2_def (dx : ℝ² → ℝ³) (L₂ : ℝ) :
    deflectCellVec2 dx L₂ = dx (pt 0 L₂) - dx 0 := by rfl
theorem rawEffectiveStrain11_def (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (L₁ : ℝ) :
    rawEffectiveStrain11 f dx L₁ = ⟪cellVec1 f L₁, deflectCellVec1 dx L₁⟫_ℝ := by rfl
theorem rawEffectiveStrain22_def (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (L₂ : ℝ) :
    rawEffectiveStrain22 f dx L₂ = ⟪cellVec2 f L₂, deflectCellVec2 dx L₂⟫_ℝ := by rfl
theorem rawEffectiveStrain12_def (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (L₁ L₂ : ℝ) :
    rawEffectiveStrain12 f dx L₁ L₂ =
      (⟪cellVec1 f L₁, deflectCellVec2 dx L₂⟫_ℝ +
        ⟪cellVec2 f L₂, deflectCellVec1 dx L₁⟫_ℝ) / 2 := by rfl
theorem rawEffectiveStrainMatrix_def (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (L₁ L₂ : ℝ) :
    rawEffectiveStrainMatrix f dx L₁ L₂ =
      symm2x2 (rawEffectiveStrain11 f dx L₁) (rawEffectiveStrain22 f dx L₂)
        (rawEffectiveStrain12 f dx L₁ L₂) := by rfl
theorem effectiveStrain11_def (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (L₁ : ℝ) :
    effectiveStrain11 f dx L₁ = rawEffectiveStrain11 f dx L₁ / ‖cellVec1 f L₁‖ ^ 2 := by rfl
theorem effectiveStrain22_def (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (L₂ : ℝ) :
    effectiveStrain22 f dx L₂ = rawEffectiveStrain22 f dx L₂ / ‖cellVec2 f L₂‖ ^ 2 := by rfl
theorem effectiveStrain12_def (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (L₁ L₂ : ℝ) :
    effectiveStrain12 f dx L₁ L₂ =
      rawEffectiveStrain12 f dx L₁ L₂ / (‖cellVec1 f L₁‖ * ‖cellVec2 f L₂‖) := by rfl
theorem effectiveStrainMatrix_def (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (L₁ L₂ : ℝ) :
    effectiveStrainMatrix f dx L₁ L₂ =
      symm2x2 (effectiveStrain11 f dx L₁) (effectiveStrain22 f dx L₂)
        (effectiveStrain12 f dx L₁ L₂) := by rfl

/-- Symmetry of `effectiveStrainMatrix f dx L₁ L₂`. -/
theorem effectiveStrainMatrix_isSymm (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (L₁ L₂ : ℝ) :
    (effectiveStrainMatrix f dx L₁ L₂).IsSymm := symm2x2_isSymm _ _ _
/-- Symmetry of `rawEffectiveStrainMatrix f dx L₁ L₂`. -/
theorem rawEffectiveStrainMatrix_isSymm (f : ℝ² → ℝ) (dx : ℝ² → ℝ³) (L₁ L₂ : ℝ) :
    (rawEffectiveStrainMatrix f dx L₁ L₂).IsSymm := symm2x2_isSymm _ _ _

/-- Under double periodicity of `f`, `cellVec1 f L₁ = (L₁, 0, 0)`. -/
theorem cellVec1_eq {f : ℝ² → ℝ} {L₁ L₂ : ℝ} (hf : IsDoublyPeriodic L₁ L₂ f) :
    cellVec1 f L₁ = WithLp.toLp 2 ![L₁, 0, 0] := by
  have hpt : pt L₁ 0 = 0 + L₁ • e0 := by rw [← pt_zero_zero, pt_add_smul_e0, zero_add]
  rw [cellVec1_def, hpt, graphImmersion_shift_x hf 0, add_sub_cancel_left]
/-- Under double periodicity of `f`, `cellVec2 f L₂ = (0, L₂, 0)`. -/
theorem cellVec2_eq {f : ℝ² → ℝ} {L₁ L₂ : ℝ} (hf : IsDoublyPeriodic L₁ L₂ f) :
    cellVec2 f L₂ = WithLp.toLp 2 ![0, L₂, 0] := by
  have hpt : pt 0 L₂ = 0 + L₂ • e1 := by rw [← pt_zero_zero, pt_add_smul_e1, zero_add]
  rw [cellVec2_def, hpt, graphImmersion_shift_y hf 0, add_sub_cancel_left]
/-- Under double periodicity of `f` and `0 < L₁`, `‖cellVec1 f L₁‖ = L₁`. -/
theorem norm_cellVec1 {f : ℝ² → ℝ} {L₁ L₂ : ℝ} (hf : IsDoublyPeriodic L₁ L₂ f) (hL₁ : 0 < L₁) :
    ‖cellVec1 f L₁‖ = L₁ := by
  rw [cellVec1_eq hf]; refine (sq_eq_sq₀ (norm_nonneg _) hL₁.le).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp
/-- Under double periodicity of `f` and `0 < L₂`, `‖cellVec2 f L₂‖ = L₂`. -/
theorem norm_cellVec2 {f : ℝ² → ℝ} {L₁ L₂ : ℝ} (hf : IsDoublyPeriodic L₁ L₂ f) (hL₂ : 0 < L₂) :
    ‖cellVec2 f L₂‖ = L₂ := by
  rw [cellVec2_eq hf]; refine (sq_eq_sq₀ (norm_nonneg _) hL₂.le).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp

private lemma deflectCellVec1_eq (dx : ℝ² → ℝ³) (L₁ : ℝ) :
    deflectCellVec1 dx L₁ = WithLp.toLp 2
      ![dispU dx (pt L₁ 0) - dispU dx 0, dispV dx (pt L₁ 0) - dispV dx 0,
        dispW dx (pt L₁ 0) - dispW dx 0] := by
  rw [deflectCellVec1_def]; ext k; fin_cases k <;> rfl
private lemma deflectCellVec2_eq (dx : ℝ² → ℝ³) (L₂ : ℝ) :
    deflectCellVec2 dx L₂ = WithLp.toLp 2
      ![dispU dx (pt 0 L₂) - dispU dx 0, dispV dx (pt 0 L₂) - dispV dx 0,
        dispW dx (pt 0 L₂) - dispW dx 0] := by
  rw [deflectCellVec2_def]; ext k; fin_cases k <;> rfl

/-- Coordinate formula for `rawEffectiveStrain11` under double periodicity of `f`. -/
theorem rawEffectiveStrain11_eq {f : ℝ² → ℝ} {L₁ L₂ : ℝ} (hf : IsDoublyPeriodic L₁ L₂ f)
    (dx : ℝ² → ℝ³) : rawEffectiveStrain11 f dx L₁ = L₁ * (dispU dx (pt L₁ 0) - dispU dx 0) := by
  rw [rawEffectiveStrain11_def, cellVec1_eq hf, deflectCellVec1_eq, inner_toLp_three]; ring
/-- Coordinate formula for `rawEffectiveStrain22` under double periodicity of `f`. -/
theorem rawEffectiveStrain22_eq {f : ℝ² → ℝ} {L₁ L₂ : ℝ} (hf : IsDoublyPeriodic L₁ L₂ f)
    (dx : ℝ² → ℝ³) : rawEffectiveStrain22 f dx L₂ = L₂ * (dispV dx (pt 0 L₂) - dispV dx 0) := by
  rw [rawEffectiveStrain22_def, cellVec2_eq hf, deflectCellVec2_eq, inner_toLp_three]; ring
/-- Coordinate formula for `rawEffectiveStrain12` under double periodicity of `f`. -/
theorem rawEffectiveStrain12_eq {f : ℝ² → ℝ} {L₁ L₂ : ℝ} (hf : IsDoublyPeriodic L₁ L₂ f)
    (dx : ℝ² → ℝ³) :
    rawEffectiveStrain12 f dx L₁ L₂ =
      (L₁ * (dispU dx (pt 0 L₂) - dispU dx 0) + L₂ * (dispV dx (pt L₁ 0) - dispV dx 0)) / 2 := by
  rw [rawEffectiveStrain12_def, cellVec1_eq hf, cellVec2_eq hf, deflectCellVec1_eq,
    deflectCellVec2_eq, inner_toLp_three, inner_toLp_three]; ring
/-- Coordinate formula for `effectiveStrain11` under double periodicity and `0 < L₁`. -/
theorem effectiveStrain11_eq {f : ℝ² → ℝ} {L₁ L₂ : ℝ} (hf : IsDoublyPeriodic L₁ L₂ f)
    (hL₁ : 0 < L₁) (dx : ℝ² → ℝ³) :
    effectiveStrain11 f dx L₁ = (dispU dx (pt L₁ 0) - dispU dx 0) / L₁ := by
  rw [effectiveStrain11_def, rawEffectiveStrain11_eq hf, norm_cellVec1 hf hL₁]; field_simp [hL₁.ne']
/-- Coordinate formula for `effectiveStrain22` under double periodicity and `0 < L₂`. -/
theorem effectiveStrain22_eq {f : ℝ² → ℝ} {L₁ L₂ : ℝ} (hf : IsDoublyPeriodic L₁ L₂ f)
    (hL₂ : 0 < L₂) (dx : ℝ² → ℝ³) :
    effectiveStrain22 f dx L₂ = (dispV dx (pt 0 L₂) - dispV dx 0) / L₂ := by
  rw [effectiveStrain22_def, rawEffectiveStrain22_eq hf, norm_cellVec2 hf hL₂]; field_simp [hL₂.ne']
/-- Coordinate formula for `effectiveStrain12` under double periodicity and `0 < L₁, 0 < L₂`. -/
theorem effectiveStrain12_eq {f : ℝ² → ℝ} {L₁ L₂ : ℝ} (hf : IsDoublyPeriodic L₁ L₂ f)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (dx : ℝ² → ℝ³) :
    effectiveStrain12 f dx L₁ L₂ =
      ((dispU dx (pt 0 L₂) - dispU dx 0) / L₂ +
        (dispV dx (pt L₁ 0) - dispV dx 0) / L₁) / 2 := by
  rw [effectiveStrain12_def, rawEffectiveStrain12_eq hf, norm_cellVec1 hf hL₁,
    norm_cellVec2 hf hL₂]; field_simp [hL₁.ne', hL₂.ne']
/-- Scaling identity `rawEffectiveStrain11 = L₁ ^ 2 * effectiveStrain11` under double periodicity
and `0 < L₁`. -/
theorem rawEffectiveStrain11_eq_mul {f : ℝ² → ℝ} {L₁ L₂ : ℝ}
    (hf : IsDoublyPeriodic L₁ L₂ f) (hL₁ : 0 < L₁) (dx : ℝ² → ℝ³) :
    rawEffectiveStrain11 f dx L₁ = L₁ ^ 2 * effectiveStrain11 f dx L₁ := by
  rw [effectiveStrain11_def, norm_cellVec1 hf hL₁]; field_simp [hL₁.ne']
/-- Scaling identity `rawEffectiveStrain22 = L₂ ^ 2 * effectiveStrain22` under double periodicity
and `0 < L₂`. -/
theorem rawEffectiveStrain22_eq_mul {f : ℝ² → ℝ} {L₁ L₂ : ℝ}
    (hf : IsDoublyPeriodic L₁ L₂ f) (hL₂ : 0 < L₂) (dx : ℝ² → ℝ³) :
    rawEffectiveStrain22 f dx L₂ = L₂ ^ 2 * effectiveStrain22 f dx L₂ := by
  rw [effectiveStrain22_def, norm_cellVec2 hf hL₂]; field_simp [hL₂.ne']
/-- Scaling identity `rawEffectiveStrain12 = (L₁ * L₂) * effectiveStrain12` under double
periodicity and `0 < L₁, 0 < L₂`. -/
theorem rawEffectiveStrain12_eq_mul {f : ℝ² → ℝ} {L₁ L₂ : ℝ}
    (hf : IsDoublyPeriodic L₁ L₂ f) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (dx : ℝ² → ℝ³) :
    rawEffectiveStrain12 f dx L₁ L₂ = (L₁ * L₂) * effectiveStrain12 f dx L₁ L₂ := by
  rw [effectiveStrain12_def, norm_cellVec1 hf hL₁, norm_cellVec2 hf hL₂]
  field_simp [hL₁.ne', hL₂.ne']

/-- Nonvanishing of normalized effective strains is equivalent to nonvanishing of raw effective
strains when `f` is doubly periodic with positive periods `L₁, L₂`. -/
theorem effectiveStrain_ne_zero_iff_raw {f : ℝ² → ℝ} {L₁ L₂ : ℝ}
    (hf : IsDoublyPeriodic L₁ L₂ f) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (dx : ℝ² → ℝ³) :
    (effectiveStrain11 f dx L₁ ≠ 0 ∨ effectiveStrain22 f dx L₂ ≠ 0 ∨
        effectiveStrain12 f dx L₁ L₂ ≠ 0) ↔
      (rawEffectiveStrain11 f dx L₁ ≠ 0 ∨ rawEffectiveStrain22 f dx L₂ ≠ 0 ∨
        rawEffectiveStrain12 f dx L₁ L₂ ≠ 0) := by
  have h1 : effectiveStrain11 f dx L₁ = 0 ↔ rawEffectiveStrain11 f dx L₁ = 0 := by
    rw [rawEffectiveStrain11_eq_mul hf hL₁, mul_eq_zero, or_iff_right (pow_ne_zero 2 hL₁.ne')]
  have h2 : effectiveStrain22 f dx L₂ = 0 ↔ rawEffectiveStrain22 f dx L₂ = 0 := by
    rw [rawEffectiveStrain22_eq_mul hf hL₂, mul_eq_zero, or_iff_right (pow_ne_zero 2 hL₂.ne')]
  have h12 : effectiveStrain12 f dx L₁ L₂ = 0 ↔ rawEffectiveStrain12 f dx L₁ L₂ = 0 := by
    rw [rawEffectiveStrain12_eq_mul hf hL₁ hL₂, mul_eq_zero,
      or_iff_right (mul_ne_zero hL₁.ne' hL₂.ne')]
  simp only [ne_eq, h1, h2, h12]

/-- A displacement field `dx : ℝ² → ℝ³` is an effective membrane mode of `(f, L₁, L₂)` if it is
an infinitesimal isometric deflection of `f`, `dispW dx` is `(L₁, L₂)`-doubly periodic, and its
normalized effective strain components are not all zero. -/
@[nolint defsWithUnderscore]
def IsEffectiveMembraneMode (f : ℝ² → ℝ) (L₁ L₂ : ℝ) (dx : ℝ² → ℝ³) : Prop :=
  IsIsometricDeflection f dx ∧ IsDoublyPeriodic L₁ L₂ (dispW dx) ∧
    (effectiveStrain11 f dx L₁ ≠ 0 ∨ effectiveStrain22 f dx L₂ ≠ 0 ∨
      effectiveStrain12 f dx L₁ L₂ ≠ 0)

@[simp] theorem isEffectiveMembraneMode_iff (f : ℝ² → ℝ) (L₁ L₂ : ℝ) (dx : ℝ² → ℝ³) :
    IsEffectiveMembraneMode f L₁ L₂ dx ↔
      IsIsometricDeflection f dx ∧ IsDoublyPeriodic L₁ L₂ (dispW dx) ∧
        (effectiveStrain11 f dx L₁ ≠ 0 ∨ effectiveStrain22 f dx L₂ ≠ 0 ∨
          effectiveStrain12 f dx L₁ L₂ ≠ 0) := by rfl

/-- Equivalence between `IsEffectiveMembraneMode` and the raw effective-strain formulation under
double periodicity of `f` with positive periods `L₁, L₂`. -/
theorem isEffectiveMembraneMode_iff_raw {f : ℝ² → ℝ} {L₁ L₂ : ℝ}
    (hf : IsDoublyPeriodic L₁ L₂ f) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (dx : ℝ² → ℝ³) :
    IsEffectiveMembraneMode f L₁ L₂ dx ↔
      IsIsometricDeflection f dx ∧ IsDoublyPeriodic L₁ L₂ (dispW dx) ∧
        (rawEffectiveStrain11 f dx L₁ ≠ 0 ∨ rawEffectiveStrain22 f dx L₂ ≠ 0 ∨
          rawEffectiveStrain12 f dx L₁ L₂ ≠ 0) := by
  rw [isEffectiveMembraneMode_iff, effectiveStrain_ne_zero_iff_raw hf hL₁ hL₂]

/-! ### Quadratic displacements, effective curvatures, and effective flexure modes -/

/-- Homogeneous quadratic vertical displacement `χ₁₁ x² / 2 + χ₂₂ y² / 2 + χ₁₂ x y` on `ℝ²`. -/
@[nolint defsWithUnderscore]
def quadraticDisplacement (χ₁₁ χ₂₂ χ₁₂ : ℝ) (p : ℝ²) : ℝ :=
  χ₁₁ * p 0 ^ 2 / 2 + χ₂₂ * p 1 ^ 2 / 2 + χ₁₂ * p 0 * p 1
/-- Symmetric `2 × 2` effective curvature matrix `χ`. -/
@[nolint defsWithUnderscore]
def curvatureMatrix (χ₁₁ χ₂₂ χ₁₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := symm2x2 χ₁₁ χ₂₂ χ₁₂

theorem quadraticDisplacement_def (χ₁₁ χ₂₂ χ₁₂ : ℝ) (p : ℝ²) :
    quadraticDisplacement χ₁₁ χ₂₂ χ₁₂ p =
      χ₁₁ * p 0 ^ 2 / 2 + χ₂₂ * p 1 ^ 2 / 2 + χ₁₂ * p 0 * p 1 := by rfl
theorem curvatureMatrix_def (χ₁₁ χ₂₂ χ₁₂ : ℝ) :
    curvatureMatrix χ₁₁ χ₂₂ χ₁₂ = symm2x2 χ₁₁ χ₂₂ χ₁₂ := by rfl

/-- Symmetry of `curvatureMatrix χ₁₁ χ₂₂ χ₁₂`. -/
theorem curvatureMatrix_isSymm (χ₁₁ χ₂₂ χ₁₂ : ℝ) :
    (curvatureMatrix χ₁₁ χ₂₂ χ₁₂).IsSymm := symm2x2_isSymm _ _ _

@[simp] theorem quadraticDisplacement_zero (p : ℝ²) :
    quadraticDisplacement 0 0 0 p = 0 := by rw [quadraticDisplacement_def]; ring

/-- `quadraticDisplacement χ₁₁ χ₂₂ χ₁₂` is `C^k` smooth on `ℝ²` for every `k`. -/
theorem contDiff_quadraticDisplacement {k : WithTop ℕ∞} (χ₁₁ χ₂₂ χ₁₂ : ℝ) :
    ContDiff ℝ k (quadraticDisplacement χ₁₁ χ₂₂ χ₁₂) := by
  have hx : ContDiff ℝ k (fun p : ℝ² ↦ p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hy : ContDiff ℝ k (fun p : ℝ² ↦ p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  rw [show quadraticDisplacement χ₁₁ χ₂₂ χ₁₂ =
      fun p : ℝ² ↦ χ₁₁ * p 0 ^ 2 / 2 + χ₂₂ * p 1 ^ 2 / 2 + χ₁₂ * p 0 * p 1 from
    funext (quadraticDisplacement_def χ₁₁ χ₂₂ χ₁₂)]
  exact (((contDiff_const.mul (hx.pow 2)).div_const 2).add
    ((contDiff_const.mul (hy.pow 2)).div_const 2)).add ((contDiff_const.mul hx).mul hy)

/-- First `x`-partial derivative of `quadraticDisplacement`. -/
theorem partialX_quadraticDisplacement (χ₁₁ χ₂₂ χ₁₂ : ℝ) (p : ℝ²) :
    partialX (quadraticDisplacement χ₁₁ χ₂₂ χ₁₂) p = χ₁₁ * p 0 + χ₁₂ * p 1 := by
  refine partialX_eq_of_hasDerivAt
    ((contDiff_quadraticDisplacement (k := 1) χ₁₁ χ₂₂ χ₁₂).differentiable one_ne_zero p) ?_
  rw [show (fun t : ℝ ↦ quadraticDisplacement χ₁₁ χ₂₂ χ₁₂ (WithLp.toLp 2 ![t, p 1])) =
      fun t : ℝ ↦ χ₁₁ * t ^ 2 / 2 + χ₂₂ * p 1 ^ 2 / 2 + χ₁₂ * t * p 1 from
    funext fun t ↦ by rw [quadraticDisplacement_def]; simp]
  have h1 : HasDerivAt (fun t : ℝ ↦ χ₁₁ * t ^ 2 / 2) (χ₁₁ * p 0) (p 0) := by
    convert ((hasDerivAt_pow 2 (p 0)).const_mul χ₁₁).div_const 2 using 1; ring
  have h2 : HasDerivAt (fun t : ℝ ↦ χ₁₂ * t * p 1) (χ₁₂ * p 1) (p 0) := by
    convert ((hasDerivAt_id' (p 0)).const_mul χ₁₂).mul_const (p 1) using 1; ring
  simpa only [add_zero] using (h1.add_const (χ₂₂ * p 1 ^ 2 / 2)).fun_add h2

/-- First `y`-partial derivative of `quadraticDisplacement`. -/
theorem partialY_quadraticDisplacement (χ₁₁ χ₂₂ χ₁₂ : ℝ) (p : ℝ²) :
    partialY (quadraticDisplacement χ₁₁ χ₂₂ χ₁₂) p = χ₂₂ * p 1 + χ₁₂ * p 0 := by
  refine partialY_eq_of_hasDerivAt
    ((contDiff_quadraticDisplacement (k := 1) χ₁₁ χ₂₂ χ₁₂).differentiable one_ne_zero p) ?_
  rw [show (fun t : ℝ ↦ quadraticDisplacement χ₁₁ χ₂₂ χ₁₂ (WithLp.toLp 2 ![p 0, t])) =
      fun t : ℝ ↦ χ₁₁ * p 0 ^ 2 / 2 + χ₂₂ * t ^ 2 / 2 + χ₁₂ * p 0 * t from
    funext fun t ↦ by rw [quadraticDisplacement_def]; simp]
  have h1 : HasDerivAt (fun t : ℝ ↦ χ₂₂ * t ^ 2 / 2) (χ₂₂ * p 1) (p 1) := by
    convert ((hasDerivAt_pow 2 (p 1)).const_mul χ₂₂).div_const 2 using 1; ring
  have h2 : HasDerivAt (fun t : ℝ ↦ χ₁₂ * p 0 * t) (χ₁₂ * p 0) (p 1) := by
    simpa only [mul_one] using (hasDerivAt_id' (p 1)).const_mul (χ₁₂ * p 0)
  simpa only [zero_add] using (h1.const_add (χ₁₁ * p 0 ^ 2 / 2)).fun_add h2

/-- Pure second `x`-partial derivative of `quadraticDisplacement` equals `χ₁₁`. -/
theorem partialXX_quadraticDisplacement (χ₁₁ χ₂₂ χ₁₂ : ℝ) (p : ℝ²) :
    partialXX (quadraticDisplacement χ₁₁ χ₂₂ χ₁₂) p = χ₁₁ := by
  rw [partialXX_def, show partialX (quadraticDisplacement χ₁₁ χ₂₂ χ₁₂) =
      fun y : ℝ² ↦ χ₁₁ * y 0 + χ₁₂ * y 1 + 0 from
    funext fun y ↦ by rw [partialX_quadraticDisplacement]; ring, partialX_affine]
/-- Mixed second partial derivative of `quadraticDisplacement` equals `χ₁₂`. -/
theorem partialXY_quadraticDisplacement (χ₁₁ χ₂₂ χ₁₂ : ℝ) (p : ℝ²) :
    partialXY (quadraticDisplacement χ₁₁ χ₂₂ χ₁₂) p = χ₁₂ := by
  rw [partialXY_def, show partialX (quadraticDisplacement χ₁₁ χ₂₂ χ₁₂) =
      fun y : ℝ² ↦ χ₁₁ * y 0 + χ₁₂ * y 1 + 0 from
    funext fun y ↦ by rw [partialX_quadraticDisplacement]; ring, partialY_affine]
/-- Pure second `y`-partial derivative of `quadraticDisplacement` equals `χ₂₂`. -/
theorem partialYY_quadraticDisplacement (χ₁₁ χ₂₂ χ₁₂ : ℝ) (p : ℝ²) :
    partialYY (quadraticDisplacement χ₁₁ χ₂₂ χ₁₂) p = χ₂₂ := by
  rw [partialYY_def, show partialY (quadraticDisplacement χ₁₁ χ₂₂ χ₁₂) =
      fun y : ℝ² ↦ χ₁₂ * y 0 + χ₂₂ * y 1 + 0 from
    funext fun y ↦ by rw [partialY_quadraticDisplacement]; ring, partialY_affine]

/-- A displacement field `dx : ℝ² → ℝ³` has effective curvatures `(χ₁₁, χ₂₂, χ₁₂)` on
`[0, L₁] × [0, L₂]` if `dispW dx - quadraticDisplacement χ₁₁ χ₂₂ χ₁₂` is `(L₁, L₂)`-doubly
periodic. -/
@[nolint defsWithUnderscore]
def HasEffectiveCurvature (L₁ L₂ : ℝ) (dx : ℝ² → ℝ³) (χ₁₁ χ₂₂ χ₁₂ : ℝ) : Prop :=
  IsDoublyPeriodic L₁ L₂ (fun p ↦ dispW dx p - quadraticDisplacement χ₁₁ χ₂₂ χ₁₂ p)

@[simp] theorem hasEffectiveCurvature_iff (L₁ L₂ : ℝ) (dx : ℝ² → ℝ³) (χ₁₁ χ₂₂ χ₁₂ : ℝ) :
    HasEffectiveCurvature L₁ L₂ dx χ₁₁ χ₂₂ χ₁₂ ↔
      IsDoublyPeriodic L₁ L₂ (fun p ↦ dispW dx p - quadraticDisplacement χ₁₁ χ₂₂ χ₁₂ p) := by rfl

/-- Uniqueness of effective curvatures for positive periods `L₁, L₂`. -/
theorem HasEffectiveCurvature.unique {L₁ L₂ : ℝ} {dx : ℝ² → ℝ³}
    {χ₁₁ χ₂₂ χ₁₂ χ₁₁' χ₂₂' χ₁₂' : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (h1 : HasEffectiveCurvature L₁ L₂ dx χ₁₁ χ₂₂ χ₁₂)
    (h2 : HasEffectiveCurvature L₁ L₂ dx χ₁₁' χ₂₂' χ₁₂') :
    χ₁₁ = χ₁₁' ∧ χ₂₂ = χ₂₂' ∧ χ₁₂ = χ₁₂' := by
  have hq : IsDoublyPeriodic L₁ L₂
      (quadraticDisplacement (χ₁₁ - χ₁₁') (χ₂₂ - χ₂₂') (χ₁₂ - χ₁₂')) := by
    convert h2.sub h1 using 1
    funext p; rw [quadraticDisplacement_def, quadraticDisplacement_def, quadraticDisplacement_def]
    ring
  have h11 : χ₁₁ = χ₁₁' := by
    have h := hq.shift_x_pt 0 0
    rw [zero_add, quadraticDisplacement_def, quadraticDisplacement_def] at h
    simp only [pt_apply_zero, pt_apply_one] at h; norm_num at h
    exact sub_eq_zero.mp (h.resolve_right hL₁.ne')
  have h12 : χ₁₂ = χ₁₂' := by
    have h := hq.shift_x_pt 0 1
    rw [zero_add, quadraticDisplacement_def, quadraticDisplacement_def, h11, sub_self] at h
    simp only [pt_apply_zero, pt_apply_one] at h; norm_num at h
    exact sub_eq_zero.mp (h.resolve_right hL₁.ne')
  have h22 : χ₂₂ = χ₂₂' := by
    have h := hq.shift_y_pt 0 0
    rw [zero_add, quadraticDisplacement_def, quadraticDisplacement_def] at h
    simp only [pt_apply_zero, pt_apply_one] at h; norm_num at h
    exact sub_eq_zero.mp (h.resolve_right hL₂.ne')
  exact ⟨h11, h22, h12⟩

/-- Zero effective curvature holds if and only if `dispW dx` is doubly periodic. -/
theorem hasEffectiveCurvature_zero_iff (L₁ L₂ : ℝ) (dx : ℝ² → ℝ³) :
    HasEffectiveCurvature L₁ L₂ dx 0 0 0 ↔ IsDoublyPeriodic L₁ L₂ (dispW dx) := by
  rw [hasEffectiveCurvature_iff]; simp only [quadraticDisplacement_zero, sub_zero]

/-- A displacement field `dx : ℝ² → ℝ³` is an effective flexure mode of `(f, L₁, L₂)` with
effective curvatures `(χ₁₁, χ₂₂, χ₁₂)` if it is an infinitesimal isometric deflection of `f`,
has effective curvatures `(χ₁₁, χ₂₂, χ₁₂)` on `[0, L₁] × [0, L₂]`, and the curvature triple
is nonzero. -/
@[nolint defsWithUnderscore]
def IsEffectiveFlexureMode (f : ℝ² → ℝ) (L₁ L₂ : ℝ) (dx : ℝ² → ℝ³)
    (χ₁₁ χ₂₂ χ₁₂ : ℝ) : Prop :=
  IsIsometricDeflection f dx ∧ HasEffectiveCurvature L₁ L₂ dx χ₁₁ χ₂₂ χ₁₂ ∧
    (χ₁₁ ≠ 0 ∨ χ₂₂ ≠ 0 ∨ χ₁₂ ≠ 0)

@[simp] theorem isEffectiveFlexureMode_iff (f : ℝ² → ℝ) (L₁ L₂ : ℝ) (dx : ℝ² → ℝ³)
    (χ₁₁ χ₂₂ χ₁₂ : ℝ) :
    IsEffectiveFlexureMode f L₁ L₂ dx χ₁₁ χ₂₂ χ₁₂ ↔
      IsIsometricDeflection f dx ∧ HasEffectiveCurvature L₁ L₂ dx χ₁₁ χ₂₂ χ₁₂ ∧
        (χ₁₁ ≠ 0 ∨ χ₂₂ ≠ 0 ∨ χ₁₂ ≠ 0) := by rfl

end

end Papers.arxiv_2511_00223
