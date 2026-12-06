module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Gaeta, Sebastian Walcher, "On
   gauge transforms of autonomous ordinary differential equations", arXiv:2506.07189,
   https://arxiv.org/abs/2506.07189, DOI: https://doi.org/10.1007/s12346-025-01416-6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.ODE.ParametricLinear
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Gauge Transforms of Autonomous Ordinary Differential Equations: Foundations and Rotating Frames

This module formalizes Sections 1 and 2 of Giuseppe Gaeta and Sebastian Walcher,
*On gauge transforms of autonomous ordinary differential equations* (`arXiv:2506.07189`),
developing the foundational calculus of linear time-dependent gauge transformations of
autonomous first-order systems, the bridge between matrix-valued curves with pointwise unit values
and curves in `Matrix.GeneralLinearGroup`, the bidirectional solution correspondence between an
autonomous ODE and its gauge transform, the first-order jet reduction of second-order mechanical
equations, and the three-dimensional and planar rotating-frame examples.

## Main declarations

* `gaugeTransform`, `gaugeTransformGL`: the nonautonomous vector field
  `f*(t, y) = (A'(t) A(t)⁻¹) y + A(t) f(A(t)⁻¹ y)` associated to a matrix curve `A` and an
  autonomous vector field `f`, together with its `GL(ι, ℝ)` formulation.
* `IsGaugeCurve`, `IsGaugeTransform`, `IsLocalGaugeTransformAtZero`: predicates
  characterizing differentiable `GL(ι, ℝ)` gauge curves, global gauge transforms, and local
  real-analytic gauge transforms near the origin, with `isGaugeTransform_iff_exists_gl`.
* `hasDerivAt_matrix_inv`, `deriv_matrix_inv`, `hasDerivAt_mulVec_gaugeTransform`,
  `hasDerivAt_inv_mulVec_autonomous`, `hasDerivAt_mulVec_gaugeTransform_iff`,
  `forall_mem_hasDerivAt_gaugeTransform_iff`: matrix-inverse derivative identity and
  bidirectional correspondence between trajectories of `x' = f(x)` and `y' = f*(t, y)`.
* `secondOrderField`, `secondOrderGaugeMatrix`,
  `isUnit_secondOrderGaugeMatrix`, `isGaugeCurve_secondOrderGaugeMatrix`,
  `hasDerivAt_jet_secondOrderGaugeMatrix`: first-order phase-space lift of `x'' = h(x, x')`
  and block gauge matrix `[[A(t), 0], [A'(t), A(t)]]` transporting second-order solutions.
* `axialVector`, `mulVec_eq_crossProduct_axialVector`,
  `transpose_deriv_mul_transpose_eq_neg`, `deriv_rotatingFrame_eq_add_crossProduct`:
  three-dimensional rotating reference frame identity `d_F v / dt = d_M v / dt + Ω × v`.
* `planarRotation`, `deriv_planarRotation_mul_inv`,
  `norm_euclidean_planarRotation_mulVec`, `gaugeTransform_planarRotation_linear`,
  `gaugeTransform_planarRotation_sub_norm_sq_smul`: planar time-dependent rotations, linear
  gauge transformation, and Euclidean `L²` rotational invariance of the cubic nonlinearity
  `-|x|² x`.
* `planarQuadField`, `planarQuadDisplayedPsi`,
  `planarRotation_mulVec_planarQuadField_inv_mulVec`,
  `gaugeTransform_planarRotation_add_planarQuadField`,
  `planarRotation_planarQuadField_ne_planarQuadDisplayedPsi`,
  `gaugeTransform_planarRotation_id_planarQuadField_ne_displayed`: exact gauge transform of
  the non-invariant planar quadratic field `Φ(x₁, x₂) = (x₁ x₂, x₂²)` and counterexample to the
  displayed expression for `Ψ(w)` in Example 1.

## Source correspondence

* Section 1, `\eqref{odeauto}`, Definition 1 (`\label{defgt}`, `\eqref{weirdgt}`):
  `gaugeTransform`, `gaugeTransformGL`, `IsGaugeCurve`, `IsGaugeTransform`,
  `IsLocalGaugeTransformAtZero`, `isGaugeTransform_iff_exists_gl`.
* Section 1, Remark 1 (`\label{correm}`): `hasDerivAt_mulVec`, `hasDerivAt_matrix_inv`,
  `deriv_matrix_inv`, `inv_mulVec_mulVec_mem_iff`, `hasDerivAt_mulVec_of_hasDerivAt`,
  `hasDerivAt_mulVec_gaugeTransform`, `hasDerivAt_inv_mulVec_autonomous`,
  `hasDerivAt_mulVec_gaugeTransform_iff`, `forall_mem_hasDerivAt_gaugeTransform_iff`.
* Section 1, Remark 2 (`\label{secordrem}`): `secondOrderField`,
  `secondOrderGaugeMatrix`, `hasDerivAt_sumElim_secondOrderField_iff`,
  `sumElim_mulVec_deriv_eq_secondOrderGaugeMatrix`, `isUnit_secondOrderGaugeMatrix`,
  `isGaugeCurve_secondOrderGaugeMatrix`, `hasDerivAt_jet_secondOrderGaugeMatrix`.
* Section 2.1, Example 1 (`\eqref{eq:velMF}`, `\eqref{eq:velMFb}`, lines 115–145):
  `axialVector`, `mulVec_eq_crossProduct_axialVector`,
  `transpose_deriv_mul_transpose_eq_neg`, `deriv_rotatingFrame_eq_add_crossProduct`,
  `planarRotation`, `deriv_planarRotation_mul_inv`,
  `norm_euclidean_planarRotation_mulVec`, `gaugeTransform_planarRotation_linear`,
  `gaugeTransform_planarRotation_sub_norm_sq_smul`, `planarQuadField`,
  `planarRotation_mulVec_planarQuadField_inv_mulVec`,
  `gaugeTransform_planarRotation_add_planarQuadField`.

## Source discrepancies

* Section 2.1, Example 1, fifth bullet (lines 136–142): for the quadratic vector field
  `Φ(x₁, x₂) = (x₁ x₂, x₂²) = x₂ (x₁, x₂)` under the planar rotation `w = R[ϑ] x`, linearity of
  `R[ϑ]` yields `R[ϑ] Φ(R[ϑ]⁻¹ w) = (-w₁ sin ϑ + w₂ cos ϑ) w`
  (`planarRotation_mulVec_planarQuadField_inv_mulVec`), rather than the expression
  `(w₁ w₂ + (w₁² - w₂²) sin ϑ cos ϑ, (w₁ sin ϑ - w₂ cos ϑ)²)` printed on lines 141–142
  (`planarQuadDisplayedPsi`). For the real-analytic uniform rotation `ϑ(t) = t` (`ω = 1`,
  `ϑ(0) = 0`) with `K = 0` at `t = π / 2` and `w = (1, 0)`, the actual transformed nonlinear term
  evaluates to `(-1, 0)` whereas the displayed expression evaluates to `(0, 1)`, and the full
  gauge-transformed vector field evaluates to `(-1, 1)` rather than `L w + Ψ_displayed(w) = (0, 2)`
  or `(0, 1)` (`planarRotation_planarQuadField_ne_planarQuadDisplayedPsi`,
  `gaugeTransform_planarRotation_id_planarQuadField_ne_displayed`).
-/

@[expose] public section

open Set Filter intervalIntegral
open scoped Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2506_07189

/-! ### Private Matrix-Vector Banach Calculus Helpers -/

section PrivateMatrixCalculus

private noncomputable def matrixEntryCLM (m n : Type*) [Fintype m] [Fintype n]
    (i : m) (j : n) : Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    (fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      simpa only [one_mul] using Matrix.norm_apply_le_linfty_opNorm M i j)

private theorem deriv_of_hasDerivAt_tvs {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F] [T2Space F]
    {g : ℝ → F} {g' : F} {t : ℝ} (hg : HasDerivAt g g' t) : deriv g t = g' := by
  rw [deriv, hg.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]

private theorem hasDerivAt_of_differentiableAt_tvs {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousSMul ℝ F] {g : ℝ → F} {t : ℝ}
    (hg : DifferentiableAt ℝ g t) : HasDerivAt g (deriv g t) t :=
  hg.hasFDerivAt.hasDerivAt

private theorem hasDerivAt_matrix_iff {m n : Type*} [Finite n]
    {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} {t : ℝ} :
    HasDerivAt A A' t ↔ ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t := by
  let _ := Fintype.ofFinite n
  have h1 := hasDerivAt_pi (𝕜 := ℝ) (ι := m) (E' := fun _ ↦ n → ℝ) (φ := A) (φ' := A') (x := t)
  have h2 (i : m) := hasDerivAt_pi (𝕜 := ℝ) (ι := n) (E' := fun _ ↦ ℝ)
    (φ := fun s ↦ A s i) (φ' := A' i) (x := t)
  convert! h1.trans (forall_congr' h2)

private theorem differentiableAt_matrix_iff {m n : Type*} [Finite n]
    {A : ℝ → Matrix m n ℝ} {t : ℝ} :
    DifferentiableAt ℝ A t ↔ ∀ i j, DifferentiableAt ℝ (fun s ↦ A s i j) t :=
  ⟨fun h i j ↦ (hasDerivAt_matrix_iff.1
      (hasDerivAt_of_differentiableAt_tvs h) i j).hasFDerivAt.differentiableAt,
    fun h ↦ (hasDerivAt_matrix_iff.2 fun i j ↦
      hasDerivAt_of_differentiableAt_tvs (h i j)).hasFDerivAt.differentiableAt⟩

private theorem differentiable_matrix_iff {m n : Type*} [Finite n] {A : ℝ → Matrix m n ℝ} :
    Differentiable ℝ A ↔ ∀ i j, Differentiable ℝ (fun s ↦ A s i j) :=
  ⟨fun h i j t ↦ differentiableAt_matrix_iff.1 (h t) i j,
    fun h t ↦ differentiableAt_matrix_iff.2 fun i j ↦ h i j t⟩

private theorem deriv_matrix_apply {m n : Type*} [Finite n]
    {A : ℝ → Matrix m n ℝ} {t : ℝ} (hA : DifferentiableAt ℝ A t) (i : m) (j : n) :
    deriv A t i j = deriv (fun s ↦ A s i j) t :=
  (deriv_of_hasDerivAt_tvs
    (hasDerivAt_matrix_iff.1 (hasDerivAt_of_differentiableAt_tvs hA) i j)).symm

private theorem inv_mulVec_mulVec_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M) (x : ι → ℝ) : M⁻¹ *ᵥ (M *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM),
    Matrix.one_mulVec]

private theorem mulVec_inv_mulVec_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M) (y : ι → ℝ) : M *ᵥ (M⁻¹ *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM),
    Matrix.one_mulVec]

end PrivateMatrixCalculus

/-! ### Section 1: Gauge Transformations and `GL(ι, ℝ)` Gauge Curves -/

section GaugeTransformDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **gauge transform** of an autonomous vector field `f : (ι → ℝ) → (ι → ℝ)` by a
matrix-valued curve `A : ℝ → Matrix ι ι ℝ`, defined at `(t, y)` by
`(deriv A t * (A t)⁻¹) *ᵥ y + A t *ᵥ f ((A t)⁻¹ *ᵥ y)`. -/
noncomputable def gaugeTransform (A : ℝ → Matrix ι ι ℝ) (f : (ι → ℝ) → (ι → ℝ))
    (t : ℝ) (y : ι → ℝ) : ι → ℝ :=
  (deriv A t * (A t)⁻¹) *ᵥ y + A t *ᵥ f ((A t)⁻¹ *ᵥ y)

/-- Function-level unfolding of `gaugeTransform`. -/
theorem gaugeTransform_def (A : ℝ → Matrix ι ι ℝ) (f : (ι → ℝ) → (ι → ℝ)) :
    gaugeTransform A f = fun t y ↦ (deriv A t * (A t)⁻¹) *ᵥ y + A t *ᵥ f ((A t)⁻¹ *ᵥ y) := rfl

@[simp, grind =]
theorem gaugeTransform_apply (A : ℝ → Matrix ι ι ℝ) (f : (ι → ℝ) → (ι → ℝ))
    (t : ℝ) (y : ι → ℝ) :
    gaugeTransform A f t y = (deriv A t * (A t)⁻¹) *ᵥ y + A t *ᵥ f ((A t)⁻¹ *ᵥ y) := rfl

/-- When `A` has explicit derivative `A'` at `t`, `gaugeTransform A f t y` evaluates to
`(A' * (A t)⁻¹) *ᵥ y + A t *ᵥ f ((A t)⁻¹ *ᵥ y)`. -/
theorem gaugeTransform_eq_of_hasDerivAt {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ}
    (f : (ι → ℝ) → (ι → ℝ)) {t : ℝ} (hA : HasDerivAt A A' t) (y : ι → ℝ) :
    gaugeTransform A f t y = (A' * (A t)⁻¹) *ᵥ y + A t *ᵥ f ((A t)⁻¹ *ᵥ y) := by
  rw [gaugeTransform_apply, deriv_of_hasDerivAt_tvs hA]

/-- Gauge transformation by the constant identity matrix curve leaves the autonomous vector field
`f` unchanged at every time `t`. -/
theorem gaugeTransform_const_one (f : (ι → ℝ) → (ι → ℝ)) (t : ℝ) :
    gaugeTransform (fun _ : ℝ ↦ (1 : Matrix ι ι ℝ)) f t = f := by
  have h0 : deriv (fun _ : ℝ ↦ (1 : Matrix ι ι ℝ)) t = 0 :=
    deriv_of_hasDerivAt_tvs (hasDerivAt_matrix_iff.2 fun i j ↦ by
      convert! hasDerivAt_const t ((1 : Matrix ι ι ℝ) i j))
  ext y i; simp [gaugeTransform_apply, h0]

/-- The **gauge transform** along a curve `A : ℝ → Matrix.GeneralLinearGroup ι ℝ` in the general
linear group, defined by coercing `A` to `ℝ → Matrix ι ι ℝ`. -/
noncomputable def gaugeTransformGL (A : ℝ → Matrix.GeneralLinearGroup ι ℝ)
    (f : (ι → ℝ) → (ι → ℝ)) : ℝ → (ι → ℝ) → (ι → ℝ) :=
  gaugeTransform (fun t ↦ (A t : Matrix ι ι ℝ)) f

/-- Function-level unfolding of `gaugeTransformGL` in terms of `gaugeTransform`. -/
theorem gaugeTransformGL_def (A : ℝ → Matrix.GeneralLinearGroup ι ℝ) (f : (ι → ℝ) → (ι → ℝ)) :
    gaugeTransformGL A f = gaugeTransform (fun t ↦ (A t : Matrix ι ι ℝ)) f := rfl

@[simp, grind =]
theorem gaugeTransformGL_apply (A : ℝ → Matrix.GeneralLinearGroup ι ℝ)
    (f : (ι → ℝ) → (ι → ℝ)) (t : ℝ) (y : ι → ℝ) :
    gaugeTransformGL A f t y =
      (deriv (fun s ↦ (A s : Matrix ι ι ℝ)) t *
        (((A t)⁻¹ : Matrix.GeneralLinearGroup ι ℝ) : Matrix ι ι ℝ)) *ᵥ y +
        (A t : Matrix ι ι ℝ) *ᵥ
          f ((((A t)⁻¹ : Matrix.GeneralLinearGroup ι ℝ) : Matrix ι ι ℝ) *ᵥ y) := by
  simp only [gaugeTransformGL_def, gaugeTransform_apply, Matrix.coe_units_inv]

/-- A matrix curve `A : ℝ → Matrix ι ι ℝ` is a **gauge curve** if it is differentiable on `ℝ` and
invertible at every time `t : ℝ`. -/
def IsGaugeCurve (A : ℝ → Matrix ι ι ℝ) : Prop :=
  Differentiable ℝ A ∧ ∀ t, IsUnit (A t)

@[simp, grind =]
theorem isGaugeCurve_iff {A : ℝ → Matrix ι ι ℝ} :
    IsGaugeCurve A ↔ Differentiable ℝ A ∧ ∀ t, IsUnit (A t) := Iff.rfl

/-- A gauge curve is differentiable on `ℝ`. -/
theorem IsGaugeCurve.differentiable {A : ℝ → Matrix ι ι ℝ} (hA : IsGaugeCurve A) :
    Differentiable ℝ A := hA.1

/-- A gauge curve is continuous on `ℝ`. -/
theorem IsGaugeCurve.continuous {A : ℝ → Matrix ι ι ℝ} (hA : IsGaugeCurve A) :
    Continuous A := hA.1.continuous

/-- Every value `A t` of a gauge curve is a unit in `Matrix ι ι ℝ`. -/
theorem IsGaugeCurve.isUnit {A : ℝ → Matrix ι ι ℝ} (hA : IsGaugeCurve A) (t : ℝ) :
    IsUnit (A t) := hA.2 t

/-- Every value `A t` of a gauge curve has nonzero determinant. -/
theorem IsGaugeCurve.det_ne_zero {A : ℝ → Matrix ι ι ℝ} (hA : IsGaugeCurve A) (t : ℝ) :
    (A t).det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (A t)).mp (hA.isUnit t))

/-- The constant identity matrix curve `fun _ ↦ 1` is a gauge curve. -/
theorem isGaugeCurve_const_one : IsGaugeCurve (fun _ : ℝ ↦ (1 : Matrix ι ι ℝ)) :=
  ⟨differentiable_const 1, fun _ ↦ isUnit_one⟩

/-- Pointwise matrix multiplication preserves `IsGaugeCurve`. -/
theorem IsGaugeCurve.mul {A B : ℝ → Matrix ι ι ℝ} (hA : IsGaugeCurve A) (hB : IsGaugeCurve B) :
    IsGaugeCurve (fun t ↦ A t * B t) :=
  ⟨hA.differentiable.mul hB.differentiable, fun t ↦ (hA.isUnit t).mul (hB.isUnit t)⟩

/-- Pointwise matrix inversion preserves `IsGaugeCurve`. -/
theorem IsGaugeCurve.inv {A : ℝ → Matrix ι ι ℝ} (hA : IsGaugeCurve A) :
    IsGaugeCurve (fun t ↦ (A t)⁻¹) :=
  ⟨fun t ↦ (Matrix.hasFDerivAt_inv_of_isUnit (hA.isUnit t)).differentiableAt.comp t
      (hA.differentiable t),
    fun t ↦ (Matrix.isUnit_nonsing_inv_iff).2 (hA.isUnit t)⟩

/-- A curve in `Matrix.GeneralLinearGroup ι ℝ` coerced to `Matrix ι ι ℝ` is a gauge curve if and
only if its underlying matrix curve is differentiable on `ℝ`. -/
theorem isGaugeCurve_coe_gl_iff {A : ℝ → Matrix.GeneralLinearGroup ι ℝ} :
    IsGaugeCurve (fun t ↦ (A t : Matrix ι ι ℝ)) ↔
      Differentiable ℝ (fun t ↦ (A t : Matrix ι ι ℝ)) :=
  ⟨fun h ↦ h.differentiable, fun h ↦ ⟨h, fun t ↦ Units.isUnit (A t)⟩⟩

/-- A nonautonomous vector field `q : ℝ → (ι → ℝ) → (ι → ℝ)` is a **gauge transform** if there
exist a gauge curve `A` and an autonomous vector field `f` such that `q = gaugeTransform A f`. -/
def IsGaugeTransform (q : ℝ → (ι → ℝ) → (ι → ℝ)) : Prop :=
  ∃ (A : ℝ → Matrix ι ι ℝ) (f : (ι → ℝ) → (ι → ℝ)),
    IsGaugeCurve A ∧ q = gaugeTransform A f

/-- Unfolded propositional definition of `IsGaugeTransform`. -/
theorem isGaugeTransform_def (q : ℝ → (ι → ℝ) → (ι → ℝ)) :
    IsGaugeTransform q =
      ∃ (A : ℝ → Matrix ι ι ℝ) (f : (ι → ℝ) → (ι → ℝ)),
        IsGaugeCurve A ∧ q = gaugeTransform A f := rfl

@[simp, grind =]
theorem isGaugeTransform_iff {q : ℝ → (ι → ℝ) → (ι → ℝ)} :
    IsGaugeTransform q ↔
      ∃ (A : ℝ → Matrix ι ι ℝ) (f : (ι → ℝ) → (ι → ℝ)),
        IsGaugeCurve A ∧ q = gaugeTransform A f := Iff.rfl

/-- Equivalence between `IsGaugeTransform` formulated over `Matrix ι ι ℝ` with
`IsGaugeCurve` and its formulation over `Matrix.GeneralLinearGroup ι ℝ` via
`gaugeTransformGL`. -/
theorem isGaugeTransform_iff_exists_gl {q : ℝ → (ι → ℝ) → (ι → ℝ)} :
    IsGaugeTransform q ↔
      ∃ (A : ℝ → Matrix.GeneralLinearGroup ι ℝ) (f : (ι → ℝ) → (ι → ℝ)),
        Differentiable ℝ (fun t ↦ (A t : Matrix ι ι ℝ)) ∧ q = gaugeTransformGL A f := by
  refine ⟨?_, fun ⟨A, f, hdiff, hq⟩ ↦
    ⟨fun t ↦ (A t : Matrix ι ι ℝ), f, isGaugeCurve_coe_gl_iff.2 hdiff, hq⟩⟩
  rintro ⟨A, f, hA, rfl⟩
  exact ⟨fun t ↦ ⟨A t, (A t)⁻¹,
      Matrix.mul_nonsing_inv (A t) ((Matrix.isUnit_iff_isUnit_det (A t)).mp (hA.isUnit t)),
      Matrix.nonsing_inv_mul (A t) ((Matrix.isUnit_iff_isUnit_det (A t)).mp (hA.isUnit t))⟩,
    f, hA.differentiable, rfl⟩

/-- A nonautonomous vector field `q : ℝ → (ι → ℝ) → (ι → ℝ)` is a **local gauge transform at
zero** if there exist a gauge curve `A` and a vector field `f` analytic at `0` such that at each
time `t`, `q t` agrees with `gaugeTransform A f t` on a neighborhood of `0`. -/
def IsLocalGaugeTransformAtZero (q : ℝ → (ι → ℝ) → (ι → ℝ)) : Prop :=
  ∃ (A : ℝ → Matrix ι ι ℝ) (f : (ι → ℝ) → (ι → ℝ)),
    IsGaugeCurve A ∧ AnalyticAt ℝ f 0 ∧ ∀ t, q t =ᶠ[nhds 0] gaugeTransform A f t

/-- Unfolded propositional definition of `IsLocalGaugeTransformAtZero`. -/
theorem isLocalGaugeTransformAtZero_def (q : ℝ → (ι → ℝ) → (ι → ℝ)) :
    IsLocalGaugeTransformAtZero q =
      ∃ (A : ℝ → Matrix ι ι ℝ) (f : (ι → ℝ) → (ι → ℝ)),
        IsGaugeCurve A ∧ AnalyticAt ℝ f 0 ∧ ∀ t, q t =ᶠ[nhds 0] gaugeTransform A f t := rfl

@[simp, grind =]
theorem isLocalGaugeTransformAtZero_iff {q : ℝ → (ι → ℝ) → (ι → ℝ)} :
    IsLocalGaugeTransformAtZero q ↔
      ∃ (A : ℝ → Matrix ι ι ℝ) (f : (ι → ℝ) → (ι → ℝ)),
        IsGaugeCurve A ∧ AnalyticAt ℝ f 0 ∧ ∀ t, q t =ᶠ[nhds 0] gaugeTransform A f t := Iff.rfl

end GaugeTransformDefs

/-! ### Remark 1: Matrix-Inverse Derivative and Bidirectional Solution Correspondence -/

section SolutionCorrespondence

/-- Bilinear product rule for the action `s ↦ A s *ᵥ z s` of a differentiable matrix curve on a
differentiable vector curve. -/
theorem hasDerivAt_mulVec {m n : Type*} [Fintype n]
    {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} {z : ℝ → n → ℝ} {z' : n → ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ A s *ᵥ z s) (A' *ᵥ z t + A t *ᵥ z') t := by
  have hAij := hasDerivAt_matrix_iff.1 hA
  have hpi_z := hasDerivAt_pi (𝕜 := ℝ) (ι := n) (E' := fun _ ↦ ℝ) (φ := z) (φ' := z') (x := t)
  have hzj := hpi_z.1 (by convert! hz)
  have hsum (i : m) : @HasDerivAt ℝ _ ℝ
      (inferInstance : NormedAddCommGroup ℝ).toAddCommGroup
      (inferInstance : NormedSpace ℝ ℝ).toModule _ _
      (fun s ↦ ∑ j : n, A s i j * z s j)
      (∑ j : n, (A' i j * z t j + A t i j * z' j)) t := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hAij' : @HasDerivAt ℝ _ ℝ
        (inferInstance : NormedAddCommGroup ℝ).toAddCommGroup
        (inferInstance : NormedSpace ℝ ℝ).toModule _ _
        (fun s ↦ A s i j) (A' i j) t := by convert! hAij i j
    exact hAij'.mul (hzj j)
  have hpi_out := (hasDerivAt_pi (𝕜 := ℝ) (ι := m) (E' := fun _ ↦ ℝ)
    (φ := fun s ↦ A s *ᵥ z s)
    (φ' := fun i ↦ ∑ j : n, (A' i j * z t j + A t i j * z' j)) (x := t)).2 hsum
  convert! hpi_out using 1
  ext i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Time derivative of the matrix inverse along a curve.** If `A : ℝ → Matrix ι ι ℝ` has
derivative `A'` at `t` and `A t` is invertible, then `s ↦ (A s)⁻¹` has derivative
`-(A t)⁻¹ * A' * (A t)⁻¹` at `t`. -/
theorem hasDerivAt_matrix_inv {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hAt : IsUnit (A t)) :
    HasDerivAt (fun s ↦ (A s)⁻¹) (-(A t)⁻¹ * A' * (A t)⁻¹) t := by
  have hA' : @HasDerivAt ℝ _ (Matrix ι ι ℝ)
      Matrix.linftyOpNormedAddCommGroup.toAddCommGroup Matrix.linftyOpNormedSpace.toModule
      (Matrix.linftyOpTopologicalSpace ι ι ℝ) _ A A' t := by
    convert! hA
  have hinv := (Matrix.hasFDerivAt_inv_of_isUnit hAt).comp_hasDerivAt t hA'
  convert! hinv using 1
  simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, neg_mul]

/-- Pointwise `deriv` formula for `s ↦ (A s)⁻¹` when `A` is differentiable at `t` and
`IsUnit (A t)`. -/
theorem deriv_matrix_inv {A : ℝ → Matrix ι ι ℝ} {t : ℝ}
    (hA : DifferentiableAt ℝ A t) (hAt : IsUnit (A t)) :
    deriv (fun s ↦ (A s)⁻¹) t = -(A t)⁻¹ * deriv A t * (A t)⁻¹ :=
  deriv_of_hasDerivAt_tvs (hasDerivAt_matrix_inv (hasDerivAt_of_differentiableAt_tvs hA) hAt)

/-- Domain-membership invariance for a transformed state: when `IsUnit (A t)`, the pulled-back
vector `(A t)⁻¹ *ᵥ (A t *ᵥ z t)` belongs to a subset `U ⊆ (ι → ℝ)` if and only if `z t ∈ U`. -/
theorem inv_mulVec_mulVec_mem_iff {A : ℝ → Matrix ι ι ℝ} {t : ℝ} (hAt : IsUnit (A t))
    (z : ℝ → ι → ℝ) (U : Set (ι → ℝ)) :
    (A t)⁻¹ *ᵥ (A t *ᵥ z t) ∈ U ↔ z t ∈ U := by
  rw [inv_mulVec_mulVec_of_isUnit hAt]

/-- Explicit-derivative forward solution correspondence: if `HasDerivAt A A' t`, `IsUnit (A t)`,
and `z` satisfies `HasDerivAt z (f (z t)) t`, then `w := fun s ↦ A s *ᵥ z s` satisfies
`HasDerivAt w ((A' * (A t)⁻¹) *ᵥ w t + A t *ᵥ f ((A t)⁻¹ *ᵥ w t)) t`. -/
theorem hasDerivAt_mulVec_of_hasDerivAt {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ}
    {f : (ι → ℝ) → (ι → ℝ)} {z : ℝ → ι → ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hAt : IsUnit (A t)) (hz : HasDerivAt z (f (z t)) t) :
    HasDerivAt (fun s ↦ A s *ᵥ z s)
      ((A' * (A t)⁻¹) *ᵥ (A t *ᵥ z t) + A t *ᵥ f ((A t)⁻¹ *ᵥ (A t *ᵥ z t))) t := by
  refine (hasDerivAt_mulVec hA hz).congr_deriv ?_
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul (A t) ((Matrix.isUnit_iff_isUnit_det (A t)).mp hAt), Matrix.mul_one,
    inv_mulVec_mulVec_of_isUnit hAt]

/-- **Forward gauge-transform solution correspondence.** If `A` is differentiable at `t` with
`IsUnit (A t)` and `z` solves the autonomous equation `HasDerivAt z (f (z t)) t` at `t`, then
`w := fun s ↦ A s *ᵥ z s` solves `HasDerivAt w (gaugeTransform A f t (w t)) t`. -/
theorem hasDerivAt_mulVec_gaugeTransform {A : ℝ → Matrix ι ι ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    {z : ℝ → ι → ℝ} {t : ℝ} (hA : DifferentiableAt ℝ A t) (hAt : IsUnit (A t))
    (hz : HasDerivAt z (f (z t)) t) :
    HasDerivAt (fun s ↦ A s *ᵥ z s) (gaugeTransform A f t (A t *ᵥ z t)) t := by
  simpa only [gaugeTransform_apply] using
    hasDerivAt_mulVec_of_hasDerivAt (hasDerivAt_of_differentiableAt_tvs hA) hAt hz

/-- **Converse gauge-transform solution correspondence.** If `A` is differentiable at `t` with
`IsUnit (A t)` and `w` solves `HasDerivAt w (gaugeTransform A f t (w t)) t`, then
`z := fun s ↦ (A s)⁻¹ *ᵥ w s` solves the autonomous equation `HasDerivAt z (f (z t)) t`. -/
theorem hasDerivAt_inv_mulVec_autonomous {A : ℝ → Matrix ι ι ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    {w : ℝ → ι → ℝ} {t : ℝ} (hA : DifferentiableAt ℝ A t) (hAt : IsUnit (A t))
    (hw : HasDerivAt w (gaugeTransform A f t (w t)) t) :
    HasDerivAt (fun s ↦ (A s)⁻¹ *ᵥ w s) (f ((A t)⁻¹ *ᵥ w t)) t := by
  refine (hasDerivAt_mulVec
    (hasDerivAt_matrix_inv (hasDerivAt_of_differentiableAt_tvs hA) hAt) hw).congr_deriv ?_
  rw [gaugeTransform_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul (A t) ((Matrix.isUnit_iff_isUnit_det (A t)).mp hAt), Matrix.one_mulVec]
  have hcancel : (-(A t)⁻¹ * deriv A t * (A t)⁻¹) *ᵥ w t +
      ((A t)⁻¹ * (deriv A t * (A t)⁻¹)) *ᵥ w t = 0 := by
    rw [← Matrix.add_mulVec]
    have hmat : -(A t)⁻¹ * deriv A t * (A t)⁻¹ + (A t)⁻¹ * (deriv A t * (A t)⁻¹) = 0 := by
      noncomm_ring
    rw [hmat, Matrix.zero_mulVec]
  rw [← add_assoc, hcancel, zero_add]

/-- Pointwise equivalence at `t` between the autonomous equation for `z` and the gauge-transformed
equation for `s ↦ A s *ᵥ z s`. -/
theorem hasDerivAt_mulVec_gaugeTransform_iff {A : ℝ → Matrix ι ι ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    {z : ℝ → ι → ℝ} {t : ℝ} (hA : DifferentiableAt ℝ A t) (hAt : IsUnit (A t)) :
    HasDerivAt (fun s ↦ A s *ᵥ z s) (gaugeTransform A f t (A t *ᵥ z t)) t ↔
      HasDerivAt z (f (z t)) t := by
  refine ⟨fun hw ↦ ?_, hasDerivAt_mulVec_gaugeTransform hA hAt⟩
  have hz' := hasDerivAt_inv_mulVec_autonomous hA hAt hw
  rw [inv_mulVec_mulVec_of_isUnit hAt] at hz'
  have hev_unit : ∀ᶠ s in 𝓝 t, IsUnit (A s) :=
    hA.continuousAt.eventually (Units.isOpen.mem_nhds hAt)
  have hev_eq : z =ᶠ[𝓝 t] fun s ↦ (A s)⁻¹ *ᵥ (A s *ᵥ z s) :=
    hev_unit.mono fun s hs ↦ (inv_mulVec_mulVec_of_isUnit hs (z s)).symm
  exact hz'.congr_of_eventuallyEq hev_eq

/-- **Bidirectional trajectory equivalence on a time set `S ⊆ ℝ`.** Under pointwise
differentiability and invertibility of `A` on `S`, a curve `z` solves `z' = f(z)` at every
`t ∈ S` (staying in `U ⊆ (ι → ℝ)`) if and only if `w := fun s ↦ A s *ᵥ z s` solves
`w' = gaugeTransform A f t w` at every `t ∈ S` with `(A t)⁻¹ *ᵥ w t ∈ U`. -/
theorem forall_mem_hasDerivAt_gaugeTransform_iff {A : ℝ → Matrix ι ι ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    {z : ℝ → ι → ℝ} {S : Set ℝ} {U : Set (ι → ℝ)}
    (hA : ∀ t ∈ S, DifferentiableAt ℝ A t) (hUnit : ∀ t ∈ S, IsUnit (A t)) :
    (∀ t ∈ S, z t ∈ U ∧ HasDerivAt z (f (z t)) t) ↔
      ∀ t ∈ S, (A t)⁻¹ *ᵥ (A t *ᵥ z t) ∈ U ∧
        HasDerivAt (fun s ↦ A s *ᵥ z s) (gaugeTransform A f t (A t *ᵥ z t)) t := by
  refine forall₂_congr fun t ht ↦ ?_
  rw [inv_mulVec_mulVec_mem_iff (hUnit t ht),
    hasDerivAt_mulVec_gaugeTransform_iff (hA t ht) (hUnit t ht)]

end SolutionCorrespondence

/-! ### Remark 2: Second-Order Mechanical Equations and Jet Gauge Matrix -/

section SecondOrder

/-- First-order phase-space vector field on `(ι ⊕ ι) → ℝ` associated to a second-order autonomous
ODE `x'' = h(x, x')`, sending `(x, y)` to `(y, h(x, y))`. -/
def secondOrderField {ι : Type*} (h : (ι → ℝ) → (ι → ℝ) → (ι → ℝ))
    (p : (ι ⊕ ι) → ℝ) : (ι ⊕ ι) → ℝ :=
  Sum.elim (p ∘ Sum.inr) (h (p ∘ Sum.inl) (p ∘ Sum.inr))

/-- Function-level unfolding of `secondOrderField`. -/
theorem secondOrderField_def {ι : Type*} (h : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) :
    secondOrderField h = fun p ↦ Sum.elim (p ∘ Sum.inr) (h (p ∘ Sum.inl) (p ∘ Sum.inr)) := rfl

/-- Unapplied `Sum.elim` representation of `secondOrderField h p`. -/
theorem secondOrderField_apply {ι : Type*} (h : (ι → ℝ) → (ι → ℝ) → (ι → ℝ))
    (p : (ι ⊕ ι) → ℝ) :
    secondOrderField h p = Sum.elim (p ∘ Sum.inr) (h (p ∘ Sum.inl) (p ∘ Sum.inr)) := rfl

@[simp, grind =]
theorem secondOrderField_inl {ι : Type*} (h : (ι → ℝ) → (ι → ℝ) → (ι → ℝ))
    (p : (ι ⊕ ι) → ℝ) (i : ι) : secondOrderField h p (Sum.inl i) = p (Sum.inr i) := rfl

@[simp, grind =]
theorem secondOrderField_inr {ι : Type*} (h : (ι → ℝ) → (ι → ℝ) → (ι → ℝ))
    (p : (ι ⊕ ι) → ℝ) (i : ι) :
    secondOrderField h p (Sum.inr i) = h (p ∘ Sum.inl) (p ∘ Sum.inr) i := rfl

/-- Evaluation of `secondOrderField` on `Sum.elim x y`. -/
theorem secondOrderField_sumElim {ι : Type*} (h : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)) (x y : ι → ℝ) :
    secondOrderField h (Sum.elim x y) = Sum.elim y (h x y) := by ext k; cases k <;> simp

/-- Equivalence between a second-order autonomous equation `z''(t) = h(z(t), z'(t))` and its
first-order phase-space system for the jet `s ↦ Sum.elim (z s) (deriv z s)`. -/
theorem hasDerivAt_sumElim_secondOrderField_iff {ι : Type*}
    {h : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)} {z : ℝ → ι → ℝ} {t : ℝ} :
    HasDerivAt z (deriv z t) t ∧ HasDerivAt (deriv z) (h (z t) (deriv z t)) t ↔
      HasDerivAt (fun s ↦ Sum.elim (z s) (deriv z s))
        (secondOrderField h (Sum.elim (z t) (deriv z t))) t := by
  rw [hasDerivAt_pi, hasDerivAt_pi, hasDerivAt_pi]
  exact ⟨fun ⟨hz, hz'⟩ k ↦ by cases k with | inl i => simpa using hz i | inr i => simpa using hz' i,
    fun hjet ↦ ⟨fun i ↦ by simpa using hjet (Sum.inl i), fun i ↦ by simpa using hjet (Sum.inr i)⟩⟩

/-- Forward implication of `hasDerivAt_sumElim_secondOrderField_iff`, lifting a solution `z` of
`z''(t) = h(z(t), z'(t))` to a solution of `secondOrderField h`. -/
theorem hasDerivAt_sumElim_secondOrderField {ι : Type*}
    {h : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)} {z : ℝ → ι → ℝ} {t : ℝ}
    (hz : HasDerivAt z (deriv z t) t) (hz' : HasDerivAt (deriv z) (h (z t) (deriv z t)) t) :
    HasDerivAt (fun s ↦ Sum.elim (z s) (deriv z s))
      (secondOrderField h (Sum.elim (z t) (deriv z t))) t :=
  hasDerivAt_sumElim_secondOrderField_iff.1 ⟨hz, hz'⟩

/-- Block-lower-triangular `(ι ⊕ ι) × (ι ⊕ ι)` gauge matrix `[[A t, 0], [deriv A t, A t]]`
acting on first-order jets `(z(t), z'(t))` of second-order systems. -/
noncomputable def secondOrderGaugeMatrix {ι : Type*} (A : ℝ → Matrix ι ι ℝ) (t : ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (A t) 0 (deriv A t) (A t)

/-- Function-level unfolding of `secondOrderGaugeMatrix`. -/
theorem secondOrderGaugeMatrix_def {ι : Type*} (A : ℝ → Matrix ι ι ℝ) :
    secondOrderGaugeMatrix A = fun t ↦ Matrix.fromBlocks (A t) 0 (deriv A t) (A t) := rfl

/-- **Second-order jet transformation identity.** For `w(s) = A(s) z(s)` with `A` and `z`
differentiable at `t`, the jet `(w(t), w'(t))` equals
`secondOrderGaugeMatrix A t *ᵥ (z(t), z'(t))`. -/
theorem sumElim_mulVec_deriv_eq_secondOrderGaugeMatrix {ι : Type*} [Fintype ι]
    {A : ℝ → Matrix ι ι ℝ} {z : ℝ → ι → ℝ} {t : ℝ}
    (hA : DifferentiableAt ℝ A t) (hz : DifferentiableAt ℝ z t) :
    Sum.elim (A t *ᵥ z t) (deriv (fun s ↦ A s *ᵥ z s) t) =
      secondOrderGaugeMatrix A t *ᵥ Sum.elim (z t) (deriv z t) := by
  rw [secondOrderGaugeMatrix_def,
    deriv_of_hasDerivAt_tvs
      (hasDerivAt_mulVec (hasDerivAt_of_differentiableAt_tvs hA)
        (hasDerivAt_of_differentiableAt_tvs hz)),
    Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem secondOrderGaugeMatrix_mul_blockInv {A : ℝ → Matrix ι ι ℝ} {t : ℝ}
    (hAt : IsUnit (A t)) :
    secondOrderGaugeMatrix A t *
        Matrix.fromBlocks (A t)⁻¹ 0 (-(A t)⁻¹ * deriv A t * (A t)⁻¹) (A t)⁻¹ = 1 := by
  have hmulR : A t * (A t)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (A t) ((Matrix.isUnit_iff_isUnit_det (A t)).mp hAt)
  rw [secondOrderGaugeMatrix_def, Matrix.fromBlocks_multiply]
  have h21 : deriv A t * (A t)⁻¹ + A t * (-(A t)⁻¹ * deriv A t * (A t)⁻¹) = 0 := by
    calc deriv A t * (A t)⁻¹ + A t * (-(A t)⁻¹ * deriv A t * (A t)⁻¹)
        = deriv A t * (A t)⁻¹ - (A t * (A t)⁻¹) * deriv A t * (A t)⁻¹ := by noncomm_ring
      _ = deriv A t * (A t)⁻¹ - 1 * deriv A t * (A t)⁻¹ := by rw [hmulR]
      _ = 0 := by noncomm_ring
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [hmulR, h21, Matrix.fromBlocks_one]

/-- If `A t` is invertible, then `secondOrderGaugeMatrix A t` is invertible, with explicit
two-sided inverse `Matrix.fromBlocks (A t)⁻¹ 0 (-(A t)⁻¹ * deriv A t * (A t)⁻¹) (A t)⁻¹`. -/
theorem isUnit_secondOrderGaugeMatrix {A : ℝ → Matrix ι ι ℝ} {t : ℝ} (hAt : IsUnit (A t)) :
    IsUnit (secondOrderGaugeMatrix A t) := by
  have hmulR := secondOrderGaugeMatrix_mul_blockInv hAt
  exact ⟨⟨secondOrderGaugeMatrix A t, _, hmulR, mul_eq_one_comm.mp hmulR⟩, rfl⟩

/-- Explicit block formula for the inverse of `secondOrderGaugeMatrix A t` when
`IsUnit (A t)`. -/
theorem secondOrderGaugeMatrix_inv {A : ℝ → Matrix ι ι ℝ} {t : ℝ} (hAt : IsUnit (A t)) :
    (secondOrderGaugeMatrix A t)⁻¹ =
      Matrix.fromBlocks (A t)⁻¹ 0 (-(A t)⁻¹ * deriv A t * (A t)⁻¹) (A t)⁻¹ :=
  Matrix.inv_eq_right_inv (secondOrderGaugeMatrix_mul_blockInv hAt)

/-- If `A : ℝ → Matrix ι ι ℝ` is `C²` and everywhere invertible, then `secondOrderGaugeMatrix A`
is a gauge curve on `ι ⊕ ι`. -/
theorem isGaugeCurve_secondOrderGaugeMatrix {A : ℝ → Matrix ι ι ℝ}
    (hA : ContDiff ℝ 2 A) (hUnit : ∀ t, IsUnit (A t)) :
    IsGaugeCurve (secondOrderGaugeMatrix A) := by
  have hAdiff : Differentiable ℝ A := hA.differentiable (by norm_num)
  have hderiv_diff : ∀ i j, Differentiable ℝ (fun s ↦ deriv A s i j) := fun i j ↦ by
    have hAij : ContDiff ℝ ((1 : ℕ) + 1) (fun s ↦ A s i j) :=
      (matrixEntryCLM ι ι i j).contDiff.comp hA
    have hc1 : ContDiff ℝ 1 (deriv fun s ↦ A s i j) := (contDiff_succ_iff_deriv.1 hAij).2.2
    have hcongr : (fun s ↦ deriv A s i j) = deriv fun s ↦ A s i j :=
      funext fun s ↦ by convert! deriv_matrix_apply (hAdiff s) i j
    exact hcongr ▸ hc1.differentiable one_ne_zero
  refine ⟨differentiable_matrix_iff.2 fun p q ↦ ?_, fun t ↦ isUnit_secondOrderGaugeMatrix (hUnit t)⟩
  cases p <;> cases q
  · exact differentiable_matrix_iff.1 hAdiff _ _
  · exact differentiable_const 0
  · exact hderiv_diff _ _
  · exact differentiable_matrix_iff.1 hAdiff _ _

/-- **Second-order gauge transformation of solutions.** If `A` is `C²` and everywhere invertible,
and a differentiable curve `z : ℝ → ι → ℝ` satisfies `HasDerivAt (deriv z) (h (z t) (deriv z t)) t`,
then the first-order jet `s ↦ Sum.elim (w s) (deriv w s)` of `w := fun s ↦ A s *ᵥ z s` solves
`gaugeTransform (secondOrderGaugeMatrix A) (secondOrderField h)` at `t`. -/
theorem hasDerivAt_jet_secondOrderGaugeMatrix {A : ℝ → Matrix ι ι ℝ}
    {h : (ι → ℝ) → (ι → ℝ) → (ι → ℝ)} {z : ℝ → ι → ℝ} {t : ℝ}
    (hA : ContDiff ℝ 2 A) (hUnit : ∀ s, IsUnit (A s))
    (hz : Differentiable ℝ z) (hz'' : HasDerivAt (deriv z) (h (z t) (deriv z t)) t) :
    HasDerivAt (fun s ↦ Sum.elim (A s *ᵥ z s) (deriv (fun τ ↦ A τ *ᵥ z τ) s))
      (gaugeTransform (secondOrderGaugeMatrix A) (secondOrderField h) t
        (Sum.elim (A t *ᵥ z t) (deriv (fun τ ↦ A τ *ᵥ z τ) t))) t := by
  have hGC : IsGaugeCurve (secondOrderGaugeMatrix A) :=
    isGaugeCurve_secondOrderGaugeMatrix hA hUnit
  have hAdiff : Differentiable ℝ A := hA.differentiable (by norm_num)
  have hjet_eq : (fun s ↦ Sum.elim (A s *ᵥ z s) (deriv (fun τ ↦ A τ *ᵥ z τ) s)) =
      fun s ↦ secondOrderGaugeMatrix A s *ᵥ Sum.elim (z s) (deriv z s) :=
    funext fun s ↦ sumElim_mulVec_deriv_eq_secondOrderGaugeMatrix (hAdiff s) (hz s)
  rw [hjet_eq, sumElim_mulVec_deriv_eq_secondOrderGaugeMatrix (hAdiff t) (hz t)]
  exact hasDerivAt_mulVec_gaugeTransform (hGC.differentiable t) (hGC.isUnit t)
    (hasDerivAt_sumElim_secondOrderField (hasDerivAt_of_differentiableAt_tvs (hz t)) hz'')

end SecondOrder

/-! ### Section 2.1, Example 1: Three-Dimensional Rotating Reference Frame -/

section RotatingFrame3D

/-- The **axial (angular velocity) vector** `![-Ω 1 2, Ω 0 2, -Ω 0 1]` in `ℝ³` associated to a
`3 × 3` real matrix `Ω`, representing its action on `ℝ³` via the Euclidean cross product when `Ω`
is skew-symmetric (`Ωᵀ = -Ω`). -/
def axialVector (Ω : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ![-Ω 1 2, Ω 0 2, -Ω 0 1]

/-- Unfolded coordinate formula for `axialVector`. -/
theorem axialVector_def (Ω : Matrix (Fin 3) (Fin 3) ℝ) :
    axialVector Ω = ![-Ω 1 2, Ω 0 2, -Ω 0 1] := rfl

@[simp, grind =]
theorem axialVector_zero (Ω : Matrix (Fin 3) (Fin 3) ℝ) : axialVector Ω 0 = -Ω 1 2 := rfl

@[simp, grind =]
theorem axialVector_one (Ω : Matrix (Fin 3) (Fin 3) ℝ) : axialVector Ω 1 = Ω 0 2 := rfl

@[simp, grind =]
theorem axialVector_two (Ω : Matrix (Fin 3) (Fin 3) ℝ) : axialVector Ω 2 = -Ω 0 1 := rfl

/-- Every skew-symmetric `3 × 3` real matrix `Ω` (`Ωᵀ = -Ω`) acts on `u : Fin 3 → ℝ` as the cross
product `crossProduct (axialVector Ω) u`. -/
theorem mulVec_eq_crossProduct_axialVector {Ω : Matrix (Fin 3) (Fin 3) ℝ} (hΩ : Ωᵀ = -Ω)
    (u : Fin 3 → ℝ) :
    Ω *ᵥ u = crossProduct (axialVector Ω) u := by
  have hentry (i j : Fin 3) : Ω j i = -Ω i j := by
    have h := congrFun (congrFun hΩ i) j
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h
  have h00 : Ω 0 0 = 0 := by linarith [hentry 0 0]
  have h11 : Ω 1 1 = 0 := by linarith [hentry 1 1]
  have h22 : Ω 2 2 = 0 := by linarith [hentry 2 2]
  have h10 : Ω 1 0 = -Ω 0 1 := hentry 0 1
  have h20 : Ω 2 0 = -Ω 0 2 := hentry 0 2
  have h21 : Ω 2 1 = -Ω 1 2 := hentry 1 2
  ext k
  fin_cases k <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply, axialVector_def,
      h00, h11, h22, h10, h20, h21] <;>
    ring

/-- Along any curve `R : ℝ → Matrix ι ι ℝ` satisfying `R s * (R s)ᵀ = 1` that is differentiable at
`t`, the angular-velocity matrix `deriv R t * (R t)ᵀ` is skew-symmetric. -/
theorem transpose_deriv_mul_transpose_eq_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ℝ → Matrix ι ι ℝ} {t : ℝ} (hR : DifferentiableAt ℝ R t)
    (horth : ∀ s, R s * (R s)ᵀ = 1) :
    (deriv R t * (R t)ᵀ)ᵀ = -(deriv R t * (R t)ᵀ) := by
  have hR' : HasDerivAt R (deriv R t) t := hasDerivAt_of_differentiableAt_tvs hR
  have hRt : HasDerivAt (fun s ↦ (R s)ᵀ) (deriv R t)ᵀ t :=
    hasDerivAt_matrix_iff.2 fun i j ↦ hasDerivAt_matrix_iff.1 hR' j i
  have hprod : HasDerivAt (fun s ↦ R s * (R s)ᵀ) (deriv R t * (R t)ᵀ + R t * (deriv R t)ᵀ) t :=
    hR'.mul hRt
  have hconst : HasDerivAt (fun s ↦ R s * (R s)ᵀ) 0 t := by
    have hc : HasDerivAt (fun _ : ℝ ↦ (1 : Matrix ι ι ℝ)) 0 t :=
      hasDerivAt_matrix_iff.2 fun i j ↦ by
        convert! hasDerivAt_const t ((1 : Matrix ι ι ℝ) i j)
    simpa only [horth] using hc
  have hsum : deriv R t * (R t)ᵀ + R t * (deriv R t)ᵀ = 0 := hprod.unique hconst
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  exact eq_neg_of_add_eq_zero_right hsum

/-- **Three-dimensional rotating-frame transport theorem.** If `R : ℝ → Matrix (Fin 3) (Fin 3) ℝ`
is differentiable at `t` with `R s * (R s)ᵀ = 1` for all `s`, and `vF s = R s *ᵥ vM s` with `vM`
differentiable at `t`, then the fixed-frame derivative `deriv vF t` decomposes into the rotated
mobile-frame derivative `R t *ᵥ deriv vM t` plus the cross product
`crossProduct (axialVector (deriv R t * (R t)ᵀ)) (vF t)`. -/
theorem deriv_rotatingFrame_eq_add_crossProduct {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {vM vF : ℝ → Fin 3 → ℝ} {t : ℝ} (hR : DifferentiableAt ℝ R t)
    (horth : ∀ s, R s * (R s)ᵀ = 1) (hvM : DifferentiableAt ℝ vM t)
    (hvF : ∀ s, vF s = R s *ᵥ vM s) :
    deriv vF t =
      R t *ᵥ deriv vM t + crossProduct (axialVector (deriv R t * (R t)ᵀ)) (vF t) := by
  have hvF_eq : vF = fun s ↦ R s *ᵥ vM s := funext hvF
  rw [hvF_eq,
    deriv_of_hasDerivAt_tvs
      (hasDerivAt_mulVec (hasDerivAt_of_differentiableAt_tvs hR)
        (hasDerivAt_of_differentiableAt_tvs hvM))]
  have hleft : (R t)ᵀ * R t = 1 := mul_eq_one_comm.mp (horth t)
  have hvM_eq : vM t = (R t)ᵀ *ᵥ (R t *ᵥ vM t) := by
    rw [Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec]
  have hskew := transpose_deriv_mul_transpose_eq_neg hR horth
  calc deriv R t *ᵥ vM t + R t *ᵥ deriv vM t
      = R t *ᵥ deriv vM t + (deriv R t * (R t)ᵀ) *ᵥ (R t *ᵥ vM t) := by
          rw [add_comm, ← Matrix.mulVec_mulVec, ← hvM_eq]
    _ = R t *ᵥ deriv vM t + crossProduct (axialVector (deriv R t * (R t)ᵀ)) (R t *ᵥ vM t) := by
          rw [mulVec_eq_crossProduct_axialVector hskew]

end RotatingFrame3D

/-! ### Section 2.1, Example 1: Planar Rotation, Linear & Nonlinear Systems, and Discrepancy -/

section PlanarRotatingFrame

/-- Standard `2 × 2` counterclockwise **planar rotation matrix**
`[[cos θ, -sin θ], [sin θ, cos θ]]`. -/
noncomputable def planarRotation (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

/-- Unfolded `Matrix.of` representation of `planarRotation`. -/
theorem planarRotation_def (θ : ℝ) :
    planarRotation θ = Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := rfl

/-- At angle `0`, `planarRotation` is the `2 × 2` identity matrix. -/
@[simp]
theorem planarRotation_zero : planarRotation 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [planarRotation_def]

/-- Every planar rotation matrix has determinant `1`. -/
@[simp]
theorem det_planarRotation (θ : ℝ) : (planarRotation θ).det = 1 := by
  rw [planarRotation_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linarith [Real.cos_sq_add_sin_sq θ]

/-- Every planar rotation matrix is a unit in `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem isUnit_planarRotation (θ : ℝ) : IsUnit (planarRotation θ) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_planarRotation]
  exact isUnit_one

/-- Angle-addition homomorphism law
`planarRotation (θ₁ + θ₂) = planarRotation θ₁ * planarRotation θ₂`. -/
theorem planarRotation_add (θ₁ θ₂ : ℝ) :
    planarRotation (θ₁ + θ₂) = planarRotation θ₁ * planarRotation θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planarRotation_def, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;>
    ring

/-- The matrix inverse of `planarRotation θ` is `planarRotation (-θ)`. -/
@[simp]
theorem planarRotation_inv (θ : ℝ) : (planarRotation θ)⁻¹ = planarRotation (-θ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← planarRotation_add, add_neg_cancel, planarRotation_zero]

/-- Chain rule for `planarRotation ∘ θ`: if `HasDerivAt θ ω' t`, then `planarRotation ∘ θ` has
derivative `ω' • [[-sin (θ t), -cos (θ t)], [cos (θ t), -sin (θ t)]]` at `t`. -/
theorem hasDerivAt_planarRotation_comp {θ : ℝ → ℝ} {ω' t : ℝ} (hθ : HasDerivAt θ ω' t) :
    HasDerivAt (planarRotation ∘ θ)
      (ω' • Matrix.of ![![-Real.sin (θ t), -Real.cos (θ t)],
        ![Real.cos (θ t), -Real.sin (θ t)]]) t := by
  refine hasDerivAt_matrix_iff.2 fun i j ↦ ?_
  have hθ' : @HasDerivAt ℝ _ ℝ NormedAddCommGroup.toAddCommGroup NormedSpace.toModule _ _
      θ ω' t := by convert! hθ
  fin_cases i <;> fin_cases j
  · convert! (Real.hasDerivAt_cos (θ t)).comp t hθ' using 1
    simp; ring
  · convert! ((Real.hasDerivAt_sin (θ t)).comp t hθ').neg using 1
    simp; ring
  · convert! (Real.hasDerivAt_sin (θ t)).comp t hθ' using 1
    simp; ring
  · convert! (Real.hasDerivAt_cos (θ t)).comp t hθ' using 1
    simp; ring

/-- Composing `planarRotation` with any differentiable angle curve `θ : ℝ → ℝ` yields a gauge
curve in `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem isGaugeCurve_planarRotation_comp {θ : ℝ → ℝ} (hθ : Differentiable ℝ θ) :
    IsGaugeCurve (planarRotation ∘ θ) :=
  ⟨fun t ↦ (hasDerivAt_planarRotation_comp
      (hasDerivAt_of_differentiableAt_tvs (hθ t))).differentiableAt,
    fun t ↦ isUnit_planarRotation (θ t)⟩

/-- Logarithmic right derivative of `planarRotation ∘ θ` at any `t` where `HasDerivAt θ ω' t`. -/
theorem deriv_planarRotation_comp_mul_inv_of_hasDerivAt {θ : ℝ → ℝ} {ω' t : ℝ}
    (hθ : HasDerivAt θ ω' t) :
    deriv (planarRotation ∘ θ) t * (planarRotation (θ t))⁻¹ =
      ω' • Matrix.of ![![(0 : ℝ), -1], ![1, 0]] := by
  rw [deriv_of_hasDerivAt_tvs (hasDerivAt_planarRotation_comp hθ), planarRotation_inv,
    Matrix.smul_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planarRotation_def, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]
  · ring
  · linarith [Real.cos_sq_add_sin_sq (θ t)]
  · linarith [Real.cos_sq_add_sin_sq (θ t)]
  · ring

/-- For a continuous angular velocity `ω : ℝ → ℝ` and integrated angle
`θ(t) = θ₀ + ∫ τ in 0..t, ω τ`, the logarithmic derivative
`deriv (planarRotation ∘ θ) t * (planarRotation (θ t))⁻¹` equals `ω t • [[0, -1], [1, 0]]`. -/
theorem deriv_planarRotation_mul_inv {ω : ℝ → ℝ} (hω : Continuous ω) (θ₀ t : ℝ) :
    let θ := fun s ↦ θ₀ + ∫ τ in (0 : ℝ)..s, ω τ
    deriv (planarRotation ∘ θ) t * (planarRotation (θ t))⁻¹ =
      ω t • Matrix.of ![![(0 : ℝ), -1], ![1, 0]] := by
  intro θ
  have hθ : HasDerivAt θ (ω t) t := by
    convert! (hasDerivAt_const t θ₀).add (hω.integral_hasStrictDerivAt 0 t).hasDerivAt using 1
    exact (zero_add (ω t)).symm
  exact deriv_planarRotation_comp_mul_inv_of_hasDerivAt hθ

/-- **Euclidean `L²` norm preservation under `planarRotation`.** Rotating `x : Fin 2 → ℝ` by
`planarRotation θ` preserves its genuine Euclidean norm in `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_euclidean_planarRotation_mulVec (θ : ℝ) (x : Fin 2 → ℝ) :
    ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (planarRotation θ *ᵥ x)‖ =
      ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [planarRotation_def, PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  calc (Real.cos θ * x 0 + -Real.sin θ * x 1) ^ 2 + (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by ring
    _ = 1 * (x 0 ^ 2 + x 1 ^ 2) := by rw [Real.cos_sq_add_sin_sq]
    _ = x 0 ^ 2 + x 1 ^ 2 := one_mul _

/-- Transported `EuclideanSpace ℝ (Fin 2)` rotational invariance of the cubic map `u ↦ ‖u‖² • u`. -/
theorem euclidean_planarRotation_norm_sq_smul (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    let e := EuclideanSpace.equiv (Fin 2) ℝ
    let u := e.symm ((planarRotation θ)⁻¹ *ᵥ e v)
    e.symm (planarRotation θ *ᵥ e ((‖u‖ ^ 2) • u)) = (‖v‖ ^ 2) • v := by
  intro e u
  have hnorm : ‖u‖ = ‖v‖ := by
    dsimp only [u]
    rw [planarRotation_inv, norm_euclidean_planarRotation_mulVec (-θ) (e v), e.symm_apply_apply]
  rw [map_smul, Matrix.mulVec_smul, map_smul, hnorm]
  congr 1
  dsimp only [u]
  rw [e.apply_symm_apply, mulVec_inv_mulVec_of_isUnit (isUnit_planarRotation θ), e.symm_apply_apply]

/-- **Planar linear system under a rotating frame.** Gauge-transforming `x ↦ K *ᵥ x` by
`planarRotation ∘ θ` produces the linear nonautonomous system `w ↦ L(t) *ᵥ w` with
`L(t) = deriv (planarRotation ∘ θ) t * (planarRotation (θ t))⁻¹ +
planarRotation (θ t) * K * (planarRotation (θ t))⁻¹`. -/
theorem gaugeTransform_planarRotation_linear (θ : ℝ → ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ)
    (t : ℝ) (w : Fin 2 → ℝ) :
    gaugeTransform (planarRotation ∘ θ) (fun x ↦ K *ᵥ x) t w =
      (deriv (planarRotation ∘ θ) t * (planarRotation (θ t))⁻¹ +
        planarRotation (θ t) * K * (planarRotation (θ t))⁻¹) *ᵥ w := by
  simp only [gaugeTransform_apply, Function.comp_apply, Matrix.add_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

/-- **Cubic rotationally-invariant planar system.** Using the Euclidean `L²` norm on `ℝ²`,
gauge-transforming `x ↦ K *ᵥ x - ‖x‖₂² • x` by `planarRotation ∘ θ` alters only the linear part
`K ↦ L(t)` while preserving the cubic nonlinearity `-‖w‖₂² • w` unchanged. -/
theorem gaugeTransform_planarRotation_sub_norm_sq_smul (θ : ℝ → ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ)
    (t : ℝ) (w : Fin 2 → ℝ) :
    gaugeTransform (planarRotation ∘ θ)
      (fun x ↦ K *ᵥ x - (‖(EuclideanSpace.equiv (Fin 2) ℝ).symm x‖ ^ 2) • x) t w =
      (deriv (planarRotation ∘ θ) t * (planarRotation (θ t))⁻¹ +
        planarRotation (θ t) * K * (planarRotation (θ t))⁻¹) *ᵥ w -
        (‖(EuclideanSpace.equiv (Fin 2) ℝ).symm w‖ ^ 2) • w := by
  rw [gaugeTransform_apply, Function.comp_apply, Matrix.mulVec_sub, Matrix.mulVec_smul,
    mulVec_inv_mulVec_of_isUnit (isUnit_planarRotation (θ t)), planarRotation_inv (θ t),
    norm_euclidean_planarRotation_mulVec (-θ t) w, ← planarRotation_inv (θ t),
    Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, add_sub_assoc]

/-- Non-rotationally-invariant planar quadratic vector field `Φ(x₁, x₂) = (x₁ x₂, x₂²)` from
Example 1. -/
def planarQuadField (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 * x 1, x 1 ^ 2]

/-- Unfolded coordinate formula for `planarQuadField`. -/
theorem planarQuadField_def (x : Fin 2 → ℝ) : planarQuadField x = ![x 0 * x 1, x 1 ^ 2] := rfl

@[simp, grind =]
theorem planarQuadField_zero (x : Fin 2 → ℝ) : planarQuadField x 0 = x 0 * x 1 := rfl

@[simp, grind =]
theorem planarQuadField_one (x : Fin 2 → ℝ) : planarQuadField x 1 = x 1 ^ 2 := rfl

/-- The quadratic polynomial vector field `planarQuadField` is real-analytic at every point
`x : Fin 2 → ℝ` (in particular at `0`). -/
theorem analyticAt_planarQuadField (x : Fin 2 → ℝ) :
    AnalyticAt ℝ planarQuadField x := by
  refine AnalyticAt.pi (f := fun i y ↦ planarQuadField y i) fun i ↦ ?_
  fin_cases i
  · exact ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).analyticAt x).mul
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).analyticAt x)
  · exact ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).analyticAt x).pow 2

/-- **Exact transformed nonlinear term for `planarQuadField`.** Because `Φ(x) = x₂ • x` is a
scalar multiple of `x` and `planarRotation θ` is linear, conjugating `planarQuadField` by
`planarRotation θ` yields `(-w 0 * sin θ + w 1 * cos θ) • w`. -/
theorem planarRotation_mulVec_planarQuadField_inv_mulVec (θ : ℝ) (w : Fin 2 → ℝ) :
    planarRotation θ *ᵥ planarQuadField ((planarRotation θ)⁻¹ *ᵥ w) =
      (-w 0 * Real.sin θ + w 1 * Real.cos θ) • w := by
  have hrad : ∀ x : Fin 2 → ℝ, planarQuadField x = x 1 • x := by
    intro x
    ext i
    fin_cases i <;> simp [sq, mul_comm]
  rw [hrad, Matrix.mulVec_smul, mulVec_inv_mulVec_of_isUnit (isUnit_planarRotation θ)]
  congr 1
  rw [planarRotation_inv]
  simp only [planarRotation_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.sin_neg, Real.cos_neg]
  ring

/-- **Exact gauge transform of `x ↦ K *ᵥ x + planarQuadField x` under `planarRotation ∘ θ`.** -/
theorem gaugeTransform_planarRotation_add_planarQuadField (θ : ℝ → ℝ)
    (K : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) (w : Fin 2 → ℝ) :
    gaugeTransform (planarRotation ∘ θ) (fun x ↦ K *ᵥ x + planarQuadField x) t w =
      (deriv (planarRotation ∘ θ) t * (planarRotation (θ t))⁻¹ +
        planarRotation (θ t) * K * (planarRotation (θ t))⁻¹) *ᵥ w +
        (-w 0 * Real.sin (θ t) + w 1 * Real.cos (θ t)) • w := by
  rw [gaugeTransform_apply, Function.comp_apply, Matrix.mulVec_add,
    planarRotation_mulVec_planarQuadField_inv_mulVec, Matrix.add_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, add_assoc]

/-- The quadratic expression `(w₁ w₂ + (w₁² - w₂²) sin θ cos θ, (w₁ sin θ - w₂ cos θ)²)` printed
for `Ψ(w)` on lines 141–142 of `arXiv:2506.07189`. -/
noncomputable def planarQuadDisplayedPsi (θ : ℝ) (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![w 0 * w 1 + (w 0 ^ 2 - w 1 ^ 2) * Real.sin θ * Real.cos θ,
    (w 0 * Real.sin θ - w 1 * Real.cos θ) ^ 2]

/-- Unfolded coordinate formula for `planarQuadDisplayedPsi`. -/
theorem planarQuadDisplayedPsi_def (θ : ℝ) (w : Fin 2 → ℝ) :
    planarQuadDisplayedPsi θ w =
      ![w 0 * w 1 + (w 0 ^ 2 - w 1 ^ 2) * Real.sin θ * Real.cos θ,
        (w 0 * Real.sin θ - w 1 * Real.cos θ) ^ 2] := rfl

/-- At `θ = π / 2` and `w = ![1, 0]`, the true conjugated quadratic term
`planarRotation (π / 2) *ᵥ planarQuadField ((planarRotation (π / 2))⁻¹ *ᵥ ![1, 0])` evaluates to
`![-1, 0]`. -/
theorem planarRotation_pi_div_two_planarQuadField_eq :
    planarRotation (Real.pi / 2) *ᵥ
        planarQuadField ((planarRotation (Real.pi / 2))⁻¹ *ᵥ ![1, 0]) = ![-1, 0] := by
  rw [planarRotation_mulVec_planarQuadField_inv_mulVec, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ext i; fin_cases i <;> simp

/-- At `θ = π / 2` and `w = ![1, 0]`, the displayed expression `planarQuadDisplayedPsi`
evaluates to `![0, 1]`. -/
theorem planarQuadDisplayedPsi_pi_div_two_eq :
    planarQuadDisplayedPsi (Real.pi / 2) ![1, 0] = ![0, 1] := by
  ext i; fin_cases i <;> simp [planarQuadDisplayedPsi_def]

/-- **Discrepancy of the displayed nonlinear term `Ψ` in Example 1.** At `θ = π / 2` and
`w = ![1, 0]`, the actual conjugated quadratic term `R[θ] Φ(R[θ]⁻¹ w)` equals `![-1, 0]`, whereas
`planarQuadDisplayedPsi (π / 2) ![1, 0]` equals `![0, 1]`. -/
theorem planarRotation_planarQuadField_ne_planarQuadDisplayedPsi :
    planarRotation (Real.pi / 2) *ᵥ
        planarQuadField ((planarRotation (Real.pi / 2))⁻¹ *ᵥ ![1, 0]) ≠
      planarQuadDisplayedPsi (Real.pi / 2) ![1, 0] := by
  rw [planarRotation_pi_div_two_planarQuadField_eq, planarQuadDisplayedPsi_pi_div_two_eq]
  intro h; have h0 := congrFun h 0; norm_num at h0

/-- For the real-analytic uniform rotation `θ(t) = t` (`ω = 1`, `θ(0) = 0`) and `K = 0`, at
`t = π / 2` and `w = ![1, 0]`, the full gauge transform
`gaugeTransform (planarRotation ∘ id) planarQuadField (π / 2) ![1, 0]` evaluates to `![-1, 1]`. -/
theorem gaugeTransform_planarRotation_id_planarQuadField_pi_div_two :
    gaugeTransform (planarRotation ∘ id) planarQuadField (Real.pi / 2) ![1, 0] = ![-1, 1] := by
  have hsum : planarQuadField =
      fun x ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x + planarQuadField x := by ext x i; simp
  rw [hsum, gaugeTransform_planarRotation_add_planarQuadField,
    deriv_planarRotation_comp_mul_inv_of_hasDerivAt (hasDerivAt_id (Real.pi / 2))]
  ext i; fin_cases i <;> simp [Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- **Standing-assumption-compliant counterexample to the displayed quadratic formula in
Example 1.** For the uniform rotation `θ = id` (`θ(t) = 0 + ∫ τ in 0..t, 1`, `IsGaugeCurve
(planarRotation ∘ id)`) and the real-analytic vector field `planarQuadField` (`K = 0`), at
`t = π / 2` and `w = ![1, 0]`, the true `gaugeTransform` disagrees both with the full displayed
right-hand side `L(π / 2) w + planarQuadDisplayedPsi (π / 2) w` (`![-1, 1] ≠ ![0, 2]`) and with
`planarQuadDisplayedPsi (π / 2) w` (`![-1, 1] ≠ ![0, 1]`). -/
theorem gaugeTransform_planarRotation_id_planarQuadField_ne_displayed :
    IsGaugeCurve (planarRotation ∘ id) ∧
      AnalyticAt ℝ planarQuadField 0 ∧
      (∀ t : ℝ, id t = 0 + ∫ _τ in (0 : ℝ)..t, (1 : ℝ)) ∧
      gaugeTransform (planarRotation ∘ id) planarQuadField (Real.pi / 2) ![1, 0] ≠
        (deriv (planarRotation ∘ id) (Real.pi / 2) * (planarRotation (Real.pi / 2))⁻¹) *ᵥ ![1, 0] +
          planarQuadDisplayedPsi (Real.pi / 2) ![1, 0] ∧
      gaugeTransform (planarRotation ∘ id) planarQuadField (Real.pi / 2) ![1, 0] ≠
        planarQuadDisplayedPsi (Real.pi / 2) ![1, 0] := by
  refine ⟨isGaugeCurve_planarRotation_comp differentiable_id, analyticAt_planarQuadField 0,
    fun t ↦ by simp, ?_, ?_⟩
  · have hderiv : deriv (planarRotation ∘ id) (Real.pi / 2) * (planarRotation (Real.pi / 2))⁻¹ =
        (1 : ℝ) • Matrix.of ![![(0 : ℝ), -1], ![1, 0]] := by
      simpa only [id_eq] using
        deriv_planarRotation_comp_mul_inv_of_hasDerivAt (hasDerivAt_id (Real.pi / 2))
    rw [gaugeTransform_planarRotation_id_planarQuadField_pi_div_two, hderiv,
      planarQuadDisplayedPsi_pi_div_two_eq]
    intro h; have h0 := congrFun h 0; simp at h0
  · rw [gaugeTransform_planarRotation_id_planarQuadField_pi_div_two,
      planarQuadDisplayedPsi_pi_div_two_eq]
    intro h; have h0 := congrFun h 0; norm_num at h0

/-- When `K = [[0, 1], [-1, 0]]` cancels the rotational drift of `θ = id` (`L(t) = 0`), the full
gauge transform of `x ↦ K *ᵥ x + planarQuadField x` at `t = π / 2` and `w = ![1, 0]` equals
`![-1, 0]`, directly contrasting with `planarQuadDisplayedPsi (π / 2) ![1, 0] = ![0, 1]`. -/
theorem gaugeTransform_planarRotation_id_driftCancel_planarQuadField_pi_div_two :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
    gaugeTransform (planarRotation ∘ id) (fun x ↦ K *ᵥ x + planarQuadField x)
      (Real.pi / 2) ![1, 0] = ![-1, 0] := by
  intro K
  rw [gaugeTransform_planarRotation_add_planarQuadField,
    deriv_planarRotation_comp_mul_inv_of_hasDerivAt (hasDerivAt_id (Real.pi / 2)), id_eq,
    planarRotation_inv]
  ext i; fin_cases i <;> simp [K, planarRotation_def, Real.sin_pi_div_two, Real.cos_pi_div_two]

end PlanarRotatingFrame

end Papers.arxiv_2506_07189
