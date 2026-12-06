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
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2506_07189.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.ODE.LocalFlow
import TauCeti.Analysis.ODE.Straightening

/-!
# Gauge Transforms of Autonomous Ordinary Differential Equations: Symmetries and Normalization

This module formalizes Section 3 of Giuseppe Gaeta and Sebastian Walcher,
*On gauge transforms of autonomous ordinary differential equations* (`arXiv:2506.07189`),
establishing the transport of solution-preserving maps, symmetries, local flows, mixed and
spacetime-suspended Lie bracket identities, flow-box straightening near nonstationary points,
linear exponential symmetries, and Cauchy initial-value-problem solutions under time-dependent
linear gauge transformations.

## Main declarations

* `gaugeConjMap`, `gaugeConjOpenPartialHomeomorph`: time-parametric conjugation
  `Γ(t, x) = A(t) Φ(A(t)⁻¹ x)` of a map or vector field `Φ` by a matrix curve `A`, together with
  its bundled `OpenPartialHomeomorph` when `A(t)` is invertible.
* `SendsSolutionsOn`, `sendsSolutionsOn_of_fderiv_eq`,
  `fderiv_eq_of_sendsSolutionsOn`, `sendsSolutionsOn_iff_mapsTo_and_fderiv_eq`:
  solution-preserving predicate between autonomous ODEs and its Fréchet pushforward criterion
  `DΦ(x) f(x) = g(Φ(x))`.
* `hasDerivAt_gaugeConjMap_time`, `deriv_gaugeConjMap_time`,
  `hasFDerivAt_gaugeConjMap_space`, `fderiv_gaugeConjMap_space`: time and spatial
  derivatives of `Γ(t, x) = A(t) Φ(A(t)⁻¹ x)`.
* `hasDerivAt_gaugeConjMap_of_fderiv_eq`, `sendsSolutions_gaugeConjMap`,
  `sendsSolutions_gaugeConjMap_openPartialHomeomorph`,
  `contDiffOn_and_sendsSolutions_gaugeConjOpenPartialHomeomorph`,
  `symmetry_gaugeConjMap_openPartialHomeomorph`, `joint_nonvacuity_symmetry_transport`:
  transport of solution-preserving maps and local-diffeomorphism symmetries to gauge-transformed
  equations, together with an unconditional non-degenerate joint-hypothesis witness.
* `gaugeConjMap_flow_zero`, `hasDerivAt_gaugeConjMap_flow`,
  `hasDerivAt_gaugeConjMap_flow_zero`, `gaugeConjMap_exp_smul_mulVec`,
  `hasDerivAt_gaugeConjMap_exp_smul`, `hasDerivAt_gaugeConjMap_exp_smul_zero`:
  parametric local flow of `ĥ(t, x) = A(t) h(A(t)⁻¹ x)` and its linear matrix-exponential
  specialization `A(t) B A(t)⁻¹ x`.
* `gaugeConjMap_ne_gaugeTransform_witness`, `fderiv_gaugeTransform_space`,
  `lieBracket_gaugeConjMap_gaugeTransform`,
  `lieBracket_eq_zero_iff_lieBracket_gaugeConjMap_gaugeTransform`,
  `lieBracket_eq_zero_iff_lieBracket_gaugeConjMap_swap`,
  `suspendedConj`, `suspendedGauge`,
  `lieBracket_suspendedConj_suspendedGauge`,
  `lieBracket_suspendedConj_suspendedGauge_eq_zero_iff`: non-coincidence of `ĥ` and `h*`,
  spatial Jacobian of `f*`, mixed Lie bracket identity `[ĥ, f*]_x = D_t ĥ + [h, f]^`, three-way
  infinitesimal symmetry equivalence, and suspended `(t, x)`-spacetime Lie bracket equivalence.
* `exists_straightening_gaugeConjMap`: flow-box straightening near a nonstationary point
  `f(w) ≠ 0`, reducing `y' = f*(t, y)` locally to the inhomogeneous linear equation
  `y' = (A'(t) A(t)⁻¹) y + A(t) f(w)`.
* `lieBracket_mulVec_eq_zero_iff_sendsSolutionsOn_exp`,
  `hasDerivAt_exp_conj_gaugeTransform_of_lieBracket_eq_zero`: linear exponential symmetries
  `exp(s B)` of `x' = f(x)` and time-dependent symmetries `A(t) exp(s B) A(t)⁻¹` of `y' = f*(t, y)`.
* `cauchy_ivp_gaugeTransform_iff`, `cauchy_ivp_gaugeTransform_on_iff`,
  `cauchy_ivp_inv_mulVec_iff`: bidirectional Cauchy initial-value-problem solution
  correspondence between `z' = f(z)` and `w' = f*(t, w)`.

## Source correspondence

* Section 3.1, Proposition 1 (`\label{spmprop}`, lines 159–202): `gaugeConjMap`,
  `gaugeConjOpenPartialHomeomorph`, `SendsSolutionsOn`,
  `sendsSolutionsOn_of_fderiv_eq`, `fderiv_eq_of_sendsSolutionsOn`,
  `sendsSolutionsOn_iff_mapsTo_and_fderiv_eq`, `hasDerivAt_gaugeConjMap_time`,
  `deriv_gaugeConjMap_time`, `hasFDerivAt_gaugeConjMap_space`,
  `fderiv_gaugeConjMap_space`, `hasDerivAt_gaugeConjMap_of_fderiv_eq`,
  `sendsSolutions_gaugeConjMap`, `sendsSolutions_gaugeConjMap_openPartialHomeomorph`,
  `contDiffOn_and_sendsSolutions_gaugeConjOpenPartialHomeomorph`.
* Section 3.1, Corollary 1 (`\label{symcor}`, lines 204–206):
  `symmetry_gaugeConjMap_openPartialHomeomorph`,
  `symmetry_gaugeConjMap_openPartialHomeomorph_self`.
* Section 3.1, Corollary 2 (`\label{symcor2}`, `\eqref{locflo}`, lines 207–225):
  `gaugeConjMap_flow_zero`, `hasDerivAt_gaugeConjMap_flow`,
  `hasDerivAt_gaugeConjMap_flow_zero`, `gaugeConjMap_exp_smul_mulVec`,
  `gaugeConjMap_exp_smul_eq_exp_conj`, `hasDerivAt_gaugeConjMap_exp_smul`,
  `hasDerivAt_gaugeConjMap_exp_smul_zero`.
* Section 3.1, Remark 3 (`\eqref{liemix}`, lines 226–257):
  `gaugeConjMap_exp_smul_one_zero_ne_gaugeTransform`,
  `gaugeConjMap_ne_gaugeTransform_witness`, `hasFDerivAt_gaugeTransform_space`,
  `fderiv_gaugeTransform_space`, `lieBracket_gaugeConjMap_gaugeTransform`,
  `lieBracket_eq_zero_iff_lieBracket_gaugeConjMap_gaugeTransform`,
  `lieBracket_eq_zero_iff_lieBracket_gaugeConjMap_swap`,
  `lieBracket_gaugeConjMap_gaugeTransform_iff_swap`,
  `suspendedConj`, `suspendedGauge`, `lieBracket_suspendedConj_suspendedGauge`,
  `lieBracket_suspendedConj_suspendedGauge_eq_zero_iff`,
  `lieBracket_suspendedConj_suspendedGauge_swap_eq_zero_iff`.
* Section 3.2.1, Straightening (`\eqref{nonautostr}`, lines 262–272):
  `gaugeTransform_const`, `exists_straightening_gaugeConjMap`.
* Section 3.2.2, Linear symmetries and Poincaré–Dulac (lines 273–280):
  `lieBracket_mulVec_eq_zero_iff_exp_mulVec_eq`,
  `lieBracket_mulVec_eq_zero_iff_sendsSolutionsOn_exp`,
  `hasDerivAt_exp_conj_gaugeTransform_of_lieBracket_eq_zero`.
* Section 3.3, Explicit solutions (lines 281–283): `cauchy_ivp_gaugeTransform_iff`,
  `cauchy_ivp_gaugeTransform_on_iff`, `cauchy_ivp_inv_mulVec_iff`.

-/

@[expose] public section

open Set Filter ODE
open scoped Matrix Matrix.Norms.Operator Topology ContDiff

namespace Papers.arxiv_2506_07189

/-! ### Private Matrix-Vector Fréchet and Derivative Helpers -/

section PrivateHelpers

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

private noncomputable def matrixEntryCLM (m n : Type*) [Fintype m] [Fintype n]
    (i : m) (j : n) : Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    (fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      simpa only [one_mul] using Matrix.norm_apply_le_linfty_opNorm M i j)

private theorem inv_mulVec_mulVec_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M) (x : ι → ℝ) : M⁻¹ *ᵥ (M *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM),
    Matrix.one_mulVec]

private theorem mulVec_inv_mulVec_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M) (y : ι → ℝ) : M *ᵥ (M⁻¹ *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM),
    Matrix.one_mulVec]

private theorem hasDerivAt_comp_pi {ι : Type*} [Finite ι]
    {Φ : (ι → ℝ) → (ι → ℝ)} {u : ℝ → ι → ℝ} {u' : ι → ℝ} {t : ℝ}
    (hΦ : DifferentiableAt ℝ Φ (u t)) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ Φ (u s)) (fderiv ℝ Φ (u t) u') t := by
  let _ := Fintype.ofFinite ι
  have hu' : @HasDerivAt ℝ _ (ι → ℝ) Pi.normedAddCommGroup.toAddCommGroup
      Pi.normedSpace.toModule _ _ u u' t := by convert! hu
  convert! hΦ.hasFDerivAt.comp_hasDerivAt t hu'

private theorem hasFDerivAt_mulVec_spacetime {ι : Type*} [Fintype ι]
    {B : ℝ → Matrix ι ι ℝ} {B' : Matrix ι ι ℝ} {u : ℝ × (ι → ℝ) → (ι → ℝ)}
    {U' : ℝ × (ι → ℝ) →L[ℝ] (ι → ℝ)} {t : ℝ} {x : ι → ℝ}
    (hB : HasDerivAt B B' t) (hu : HasFDerivAt u U' (t, x)) :
    HasFDerivAt (fun p : ℝ × (ι → ℝ) ↦ B p.1 *ᵥ u p)
      ((ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).smulRight (B' *ᵥ u (t, x)) +
        (Matrix.mulVecLin (B t)).toContinuousLinearMap.comp U') (t, x) := by
  have hBij := hasDerivAt_matrix_iff.1 hB
  have hu_coord (j : ι) :
      HasFDerivAt (fun p ↦ u p j)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).comp U') (t, x) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).hasFDerivAt.comp (t, x) hu
  have hpi : HasFDerivAt (fun p : ℝ × (ι → ℝ) ↦ B p.1 *ᵥ u p)
      (ContinuousLinearMap.pi fun i ↦
        ∑ j : ι,
          (B t i j • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).comp U' +
            u (t, x) j • (ContinuousLinearMap.id ℝ ℝ).smulRight (B' i j) ∘L
              ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)))
      (t, x) := by
    refine (hasFDerivAt_pi (𝕜 := ℝ) (E := ℝ × (ι → ℝ)) (ι := ι) (F' := fun _ ↦ ℝ)).2 fun i ↦ ?_
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hB_fst : HasFDerivAt (fun p : ℝ × (ι → ℝ) ↦ B p.1 i j)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (B' i j) ∘L ContinuousLinearMap.fst ℝ ℝ (ι → ℝ))
        (t, x) := by
      have hij : @HasDerivAt ℝ _ ℝ NormedAddCommGroup.toAddCommGroup NormedSpace.toModule _ _
          (fun s ↦ B s i j) (B' i j) t := by convert! hBij i j
      exact hij.hasFDerivAt.comp (t, x) (hasFDerivAt_fst (𝕜 := ℝ))
    exact hB_fst.mul (hu_coord j)
  refine hpi.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨δt, δx⟩
  ext i
  simp only [ContinuousLinearMap.pi_apply, sum_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Pi.add_apply, Pi.smul_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end PrivateHelpers

/-! ### Section 3.1: Time-Parametric Conjugated Maps and Local Diffeomorphisms -/

section GaugeConjMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Time-parametric linear conjugation `Γ(t, x) = A t *ᵥ Φ ((A t)⁻¹ *ᵥ x)` of a map or vector field
`Φ : (ι → ℝ) → (ι → ℝ)` by a matrix curve `A : ℝ → Matrix ι ι ℝ`. -/
noncomputable def gaugeConjMap (A : ℝ → Matrix ι ι ℝ) (Φ : (ι → ℝ) → (ι → ℝ))
    (t : ℝ) (x : ι → ℝ) : ι → ℝ :=
  A t *ᵥ Φ ((A t)⁻¹ *ᵥ x)

/-- Function-level unfolding of `gaugeConjMap`. -/
theorem gaugeConjMap_def (A : ℝ → Matrix ι ι ℝ) (Φ : (ι → ℝ) → (ι → ℝ)) :
    gaugeConjMap A Φ = fun t x ↦ A t *ᵥ Φ ((A t)⁻¹ *ᵥ x) := rfl

@[simp, grind =]
theorem gaugeConjMap_apply (A : ℝ → Matrix ι ι ℝ) (Φ : (ι → ℝ) → (ι → ℝ))
    (t : ℝ) (x : ι → ℝ) :
    gaugeConjMap A Φ t x = A t *ᵥ Φ ((A t)⁻¹ *ᵥ x) := rfl

/-- When `A t` is invertible, conjugating the identity map yields the identity at `(t, x)`. -/
theorem gaugeConjMap_id {A : ℝ → Matrix ι ι ℝ} {t : ℝ} (hAt : IsUnit (A t)) (x : ι → ℝ) :
    gaugeConjMap A id t x = x :=
  mulVec_inv_mulVec_of_isUnit hAt x

/-- When `A t` is invertible, `gaugeConjMap` respects composition of maps:
`gaugeConjMap A (Ψ ∘ Φ) t x = gaugeConjMap A Ψ t (gaugeConjMap A Φ t x)`. -/
theorem gaugeConjMap_comp {A : ℝ → Matrix ι ι ℝ} (Ψ Φ : (ι → ℝ) → (ι → ℝ)) {t : ℝ}
    (hAt : IsUnit (A t)) (x : ι → ℝ) :
    gaugeConjMap A (Ψ ∘ Φ) t x = gaugeConjMap A Ψ t (gaugeConjMap A Φ t x) := by
  simp only [gaugeConjMap_apply, Function.comp_apply, inv_mulVec_mulVec_of_isUnit hAt]

/-- Conjugating a linear map `y ↦ B *ᵥ y` by `A` produces `x ↦ (A t * B * (A t)⁻¹) *ᵥ x`. -/
theorem gaugeConjMap_linear (A : ℝ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (t : ℝ) (x : ι → ℝ) :
    gaugeConjMap A (fun y ↦ B *ᵥ y) t x = (A t * B * (A t)⁻¹) *ᵥ x := by
  simp only [gaugeConjMap_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Pulling back `gaugeConjMap A Φ t x` by `(A t)⁻¹` when `IsUnit (A t)` recovers
`Φ ((A t)⁻¹ *ᵥ x)`. -/
theorem inv_mulVec_gaugeConjMap {A : ℝ → Matrix ι ι ℝ} (Φ : (ι → ℝ) → (ι → ℝ)) {t : ℝ}
    (hAt : IsUnit (A t)) (x : ι → ℝ) :
    (A t)⁻¹ *ᵥ gaugeConjMap A Φ t x = Φ ((A t)⁻¹ *ᵥ x) :=
  inv_mulVec_mulVec_of_isUnit hAt (Φ ((A t)⁻¹ *ᵥ x))

/-- Decomposition of `gaugeTransform` into the linear drift `(deriv A t * (A t)⁻¹) *ᵥ y` plus
`gaugeConjMap A f t y`. -/
theorem gaugeTransform_eq_add_gaugeConjMap (A : ℝ → Matrix ι ι ℝ) (f : (ι → ℝ) → (ι → ℝ))
    (t : ℝ) (y : ι → ℝ) :
    gaugeTransform A f t y = (deriv A t * (A t)⁻¹) *ᵥ y + gaugeConjMap A f t y := by
  rw [gaugeTransform_apply, gaugeConjMap_apply]

/-- Bundled `OpenPartialHomeomorph` on `ι → ℝ` obtained by conjugating an `OpenPartialHomeomorph`
`Φ` by `A t` when `IsUnit (A t)`. Its forward map is `gaugeConjMap A Φ t`, its inverse map is
`gaugeConjMap A Φ.symm t`, its source is `{x | (A t)⁻¹ *ᵥ x ∈ Φ.source}`, and its target is
`{y | (A t)⁻¹ *ᵥ y ∈ Φ.target}`. -/
noncomputable def gaugeConjOpenPartialHomeomorph (A : ℝ → Matrix ι ι ℝ) {t : ℝ}
    (hAt : IsUnit (A t)) (Φ : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ)) :
    OpenPartialHomeomorph (ι → ℝ) (ι → ℝ) where
  toFun := gaugeConjMap A Φ t
  invFun := gaugeConjMap A Φ.symm t
  source := {x | (A t)⁻¹ *ᵥ x ∈ Φ.source}
  target := {y | (A t)⁻¹ *ᵥ y ∈ Φ.target}
  map_source' x hx := by
    change (A t)⁻¹ *ᵥ gaugeConjMap A Φ t x ∈ Φ.target
    rw [inv_mulVec_gaugeConjMap Φ hAt]
    exact Φ.map_source hx
  map_target' y hy := by
    change (A t)⁻¹ *ᵥ gaugeConjMap A Φ.symm t y ∈ Φ.source
    rw [inv_mulVec_gaugeConjMap Φ.symm hAt]
    exact Φ.map_target hy
  left_inv' x hx := by
    rw [gaugeConjMap_apply, inv_mulVec_gaugeConjMap Φ hAt, Φ.left_inv hx,
      mulVec_inv_mulVec_of_isUnit hAt]
  right_inv' y hy := by
    rw [gaugeConjMap_apply, inv_mulVec_gaugeConjMap Φ.symm hAt, Φ.right_inv hy,
      mulVec_inv_mulVec_of_isUnit hAt]
  open_source :=
    Φ.open_source.preimage (Matrix.mulVecLin (A t)⁻¹).toContinuousLinearMap.continuous
  open_target :=
    Φ.open_target.preimage (Matrix.mulVecLin (A t)⁻¹).toContinuousLinearMap.continuous
  continuousOn_toFun :=
    (Matrix.mulVecLin (A t)).toContinuousLinearMap.continuous.comp_continuousOn
      (Φ.continuousOn.comp
        (Matrix.mulVecLin (A t)⁻¹).toContinuousLinearMap.continuous.continuousOn fun _ hx ↦ hx)
  continuousOn_invFun :=
    (Matrix.mulVecLin (A t)).toContinuousLinearMap.continuous.comp_continuousOn
      (Φ.continuousOn_symm.comp
        (Matrix.mulVecLin (A t)⁻¹).toContinuousLinearMap.continuous.continuousOn fun _ hy ↦ hy)

@[simp, grind =]
theorem gaugeConjOpenPartialHomeomorph_apply (A : ℝ → Matrix ι ι ℝ) {t : ℝ}
    (hAt : IsUnit (A t)) (Φ : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ)) (x : ι → ℝ) :
    gaugeConjOpenPartialHomeomorph A hAt Φ x = gaugeConjMap A Φ t x := rfl

@[simp, grind =]
theorem gaugeConjOpenPartialHomeomorph_symm_apply (A : ℝ → Matrix ι ι ℝ) {t : ℝ}
    (hAt : IsUnit (A t)) (Φ : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ)) (y : ι → ℝ) :
    (gaugeConjOpenPartialHomeomorph A hAt Φ).symm y = gaugeConjMap A Φ.symm t y := rfl

@[simp, grind =]
theorem gaugeConjOpenPartialHomeomorph_source (A : ℝ → Matrix ι ι ℝ) {t : ℝ}
    (hAt : IsUnit (A t)) (Φ : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ)) :
    (gaugeConjOpenPartialHomeomorph A hAt Φ).source = {x | (A t)⁻¹ *ᵥ x ∈ Φ.source} := rfl

@[simp, grind =]
theorem gaugeConjOpenPartialHomeomorph_target (A : ℝ → Matrix ι ι ℝ) {t : ℝ}
    (hAt : IsUnit (A t)) (Φ : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ)) :
    (gaugeConjOpenPartialHomeomorph A hAt Φ).target = {y | (A t)⁻¹ *ᵥ y ∈ Φ.target} := rfl

/-- If `Φ` is `C^k` on `Φ.source` and `IsUnit (A t)`, then `gaugeConjOpenPartialHomeomorph A hAt Φ`
is `C^k` on its source `{x | (A t)⁻¹ *ᵥ x ∈ Φ.source}`. -/
theorem contDiffOn_gaugeConjOpenPartialHomeomorph {k : WithTop ℕ∞}
    {A : ℝ → Matrix ι ι ℝ} {t : ℝ} (hAt : IsUnit (A t))
    {Φ : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ)} (hΦ : ContDiffOn ℝ k Φ Φ.source) :
    ContDiffOn ℝ k (gaugeConjOpenPartialHomeomorph A hAt Φ)
      (gaugeConjOpenPartialHomeomorph A hAt Φ).source :=
  (Matrix.mulVecLin (A t)).toContinuousLinearMap.contDiff.comp_contDiffOn
    (hΦ.comp (Matrix.mulVecLin (A t)⁻¹).toContinuousLinearMap.contDiff.contDiffOn fun _ hx ↦ hx)

/-- If `Φ.symm` is `C^k` on `Φ.target` and `IsUnit (A t)`, then the inverse
`(gaugeConjOpenPartialHomeomorph A hAt Φ).symm` is `C^k` on its target
`{y | (A t)⁻¹ *ᵥ y ∈ Φ.target}`. -/
theorem contDiffOn_gaugeConjOpenPartialHomeomorph_symm {k : WithTop ℕ∞}
    {A : ℝ → Matrix ι ι ℝ} {t : ℝ} (hAt : IsUnit (A t))
    {Φ : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ)} (hΦsymm : ContDiffOn ℝ k Φ.symm Φ.target) :
    ContDiffOn ℝ k (gaugeConjOpenPartialHomeomorph A hAt Φ).symm
      (gaugeConjOpenPartialHomeomorph A hAt Φ).target :=
  (Matrix.mulVecLin (A t)).toContinuousLinearMap.contDiff.comp_contDiffOn
    (hΦsymm.comp (Matrix.mulVecLin (A t)⁻¹).toContinuousLinearMap.contDiff.contDiffOn
      fun _ hy ↦ hy)

end GaugeConjMap

/-! ### Section 3.1: Solution-Preserving Maps and Differential Pushforward Criterion -/

section SendsSolutions

/-- A map `Φ : (ι → ℝ) → (ι → ℝ)` **sends solutions** of `x' = f(x)` on `U` to solutions of
`y' = g(y)` on `V` if for every time set `I ⊆ ℝ` and every trajectory `z : ℝ → (ι → ℝ)` staying in
`U` and solving `z'(t) = f(z(t))` on `I`, the image curve `Φ ∘ z` stays in `V` and solves
`(Φ ∘ z)'(t) = g(Φ(z(t)))` on `I`. -/
def SendsSolutionsOn {ι : Type*} (U V : Set (ι → ℝ)) (f g Φ : (ι → ℝ) → (ι → ℝ)) : Prop :=
  ∀ (I : Set ℝ) (z : ℝ → (ι → ℝ)),
    (∀ t ∈ I, z t ∈ U ∧ HasDerivAt z (f (z t)) t) →
      ∀ t ∈ I, Φ (z t) ∈ V ∧ HasDerivAt (Φ ∘ z) (g (Φ (z t))) t

/-- Unfolded propositional definition of `SendsSolutionsOn`. -/
theorem sendsSolutionsOn_def {ι : Type*} (U V : Set (ι → ℝ))
    (f g Φ : (ι → ℝ) → (ι → ℝ)) :
    SendsSolutionsOn U V f g Φ =
      ∀ (I : Set ℝ) (z : ℝ → (ι → ℝ)),
        (∀ t ∈ I, z t ∈ U ∧ HasDerivAt z (f (z t)) t) →
          ∀ t ∈ I, Φ (z t) ∈ V ∧ HasDerivAt (Φ ∘ z) (g (Φ (z t))) t := rfl

@[simp, grind =]
theorem sendsSolutionsOn_iff {ι : Type*} {U V : Set (ι → ℝ)}
    {f g Φ : (ι → ℝ) → (ι → ℝ)} :
    SendsSolutionsOn U V f g Φ ↔
      ∀ (I : Set ℝ) (z : ℝ → (ι → ℝ)),
        (∀ t ∈ I, z t ∈ U ∧ HasDerivAt z (f (z t)) t) →
          ∀ t ∈ I, Φ (z t) ∈ V ∧ HasDerivAt (Φ ∘ z) (g (Φ (z t))) t := Iff.rfl

/-- **Sufficiency of the Fréchet pushforward criterion.** If `MapsTo Φ U V` and at every `x ∈ U`
the map `Φ` is differentiable with `fderiv ℝ Φ x (f x) = g (Φ x)`, then
`SendsSolutionsOn U V f g Φ`. -/
theorem sendsSolutionsOn_of_fderiv_eq {ι : Type*} [Finite ι]
    {U V : Set (ι → ℝ)} {f g Φ : (ι → ℝ) → (ι → ℝ)}
    (hUV : MapsTo Φ U V)
    (hΦ : ∀ x ∈ U, DifferentiableAt ℝ Φ x ∧ fderiv ℝ Φ x (f x) = g (Φ x)) :
    SendsSolutionsOn U V f g Φ := by
  let _ := Fintype.ofFinite ι
  intro I z hz t ht
  obtain ⟨hzt, hdz⟩ := hz t ht
  obtain ⟨hdΦ, hfΦ⟩ := hΦ (z t) hzt
  have hcomp : HasDerivAt (Φ ∘ z) (g (Φ (z t))) t := by
    simpa only [Function.comp_def, hfΦ] using hasDerivAt_comp_pi hdΦ hdz
  exact ⟨hUV hzt, hcomp⟩

/-- **Necessity of the Fréchet pushforward criterion.** If `U` is open, `f` is `C¹` on `U`, `Φ` is
differentiable on `U`, and `SendsSolutionsOn U V f g Φ`, then at every `x ∈ U` one has `Φ x ∈ V`
and `fderiv ℝ Φ x (f x) = g (Φ x)`. -/
theorem mapsTo_and_fderiv_eq_of_sendsSolutionsOn {ι : Type*} [Fintype ι]
    {U V : Set (ι → ℝ)} {f g Φ : (ι → ℝ) → (ι → ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hΦ : DifferentiableOn ℝ Φ U)
    (hSends : SendsSolutionsOn U V f g Φ) :
    MapsTo Φ U V ∧ ∀ x ∈ U, fderiv ℝ Φ x (f x) = g (Φ x) := by
  have hmain : ∀ x ∈ U, Φ x ∈ V ∧ fderiv ℝ Φ x (f x) = g (Φ x) := by
    intro x hx
    obtain ⟨Ψ, _, hΨ0, _, hΨderiv⟩ :=
      exists_contDiffAt_localFlow (n := 0) f (by simpa using hf) (hU.mem_nhds hx)
    set z : ℝ → (ι → ℝ) := Ψ x
    have hz0_eq : z 0 = x := hΨ0 x
    have hev_deriv : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt z (f (z s)) s :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually hΨderiv
    have hz0_deriv : HasDerivAt z (f (z 0)) 0 := hev_deriv.self_of_nhds
    have hev_mem : ∀ᶠ s in 𝓝 (0 : ℝ), z s ∈ U :=
      hz0_deriv.continuousAt.eventually (hz0_eq.symm ▸ hU.mem_nhds hx)
    obtain ⟨I, hI_prop, hI_open, h0I⟩ := mem_nhds_iff.mp (hev_mem.and hev_deriv)
    obtain ⟨hΦz0_mem, hΦz0_deriv⟩ := hSends I z (fun t ht ↦ hI_prop ht) 0 h0I
    have hdΦ : DifferentiableAt ℝ Φ (z 0) :=
      hz0_eq.symm ▸ hΦ.differentiableAt (hU.mem_nhds hx)
    have hchain : HasDerivAt (Φ ∘ z) (fderiv ℝ Φ (z 0) (f (z 0))) 0 :=
      hdΦ.hasFDerivAt.comp_hasDerivAt 0 hz0_deriv
    rw [hz0_eq] at hΦz0_mem hΦz0_deriv hchain
    exact ⟨hΦz0_mem, hchain.unique hΦz0_deriv⟩
  exact ⟨fun x hx ↦ (hmain x hx).1, fun x hx ↦ (hmain x hx).2⟩

/-- Pointwise necessity of the differential pushforward criterion: if `U` is open, `f` is `C¹` on
`U`, `Φ` is differentiable on `U`, and `SendsSolutionsOn U V f g Φ`, then
`fderiv ℝ Φ x (f x) = g (Φ x)` for every `x ∈ U`. -/
theorem fderiv_eq_of_sendsSolutionsOn {ι : Type*} [Fintype ι]
    {U V : Set (ι → ℝ)} {f g Φ : (ι → ℝ) → (ι → ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hΦ : DifferentiableOn ℝ Φ U)
    (hSends : SendsSolutionsOn U V f g Φ) {x : ι → ℝ} (hx : x ∈ U) :
    fderiv ℝ Φ x (f x) = g (Φ x) :=
  (mapsTo_and_fderiv_eq_of_sendsSolutionsOn hU hf hΦ hSends).2 x hx

/-- **Fréchet pushforward equivalence for solution-preserving maps on open sets.** When `U` is open,
`f` is `C¹` on `U`, and `Φ` is differentiable on `U`, `SendsSolutionsOn U V f g Φ` holds if and only
if `MapsTo Φ U V` and `fderiv ℝ Φ x (f x) = g (Φ x)` for all `x ∈ U`. -/
theorem sendsSolutionsOn_iff_mapsTo_and_fderiv_eq {ι : Type*} [Fintype ι]
    {U V : Set (ι → ℝ)} {f g Φ : (ι → ℝ) → (ι → ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hΦ : DifferentiableOn ℝ Φ U) :
    SendsSolutionsOn U V f g Φ ↔
      MapsTo Φ U V ∧ ∀ x ∈ U, fderiv ℝ Φ x (f x) = g (Φ x) :=
  ⟨mapsTo_and_fderiv_eq_of_sendsSolutionsOn hU hf hΦ, fun ⟨hUV, hPush⟩ ↦
    sendsSolutionsOn_of_fderiv_eq hUV fun x hx ↦ ⟨hΦ.differentiableAt (hU.mem_nhds hx), hPush x hx⟩⟩

end SendsSolutions

/-! ### Section 3.1: Partial Derivatives of `Γ(t, x)` and Solution-Preserving Gauge Transport -/

section GaugeConjCalculusAndTransport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Time partial derivative of `gaugeConjMap`.** If `HasDerivAt A A' t`, `IsUnit (A t)`, and
`Φ` is differentiable at `(A t)⁻¹ *ᵥ x`, then `s ↦ gaugeConjMap A Φ s x` has derivative
`A' *ᵥ Φ ((A t)⁻¹ *ᵥ x) - A t *ᵥ fderiv ℝ Φ ((A t)⁻¹ *ᵥ x) (((A t)⁻¹ * A' * (A t)⁻¹) *ᵥ x)` at
`t`. -/
theorem hasDerivAt_gaugeConjMap_time {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ}
    {Φ : (ι → ℝ) → (ι → ℝ)} {t : ℝ} {x : ι → ℝ}
    (hA : HasDerivAt A A' t) (hAt : IsUnit (A t))
    (hΦ : DifferentiableAt ℝ Φ ((A t)⁻¹ *ᵥ x)) :
    HasDerivAt (fun s ↦ gaugeConjMap A Φ s x)
      (A' *ᵥ Φ ((A t)⁻¹ *ᵥ x) -
        A t *ᵥ fderiv ℝ Φ ((A t)⁻¹ *ᵥ x) (((A t)⁻¹ * A' * (A t)⁻¹) *ᵥ x)) t := by
  have hu : HasDerivAt (fun s ↦ (A s)⁻¹ *ᵥ x) (-(((A t)⁻¹ * A' * (A t)⁻¹) *ᵥ x)) t := by
    refine (hasDerivAt_mulVec (hasDerivAt_matrix_inv hA hAt) (hasDerivAt_const t x)).congr_deriv ?_
    rw [Matrix.mulVec_zero, add_zero, neg_mul, neg_mul, Matrix.neg_mulVec]
  have hΦu : HasDerivAt (fun s ↦ Φ ((A s)⁻¹ *ᵥ x))
      (-(fderiv ℝ Φ ((A t)⁻¹ *ᵥ x) (((A t)⁻¹ * A' * (A t)⁻¹) *ᵥ x))) t := by
    simpa only [map_neg] using hasDerivAt_comp_pi hΦ hu
  refine (hasDerivAt_mulVec hA hΦu).congr_deriv ?_
  rw [Matrix.mulVec_neg, sub_eq_add_neg]

/-- Pointwise `deriv` formula for `s ↦ gaugeConjMap A Φ s x` when `A` is differentiable at `t`,
`IsUnit (A t)`, and `Φ` is differentiable at `(A t)⁻¹ *ᵥ x`. -/
theorem deriv_gaugeConjMap_time {A : ℝ → Matrix ι ι ℝ} {Φ : (ι → ℝ) → (ι → ℝ)}
    {t : ℝ} {x : ι → ℝ} (hA : DifferentiableAt ℝ A t) (hAt : IsUnit (A t))
    (hΦ : DifferentiableAt ℝ Φ ((A t)⁻¹ *ᵥ x)) :
    deriv (fun s ↦ gaugeConjMap A Φ s x) t =
      deriv A t *ᵥ Φ ((A t)⁻¹ *ᵥ x) -
        A t *ᵥ fderiv ℝ Φ ((A t)⁻¹ *ᵥ x) (((A t)⁻¹ * deriv A t * (A t)⁻¹) *ᵥ x) :=
  (hasDerivAt_gaugeConjMap_time (hasDerivAt_of_differentiableAt_tvs hA) hAt hΦ).deriv

/-- **Spatial Fréchet derivative of `gaugeConjMap`.** When `Φ` is differentiable at
`(A t)⁻¹ *ᵥ x`, `gaugeConjMap A Φ t` has Fréchet derivative
`A t ∘L fderiv ℝ Φ ((A t)⁻¹ *ᵥ x) ∘L (A t)⁻¹` at `x`. -/
theorem hasFDerivAt_gaugeConjMap_space {A : ℝ → Matrix ι ι ℝ} {Φ : (ι → ℝ) → (ι → ℝ)}
    {t : ℝ} {x : ι → ℝ} (hΦ : DifferentiableAt ℝ Φ ((A t)⁻¹ *ᵥ x)) :
    HasFDerivAt (gaugeConjMap A Φ t)
      ((Matrix.mulVecLin (A t)).toContinuousLinearMap.comp
        ((fderiv ℝ Φ ((A t)⁻¹ *ᵥ x)).comp
          (Matrix.mulVecLin (A t)⁻¹).toContinuousLinearMap)) x := by
  have hin : HasFDerivAt (fun y : ι → ℝ ↦ (A t)⁻¹ *ᵥ y)
      (Matrix.mulVecLin (A t)⁻¹).toContinuousLinearMap x :=
    (Matrix.mulVecLin (A t)⁻¹).toContinuousLinearMap.hasFDerivAt
  have hout : HasFDerivAt (fun y : ι → ℝ ↦ A t *ᵥ y)
      (Matrix.mulVecLin (A t)).toContinuousLinearMap (Φ ((A t)⁻¹ *ᵥ x)) :=
    (Matrix.mulVecLin (A t)).toContinuousLinearMap.hasFDerivAt
  exact hout.comp x (hΦ.hasFDerivAt.comp x hin)

/-- Evaluation of the spatial Fréchet derivative `fderiv ℝ (gaugeConjMap A Φ t) x` on a tangent
vector `v : ι → ℝ`. -/
theorem fderiv_gaugeConjMap_space {A : ℝ → Matrix ι ι ℝ} {Φ : (ι → ℝ) → (ι → ℝ)}
    {t : ℝ} {x : ι → ℝ} (hΦ : DifferentiableAt ℝ Φ ((A t)⁻¹ *ᵥ x)) (v : ι → ℝ) :
    fderiv ℝ (gaugeConjMap A Φ t) x v =
      A t *ᵥ fderiv ℝ Φ ((A t)⁻¹ *ᵥ x) ((A t)⁻¹ *ᵥ v) := by
  rw [(hasFDerivAt_gaugeConjMap_space hΦ).fderiv]
  rfl

/-- **Total time derivative of `s ↦ gaugeConjMap A Φ s (z s)` along a curve `z`.** -/
theorem hasDerivAt_gaugeConjMap_comp {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ}
    {Φ : (ι → ℝ) → (ι → ℝ)} {z : ℝ → ι → ℝ} {z' : ι → ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hAt : IsUnit (A t))
    (hΦ : DifferentiableAt ℝ Φ ((A t)⁻¹ *ᵥ z t)) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ gaugeConjMap A Φ s (z s))
      ((A' *ᵥ Φ ((A t)⁻¹ *ᵥ z t) -
          A t *ᵥ fderiv ℝ Φ ((A t)⁻¹ *ᵥ z t) (((A t)⁻¹ * A' * (A t)⁻¹) *ᵥ z t)) +
        A t *ᵥ fderiv ℝ Φ ((A t)⁻¹ *ᵥ z t) ((A t)⁻¹ *ᵥ z')) t := by
  have hu : HasDerivAt (fun s ↦ (A s)⁻¹ *ᵥ z s)
      ((-(A t)⁻¹ * A' * (A t)⁻¹) *ᵥ z t + (A t)⁻¹ *ᵥ z') t :=
    hasDerivAt_mulVec (hasDerivAt_matrix_inv hA hAt) hz
  have hΦu := hasDerivAt_comp_pi hΦ hu
  refine (hasDerivAt_mulVec hA hΦu).congr_deriv ?_
  rw [neg_mul, neg_mul, Matrix.neg_mulVec, map_add, map_neg, Matrix.mulVec_add,
    Matrix.mulVec_neg, sub_eq_add_neg, add_assoc]

/-- **Pointwise differential chain-rule transfer for gauge-transformed solutions.** If `A` is
differentiable at `t` with `IsUnit (A t)`, `Φ` is differentiable at `(A t)⁻¹ *ᵥ z t` with
`fderiv ℝ Φ ((A t)⁻¹ *ᵥ z t) (f ((A t)⁻¹ *ᵥ z t)) = g (Φ ((A t)⁻¹ *ᵥ z t))`, and `z` solves
`HasDerivAt z (gaugeTransform A f t (z t)) t`, then `s ↦ gaugeConjMap A Φ s (z s)` solves
`HasDerivAt · (gaugeTransform A g t (gaugeConjMap A Φ t (z t))) t`. -/
theorem hasDerivAt_gaugeConjMap_of_fderiv_eq {A : ℝ → Matrix ι ι ℝ}
    {f g Φ : (ι → ℝ) → (ι → ℝ)} {z : ℝ → ι → ℝ} {t : ℝ}
    (hA : DifferentiableAt ℝ A t) (hAt : IsUnit (A t))
    (hΦ : DifferentiableAt ℝ Φ ((A t)⁻¹ *ᵥ z t))
    (hPush : fderiv ℝ Φ ((A t)⁻¹ *ᵥ z t) (f ((A t)⁻¹ *ᵥ z t)) = g (Φ ((A t)⁻¹ *ᵥ z t)))
    (hz : HasDerivAt z (gaugeTransform A f t (z t)) t) :
    HasDerivAt (fun s ↦ gaugeConjMap A Φ s (z s))
      (gaugeTransform A g t (gaugeConjMap A Φ t (z t))) t := by
  refine (hasDerivAt_gaugeConjMap_comp (hasDerivAt_of_differentiableAt_tvs hA) hAt hΦ hz
    |>.congr_deriv ?_)
  have hz' : (A t)⁻¹ *ᵥ gaugeTransform A f t (z t) =
      ((A t)⁻¹ * deriv A t * (A t)⁻¹) *ᵥ z t + f ((A t)⁻¹ *ᵥ z t) := by
    rw [gaugeTransform_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      inv_mulVec_mulVec_of_isUnit hAt]
  have hg' : gaugeTransform A g t (gaugeConjMap A Φ t (z t)) =
      deriv A t *ᵥ Φ ((A t)⁻¹ *ᵥ z t) + A t *ᵥ g (Φ ((A t)⁻¹ *ᵥ z t)) := by
    rw [gaugeTransform_apply, inv_mulVec_gaugeConjMap Φ hAt, gaugeConjMap_apply,
      Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul (A t) ((Matrix.isUnit_iff_isUnit_det (A t)).mp hAt), Matrix.mul_one]
  rw [hz', map_add, Matrix.mulVec_add, hPush, hg']
  abel

/-- **Trajectory-level gauge transport of solution-preserving maps.** If
`SendsSolutionsOn U V f g Φ` and `IsGaugeCurve A`, then for every curve `z` solving
`z' = gaugeTransform A f t z` on `I` with `(A t)⁻¹ *ᵥ z t ∈ U`, the conjugated trajectory
`s ↦ gaugeConjMap A Φ s (z s)` satisfies `(A t)⁻¹ *ᵥ gaugeConjMap A Φ t (z t) ∈ V` and solves
`y' = gaugeTransform A g t y` on `I`. -/
theorem sendsSolutions_gaugeConjMap {U V : Set (ι → ℝ)} {f g Φ : (ι → ℝ) → (ι → ℝ)}
    {A : ℝ → Matrix ι ι ℝ} (hSends : SendsSolutionsOn U V f g Φ) (hA : IsGaugeCurve A)
    {I : Set ℝ} {z : ℝ → ι → ℝ}
    (hz : ∀ t ∈ I, (A t)⁻¹ *ᵥ z t ∈ U ∧ HasDerivAt z (gaugeTransform A f t (z t)) t) :
    ∀ t ∈ I, (A t)⁻¹ *ᵥ gaugeConjMap A Φ t (z t) ∈ V ∧
      HasDerivAt (fun s ↦ gaugeConjMap A Φ s (z s))
        (gaugeTransform A g t (gaugeConjMap A Φ t (z t))) t := by
  have hu : ∀ t ∈ I, (A t)⁻¹ *ᵥ z t ∈ U ∧
      HasDerivAt (fun s ↦ (A s)⁻¹ *ᵥ z s) (f ((A t)⁻¹ *ᵥ z t)) t := fun t ht ↦
    ⟨(hz t ht).1, hasDerivAt_inv_mulVec_autonomous (hA.differentiable t) (hA.isUnit t) (hz t ht).2⟩
  have hΦu := hSends I (fun s ↦ (A s)⁻¹ *ᵥ z s) hu
  intro t ht
  rw [inv_mulVec_gaugeConjMap Φ (hA.isUnit t)]
  exact ⟨(hΦu t ht).1,
    hasDerivAt_mulVec_gaugeTransform (hA.differentiable t) (hA.isUnit t) (hΦu t ht).2⟩

/-- **Local-diffeomorphism gauge transport of solutions.** If a partial homeomorphism
`Φ : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ)` sends solutions of `x' = f(x)` on `Φ.source` to
solutions of `x' = g(x)` on `Φ.target` and `IsGaugeCurve A`, then `gaugeConjMap A Φ` sends
solutions of `y' = gaugeTransform A f t y` with `(A t)⁻¹ *ᵥ z t ∈ Φ.source` to solutions of
`y' = gaugeTransform A g t y` with `(A t)⁻¹ *ᵥ gaugeConjMap A Φ t (z t) ∈ Φ.target`. -/
theorem sendsSolutions_gaugeConjMap_openPartialHomeomorph
    {f g : (ι → ℝ) → (ι → ℝ)} {Φ : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ)}
    {A : ℝ → Matrix ι ι ℝ} (hSends : SendsSolutionsOn Φ.source Φ.target f g Φ)
    (hA : IsGaugeCurve A) {I : Set ℝ} {z : ℝ → ι → ℝ}
    (hz : ∀ t ∈ I, (A t)⁻¹ *ᵥ z t ∈ Φ.source ∧ HasDerivAt z (gaugeTransform A f t (z t)) t) :
    ∀ t ∈ I, (A t)⁻¹ *ᵥ gaugeConjMap A Φ t (z t) ∈ Φ.target ∧
      HasDerivAt (fun s ↦ gaugeConjMap A Φ s (z s))
        (gaugeTransform A g t (gaugeConjMap A Φ t (z t))) t :=
  sendsSolutions_gaugeConjMap hSends hA hz

/-- **`C¹` local-diffeomorphism gauge transport theorem.** If `Φ` is a `C¹` local diffeomorphism
(`ContDiffOn ℝ 1 Φ Φ.source` and `ContDiffOn ℝ 1 Φ.symm Φ.target`) satisfying
`SendsSolutionsOn Φ.source Φ.target f g Φ`, and `IsGaugeCurve A`, then at every time `t` the
conjugated partial homeomorphism `gaugeConjOpenPartialHomeomorph A (hA.isUnit t) Φ` is a `C¹` local
diffeomorphism, and `gaugeConjMap A Φ` transports every trajectory of `gaugeTransform A f` in its
time-dependent source to a trajectory of `gaugeTransform A g` in its time-dependent target. -/
theorem contDiffOn_and_sendsSolutions_gaugeConjOpenPartialHomeomorph
    {f g : (ι → ℝ) → (ι → ℝ)} {Φ : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ)}
    {A : ℝ → Matrix ι ι ℝ} (hΦ : ContDiffOn ℝ 1 Φ Φ.source)
    (hΦsymm : ContDiffOn ℝ 1 Φ.symm Φ.target)
    (hSends : SendsSolutionsOn Φ.source Φ.target f g Φ) (hA : IsGaugeCurve A) :
    (∀ t, ContDiffOn ℝ 1 (gaugeConjOpenPartialHomeomorph A (hA.isUnit t) Φ)
      (gaugeConjOpenPartialHomeomorph A (hA.isUnit t) Φ).source) ∧
    (∀ t, ContDiffOn ℝ 1 (gaugeConjOpenPartialHomeomorph A (hA.isUnit t) Φ).symm
      (gaugeConjOpenPartialHomeomorph A (hA.isUnit t) Φ).target) ∧
    ∀ (I : Set ℝ) (z : ℝ → ι → ℝ),
      (∀ t ∈ I, (A t)⁻¹ *ᵥ z t ∈ Φ.source ∧ HasDerivAt z (gaugeTransform A f t (z t)) t) →
      ∀ t ∈ I, (A t)⁻¹ *ᵥ gaugeConjMap A Φ t (z t) ∈ Φ.target ∧
        HasDerivAt (fun s ↦ gaugeConjMap A Φ s (z s))
          (gaugeTransform A g t (gaugeConjMap A Φ t (z t))) t :=
  ⟨fun t ↦ contDiffOn_gaugeConjOpenPartialHomeomorph (hA.isUnit t) hΦ,
    fun t ↦ contDiffOn_gaugeConjOpenPartialHomeomorph_symm (hA.isUnit t) hΦsymm,
    fun _ _ hz ↦ sendsSolutions_gaugeConjMap_openPartialHomeomorph hSends hA hz⟩

/-- **Symmetry transport for `C¹` local diffeomorphisms.** If `Φ` is a `C¹` local diffeomorphism
(`ContDiffOn ℝ 1 Φ Φ.source`, `ContDiffOn ℝ 1 Φ.symm Φ.target`) that is a symmetry of `x' = f(x)`
(`SendsSolutionsOn Φ.source Φ.target f f Φ`), and `IsGaugeCurve A`, then `gaugeConjMap A Φ` defines
a `C¹` local diffeomorphism at each time `t` and maps solutions of `y' = gaugeTransform A f t y`
satisfying `(A t)⁻¹ *ᵥ z t ∈ Φ.source` to solutions of `y' = gaugeTransform A f t y`
satisfying `(A t)⁻¹ *ᵥ gaugeConjMap A Φ t (z t) ∈ Φ.target`. -/
theorem symmetry_gaugeConjMap_openPartialHomeomorph
    {f : (ι → ℝ) → (ι → ℝ)} {Φ : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ)}
    {A : ℝ → Matrix ι ι ℝ} (hΦ : ContDiffOn ℝ 1 Φ Φ.source)
    (hΦsymm : ContDiffOn ℝ 1 Φ.symm Φ.target)
    (hSym : SendsSolutionsOn Φ.source Φ.target f f Φ) (hA : IsGaugeCurve A) :
    (∀ t, ContDiffOn ℝ 1 (gaugeConjOpenPartialHomeomorph A (hA.isUnit t) Φ)
      (gaugeConjOpenPartialHomeomorph A (hA.isUnit t) Φ).source) ∧
    (∀ t, ContDiffOn ℝ 1 (gaugeConjOpenPartialHomeomorph A (hA.isUnit t) Φ).symm
      (gaugeConjOpenPartialHomeomorph A (hA.isUnit t) Φ).target) ∧
    ∀ (I : Set ℝ) (z : ℝ → ι → ℝ),
      (∀ t ∈ I, (A t)⁻¹ *ᵥ z t ∈ Φ.source ∧ HasDerivAt z (gaugeTransform A f t (z t)) t) →
      ∀ t ∈ I, (A t)⁻¹ *ᵥ gaugeConjMap A Φ t (z t) ∈ Φ.target ∧
        HasDerivAt (fun s ↦ gaugeConjMap A Φ s (z s))
          (gaugeTransform A f t (gaugeConjMap A Φ t (z t))) t :=
  contDiffOn_and_sendsSolutions_gaugeConjOpenPartialHomeomorph hΦ hΦsymm hSym hA

/-- Trajectory-level symmetry specialization for `Φ : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ)`
satisfying `SendsSolutionsOn Φ.source Φ.source f f Φ` and `IsGaugeCurve A`. -/
theorem symmetry_gaugeConjMap_openPartialHomeomorph_self
    {f : (ι → ℝ) → (ι → ℝ)} {Φ : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ)}
    {A : ℝ → Matrix ι ι ℝ} (hSym : SendsSolutionsOn Φ.source Φ.source f f Φ)
    (hA : IsGaugeCurve A) {I : Set ℝ} {z : ℝ → ι → ℝ}
    (hz : ∀ t ∈ I, (A t)⁻¹ *ᵥ z t ∈ Φ.source ∧ HasDerivAt z (gaugeTransform A f t (z t)) t) :
    ∀ t ∈ I, (A t)⁻¹ *ᵥ gaugeConjMap A Φ t (z t) ∈ Φ.source ∧
      HasDerivAt (fun s ↦ gaugeConjMap A Φ s (z s))
        (gaugeTransform A f t (gaugeConjMap A Φ t (z t))) t :=
  sendsSolutions_gaugeConjMap hSym hA hz

/-- **Unconditional non-degenerate joint-hypothesis witness for
`symmetry_gaugeConjMap_openPartialHomeomorph`.** On `Fin 2 → ℝ`, the nonlinear autonomous vector
field `f(x₁, x₂) = (x₂² + 1, 0)`, the local horizontal translation `Φ(x) = x + (1, 0)` restricted
to the open strip `0 < x₁ < 1` (with disjoint nonempty image `1 < y₁ < 2`), and the non-constant
planar rotation gauge curve `A(t) = planarRotation t` jointly satisfy every hypothesis of
`symmetry_gaugeConjMap_openPartialHomeomorph`. -/
theorem joint_nonvacuity_symmetry_transport :
    ∃ (f : (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (Φ : OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ))
      (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      Φ.source.Nonempty ∧
      Φ.source ≠ Φ.target ∧
      ContDiffOn ℝ 1 Φ Φ.source ∧
      ContDiffOn ℝ 1 Φ.symm Φ.target ∧
      SendsSolutionsOn Φ.source Φ.target f f Φ ∧
      IsGaugeCurve A ∧
      A 0 ≠ A (Real.pi / 2) := by
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 1 ^ 2 + 1, 0]
  let v : Fin 2 → ℝ := ![1, 0]
  let Φ : OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ) :=
    { toFun := fun x ↦ x + v
      invFun := fun y ↦ y - v
      source := {x : Fin 2 → ℝ | 0 < x 0 ∧ x 0 < 1}
      target := {y : Fin 2 → ℝ | 1 < y 0 ∧ y 0 < 2}
      map_source' := fun x ⟨h0, h1⟩ ↦ by
        change 1 < (x + v) 0 ∧ (x + v) 0 < 2
        have hv0 : v 0 = 1 := rfl
        simp only [Pi.add_apply, hv0]
        constructor <;> linarith
      map_target' := fun y ⟨h1, h2⟩ ↦ by
        change 0 < (y - v) 0 ∧ (y - v) 0 < 1
        have hv0 : v 0 = 1 := rfl
        simp only [Pi.sub_apply, hv0]
        constructor <;> linarith
      left_inv' := fun x _ ↦ add_sub_cancel_right x v
      right_inv' := fun y _ ↦ sub_add_cancel y v
      open_source :=
        (isOpen_lt continuous_const (continuous_apply 0)).inter
          (isOpen_lt (continuous_apply 0) continuous_const)
      open_target :=
        (isOpen_lt continuous_const (continuous_apply 0)).inter
          (isOpen_lt (continuous_apply 0) continuous_const)
      continuousOn_toFun := (continuous_id.add continuous_const).continuousOn
      continuousOn_invFun := (continuous_id.sub continuous_const).continuousOn }
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := planarRotation ∘ id
  refine ⟨f, Φ, A, ?_, ?_, ?_, ?_, ?_, isGaugeCurve_planarRotation_comp differentiable_id, ?_⟩
  · refine ⟨![(1 : ℝ) / 2, 0], ?_⟩
    change 0 < (![(1 : ℝ) / 2, 0] : Fin 2 → ℝ) 0 ∧ (![(1 : ℝ) / 2, 0] : Fin 2 → ℝ) 0 < 1
    norm_num
  · intro heq
    have hmem : (![(1 : ℝ) / 2, 0] : Fin 2 → ℝ) ∈ Φ.source := by
      change 0 < (![(1 : ℝ) / 2, 0] : Fin 2 → ℝ) 0 ∧ (![(1 : ℝ) / 2, 0] : Fin 2 → ℝ) 0 < 1
      norm_num
    rw [heq] at hmem
    have hgt : (1 : ℝ) < (![(1 : ℝ) / 2, 0] : Fin 2 → ℝ) 0 := hmem.1
    norm_num at hgt
  · exact (contDiff_id.add contDiff_const).contDiffOn
  · exact (contDiff_id.sub contDiff_const).contDiffOn
  · refine sendsSolutionsOn_of_fderiv_eq Φ.mapsTo fun x _ ↦ ?_
    have hΦx : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y + v)
        (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) x := by
      convert! (hasFDerivAt_id (𝕜 := ℝ) x).add_const v
    refine ⟨hΦx.differentiableAt, ?_⟩
    change fderiv ℝ (fun y : Fin 2 → ℝ ↦ y + v) x (f x) = f (x + v)
    rw [hΦx.fderiv, ContinuousLinearMap.id_apply]
    have hv1 : v 1 = 0 := rfl
    ext i
    fin_cases i
    · change x 1 ^ 2 + 1 = (x 1 + v 1) ^ 2 + 1
      rw [hv1, add_zero]
    · rfl
  · intro hAeq
    have h00 := congrFun (congrFun hAeq 0) 0
    simp [A, planarRotation_def] at h00

end GaugeConjCalculusAndTransport

/-! ### Section 3.1: Parametric Local Flows and Linear Matrix-Exponential Flows -/

section ParametricFlows

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Initial condition at flow parameter `s = 0` for a conjugated flow `Γ(s, t, x) =
gaugeConjMap A (H s) t x`: if `H 0 ((A t)⁻¹ *ᵥ x) = (A t)⁻¹ *ᵥ x` and `IsUnit (A t)`, then
`gaugeConjMap A (H 0) t x = x`. -/
theorem gaugeConjMap_flow_zero {A : ℝ → Matrix ι ι ℝ} {H : ℝ → (ι → ℝ) → (ι → ℝ)}
    {t : ℝ} {x : ι → ℝ} (hAt : IsUnit (A t))
    (hH0 : H 0 ((A t)⁻¹ *ᵥ x) = (A t)⁻¹ *ᵥ x) :
    gaugeConjMap A (H 0) t x = x := by
  rw [gaugeConjMap_apply, hH0, mulVec_inv_mulVec_of_isUnit hAt]

/-- **Conjugated parametric flow differential equation.** If `IsUnit (A t)` and `r ↦ H r y` solves
`∂_r H(r, y) = h(H(r, y))` at `r = s` and `y = (A t)⁻¹ *ᵥ x`, then `r ↦ gaugeConjMap A (H r) t x`
solves `∂_r Γ(r, t, x) = gaugeConjMap A h t (Γ(r, t, x))` at `r = s` with `t` treated as a
parameter. -/
theorem hasDerivAt_gaugeConjMap_flow {A : ℝ → Matrix ι ι ℝ}
    {H : ℝ → (ι → ℝ) → (ι → ℝ)} {h : (ι → ℝ) → (ι → ℝ)} {s t : ℝ} {x : ι → ℝ}
    (hAt : IsUnit (A t))
    (hHs : HasDerivAt (fun r ↦ H r ((A t)⁻¹ *ᵥ x)) (h (H s ((A t)⁻¹ *ᵥ x))) s) :
    HasDerivAt (fun r ↦ gaugeConjMap A (H r) t x)
      (gaugeConjMap A h t (gaugeConjMap A (H s) t x)) s := by
  refine (hasDerivAt_mulVec (hasDerivAt_const s (A t)) hHs).congr_deriv ?_
  rw [Matrix.zero_mulVec, zero_add, gaugeConjMap_apply, inv_mulVec_gaugeConjMap (H s) hAt]

/-- **Infinitesimal generator of a conjugated local flow at `s = 0`.** If
`H 0 ((A t)⁻¹ *ᵥ x) = (A t)⁻¹ *ᵥ x` and `r ↦ H r ((A t)⁻¹ *ᵥ x)` has derivative
`h (H 0 ((A t)⁻¹ *ᵥ x))` at `r = 0`, then `r ↦ gaugeConjMap A (H r) t x` has derivative
`gaugeConjMap A h t x` at `r = 0`. -/
theorem hasDerivAt_gaugeConjMap_flow_zero {A : ℝ → Matrix ι ι ℝ}
    {H : ℝ → (ι → ℝ) → (ι → ℝ)} {h : (ι → ℝ) → (ι → ℝ)} {t : ℝ} {x : ι → ℝ}
    (hH0 : H 0 ((A t)⁻¹ *ᵥ x) = (A t)⁻¹ *ᵥ x)
    (hHs : HasDerivAt (fun r ↦ H r ((A t)⁻¹ *ᵥ x)) (h (H 0 ((A t)⁻¹ *ᵥ x))) 0) :
    HasDerivAt (fun r ↦ gaugeConjMap A (H r) t x) (gaugeConjMap A h t x) 0 := by
  refine (hasDerivAt_mulVec (hasDerivAt_const (0 : ℝ) (A t)) hHs).congr_deriv ?_
  rw [Matrix.zero_mulVec, zero_add, hH0, gaugeConjMap_apply]

/-- Conjugating the linear matrix-exponential flow `y ↦ NormedSpace.exp (s • B) *ᵥ y` by `A` yields
`(A t * NormedSpace.exp (s • B) * (A t)⁻¹) *ᵥ x`. -/
theorem gaugeConjMap_exp_smul_mulVec (A : ℝ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ)
    (s t : ℝ) (x : ι → ℝ) :
    gaugeConjMap A (fun y ↦ NormedSpace.exp (s • B) *ᵥ y) t x =
      (A t * NormedSpace.exp (s • B) * (A t)⁻¹) *ᵥ x :=
  gaugeConjMap_linear A (NormedSpace.exp (s • B)) t x

/-- When `IsUnit (A t)`, the conjugated linear flow `gaugeConjMap A (exp(s • B) *ᵥ ·) t x` equals
`NormedSpace.exp (s • (A t * B * (A t)⁻¹)) *ᵥ x`. -/
theorem gaugeConjMap_exp_smul_eq_exp_conj {A : ℝ → Matrix ι ι ℝ} (B : Matrix ι ι ℝ)
    {t : ℝ} (hAt : IsUnit (A t)) (s : ℝ) (x : ι → ℝ) :
    gaugeConjMap A (fun y ↦ NormedSpace.exp (s • B) *ᵥ y) t x =
      NormedSpace.exp (s • (A t * B * (A t)⁻¹)) *ᵥ x := by
  rw [gaugeConjMap_exp_smul_mulVec, ← Matrix.exp_conj (A t) (s • B) hAt,
    Matrix.mul_smul, Matrix.smul_mul]

/-- **Flow differential equation for the conjugated matrix-exponential flow.** When `IsUnit (A t)`,
`r ↦ gaugeConjMap A (fun y ↦ NormedSpace.exp (r • B) *ᵥ y) t x` solves
`∂_r Γ = (A t * B * (A t)⁻¹) *ᵥ Γ` at every flow parameter `s : ℝ`. -/
theorem hasDerivAt_gaugeConjMap_exp_smul {A : ℝ → Matrix ι ι ℝ} (B : Matrix ι ι ℝ)
    {t : ℝ} (hAt : IsUnit (A t)) (s : ℝ) (x : ι → ℝ) :
    HasDerivAt (fun r ↦ gaugeConjMap A (fun y ↦ NormedSpace.exp (r • B) *ᵥ y) t x)
      ((A t * B * (A t)⁻¹) *ᵥ
        gaugeConjMap A (fun y ↦ NormedSpace.exp (s • B) *ᵥ y) t x) s := by
  have hexp : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • B))
      (B * NormedSpace.exp (s • B)) s := hasDerivAt_exp_smul_const' B s
  have hlin : HasDerivAt (fun r ↦ NormedSpace.exp (r • B) *ᵥ ((A t)⁻¹ *ᵥ x))
      (B *ᵥ (NormedSpace.exp (s • B) *ᵥ ((A t)⁻¹ *ᵥ x))) s := by
    refine (hasDerivAt_mulVec hexp (hasDerivAt_const s ((A t)⁻¹ *ᵥ x))).congr_deriv ?_
    rw [Matrix.mulVec_zero, add_zero, ← Matrix.mulVec_mulVec]
  simpa only [gaugeConjMap_linear] using
    hasDerivAt_gaugeConjMap_flow (h := fun y ↦ B *ᵥ y) hAt hlin

/-- At `s = 0` with `IsUnit (A t)`, the conjugated matrix-exponential flow has derivative
`(A t * B * (A t)⁻¹) *ᵥ x`. -/
theorem hasDerivAt_gaugeConjMap_exp_smul_zero {A : ℝ → Matrix ι ι ℝ} (B : Matrix ι ι ℝ)
    {t : ℝ} (hAt : IsUnit (A t)) (x : ι → ℝ) :
    HasDerivAt (fun r : ℝ ↦ gaugeConjMap A (fun y ↦ NormedSpace.exp (r • B) *ᵥ y) t x)
      ((A t * B * (A t)⁻¹) *ᵥ x) 0 := by
  refine (hasDerivAt_gaugeConjMap_exp_smul B hAt 0 x).congr_deriv ?_
  rw [gaugeConjMap_exp_smul_mulVec, zero_smul, NormedSpace.exp_zero, Matrix.mul_one,
    Matrix.mul_nonsing_inv (A t) ((Matrix.isUnit_iff_isUnit_det (A t)).mp hAt), Matrix.one_mulVec]

end ParametricFlows

/-! ### Section 3.1, Remark 3: Mixed Lie Bracket Identity and Suspended Spacetime Equivalence -/

section LieBrackets

/-- Explicit non-coincidence on `Fin 2 → ℝ`: for the gauge curve `A t = exp t • 1` and `h = 0`, at
`t = 0` and `x = ![1, 0]`, `gaugeConjMap` evaluates to `0` whereas `gaugeTransform` evaluates to
`![1, 0]`. -/
theorem gaugeConjMap_exp_smul_one_zero_ne_gaugeTransform :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Real.exp t • 1
    gaugeConjMap A 0 0 ![1, 0] ≠ gaugeTransform A 0 0 ![1, 0] := by
  intro A
  have hA0 : HasDerivAt A 1 0 := by
    refine hasDerivAt_matrix_iff.2 fun i j ↦ ?_
    have hexp : @HasDerivAt ℝ _ ℝ NormedAddCommGroup.toAddCommGroup NormedSpace.toModule _ _
        Real.exp 1 0 := by
      simpa only [Real.exp_zero] using Real.hasDerivAt_exp 0
    convert! hexp.smul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j) using 1
    simp
  rw [gaugeTransform_eq_of_hasDerivAt 0 hA0]
  simp only [A, gaugeConjMap_apply, Pi.zero_apply, Matrix.mulVec_zero, Real.exp_zero, one_smul,
    inv_one, mul_one, Matrix.one_mulVec, add_zero]
  intro h
  have h0 := congrFun h 0
  norm_num at h0

/-- **Witness that `gaugeConjMap A h` is not `gaugeTransform A h` in general.** On `Fin 2 → ℝ`,
`A(t) = exp(t) • 1` and `h = 0` satisfy both `IsGaugeCurve A` and `AnalyticAt ℝ h 0`, yet
`gaugeConjMap A h ≠ gaugeTransform A h`. -/
theorem gaugeConjMap_ne_gaugeTransform_witness :
    ∃ (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (h : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      IsGaugeCurve A ∧ AnalyticAt ℝ h 0 ∧ gaugeConjMap A h ≠ gaugeTransform A h := by
  refine ⟨fun t ↦ Real.exp t • 1, 0, ?_, analyticAt_const, fun heq ↦
    gaugeConjMap_exp_smul_one_zero_ne_gaugeTransform (congrFun (congrFun heq 0) ![1, 0])⟩
  rw [isGaugeCurve_iff]
  refine ⟨?_, fun t ↦ ?_⟩
  · intro t
    have hderiv : HasDerivAt (fun s : ℝ ↦ Real.exp s • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (Real.exp t • (1 : Matrix (Fin 2) (Fin 2) ℝ)) t := by
      refine hasDerivAt_matrix_iff.2 fun i j ↦ ?_
      have hexp : @HasDerivAt ℝ _ ℝ NormedAddCommGroup.toAddCommGroup NormedSpace.toModule _ _
          Real.exp (Real.exp t) t := by convert! Real.hasDerivAt_exp t
      exact hexp.smul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
    exact hderiv.hasFDerivAt.differentiableAt
  · refine ⟨⟨Real.exp t • 1, Real.exp (-t) • 1, ?_, ?_⟩, rfl⟩
    · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Spatial Fréchet derivative of `gaugeTransform`.** When `f` is differentiable at
`(A t)⁻¹ *ᵥ x`, `gaugeTransform A f t` has Fréchet derivative
`(deriv A t * (A t)⁻¹) + A t ∘L fderiv ℝ f ((A t)⁻¹ *ᵥ x) ∘L (A t)⁻¹` at `x`. -/
theorem hasFDerivAt_gaugeTransform_space {A : ℝ → Matrix ι ι ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    {t : ℝ} {x : ι → ℝ} (hf : DifferentiableAt ℝ f ((A t)⁻¹ *ᵥ x)) :
    HasFDerivAt (gaugeTransform A f t)
      ((Matrix.mulVecLin (deriv A t * (A t)⁻¹)).toContinuousLinearMap +
        (Matrix.mulVecLin (A t)).toContinuousLinearMap.comp
          ((fderiv ℝ f ((A t)⁻¹ *ᵥ x)).comp
            (Matrix.mulVecLin (A t)⁻¹).toContinuousLinearMap)) x := by
  have heq : gaugeTransform A f t =
      fun y ↦ (deriv A t * (A t)⁻¹) *ᵥ y + gaugeConjMap A f t y :=
    funext (gaugeTransform_eq_add_gaugeConjMap A f t)
  rw [heq]
  exact (Matrix.mulVecLin (deriv A t * (A t)⁻¹)).toContinuousLinearMap.hasFDerivAt.add
    (hasFDerivAt_gaugeConjMap_space hf)

/-- Evaluation of the spatial Fréchet derivative `fderiv ℝ (gaugeTransform A f t) x` on `v`. -/
theorem fderiv_gaugeTransform_space {A : ℝ → Matrix ι ι ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    {t : ℝ} {x : ι → ℝ} (hf : DifferentiableAt ℝ f ((A t)⁻¹ *ᵥ x)) (v : ι → ℝ) :
    fderiv ℝ (gaugeTransform A f t) x v =
      (deriv A t * (A t)⁻¹) *ᵥ v + A t *ᵥ fderiv ℝ f ((A t)⁻¹ *ᵥ x) ((A t)⁻¹ *ᵥ v) := by
  rw [(hasFDerivAt_gaugeTransform_space hf).fderiv]
  rfl

/-- **Mixed Lie bracket identity between `gaugeConjMap A h t` and `gaugeTransform A f t`.** If `A`
is differentiable at `t` with `IsUnit (A t)` and `f, h` are differentiable at `(A t)⁻¹ *ᵥ x`, then
`[gaugeConjMap A h t, gaugeTransform A f t]_x = D_t (gaugeConjMap A h · x)(t) +
gaugeConjMap A [h, f] t x`. -/
theorem lieBracket_gaugeConjMap_gaugeTransform {A : ℝ → Matrix ι ι ℝ}
    {f h : (ι → ℝ) → (ι → ℝ)} {t : ℝ} {x : ι → ℝ}
    (hA : DifferentiableAt ℝ A t) (hAt : IsUnit (A t))
    (hf : DifferentiableAt ℝ f ((A t)⁻¹ *ᵥ x)) (hh : DifferentiableAt ℝ h ((A t)⁻¹ *ᵥ x)) :
    VectorField.lieBracket ℝ (gaugeConjMap A h t) (gaugeTransform A f t) x =
      deriv (fun s ↦ gaugeConjMap A h s x) t +
        gaugeConjMap A (VectorField.lieBracket ℝ h f) t x := by
  rw [VectorField.lieBracket, fderiv_gaugeTransform_space hf, fderiv_gaugeConjMap_space hh,
    deriv_gaugeConjMap_time hA hAt hh, inv_mulVec_gaugeConjMap h hAt]
  have h1 : (deriv A t * (A t)⁻¹) *ᵥ gaugeConjMap A h t x =
      deriv A t *ᵥ h ((A t)⁻¹ *ᵥ x) := by
    rw [gaugeConjMap_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul (A t) ((Matrix.isUnit_iff_isUnit_det (A t)).mp hAt), Matrix.mul_one]
  have h2 : (A t)⁻¹ *ᵥ gaugeTransform A f t x =
      ((A t)⁻¹ * deriv A t * (A t)⁻¹) *ᵥ x + f ((A t)⁻¹ *ᵥ x) := by
    rw [gaugeTransform_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      inv_mulVec_mulVec_of_isUnit hAt]
  rw [h1, h2, map_add, Matrix.mulVec_add, gaugeConjMap_apply, VectorField.lieBracket,
    Matrix.mulVec_sub]
  abel

/-- **Infinitesimal symmetry equivalence (`[h, f] = 0 ↔ [ĥ, f*]_x = D_t ĥ`).** For a gauge curve `A`
and differentiable vector fields `f, h`, `[h, f] = 0` holds if and only if
`VectorField.lieBracket ℝ (gaugeConjMap A h t) (gaugeTransform A f t) x =
deriv (fun s ↦ gaugeConjMap A h s x) t` for all `t` and `x`. -/
theorem lieBracket_eq_zero_iff_lieBracket_gaugeConjMap_gaugeTransform
    {A : ℝ → Matrix ι ι ℝ} {f h : (ι → ℝ) → (ι → ℝ)}
    (hA : IsGaugeCurve A) (hf : Differentiable ℝ f) (hh : Differentiable ℝ h) :
    VectorField.lieBracket ℝ h f = 0 ↔
      ∀ t x, VectorField.lieBracket ℝ (gaugeConjMap A h t) (gaugeTransform A f t) x =
        deriv (fun s ↦ gaugeConjMap A h s x) t := by
  refine ⟨fun h0 t x ↦ ?_, fun hcond ↦ ?_⟩
  · rw [lieBracket_gaugeConjMap_gaugeTransform (hA.differentiable t) (hA.isUnit t) (hf _) (hh _),
      h0, gaugeConjMap_apply, Pi.zero_apply, Matrix.mulVec_zero, add_zero]
  · ext y i
    have h0 := hcond 0 (A 0 *ᵥ y)
    rw [lieBracket_gaugeConjMap_gaugeTransform (hA.differentiable 0) (hA.isUnit 0) (hf _) (hh _)]
      at h0
    have hconj0 : gaugeConjMap A (VectorField.lieBracket ℝ h f) 0 (A 0 *ᵥ y) = 0 := by
      ext k
      have hk := congrFun h0 k
      simp only [Pi.add_apply, Pi.zero_apply] at hk ⊢
      linarith
    rw [gaugeConjMap_apply, inv_mulVec_mulVec_of_isUnit (hA.isUnit 0)] at hconj0
    have hy : VectorField.lieBracket ℝ h f y = 0 := by
      calc VectorField.lieBracket ℝ h f y
          = (A 0)⁻¹ *ᵥ (A 0 *ᵥ VectorField.lieBracket ℝ h f y) :=
            (inv_mulVec_mulVec_of_isUnit (hA.isUnit 0) _).symm
        _ = (A 0)⁻¹ *ᵥ 0 := by rw [hconj0]
        _ = 0 := Matrix.mulVec_zero _
    simp [hy]

/-- **Dual infinitesimal symmetry equivalence (`[h, f] = 0 ↔ [f̂, h*]_x = D_t f̂`).** By
antisymmetry of `VectorField.lieBracket`, `[h, f] = 0` is also equivalent to the swapped gauge
condition `[gaugeConjMap A f t, gaugeTransform A h t]_x = D_t (gaugeConjMap A f · x)(t)`. -/
theorem lieBracket_eq_zero_iff_lieBracket_gaugeConjMap_swap
    {A : ℝ → Matrix ι ι ℝ} {f h : (ι → ℝ) → (ι → ℝ)}
    (hA : IsGaugeCurve A) (hf : Differentiable ℝ f) (hh : Differentiable ℝ h) :
    VectorField.lieBracket ℝ h f = 0 ↔
      ∀ t x, VectorField.lieBracket ℝ (gaugeConjMap A f t) (gaugeTransform A h t) x =
        deriv (fun s ↦ gaugeConjMap A f s x) t := by
  have hswap : VectorField.lieBracket ℝ h f = 0 ↔ VectorField.lieBracket ℝ f h = 0 := by
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩ <;> ext x i <;>
      rw [VectorField.lieBracket_swap, Pi.zero_apply] <;> simp [h0]
  exact hswap.trans (lieBracket_eq_zero_iff_lieBracket_gaugeConjMap_gaugeTransform hA hh hf)

/-- Direct equivalence between `[ĥ, f*]_x = D_t ĥ` and `[f̂, h*]_x = D_t f̂` for a gauge curve `A`
and differentiable vector fields `f, h`. -/
theorem lieBracket_gaugeConjMap_gaugeTransform_iff_swap
    {A : ℝ → Matrix ι ι ℝ} {f h : (ι → ℝ) → (ι → ℝ)}
    (hA : IsGaugeCurve A) (hf : Differentiable ℝ f) (hh : Differentiable ℝ h) :
    (∀ t x, VectorField.lieBracket ℝ (gaugeConjMap A h t) (gaugeTransform A f t) x =
      deriv (fun s ↦ gaugeConjMap A h s x) t) ↔
    (∀ t x, VectorField.lieBracket ℝ (gaugeConjMap A f t) (gaugeTransform A h t) x =
      deriv (fun s ↦ gaugeConjMap A f s x) t) :=
  (lieBracket_eq_zero_iff_lieBracket_gaugeConjMap_gaugeTransform hA hf hh).symm.trans
    (lieBracket_eq_zero_iff_lieBracket_gaugeConjMap_swap hA hf hh)

/-- Suspended `(t, x)`-spacetime vector field `(0, gaugeConjMap A h t x)` on `ℝ × (ι → ℝ)`
generating the fixed-time flow of `ĥ`. -/
noncomputable def suspendedConj (A : ℝ → Matrix ι ι ℝ) (h : (ι → ℝ) → (ι → ℝ))
    (p : ℝ × (ι → ℝ)) : ℝ × (ι → ℝ) :=
  (0, gaugeConjMap A h p.1 p.2)

/-- Function-level unfolding of `suspendedConj`. -/
theorem suspendedConj_def (A : ℝ → Matrix ι ι ℝ) (h : (ι → ℝ) → (ι → ℝ)) :
    suspendedConj A h = fun p ↦ (0, gaugeConjMap A h p.1 p.2) := rfl

@[simp, grind =]
theorem suspendedConj_apply (A : ℝ → Matrix ι ι ℝ) (h : (ι → ℝ) → (ι → ℝ))
    (p : ℝ × (ι → ℝ)) :
    suspendedConj A h p = (0, gaugeConjMap A h p.1 p.2) := rfl

/-- Autonomous suspension `(1, gaugeTransform A f t x)` on `ℝ × (ι → ℝ)` of the nonautonomous ODE
`y' = gaugeTransform A f t y`. -/
noncomputable def suspendedGauge (A : ℝ → Matrix ι ι ℝ) (f : (ι → ℝ) → (ι → ℝ))
    (p : ℝ × (ι → ℝ)) : ℝ × (ι → ℝ) :=
  (1, gaugeTransform A f p.1 p.2)

/-- Function-level unfolding of `suspendedGauge`. -/
theorem suspendedGauge_def (A : ℝ → Matrix ι ι ℝ) (f : (ι → ℝ) → (ι → ℝ)) :
    suspendedGauge A f = fun p ↦ (1, gaugeTransform A f p.1 p.2) := rfl

@[simp, grind =]
theorem suspendedGauge_apply (A : ℝ → Matrix ι ι ℝ) (f : (ι → ℝ) → (ι → ℝ))
    (p : ℝ × (ι → ℝ)) :
    suspendedGauge A f p = (1, gaugeTransform A f p.1 p.2) := rfl

private theorem hasFDerivAt_gaugeConjMap_spacetime {A : ℝ → Matrix ι ι ℝ}
    {h : (ι → ℝ) → (ι → ℝ)} {t : ℝ} {x : ι → ℝ}
    (hA : DifferentiableAt ℝ A t) (hAt : IsUnit (A t))
    (hh : DifferentiableAt ℝ h ((A t)⁻¹ *ᵥ x)) :
    HasFDerivAt (fun p : ℝ × (ι → ℝ) ↦ gaugeConjMap A h p.1 p.2)
      ((ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).smulRight (deriv (fun s ↦ gaugeConjMap A h s x) t) +
        (Matrix.mulVecLin (A t)).toContinuousLinearMap.comp
          ((fderiv ℝ h ((A t)⁻¹ *ᵥ x)).comp
            (((Matrix.mulVecLin (A t)⁻¹).toContinuousLinearMap).comp
              (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))))) (t, x) := by
  have hA' := hasDerivAt_of_differentiableAt_tvs hA
  have hu := hasFDerivAt_mulVec_spacetime (hasDerivAt_matrix_inv hA' hAt)
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ι → ℝ) (p := (t, x)))
  have hhu := hh.hasFDerivAt.comp (t, x) hu
  refine (hasFDerivAt_mulVec_spacetime hA' hhu).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨δt, δx⟩
  rw [deriv_gaugeConjMap_time hA hAt hh]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, Function.comp_apply,
    ContinuousLinearMap.coe_snd', LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
    map_add, map_smul, smul_sub]
  rw [neg_mul, neg_mul, Matrix.neg_mulVec, map_neg, Matrix.mulVec_neg, smul_neg,
    sub_eq_add_neg, add_assoc]

omit [DecidableEq ι] in
private theorem hasDerivAt_deriv_matrix_of_contDiffAt_two {A : ℝ → Matrix ι ι ℝ} {t : ℝ}
    (hA : ContDiffAt ℝ 2 A t) :
    DifferentiableAt ℝ (deriv A) t := by
  have hmat : HasDerivAt (deriv A)
      (fun i j ↦ deriv (deriv fun s ↦ A s i j) t) t := by
    refine hasDerivAt_matrix_iff.2 fun i j ↦ ?_
    have hAij : ContDiffAt ℝ ((1 : ℕ) + 1) (fun s ↦ A s i j) t :=
      (matrixEntryCLM ι ι i j).contDiff.contDiffAt.comp t hA
    have hev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ A s :=
      (hA.eventually (by simp)).mono fun s hs ↦ hs.differentiableAt (by norm_num)
    have heq : (fun s ↦ deriv A s i j) =ᶠ[𝓝 t] deriv (fun s ↦ A s i j) := by
      refine hev.mono fun s hs ↦ ?_
      have h1 := hasDerivAt_matrix_iff.1 (hasDerivAt_of_differentiableAt_tvs hs) i j
      exact (deriv_of_hasDerivAt_tvs h1).symm
    have hd : DifferentiableAt ℝ (deriv fun s ↦ A s i j) t :=
      (hAij.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
        |>.clm_apply (differentiableAt_const 1) |>.congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ rfl)
    exact hd.hasDerivAt.congr_of_eventuallyEq heq
  exact hmat.hasFDerivAt.differentiableAt

/-- **Suspended spacetime Lie bracket identity.** If `A` is `C²` at `t` with `IsUnit (A t)` and
`f, h` are differentiable at `(A t)⁻¹ *ᵥ x`, then on `ℝ × (ι → ℝ)` one has
`[(0, ĥ), (1, f*)] (t, x) = (0, gaugeConjMap A [h, f] t x)`. -/
theorem lieBracket_suspendedConj_suspendedGauge {A : ℝ → Matrix ι ι ℝ}
    {f h : (ι → ℝ) → (ι → ℝ)} {t : ℝ} {x : ι → ℝ}
    (hA : ContDiffAt ℝ 2 A t) (hAt : IsUnit (A t))
    (hf : DifferentiableAt ℝ f ((A t)⁻¹ *ᵥ x)) (hh : DifferentiableAt ℝ h ((A t)⁻¹ *ᵥ x)) :
    VectorField.lieBracket ℝ (suspendedConj A h) (suspendedGauge A f) (t, x) =
      (0, gaugeConjMap A (VectorField.lieBracket ℝ h f) t x) := by
  have hAdiff : DifferentiableAt ℝ A t := hA.differentiableAt (by norm_num)
  have hA' := hasDerivAt_of_differentiableAt_tvs hAdiff
  have hA'' := hasDerivAt_of_differentiableAt_tvs (hasDerivAt_deriv_matrix_of_contDiffAt_two hA)
  have hdrift : HasDerivAt (fun s ↦ deriv A s * (A s)⁻¹)
      (deriv (deriv A) t * (A t)⁻¹ + deriv A t * (-(A t)⁻¹ * deriv A t * (A t)⁻¹)) t :=
    hA''.mul (hasDerivAt_matrix_inv hA' hAt)
  have hP : HasFDerivAt (suspendedConj A h) _ (t, x) :=
    (hasFDerivAt_const (0 : ℝ) (t, x)).prodMk
      (hasFDerivAt_gaugeConjMap_spacetime hAdiff hAt hh)
  have hQ_snd := HasFDerivAt.fun_add (hasFDerivAt_mulVec_spacetime hdrift
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ι → ℝ) (p := (t, x))))
    (hasFDerivAt_gaugeConjMap_spacetime hAdiff hAt hf)
  have hQ_eq : suspendedGauge A f = fun p : ℝ × (ι → ℝ) ↦
      (1, (deriv A p.1 * (A p.1)⁻¹) *ᵥ p.2 + gaugeConjMap A f p.1 p.2) :=
    funext fun p ↦ by rw [suspendedGauge_apply, gaugeTransform_eq_add_gaugeConjMap]
  have hQ : HasFDerivAt (suspendedGauge A f) _ (t, x) :=
    hQ_eq ▸ (hasFDerivAt_const (1 : ℝ) (t, x)).prodMk hQ_snd
  rw [VectorField.lieBracket, hQ.fderiv, hP.fderiv]
  refine Prod.ext ?_ ?_
  · simp
  · simp only [Prod.snd_sub, ContinuousLinearMap.prod_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', suspendedConj_apply,
      suspendedGauge_apply, zero_smul, zero_add, one_smul, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply]
    have hbr := lieBracket_gaugeConjMap_gaugeTransform hAdiff hAt hf hh
    rw [VectorField.lieBracket, fderiv_gaugeTransform_space hf, fderiv_gaugeConjMap_space hh] at hbr
    calc (deriv A t * (A t)⁻¹) *ᵥ gaugeConjMap A h t x +
          A t *ᵥ (fderiv ℝ f ((A t)⁻¹ *ᵥ x)) ((A t)⁻¹ *ᵥ gaugeConjMap A h t x) -
          (deriv (fun s ↦ gaugeConjMap A h s x) t +
            A t *ᵥ (fderiv ℝ h ((A t)⁻¹ *ᵥ x)) ((A t)⁻¹ *ᵥ gaugeTransform A f t x))
        = ((deriv A t * (A t)⁻¹) *ᵥ gaugeConjMap A h t x +
            A t *ᵥ (fderiv ℝ f ((A t)⁻¹ *ᵥ x)) ((A t)⁻¹ *ᵥ gaugeConjMap A h t x) -
            A t *ᵥ (fderiv ℝ h ((A t)⁻¹ *ᵥ x)) ((A t)⁻¹ *ᵥ gaugeTransform A f t x)) -
            deriv (fun s ↦ gaugeConjMap A h s x) t := by abel
      _ = gaugeConjMap A (VectorField.lieBracket ℝ h f) t x := by
          rw [hbr, add_sub_cancel_left]

/-- **Suspended spacetime Lie bracket symmetry equivalence.** If `A` is `C²` and everywhere
invertible and `f, h` are differentiable, then `[(0, ĥ), (1, f*)] = 0` on `ℝ × (ι → ℝ)` if and only
if `[h, f] = 0` on `ι → ℝ`. -/
theorem lieBracket_suspendedConj_suspendedGauge_eq_zero_iff
    {A : ℝ → Matrix ι ι ℝ} {f h : (ι → ℝ) → (ι → ℝ)}
    (hA : ContDiff ℝ 2 A) (hUnit : ∀ t, IsUnit (A t))
    (hf : Differentiable ℝ f) (hh : Differentiable ℝ h) :
    VectorField.lieBracket ℝ (suspendedConj A h) (suspendedGauge A f) = 0 ↔
      VectorField.lieBracket ℝ h f = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · ext y i
    have hp : (VectorField.lieBracket ℝ (suspendedConj A h) (suspendedGauge A f)
        (0, A 0 *ᵥ y)).2 = 0 := by rw [h0]; rfl
    rw [lieBracket_suspendedConj_suspendedGauge hA.contDiffAt (hUnit 0) (hf _) (hh _),
      gaugeConjMap_apply, inv_mulVec_mulVec_of_isUnit (hUnit 0)] at hp
    dsimp only at hp
    have hy : VectorField.lieBracket ℝ h f y = 0 := by
      calc VectorField.lieBracket ℝ h f y
          = (A 0)⁻¹ *ᵥ (A 0 *ᵥ VectorField.lieBracket ℝ h f y) :=
            (inv_mulVec_mulVec_of_isUnit (hUnit 0) _).symm
        _ = (A 0)⁻¹ *ᵥ 0 := by rw [hp]
        _ = 0 := Matrix.mulVec_zero _
    simp [hy]
  · funext ⟨t, x⟩
    rw [lieBracket_suspendedConj_suspendedGauge hA.contDiffAt (hUnit t) (hf _) (hh _), h0,
      gaugeConjMap_apply, Pi.zero_apply, Matrix.mulVec_zero]
    rfl

/-- Swapped suspended spacetime Lie bracket equivalence: `[(0, f̂), (1, h*)] = 0` on
`ℝ × (ι → ℝ)` holds if and only if `[h, f] = 0` on `ι → ℝ`. -/
theorem lieBracket_suspendedConj_suspendedGauge_swap_eq_zero_iff
    {A : ℝ → Matrix ι ι ℝ} {f h : (ι → ℝ) → (ι → ℝ)}
    (hA : ContDiff ℝ 2 A) (hUnit : ∀ t, IsUnit (A t))
    (hf : Differentiable ℝ f) (hh : Differentiable ℝ h) :
    VectorField.lieBracket ℝ (suspendedConj A f) (suspendedGauge A h) = 0 ↔
      VectorField.lieBracket ℝ h f = 0 := by
  rw [lieBracket_suspendedConj_suspendedGauge_eq_zero_iff hA hUnit hh hf]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩ <;> ext x i <;>
    rw [VectorField.lieBracket_swap, Pi.zero_apply] <;> simp [h0]

end LieBrackets

/-! ### Section 3.2.1: Straightening Near Nonstationary Points -/

section Straightening

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Gauge transform of a constant vector field `fun _ ↦ b`:
`gaugeTransform A (fun _ ↦ b) t y = (deriv A t * (A t)⁻¹) *ᵥ y + A t *ᵥ b`. -/
@[simp]
theorem gaugeTransform_const (A : ℝ → Matrix ι ι ℝ) (b : ι → ℝ) (t : ℝ) (y : ι → ℝ) :
    gaugeTransform A (fun _ ↦ b) t y = (deriv A t * (A t)⁻¹) *ᵥ y + A t *ᵥ b := by
  rw [gaugeTransform_apply]

/-- **Local straightening of gauge transforms near a nonstationary point.** Given `1 ≤ k`, a `C^k`
autonomous vector field `f` on a neighborhood `U` of `w : ι → ℝ` with `f w ≠ 0`, there exists a
`C^k` local diffeomorphism `Ψ : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ)` around `w` pushing `f`
forward to the constant vector field `fun _ ↦ f w`, such that for every gauge curve `A`,
`Δ(t, x) = gaugeConjMap A Ψ t x` sends every solution `z` of `y' = gaugeTransform A f t y` with
`(A t)⁻¹ *ᵥ z t ∈ Ψ.source` to a solution of the inhomogeneous linear ODE
`y' = (deriv A t * (A t)⁻¹) *ᵥ y + A t *ᵥ f w`. -/
theorem exists_straightening_gaugeConjMap {k : ℕ∞} (hk : 1 ≤ k)
    {f : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)} {w : ι → ℝ}
    (hf : ContDiffOn ℝ k f U) (hU : U ∈ 𝓝 w) (hfw : f w ≠ 0) :
    ∃ Ψ : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ),
      w ∈ Ψ.source ∧
      (∀ y ∈ Ψ.source, ContDiffAt ℝ k Ψ y) ∧
      (∀ z ∈ Ψ.target, ContDiffAt ℝ k Ψ.symm z) ∧
      (∀ y ∈ Ψ.source, fderiv ℝ Ψ y (f y) = f w) ∧
      SendsSolutionsOn Ψ.source Ψ.target f (fun _ ↦ f w) Ψ ∧
      ∀ (A : ℝ → Matrix ι ι ℝ), IsGaugeCurve A →
        ∀ (I : Set ℝ) (z : ℝ → ι → ℝ),
          (∀ t ∈ I, (A t)⁻¹ *ᵥ z t ∈ Ψ.source ∧ HasDerivAt z (gaugeTransform A f t (z t)) t) →
          ∀ t ∈ I, (A t)⁻¹ *ᵥ gaugeConjMap A Ψ t (z t) ∈ Ψ.target ∧
            HasDerivAt (fun s ↦ gaugeConjMap A Ψ s (z s))
              ((deriv A t * (A t)⁻¹) *ᵥ gaugeConjMap A Ψ t (z t) + A t *ᵥ f w) t := by
  obtain ⟨Ψ, hw, hΨ, hΨsymm, hfderiv⟩ :=
    TauCeti.exists_openPartialHomeomorph_fderiv_eq_const hk hf hU hfw
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by
    have h1 : (1 : WithTop ℕ∞) ≤ k := by exact_mod_cast hk
    exact (lt_of_lt_of_le zero_lt_one h1).ne'
  have hSends : SendsSolutionsOn Ψ.source Ψ.target f (fun _ ↦ f w) Ψ :=
    sendsSolutionsOn_of_fderiv_eq Ψ.mapsTo fun y hy ↦
      ⟨(hΨ y hy).differentiableAt hk0, hfderiv y hy⟩
  refine ⟨Ψ, hw, hΨ, hΨsymm, hfderiv, hSends, fun A hA I z hz t ht ↦ ?_⟩
  simpa only [gaugeTransform_const] using
    sendsSolutions_gaugeConjMap_openPartialHomeomorph hSends hA hz t ht

end Straightening

/-! ### Section 3.2.2: Linear Symmetries and Matrix-Exponential Gauge Symmetries -/

section LinearSymmetries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Equivariance characterization of `[B x, f] = 0`.** For a matrix `B : Matrix ι ι ℝ` and a
differentiable vector field `f : (ι → ℝ) → (ι → ℝ)`, `VectorField.lieBracket ℝ (B *ᵥ ·) f = 0`
holds if and only if `NormedSpace.exp (s • B) *ᵥ f x = f (NormedSpace.exp (s • B) *ᵥ x)` for all
`s : ℝ` and `x : ι → ℝ`. -/
theorem lieBracket_mulVec_eq_zero_iff_exp_mulVec_eq (B : Matrix ι ι ℝ)
    {f : (ι → ℝ) → (ι → ℝ)} (hf : Differentiable ℝ f) :
    VectorField.lieBracket ℝ (fun x ↦ B *ᵥ x) f = 0 ↔
      ∀ (s : ℝ) (x : ι → ℝ),
        NormedSpace.exp (s • B) *ᵥ f x = f (NormedSpace.exp (s • B) *ᵥ x) := by
  have hfderivB : ∀ x : ι → ℝ,
      fderiv ℝ (fun y ↦ B *ᵥ y) x = (Matrix.mulVecLin B).toContinuousLinearMap :=
    fun x ↦ (Matrix.mulVecLin B).toContinuousLinearMap.hasFDerivAt.fderiv
  refine ⟨fun hbr s x ↦ ?_, fun heq ↦ ?_⟩
  · have hDf : ∀ y, fderiv ℝ f y (B *ᵥ y) = B *ᵥ f y := by
      intro y
      have hy := congrFun hbr y
      rw [VectorField.lieBracket, hfderivB y, Pi.zero_apply, sub_eq_zero] at hy
      exact hy
    set φ : ℝ → ι → ℝ := fun r ↦
      NormedSpace.exp (r • (-B)) *ᵥ f (NormedSpace.exp (r • B) *ᵥ x)
    have hφ_deriv : ∀ r : ℝ, HasDerivAt φ 0 r := by
      intro r
      have hexp_pos : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • B))
          (B * NormedSpace.exp (r • B)) r := by
        convert! hasDerivAt_exp_smul_const' B r
      have hy : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • B) *ᵥ x)
          (B *ᵥ (NormedSpace.exp (r • B) *ᵥ x)) r := by
        refine (hasDerivAt_mulVec hexp_pos (hasDerivAt_const r x)).congr_deriv ?_
        rw [Matrix.mulVec_zero, add_zero, ← Matrix.mulVec_mulVec]
      have hfy : HasDerivAt (fun τ : ℝ ↦ f (NormedSpace.exp (τ • B) *ᵥ x))
          (B *ᵥ f (NormedSpace.exp (r • B) *ᵥ x)) r := by
        rw [← hDf (NormedSpace.exp (r • B) *ᵥ x)]
        exact hasDerivAt_comp_pi (hf _) hy
      have hexp_neg : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • (-B)))
          (NormedSpace.exp (r • (-B)) * (-B)) r := by
        convert! hasDerivAt_exp_smul_const (-B) r
      refine (hasDerivAt_mulVec hexp_neg hfy).congr_deriv ?_
      rw [mul_neg, Matrix.neg_mulVec, Matrix.mulVec_mulVec, neg_add_cancel]
    have hconst : φ s = φ 0 :=
      is_const_of_deriv_eq_zero (fun r ↦ (hφ_deriv r).differentiableAt)
        (fun r ↦ (hφ_deriv r).deriv) s 0
    have hφ0 : φ 0 = f x := by
      simp [φ]
    rw [hφ0] at hconst
    have hcomm : Commute (s • B) (s • (-B)) :=
      ((Commute.refl B).neg_right.smul_left s).smul_right s
    have hmul : NormedSpace.exp (s • B) * NormedSpace.exp (s • (-B)) = 1 := by
      rw [← Matrix.exp_add_of_commute _ _ hcomm, smul_neg, add_neg_cancel, NormedSpace.exp_zero]
    calc NormedSpace.exp (s • B) *ᵥ f x
        = NormedSpace.exp (s • B) *ᵥ φ s := by rw [hconst]
      _ = (NormedSpace.exp (s • B) * NormedSpace.exp (s • (-B))) *ᵥ
            f (NormedSpace.exp (s • B) *ᵥ x) := by
          simp only [φ, Matrix.mulVec_mulVec]
      _ = f (NormedSpace.exp (s • B) *ᵥ x) := by rw [hmul, Matrix.one_mulVec]
  · ext x i
    have hexp0 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • B)) B 0 := by
      simpa only [zero_smul, NormedSpace.exp_zero, mul_one] using
        (by convert! hasDerivAt_exp_smul_const' B (0 : ℝ) :
          HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • B))
            (B * NormedSpace.exp ((0 : ℝ) • B)) 0)
    have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • B) *ᵥ f x) (B *ᵥ f x) 0 := by
      refine (hasDerivAt_mulVec hexp0 (hasDerivAt_const (0 : ℝ) (f x))).congr_deriv ?_
      rw [Matrix.mulVec_zero, add_zero]
    have hx0 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • B) *ᵥ x) (B *ᵥ x) 0 := by
      refine (hasDerivAt_mulVec hexp0 (hasDerivAt_const (0 : ℝ) x)).congr_deriv ?_
      rw [Matrix.mulVec_zero, add_zero]
    have h2 : HasDerivAt (fun s : ℝ ↦ f (NormedSpace.exp (s • B) *ᵥ x))
        (fderiv ℝ f x (B *ᵥ x)) 0 := by
      simpa only [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] using
        hasDerivAt_comp_pi (hf _) hx0
    have hfun : (fun s : ℝ ↦ NormedSpace.exp (s • B) *ᵥ f x) =
        fun s : ℝ ↦ f (NormedSpace.exp (s • B) *ᵥ x) := funext fun s ↦ heq s x
    rw [hfun] at h1
    have huniq := h2.unique h1
    rw [VectorField.lieBracket, hfderivB x]
    change (fderiv ℝ f x (B *ᵥ x) - B *ᵥ f x) i = 0
    rw [huniq, sub_self, Pi.zero_apply]

/-- **Linear symmetry equivalence (`[B x, f] = 0 ↔ ∀ s, exp(s • B)` preserves solutions of `f`).**
For `B : Matrix ι ι ℝ` and a `C¹` vector field `f : (ι → ℝ) → (ι → ℝ)`,
`VectorField.lieBracket ℝ (fun x ↦ B *ᵥ x) f = 0` holds if and only if for every `s : ℝ`,
`x ↦ NormedSpace.exp (s • B) *ᵥ x` sends solutions of `x' = f(x)` to solutions of `x' = f(x)`. -/
theorem lieBracket_mulVec_eq_zero_iff_sendsSolutionsOn_exp (B : Matrix ι ι ℝ)
    {f : (ι → ℝ) → (ι → ℝ)} (hf : ContDiff ℝ 1 f) :
    VectorField.lieBracket ℝ (fun x ↦ B *ᵥ x) f = 0 ↔
      ∀ s : ℝ, SendsSolutionsOn univ univ f f (fun x ↦ NormedSpace.exp (s • B) *ᵥ x) := by
  rw [lieBracket_mulVec_eq_zero_iff_exp_mulVec_eq B (hf.differentiable one_ne_zero)]
  refine forall_congr' fun s ↦ ?_
  let hlin : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    (Matrix.mulVecLin (NormedSpace.exp (s • B))).toContinuousLinearMap
  have hdiff : DifferentiableOn ℝ (fun x ↦ NormedSpace.exp (s • B) *ᵥ x) univ :=
    hlin.differentiable.differentiableOn
  have hfderiv_lin : ∀ x : ι → ℝ,
      fderiv ℝ (fun y ↦ NormedSpace.exp (s • B) *ᵥ y) x = hlin :=
    fun _ ↦ hlin.hasFDerivAt.fderiv
  rw [sendsSolutionsOn_iff_mapsTo_and_fderiv_eq isOpen_univ hf.contDiffOn hdiff]
  refine ⟨fun h ↦ ⟨mapsTo_univ _ _, fun x _ ↦ ?_⟩, fun ⟨_, h⟩ x ↦ ?_⟩
  · rw [hfderiv_lin x]
    exact h x
  · have hx := h x (mem_univ x)
    rwa [hfderiv_lin x] at hx

/-- **Matrix-exponential symmetry transfer to gauge transforms.** If `ContDiff ℝ 1 f`,
`VectorField.lieBracket ℝ (fun x ↦ B *ᵥ x) f = 0`, and `IsGaugeCurve A`, then for every `s : ℝ`
and every solution `z` of `y' = gaugeTransform A f t y` on `I`, the time-dependently transformed
curve `t ↦ (A t * NormedSpace.exp (s • B) * (A t)⁻¹) *ᵥ z t` also solves
`y' = gaugeTransform A f t y` on `I`. -/
theorem hasDerivAt_exp_conj_gaugeTransform_of_lieBracket_eq_zero
    {B : Matrix ι ι ℝ} {f : (ι → ℝ) → (ι → ℝ)} {A : ℝ → Matrix ι ι ℝ}
    (hf : ContDiff ℝ 1 f) (hBf : VectorField.lieBracket ℝ (fun x ↦ B *ᵥ x) f = 0)
    (hA : IsGaugeCurve A) (s : ℝ) {I : Set ℝ} {z : ℝ → ι → ℝ}
    (hz : ∀ t ∈ I, HasDerivAt z (gaugeTransform A f t (z t)) t) :
    ∀ t ∈ I, HasDerivAt (fun τ ↦ (A τ * NormedSpace.exp (s • B) * (A τ)⁻¹) *ᵥ z τ)
      (gaugeTransform A f t ((A t * NormedSpace.exp (s • B) * (A t)⁻¹) *ᵥ z t)) t := by
  have hSends := (lieBracket_mulVec_eq_zero_iff_sendsSolutionsOn_exp B hf).mp hBf s
  have htr := sendsSolutions_gaugeConjMap hSends hA (I := I) (z := z)
    fun t ht ↦ ⟨mem_univ _, hz t ht⟩
  intro t ht
  simpa only [gaugeConjMap_exp_smul_mulVec] using (htr t ht).2

end LinearSymmetries

/-! ### Section 3.3: Explicit Solutions and Cauchy Initial-Value-Problem Correspondence -/

section ExplicitSolutions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Bidirectional Cauchy initial-value-problem correspondence for gauge curves.** For a gauge
curve `A : ℝ → Matrix ι ι ℝ`, a curve `z : ℝ → ι → ℝ` solves `z' = f(z)` on `I` with initial
condition `z t₀ = (A t₀)⁻¹ *ᵥ y₀` if and only if `w(t) := A t *ᵥ z t` solves
`w' = gaugeTransform A f t w` on `I` with `w t₀ = y₀`. -/
theorem cauchy_ivp_gaugeTransform_iff {A : ℝ → Matrix ι ι ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    (hA : IsGaugeCurve A) {I : Set ℝ} {z : ℝ → ι → ℝ} (t₀ : ℝ) (y₀ : ι → ℝ) :
    ((∀ t ∈ I, HasDerivAt z (f (z t)) t) ∧ z t₀ = (A t₀)⁻¹ *ᵥ y₀) ↔
      ((∀ t ∈ I, HasDerivAt (fun s ↦ A s *ᵥ z s) (gaugeTransform A f t (A t *ᵥ z t)) t) ∧
        A t₀ *ᵥ z t₀ = y₀) := by
  refine and_congr ?_ ?_
  · exact forall₂_congr fun t _ ↦
      (hasDerivAt_mulVec_gaugeTransform_iff (hA.differentiable t) (hA.isUnit t)).symm
  · refine ⟨fun h ↦ by rw [h, mulVec_inv_mulVec_of_isUnit (hA.isUnit t₀)],
      fun h ↦ by rw [← h, inv_mulVec_mulVec_of_isUnit (hA.isUnit t₀)]⟩

/-- **Localized Cauchy initial-value-problem correspondence on `I` and `U`.** When `A` is
differentiable and invertible on `I` and `t₀ ∈ I`, `z` stays in `U` and solves `z' = f(z)` on `I`
with `z t₀ = (A t₀)⁻¹ *ᵥ y₀` if and only if `w(t) := A t *ᵥ z t` satisfies `(A t)⁻¹ *ᵥ w t ∈ U`
and solves `w' = gaugeTransform A f t w` on `I` with `w t₀ = y₀`. -/
theorem cauchy_ivp_gaugeTransform_on_iff {A : ℝ → Matrix ι ι ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    {I : Set ℝ} {U : Set (ι → ℝ)} {z : ℝ → ι → ℝ} {t₀ : ℝ}
    (hA : ∀ t ∈ I, DifferentiableAt ℝ A t) (hUnit : ∀ t ∈ I, IsUnit (A t))
    (ht₀ : t₀ ∈ I) (y₀ : ι → ℝ) :
    ((∀ t ∈ I, z t ∈ U ∧ HasDerivAt z (f (z t)) t) ∧ z t₀ = (A t₀)⁻¹ *ᵥ y₀) ↔
      ((∀ t ∈ I, (A t)⁻¹ *ᵥ (A t *ᵥ z t) ∈ U ∧
          HasDerivAt (fun s ↦ A s *ᵥ z s) (gaugeTransform A f t (A t *ᵥ z t)) t) ∧
        A t₀ *ᵥ z t₀ = y₀) := by
  refine and_congr (forall_mem_hasDerivAt_gaugeTransform_iff hA hUnit) ?_
  exact ⟨fun h ↦ by rw [h, mulVec_inv_mulVec_of_isUnit (hUnit t₀ ht₀)],
    fun h ↦ by rw [← h, inv_mulVec_mulVec_of_isUnit (hUnit t₀ ht₀)]⟩

/-- **Inverse Cauchy initial-value-problem correspondence.** For a gauge curve `A` and any curve
`w : ℝ → ι → ℝ`, `w` solves `w' = gaugeTransform A f t w` on `I` with `w t₀ = y₀` if and only if
`z(t) := (A t)⁻¹ *ᵥ w t` solves `z' = f(z)` on `I` with `z t₀ = (A t₀)⁻¹ *ᵥ y₀`. -/
theorem cauchy_ivp_inv_mulVec_iff {A : ℝ → Matrix ι ι ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    (hA : IsGaugeCurve A) {I : Set ℝ} {w : ℝ → ι → ℝ} (t₀ : ℝ) (y₀ : ι → ℝ) :
    ((∀ t ∈ I, HasDerivAt w (gaugeTransform A f t (w t)) t) ∧ w t₀ = y₀) ↔
      ((∀ t ∈ I, HasDerivAt (fun s ↦ (A s)⁻¹ *ᵥ w s) (f ((A t)⁻¹ *ᵥ w t)) t) ∧
        (A t₀)⁻¹ *ᵥ w t₀ = (A t₀)⁻¹ *ᵥ y₀) := by
  have hw_eq : w = fun s ↦ A s *ᵥ ((A s)⁻¹ *ᵥ w s) :=
    funext fun s ↦ (mulVec_inv_mulVec_of_isUnit (hA.isUnit s) (w s)).symm
  refine and_congr ?_ ?_
  · refine forall₂_congr fun t _ ↦ ?_
    conv_lhs => rw [hw_eq]
    exact hasDerivAt_mulVec_gaugeTransform_iff (hA.differentiable t) (hA.isUnit t)
  · exact ⟨fun h ↦ by rw [h], fun h ↦ by
      calc w t₀ = A t₀ *ᵥ ((A t₀)⁻¹ *ᵥ w t₀) :=
            (mulVec_inv_mulVec_of_isUnit (hA.isUnit t₀) (w t₀)).symm
        _ = A t₀ *ᵥ ((A t₀)⁻¹ *ᵥ y₀) := by rw [h]
        _ = y₀ := mulVec_inv_mulVec_of_isUnit (hA.isUnit t₀) y₀⟩

end ExplicitSolutions

end Papers.arxiv_2506_07189
