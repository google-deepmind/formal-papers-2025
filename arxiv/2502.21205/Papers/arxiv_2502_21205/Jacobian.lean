module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gian Paolo Leonardi and Giacomo Vianello, "Stability of axial free-boundary hyperplanes in
circular cones", arXiv:2502.21205v3, https://arxiv.org/abs/2502.21205 (DOI:
https://doi.org/10.1007/s00526-025-03145-9). Original paper copyright (c) 2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2502_21205.Determinant
public import Papers.arxiv_2502_21205.Foliation

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Analysis.InnerProductSpace.NormDet

/-!
# Flow Partial Derivatives and Jacobian Expansion in Circular Cones (`arXiv:2502.21205v3`)

Computes the Fréchet derivative and coordinate partial derivatives of the free-boundary-preserving
deformation flow `Φ[f](x, t)` in the `(n + 1)`-dimensional circular cone `Ω_λ` (`n = d + 1`),
derives the quadratic expansion in `t²` of the squared Jacobian `J[f](x, t)²`, establishes the
support, pointwise-limit, and global uniform boundedness properties of the remainder `R[f](x, t)`,
and records the `s = t²` difference-quotient asymptotics used for the second variation of area.

## Main declarations

* `Papers.arxiv_2502_21205.partialDerivSlice`, `Papers.arxiv_2502_21205.partialDerivSlice_def`:
  coordinate partial derivative `∂_j f(x)` along the `j`-th standard basis vector of
  `EuclideanSpace ℝ (Fin (d + 1))`.
* `Papers.arxiv_2502_21205.flowAlpha`, `Papers.arxiv_2502_21205.flowBeta`,
  `Papers.arxiv_2502_21205.flowRemainder`:
  coefficients `α_j(x, t)`, `β_j(x, t)` of `∂_j Φ[f](x, t)` and remainder `R[f](x, t)`.
* `Papers.arxiv_2502_21205.flowDiffSet`, `Papers.arxiv_2502_21205.volume_sliceHoriz_eq_zero`,
  `Papers.arxiv_2502_21205.ae_differentiableAt_and_sliceHoriz_ne_zero`,
  `Papers.arxiv_2502_21205.volume_coneSlice_diff_flowDiffSet_eq_zero`:
  full-measure differentiability locus `Δ_f` in `coneSlice d lam` for `1 ≤ d`.
* `Papers.arxiv_2502_21205.differentiableAt_deformationFlow_cone`,
  `Papers.arxiv_2502_21205.fderiv_deformationFlow_cone`,
  `Papers.arxiv_2502_21205.fderiv_deformationFlow_cone_castSucc`,
  `Papers.arxiv_2502_21205.fderiv_deformationFlow_cone_last`,
  `Papers.arxiv_2502_21205.fderiv_deformationFlow_cone_of_mem_flowDiffSet`:
  partial-derivative formulas for `x ↦ Φ[f](x, t)` in `Ω_λ`.
* `Papers.arxiv_2502_21205.flowJacobian_sq_eq_cone`,
  `Papers.arxiv_2502_21205.flowJacobian_sq_eq_cone_of_mem_flowDiffSet`,
  `Papers.arxiv_2502_21205.ae_flowJacobian_sq_eq_cone`,
  `Papers.arxiv_2502_21205.jacobian_sq_expansion`:
  quadratic expansion of `J[f](x, t)²` and properties of `R[f](x, t)`.
* `Papers.arxiv_2502_21205.sliceSupport_flowRemainder_subset`,
  `Papers.arxiv_2502_21205.tendsto_flowRemainder_div_sq_nhds_zero`,
  `Papers.arxiv_2502_21205.ae_tendsto_flowRemainder_div_sq`,
  `Papers.arxiv_2502_21205.abs_flowRemainder_div_sq_le`:
  support inclusion, almost-everywhere vanishing limit, and global `L^∞` bound for
  `R[f](x, t) / t²`.
* `Papers.arxiv_2502_21205.squaredJacobianSlope`,
  `Papers.arxiv_2502_21205.measurable_squaredJacobianSlope`,
  `Papers.arxiv_2502_21205.abs_sqrt_mul_squaredJacobianSlope_le`,
  `Papers.arxiv_2502_21205.ae_tendsto_sqrt_mul_squaredJacobianSlope`:
  measurability, uniform bound, and almost-everywhere limit of `√s · (J[f](x, √s)² - 1) / s` as
  `s → 0⁺`.
* `Papers.arxiv_2502_21205.sliceHoriz_div_norm_ne_div_norm_slice`,
  `Papers.arxiv_2502_21205.cone_de_i_literal_norm_counterexample`,
  `Papers.arxiv_2502_21205.cone_not_differentiableAt_vertical_axis_counterexample`:
  concrete witnesses illustrating the horizontal-norm `‖x'‖` vs full-norm `‖x‖` typographical
  distinction in Section 3.

## Source correspondence

* `ArXiv_resub_14_09_25.tex`:
  * Section 3, `Δ_f` and `ℋ^n(Σ \ Δ_f) = 0`:
    `Papers.arxiv_2502_21205.flowDiffSet`,
    `Papers.arxiv_2502_21205.ae_differentiableAt_and_sliceHoriz_ne_zero`,
    `Papers.arxiv_2502_21205.volume_coneSlice_diff_flowDiffSet_eq_zero`.
  * Section 3, Eq. (3.5) (`ArXiv_resub_14_09_25.tex:357`):
    `Papers.arxiv_2502_21205.partialDerivSlice`,
    `Papers.arxiv_2502_21205.flowAlpha`, `Papers.arxiv_2502_21205.flowBeta`,
    `Papers.arxiv_2502_21205.fderiv_deformationFlow_cone`,
    `Papers.arxiv_2502_21205.fderiv_deformationFlow_cone_castSucc`,
    `Papers.arxiv_2502_21205.fderiv_deformationFlow_cone_last`,
    `Papers.arxiv_2502_21205.fderiv_deformationFlow_cone_of_mem_flowDiffSet`.
  * Section 3, Eq. (3.11) (`ArXiv_resub_14_09_25.tex:389`): `Papers.arxiv_2502_21205.flowRemainder`,
    `Papers.arxiv_2502_21205.flowJacobian_sq_eq_cone`,
    `Papers.arxiv_2502_21205.jacobian_sq_expansion`,
    `Papers.arxiv_2502_21205.sliceSupport_flowRemainder_subset`,
    `Papers.arxiv_2502_21205.tendsto_flowRemainder_div_sq_nhds_zero`,
    `Papers.arxiv_2502_21205.ae_tendsto_flowRemainder_div_sq`,
    `Papers.arxiv_2502_21205.abs_flowRemainder_div_sq_le`,
    `Papers.arxiv_2502_21205.tendsto_flowAlpha_castSucc_nhds_zero`,
    `Papers.arxiv_2502_21205.tendsto_flowAlpha_last_div_nhds_zero`,
    `Papers.arxiv_2502_21205.abs_flowAlpha_last_div_le`.

## Formalization Notes

* In Eqs. (3.1) and (3.3) (`ArXiv_resub_14_09_25.tex:337–352`) of `arXiv:2502.21205v3`, the term
  expanding `-∂_i ω_λ(x', 0) = -∂_i (λ |x'|)` is printed as `-λ x_i / |x|` rather than
  `-λ x_i / |x'|`, and the singular set in `Δ_f` and Eqs. (3.9)–(3.10) is written with
  `x ≠ 0` rather than `x' ≠ 0` (also Eq. (3.11) divides by `t` rather than `|t|` for
  negative `t`). On `Σ = coneSlice d lam` with `λ > 0`, every point with `x_i ≠ 0` has `|x| > |x'|`
  (`Papers.arxiv_2502_21205.sliceHoriz_div_norm_ne_div_norm_slice`,
  `Papers.arxiv_2502_21205.cone_de_i_literal_norm_counterexample`), and points on the vertical
  axis `x' = 0` inside `Σ` satisfy `x ≠ 0` while `y ↦ |y'|` is non-differentiable there
  (`Papers.arxiv_2502_21205.cone_not_differentiableAt_vertical_axis_counterexample`). Using
  `‖sliceHoriz x‖` (`|x'|`) in `Papers.arxiv_2502_21205.flowAlpha` and `sliceHoriz x ≠ 0`
  (`x' ≠ 0`) in `Papers.arxiv_2502_21205.flowDiffSet` restores all identities and limits verbatim,
  since `{x | x' = 0}` has measure zero in `ℝ^{d+1}` whenever `1 ≤ d` (`n ≥ 2`).
-/

public section

open MeasureTheory Measure Set TopologicalSpace Filter
open scoped NNReal ENNReal Topology Gradient RealInnerProductSpace

namespace Papers.arxiv_2502_21205

section PartialDerivatives

variable {d : ℕ}

/-! ### Coordinate partial derivatives and gradient on the axial slice -/

/-- Coordinate partial derivative `∂_j f(x)` of `f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ` along the
`j`-th standard basis vector. -/
noncomputable def partialDerivSlice (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (j : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

/-- Definitional equation for `partialDerivSlice`. -/
theorem partialDerivSlice_def (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (j : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    partialDerivSlice f j x = fderiv ℝ f x (EuclideanSpace.single j 1) := by
  rfl

@[simp, grind =]
theorem gradient_apply_eq_partialDerivSlice (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin (d + 1)) :
    ∇ f x j = partialDerivSlice f j x := by
  have h := inner_gradient_left (𝕜 := ℝ) (f := f) (x := x) (y := EuclideanSpace.single j 1)
  rw [EuclideanSpace.inner_single_right] at h
  simpa [partialDerivSlice_def] using h

/-- Euclidean Parseval identity `‖∇ f(x)‖² = ∑ j, (∂_j f(x))²` on `EuclideanSpace ℝ (Fin (d + 1))`.
-/
theorem norm_sq_gradient_eq_sum_partialDerivSlice_sq (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖∇ f x‖ ^ 2 = ∑ j : Fin (d + 1), partialDerivSlice f j x ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp

/-- The Euclidean norm of `∇ f x` equals the operator norm of `fderiv ℝ f x`. -/
theorem norm_gradient_eq_norm_fderiv_slice (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖∇ f x‖ = ‖fderiv ℝ f x‖ := by
  rw [← (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).norm_map (∇ f x),
    toDual_gradient]

/-- Local Lipschitz bound `‖∇ f(x)‖ ≤ L` when `f` is `L`-Lipschitz on a neighborhood of `x`. -/
theorem norm_gradient_le_of_lipschitzOnWith {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin (d + 1)))} {x : EuclideanSpace ℝ (Fin (d + 1))} {L : ℝ≥0}
    (hs : s ∈ 𝓝 x) (hf : LipschitzOnWith L f s) :
    ‖∇ f x‖ ≤ L := by
  rw [norm_gradient_eq_norm_fderiv_slice]
  exact norm_fderiv_le_of_lipschitzOn ℝ hs hf

/-- Local Lipschitz bound `|∂_j f(x)| ≤ L` when `f` is `L`-Lipschitz on a neighborhood of `x`. -/
theorem abs_partialDerivSlice_le_of_lipschitzOnWith {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin (d + 1)))} {x : EuclideanSpace ℝ (Fin (d + 1))} {L : ℝ≥0}
    (hs : s ∈ 𝓝 x) (hf : LipschitzOnWith L f s) (j : Fin (d + 1)) :
    |partialDerivSlice f j x| ≤ L := by
  calc |partialDerivSlice f j x|
      = |(∇ f x) j| := by rw [gradient_apply_eq_partialDerivSlice]
    _ = ‖(∇ f x) j‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖∇ f x‖ := PiLp.norm_apply_le (∇ f x) j
    _ ≤ L := norm_gradient_le_of_lipschitzOnWith hs hf

@[simp]
theorem partialDerivSlice_zero (j : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    partialDerivSlice (0 : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) j x = 0 := by
  simp [partialDerivSlice_def]

/-- Outside `sliceSupport ω f` inside the open slice `axialSlice ω`, every coordinate partial
derivative `∂_j f(x)` vanishes. -/
theorem partialDerivSlice_eq_zero_of_notMem_sliceSupport {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hω : Continuous (Function.uncurry ω)) {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ axialSlice ω \ sliceSupport ω f)
    (j : Fin (d + 1)) :
    partialDerivSlice f j x = 0 := by
  rw [partialDerivSlice_def, fderiv_eq_zero_of_notMem_sliceSupport hω hx, zero_apply]

/-- `∇ f` is Borel measurable on `EuclideanSpace ℝ (Fin (d + 1))` for every function `f`. -/
@[fun_prop]
theorem measurable_gradient_slice (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    Measurable (∇ f) := by
  have h : ∇ f =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm ∘ fderiv ℝ f := rfl
  rw [h]
  exact (InnerProductSpace.toDual ℝ _).symm.continuous.measurable.comp (measurable_fderiv ℝ f)

/-- Every coordinate partial derivative `partialDerivSlice f j` is Borel measurable. -/
@[fun_prop]
theorem measurable_partialDerivSlice (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (j : Fin (d + 1)) :
    Measurable (partialDerivSlice f j) := by
  have h : partialDerivSlice f j = fun x ↦ (∇ f x) j :=
    funext fun x ↦ (gradient_apply_eq_partialDerivSlice f x j).symm
  rw [h]
  exact (PiLp.continuous_apply 2 _ j).measurable.comp (measurable_gradient_slice f)

end PartialDerivatives

section FlowCoefficients

variable {d : ℕ}

/-! ### Axial and transverse derivative coefficients `flowAlpha`, `flowBeta`, `flowRemainder` -/

/-- Axial (`e_n`) coefficient `α_j(x, t)` of the partial derivative `∂_j Φ[f](x, t)` in the
circular cone `Ω_λ`. -/
noncomputable def flowAlpha (lam : ℝ) (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (j : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) : ℝ :=
  Fin.lastCases
    (lam * (t ^ 2 * f x * partialDerivSlice f (Fin.last d) x /
      Real.sqrt (‖sliceHoriz x‖ ^ 2 + t ^ 2 * f x ^ 2)))
    (fun i : Fin d ↦
      lam * (t ^ 2 * f x * partialDerivSlice f i.castSucc x /
        Real.sqrt (‖sliceHoriz x‖ ^ 2 + t ^ 2 * f x ^ 2) +
        sliceHoriz x i / Real.sqrt (‖sliceHoriz x‖ ^ 2 + t ^ 2 * f x ^ 2) -
        sliceHoriz x i / ‖sliceHoriz x‖))
    j

/-- Definitional equation for `flowAlpha`. -/
theorem flowAlpha_def (lam : ℝ) (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (j : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    flowAlpha lam f j x t =
      Fin.lastCases
        (lam * (t ^ 2 * f x * partialDerivSlice f (Fin.last d) x /
          Real.sqrt (‖sliceHoriz x‖ ^ 2 + t ^ 2 * f x ^ 2)))
        (fun i : Fin d ↦
          lam * (t ^ 2 * f x * partialDerivSlice f i.castSucc x /
            Real.sqrt (‖sliceHoriz x‖ ^ 2 + t ^ 2 * f x ^ 2) +
            sliceHoriz x i / Real.sqrt (‖sliceHoriz x‖ ^ 2 + t ^ 2 * f x ^ 2) -
            sliceHoriz x i / ‖sliceHoriz x‖))
        j := by
  rfl

@[simp, grind =]
theorem flowAlpha_last (lam : ℝ) (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    flowAlpha lam f (Fin.last d) x t =
      lam * (t ^ 2 * f x * partialDerivSlice f (Fin.last d) x /
        Real.sqrt (‖sliceHoriz x‖ ^ 2 + t ^ 2 * f x ^ 2)) := by
  simp [flowAlpha]

@[simp, grind =]
theorem flowAlpha_castSucc (lam : ℝ) (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (i : Fin d) (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    flowAlpha lam f i.castSucc x t =
      lam * (t ^ 2 * f x * partialDerivSlice f i.castSucc x /
        Real.sqrt (‖sliceHoriz x‖ ^ 2 + t ^ 2 * f x ^ 2) +
        sliceHoriz x i / Real.sqrt (‖sliceHoriz x‖ ^ 2 + t ^ 2 * f x ^ 2) -
        sliceHoriz x i / ‖sliceHoriz x‖) := by
  simp [flowAlpha]

@[simp]
theorem flowAlpha_zero_time (lam : ℝ) (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (j : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    flowAlpha lam f j x 0 = 0 := by
  induction j using Fin.lastCases with
  | last => simp
  | cast i => simp [Real.sqrt_sq (norm_nonneg (sliceHoriz x))]

/-- Whenever `f x = 0`, `flowAlpha lam f j x t = 0` for all `j` and `t`. -/
theorem flowAlpha_eq_zero_of_eq_zero (lam : ℝ) {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hf : f x = 0) (j : Fin (d + 1)) (t : ℝ) :
    flowAlpha lam f j x t = 0 := by
  induction j using Fin.lastCases with
  | last => simp [hf]
  | cast i => simp [hf, Real.sqrt_sq (norm_nonneg (sliceHoriz x))]

/-- Transverse (`e_{n+1}`) coefficient `β_j(x, t) = t ∂_j f(x)` of `∂_j Φ[f](x, t)`. -/
noncomputable def flowBeta (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (j : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) : ℝ :=
  t * partialDerivSlice f j x

/-- Definitional equation for `flowBeta`. -/
theorem flowBeta_def (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (j : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    flowBeta f j x t = t * partialDerivSlice f j x := by
  rfl

@[simp]
theorem flowBeta_zero_time (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (j : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    flowBeta f j x 0 = 0 := by
  simp [flowBeta]

/-- Remainder term `R[f](x, t)` in the quadratic expansion of the squared Jacobian `J[f](x, t)²`. -/
noncomputable def flowRemainder (lam : ℝ) (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) : ℝ :=
  jacobianRemainderExpr (fun j ↦ flowAlpha lam f j x t) (fun j ↦ flowBeta f j x t)

/-- Definitional equation for `flowRemainder`. -/
theorem flowRemainder_def (lam : ℝ) (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    flowRemainder lam f x t =
      jacobianRemainderExpr (fun j ↦ flowAlpha lam f j x t) (fun j ↦ flowBeta f j x t) := by
  rfl

@[simp]
theorem flowRemainder_zero_time (lam : ℝ) (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    flowRemainder lam f x 0 = 0 := by
  rw [flowRemainder_def, jacobianRemainderExpr_def]
  simp

/-- Whenever `f x = 0`, the Jacobian remainder `flowRemainder lam f x t` vanishes for all `t`. -/
theorem flowRemainder_eq_zero_of_eq_zero (lam : ℝ) {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hf : f x = 0) (t : ℝ) :
    flowRemainder lam f x t = 0 := by
  rw [flowRemainder_def, jacobianRemainderExpr_def]
  simp [flowAlpha_eq_zero_of_eq_zero lam hf]

/-- `flowBeta f j · t` is Borel measurable for every function `f`. -/
@[fun_prop]
theorem measurable_flowBeta (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (j : Fin (d + 1)) (t : ℝ) :
    Measurable (fun x ↦ flowBeta f j x t) := by
  simp only [flowBeta_def]
  fun_prop

/-- When `f` is Borel measurable, `flowAlpha lam f j · t` is Borel measurable. -/
theorem measurable_flowAlpha (lam : ℝ) {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf : Measurable f) (j : Fin (d + 1)) (t : ℝ) :
    Measurable (fun x ↦ flowAlpha lam f j x t) := by
  induction j using Fin.lastCases with
  | last =>
    simp only [flowAlpha_last]
    fun_prop
  | cast i =>
    have hcoord : Measurable (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ sliceHoriz x i) :=
      (PiLp.continuous_apply 2 _ i).measurable.comp continuous_sliceHoriz.measurable
    simp only [flowAlpha_castSucc]
    fun_prop

/-- When `f` is Borel measurable, `flowRemainder lam f · t` is Borel measurable. -/
theorem measurable_flowRemainder (lam : ℝ) {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf : Measurable f) (t : ℝ) :
    Measurable (fun x ↦ flowRemainder lam f x t) := by
  have hα : ∀ j : Fin (d + 1), Measurable (fun x ↦ flowAlpha lam f j x t) :=
    fun j ↦ measurable_flowAlpha lam hf j t
  simp only [flowRemainder_def, jacobianRemainderExpr_def]
  fun_prop

end FlowCoefficients

section FlowDerivatives

variable {d : ℕ}

/-! ### Differentiability set `Δ_f` and partial derivatives of `Φ[f]` -/

/-- Full-measure differentiability set
`Δ_f = {x ∈ Σ | x' ≠ 0 ∧ DifferentiableAt ℝ f x} ∪ (Σ \ spt(f))` in `coneSlice d lam`. -/
noncomputable def flowDiffSet (lam : ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {x ∈ coneSlice d lam | sliceHoriz x ≠ 0 ∧ DifferentiableAt ℝ f x} ∪
    (coneSlice d lam \ sliceSupport (coneProfile lam) f)

/-- Definitional equation for `flowDiffSet`. -/
theorem flowDiffSet_def (lam : ℝ) (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    flowDiffSet lam f =
      {x ∈ coneSlice d lam | sliceHoriz x ≠ 0 ∧ DifferentiableAt ℝ f x} ∪
        (coneSlice d lam \ sliceSupport (coneProfile lam) f) := by
  rfl

/-- `flowDiffSet lam f` is contained in `coneSlice d lam`. -/
theorem flowDiffSet_subset_coneSlice (lam : ℝ) (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    flowDiffSet lam f ⊆ coneSlice d lam := by
  rintro x (hx | hx) <;> exact hx.1

/-- For `1 ≤ d` (`n ≥ 2`), the vertical axis `{x | sliceHoriz x = 0}` has zero Lebesgue measure in
`EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem volume_sliceHoriz_eq_zero (hd : 1 ≤ d) :
    volume {x : EuclideanSpace ℝ (Fin (d + 1)) | sliceHoriz x = 0} = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, fun h ↦ by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h⟩⟩
  let g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ × EuclideanSpace ℝ (Fin d) :=
    WithLp.ofLp ∘ sliceToNormalProd d
  have hmp : MeasurePreserving g volume volume :=
    (WithLp.volume_preserving_ofLp ℝ (EuclideanSpace ℝ (Fin d))).comp
      (sliceToNormalProd d).measurePreserving
  let axis : Set (ℝ × EuclideanSpace ℝ (Fin d)) := univ ×ˢ {0}
  have haxis_closed : IsClosed axis := isClosed_univ.prod isClosed_singleton
  have hpre : g ⁻¹' axis = {x : EuclideanSpace ℝ (Fin (d + 1)) | sliceHoriz x = 0} := by
    ext x
    simp [g, axis]
  rw [← hpre, hmp.measure_preimage haxis_closed.measurableSet.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]

/-- For `1 ≤ d` and `f` Lipschitz on `closure (coneSlice d lam)`, almost every point of
`coneSlice d lam` satisfies `DifferentiableAt ℝ f x` and `sliceHoriz x ≠ 0`. -/
theorem ae_differentiableAt_and_sliceHoriz_ne_zero (hd : 1 ≤ d) (lam : ℝ) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam))) :
    ∀ᵐ x ∂volume.restrict (coneSlice d lam), DifferentiableAt ℝ f x ∧ sliceHoriz x ≠ 0 := by
  obtain ⟨f_ext, hf_ext_lip, hf_ext_eq⟩ := hf_lip.extend_real
  have hae_diff : ∀ᵐ x ∂volume.restrict (coneSlice d lam), DifferentiableAt ℝ f_ext x :=
    ae_restrict_of_ae hf_ext_lip.ae_differentiableAt
  have hae_axis : ∀ᵐ x ∂volume.restrict (coneSlice d lam), sliceHoriz x ≠ 0 := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simpa using volume_sliceHoriz_eq_zero hd
  filter_upwards [ae_restrict_mem (isOpen_coneSlice d lam).measurableSet, hae_diff, hae_axis] with
    x hx hdiff hne
  have hev : f =ᶠ[𝓝 x] f_ext := by
    filter_upwards [(isOpen_coneSlice d lam).mem_nhds hx] with y hy
    exact hf_ext_eq (subset_closure hy)
  exact ⟨hdiff.congr_of_eventuallyEq hev, hne⟩

/-- For `1 ≤ d` and `f` Lipschitz on `closure (coneSlice d lam)`, `coneSlice d lam \ Δ_f` has
measure zero (`ℋ^n(Σ \ Δ_f) = 0`). -/
theorem volume_coneSlice_diff_flowDiffSet_eq_zero (hd : 1 ≤ d) (lam : ℝ) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam))) :
    volume (coneSlice d lam \ flowDiffSet lam f) = 0 := by
  have hae := ae_differentiableAt_and_sliceHoriz_ne_zero hd lam hf_lip
  rw [ae_restrict_iff' (isOpen_coneSlice d lam).measurableSet, ae_iff] at hae
  refine measure_mono_null (fun x hx ↦ ?_) hae
  intro h
  have hx_slice : x ∈ coneSlice d lam := hx.1
  exact hx.2 (Or.inl ⟨hx_slice, ( h hx_slice ).2, ( h hx_slice ).1⟩)

private lemma inner_sliceHoriz_single_last (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ⟪sliceHoriz x, sliceHoriz (EuclideanSpace.single (Fin.last d) (1 : ℝ))⟫ = 0 := by
  have hzero : sliceHoriz (EuclideanSpace.single (Fin.last d) (1 : ℝ)) = 0 := by
    ext i
    simp [Fin.castSucc_ne_last]
  rw [hzero, inner_zero_right]

private lemma inner_sliceHoriz_single_castSucc (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    ⟪sliceHoriz x, sliceHoriz (EuclideanSpace.single i.castSucc (1 : ℝ))⟫ = sliceHoriz x i := by
  have hsingle : sliceHoriz (EuclideanSpace.single i.castSucc (1 : ℝ)) =
      EuclideanSpace.single i 1 := by
    ext k
    simp [PiLp.single_apply, Fin.castSucc_inj]
  rw [hsingle, EuclideanSpace.inner_single_right]
  simp

private theorem hasFDerivAt_deformationFlow_cone_aux (lam : ℝ)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx' : sliceHoriz x ≠ 0) (hf : DifferentiableAt ℝ f x) (t : ℝ) :
    ∃ L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 2)),
      HasFDerivAt (fun y ↦ deformationFlow (coneProfile lam) f y t) L x ∧
      ∀ j : Fin (d + 1),
        L (EuclideanSpace.single j 1) =
          EuclideanSpace.single j.castSucc 1 +
            flowAlpha lam f j x t • EuclideanSpace.single (Fin.last d).castSucc 1 +
            flowBeta f j x t • EuclideanSpace.single (Fin.last (d + 1)) 1 := by
  have hnorm_pos : 0 < ‖sliceHoriz x‖ := norm_pos_iff.2 hx'
  let ψ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun y ↦ ‖sliceHoriz y‖ ^ 2
  let φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun y ↦ ‖sliceHoriz y‖ ^ 2 + t ^ 2 * f y ^ 2
  have hψ_ne : ψ x ≠ 0 := (sq_pos_of_pos hnorm_pos).ne'
  have hφ_pos : 0 < Real.sqrt (φ x) := by
    apply Real.sqrt_pos.2
    have h1 : 0 < ‖sliceHoriz x‖ ^ 2 := sq_pos_of_pos hnorm_pos
    have h2 : 0 ≤ t ^ 2 * f x ^ 2 := by positivity
    linarith
  have hφ_ne : φ x ≠ 0 := (Real.sqrt_pos.1 hφ_pos).ne'
  have hψ_deriv : HasFDerivAt ψ (2 • (innerSL ℝ (sliceHoriz x)).comp (sliceHorizL d)) x := by
    simpa only [ψ, sliceHorizL_apply] using (sliceHorizL d).hasFDerivAt.norm_sq
  have hf_sq : HasFDerivAt (fun y ↦ f y ^ 2) (2 • (innerSL ℝ (f x)).comp (fderiv ℝ f x)) x := by
    simpa only [Real.norm_eq_abs, sq_abs] using hf.hasFDerivAt.norm_sq
  have hφ_deriv : HasFDerivAt φ
      (2 • (innerSL ℝ (sliceHoriz x)).comp (sliceHorizL d) +
        t ^ 2 • (2 • (innerSL ℝ (f x)).comp (fderiv ℝ f x))) x :=
    hψ_deriv.add (hf_sq.const_mul (t ^ 2))
  have h_sqrt_φ := hφ_deriv.sqrt hφ_ne
  have h_sqrt_ψ := hψ_deriv.sqrt hψ_ne
  have h_coeff := (h_sqrt_φ.sub h_sqrt_ψ).const_mul lam
  let en : EuclideanSpace ℝ (Fin (d + 2)) := EuclideanSpace.single (Fin.last d).castSucc 1
  let en1 : EuclideanSpace ℝ (Fin (d + 2)) := EuclideanSpace.single (Fin.last (d + 1)) 1
  have h_term2 := h_coeff.smul_const en
  have h_term3 := (hf.hasFDerivAt.const_mul t).smul_const en1
  have h_sum := ((embedSliceL d).hasFDerivAt.add h_term2).add h_term3
  have hev_fn : (fun y ↦ deformationFlow (coneProfile lam) f y t) =ᶠ[𝓝 x]
      ((⇑(embedSliceL d) + fun y ↦ (lam * ((fun y ↦ Real.sqrt (φ y)) -
        fun y ↦ Real.sqrt (ψ y)) y) • en) + fun y ↦ (t * f y) • en1) := by
    refine Eventually.of_forall fun y ↦ ?_
    simp only [Pi.add_apply, Pi.sub_apply, embedSliceL_apply]
    rw [deformationFlow_def, foliationCurve_eq_embedSlice_add]
    have hprof : coneProfile lam (sliceHoriz y) (t * f y) - coneProfile lam (sliceHoriz y) 0 =
        lam * (Real.sqrt (φ y) - Real.sqrt (ψ y)) := by
      rw [coneProfile_def, coneProfile_zero]
      have hsq_ψ : Real.sqrt (ψ y) = ‖sliceHoriz y‖ := Real.sqrt_sq (norm_nonneg _)
      have hmul_sq : (t * f y) ^ 2 = t ^ 2 * f y ^ 2 := mul_pow t (f y) 2
      rw [hsq_ψ, hmul_sq]
      ring
    rw [hprof]
  refine ⟨_, h_sum.congr_of_eventuallyEq hev_fn, fun j ↦ ?_⟩
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, _root_.sub_apply,
    ContinuousLinearMap.comp_apply, embedSliceL_apply, embedSlice_single, sliceHorizL_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have hflow_beta : (t * (fderiv ℝ f x) (EuclideanSpace.single j 1)) • en1 =
      flowBeta f j x t • en1 := rfl
  rw [hflow_beta]
  congr 2
  congr 1
  have hsqrt_ψ_x : Real.sqrt (ψ x) = ‖sliceHoriz x‖ := Real.sqrt_sq hnorm_pos.le
  rw [hsqrt_ψ_x]
  have hinner_f : ⟪f x, fderiv ℝ f x (EuclideanSpace.single j 1)⟫ =
      f x * partialDerivSlice f j x := by
    rw [partialDerivSlice_def, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hinner_f]
  induction j using Fin.lastCases with
  | last =>
    rw [inner_sliceHoriz_single_last, flowAlpha_last]
    have hS_ne : Real.sqrt (φ x) ≠ 0 := hφ_pos.ne'
    simp only [φ] at hS_ne ⊢
    field_simp [hS_ne]
    ring
  | cast i =>
    rw [inner_sliceHoriz_single_castSucc, flowAlpha_castSucc]
    have hS_ne : Real.sqrt (φ x) ≠ 0 := hφ_pos.ne'
    have hnorm_ne : ‖sliceHoriz x‖ ≠ 0 := hnorm_pos.ne'
    simp only [φ] at hS_ne ⊢
    field_simp [hS_ne, hnorm_ne]
    ring

/-- Whenever `sliceHoriz x ≠ 0` and `f` is differentiable at `x`, the deformation flow
`y ↦ Φ[f](y, t)` in `Ω_λ` is differentiable at `x`. -/
theorem differentiableAt_deformationFlow_cone (lam : ℝ)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx' : sliceHoriz x ≠ 0) (hf : DifferentiableAt ℝ f x) (t : ℝ) :
    DifferentiableAt ℝ (fun y ↦ deformationFlow (coneProfile lam) f y t) x := by
  obtain ⟨_, hderiv, _⟩ := hasFDerivAt_deformationFlow_cone_aux lam hx' hf t
  exact hderiv.differentiableAt

/-- At every point `x ∈ flowDiffSet lam f`, `y ↦ Φ[f](y, t)` is differentiable at `x`. -/
theorem differentiableAt_deformationFlow_cone_of_mem_flowDiffSet {lam : ℝ}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : x ∈ flowDiffSet lam f) (t : ℝ) :
    DifferentiableAt ℝ (fun y ↦ deformationFlow (coneProfile lam) f y t) x := by
  rcases hx with ⟨_, hx', hf⟩ | hx_out
  · exact differentiableAt_deformationFlow_cone lam hx' hf t
  · have hx_ax : x ∈ axialSlice (coneProfile lam) \ sliceSupport (coneProfile lam) f := by
      rwa [← coneSlice_def]
    have hev : (fun y ↦ deformationFlow (coneProfile lam) f y t) =ᶠ[𝓝 x] embedSliceL d := by
      filter_upwards [eventuallyEq_zero_of_notMem_sliceSupport (continuous_coneProfile lam) hx_ax]
        with y hy
      rw [deformationFlow_eq_of_eq_zero hy t, embedSliceL_apply]
    exact (embedSliceL d).differentiableAt.congr_of_eventuallyEq hev

/-- Partial-derivative column formula `∂_j Φ[f](x, t) = e_j + α_j(x, t) e_n + β_j(x, t) e_{n+1}`
at any point with `sliceHoriz x ≠ 0` and `DifferentiableAt ℝ f x`. -/
theorem fderiv_deformationFlow_cone (lam : ℝ)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx' : sliceHoriz x ≠ 0) (hf : DifferentiableAt ℝ f x) (t : ℝ) (j : Fin (d + 1)) :
    fderiv ℝ (fun y ↦ deformationFlow (coneProfile lam) f y t) x (EuclideanSpace.single j 1) =
      EuclideanSpace.single j.castSucc 1 +
        flowAlpha lam f j x t • EuclideanSpace.single (Fin.last d).castSucc 1 +
        flowBeta f j x t • EuclideanSpace.single (Fin.last (d + 1)) 1 := by
  obtain ⟨L, hderiv, hcol⟩ := hasFDerivAt_deformationFlow_cone_aux lam hx' hf t
  rw [hderiv.fderiv]
  exact hcol j

/-- Horizontal partial derivative `∂_i Φ[f](x, t)` (`1 ≤ i ≤ n - 1`, i.e. `i : Fin d`) at any
point with `sliceHoriz x ≠ 0` and `DifferentiableAt ℝ f x`. -/
theorem fderiv_deformationFlow_cone_castSucc (lam : ℝ)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx' : sliceHoriz x ≠ 0) (hf : DifferentiableAt ℝ f x) (t : ℝ) (i : Fin d) :
    fderiv ℝ (fun y ↦ deformationFlow (coneProfile lam) f y t) x
        (EuclideanSpace.single i.castSucc 1) =
      EuclideanSpace.single i.castSucc.castSucc 1 +
        (lam * (t ^ 2 * f x * partialDerivSlice f i.castSucc x /
          Real.sqrt (‖sliceHoriz x‖ ^ 2 + t ^ 2 * f x ^ 2) +
          sliceHoriz x i / Real.sqrt (‖sliceHoriz x‖ ^ 2 + t ^ 2 * f x ^ 2) -
          sliceHoriz x i / ‖sliceHoriz x‖)) •
          EuclideanSpace.single (Fin.last d).castSucc 1 +
        (t * partialDerivSlice f i.castSucc x) • EuclideanSpace.single (Fin.last (d + 1)) 1 := by
  rw [fderiv_deformationFlow_cone lam hx' hf t i.castSucc, flowAlpha_castSucc, flowBeta_def]

/-- Axial partial derivative `∂_n Φ[f](x, t)` (`j = Fin.last d`) at any point with
`sliceHoriz x ≠ 0` and `DifferentiableAt ℝ f x`. -/
theorem fderiv_deformationFlow_cone_last (lam : ℝ)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx' : sliceHoriz x ≠ 0) (hf : DifferentiableAt ℝ f x) (t : ℝ) :
    fderiv ℝ (fun y ↦ deformationFlow (coneProfile lam) f y t) x
        (EuclideanSpace.single (Fin.last d) 1) =
      (1 + lam * (t ^ 2 * f x * partialDerivSlice f (Fin.last d) x /
          Real.sqrt (‖sliceHoriz x‖ ^ 2 + t ^ 2 * f x ^ 2))) •
        EuclideanSpace.single (Fin.last d).castSucc 1 +
        (t * partialDerivSlice f (Fin.last d) x) • EuclideanSpace.single (Fin.last (d + 1)) 1 := by
  rw [fderiv_deformationFlow_cone lam hx' hf t (Fin.last d), flowAlpha_last, flowBeta_def,
    add_smul, one_smul]

/-- Partial-derivative column formula `∂_j Φ[f](x, t) = e_j + α_j(x, t) e_n + β_j(x, t) e_{n+1}`
across the entire differentiability locus `flowDiffSet lam f`. -/
theorem fderiv_deformationFlow_cone_of_mem_flowDiffSet {lam : ℝ}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : x ∈ flowDiffSet lam f) (t : ℝ) (j : Fin (d + 1)) :
    fderiv ℝ (fun y ↦ deformationFlow (coneProfile lam) f y t) x (EuclideanSpace.single j 1) =
      EuclideanSpace.single j.castSucc 1 +
        flowAlpha lam f j x t • EuclideanSpace.single (Fin.last d).castSucc 1 +
        flowBeta f j x t • EuclideanSpace.single (Fin.last (d + 1)) 1 := by
  rcases hx with ⟨_, hx', hf⟩ | hx_out
  · exact fderiv_deformationFlow_cone lam hx' hf t j
  · have hx_ax : x ∈ axialSlice (coneProfile lam) \ sliceSupport (coneProfile lam) f := by
      rwa [← coneSlice_def]
    have hev : (fun y ↦ deformationFlow (coneProfile lam) f y t) =ᶠ[𝓝 x] embedSliceL d := by
      filter_upwards [eventuallyEq_zero_of_notMem_sliceSupport (continuous_coneProfile lam) hx_ax]
        with y hy
      rw [deformationFlow_eq_of_eq_zero hy t, embedSliceL_apply]
    have hfx : f x = 0 := eq_zero_of_notMem_sliceSupport (subset_closure hx_ax.1) hx_ax.2
    have hdf : partialDerivSlice f j x = 0 :=
      partialDerivSlice_eq_zero_of_notMem_sliceSupport (continuous_coneProfile lam) hx_ax j
    rw [Filter.EventuallyEq.fderiv_eq hev, (embedSliceL d).hasFDerivAt.fderiv, embedSliceL_apply,
      embedSlice_single, flowAlpha_eq_zero_of_eq_zero lam hfx, flowBeta_def, hdf]
    simp

end FlowDerivatives

section RemainderAsymptotics

variable {d : ℕ}

/-! ### Remainder cancellation identity, limits, support, and uniform global bounds -/

private lemma div_sqrt_add_sq_le_one (b a : ℝ) :
    |a / Real.sqrt (b ^ 2 + a ^ 2)| ≤ 1 := by
  by_cases h0 : Real.sqrt (b ^ 2 + a ^ 2) = 0
  · simp [h0]
  · have hpos : 0 < Real.sqrt (b ^ 2 + a ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])

/-- Algebraic cancellation identity factoring `t²` out of `flowRemainder lam f x t` for all
`t ∈ ℝ`. -/
private theorem flowRemainder_eq_mul_sq (lam : ℝ) (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    let S := Real.sqrt (‖sliceHoriz x‖ ^ 2 + t ^ 2 * f x ^ 2)
    let u := lam * (t * f x / S)
    let γ : Fin d → ℝ := fun i ↦ lam * (sliceHoriz x i / S - sliceHoriz x i / ‖sliceHoriz x‖)
    let fn := partialDerivSlice f (Fin.last d) x
    let fi : Fin d → ℝ := fun i ↦ partialDerivSlice f i.castSucc x
    flowRemainder lam f x t =
      t ^ 2 * (u ^ 2 * fn ^ 2 + fn ^ 2 * ∑ i : Fin d, γ i ^ 2 -
        2 * fn * ∑ i : Fin d, fi i * γ i) := by
  intro S u γ fn fi
  have hα_last : flowAlpha lam f (Fin.last d) x t = t * u * fn := by
    rw [flowAlpha_last]
    change lam * (t ^ 2 * f x * fn / S) = t * (lam * (t * f x / S)) * fn
    ring
  have hα_cast : ∀ i : Fin d, flowAlpha lam f i.castSucc x t = t * u * fi i + γ i := fun i ↦ by
    rw [flowAlpha_castSucc]
    change lam * (t ^ 2 * f x * fi i / S + sliceHoriz x i / S -
        sliceHoriz x i / ‖sliceHoriz x‖) =
      t * (lam * (t * f x / S)) * fi i +
        lam * (sliceHoriz x i / S - sliceHoriz x i / ‖sliceHoriz x‖)
    ring
  have hβ_last : flowBeta f (Fin.last d) x t = t * fn := rfl
  have hβ_cast : ∀ i : Fin d, flowBeta f i.castSucc x t = t * fi i := fun _ ↦ rfl
  rw [flowRemainder_def, jacobianRemainderExpr_def, hα_last, hβ_last]
  simp only [hα_cast, hβ_cast]
  have hsum1 : ∑ i : Fin d, (t * fi i) ^ 2 = t ^ 2 * ∑ i : Fin d, fi i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hsum2 : ∑ i : Fin d, (t * u * fi i + γ i) ^ 2 =
      t ^ 2 * u ^ 2 * (∑ i : Fin d, fi i ^ 2) +
        2 * t * u * (∑ i : Fin d, fi i * γ i) +
        ∑ i : Fin d, γ i ^ 2 := by
    have hexp : ∀ i : Fin d, (t * u * fi i + γ i) ^ 2 =
        t ^ 2 * u ^ 2 * fi i ^ 2 + 2 * t * u * (fi i * γ i) + γ i ^ 2 := fun i ↦ by ring
    simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum3 : ∑ i : Fin d, (t * u * fi i + γ i) * (t * fi i) =
      t ^ 2 * u * (∑ i : Fin d, fi i ^ 2) + t * ∑ i : Fin d, fi i * γ i := by
    have hexp : ∀ i : Fin d, (t * u * fi i + γ i) * (t * fi i) =
        t ^ 2 * u * fi i ^ 2 + t * (fi i * γ i) := fun i ↦ by ring
    simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum1, hsum2, hsum3]
  ring

/-- Limit `lim_{t → 0} α_i(x, t) = 0` (`1 ≤ i ≤ n - 1`) whenever `sliceHoriz x ≠ 0`. -/
theorem tendsto_flowAlpha_castSucc_nhds_zero (lam : ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (i : Fin d)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx' : sliceHoriz x ≠ 0) :
    Tendsto (fun t ↦ flowAlpha lam f i.castSucc x t) (𝓝 0) (𝓝 0) := by
  have hS0 : Real.sqrt (‖sliceHoriz x‖ ^ 2 + (0 : ℝ) ^ 2 * f x ^ 2) ≠ 0 := by
    simpa [Real.sqrt_sq (norm_nonneg (sliceHoriz x))] using norm_ne_zero_iff.2 hx'
  have hcont : ContinuousAt (fun t : ℝ ↦
      lam * (t ^ 2 * f x * partialDerivSlice f i.castSucc x /
        Real.sqrt (‖sliceHoriz x‖ ^ 2 + t ^ 2 * f x ^ 2) +
        sliceHoriz x i / Real.sqrt (‖sliceHoriz x‖ ^ 2 + t ^ 2 * f x ^ 2) -
        sliceHoriz x i / ‖sliceHoriz x‖)) 0 := by
    fun_prop (disch := assumption)
  have hlim : Tendsto (fun t : ℝ ↦ flowAlpha lam f i.castSucc x t)
      (𝓝 0) (𝓝 (flowAlpha lam f i.castSucc x 0)) := by
    simpa only [flowAlpha_castSucc] using hcont.tendsto
  simpa using hlim

/-- Limit `lim_{t → 0} α_n(x, t) / t = 0` whenever `sliceHoriz x ≠ 0`. -/
theorem tendsto_flowAlpha_last_div_nhds_zero (lam : ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx' : sliceHoriz x ≠ 0) :
    Tendsto (fun t ↦ flowAlpha lam f (Fin.last d) x t / t) (𝓝 0) (𝓝 0) := by
  have hS0 : Real.sqrt (‖sliceHoriz x‖ ^ 2 + (0 : ℝ) ^ 2 * f x ^ 2) ≠ 0 := by
    simpa [Real.sqrt_sq (norm_nonneg (sliceHoriz x))] using norm_ne_zero_iff.2 hx'
  have hcont : ContinuousAt (fun t : ℝ ↦
      lam * (t * f x * partialDerivSlice f (Fin.last d) x /
        Real.sqrt (‖sliceHoriz x‖ ^ 2 + t ^ 2 * f x ^ 2))) 0 := by
    fun_prop (disch := assumption)
  have hg : Tendsto (fun t : ℝ ↦
      lam * (t * f x * partialDerivSlice f (Fin.last d) x /
        Real.sqrt (‖sliceHoriz x‖ ^ 2 + t ^ 2 * f x ^ 2))) (𝓝 0) (𝓝 0) := by
    simpa using hcont.tendsto
  refine hg.congr fun t ↦ ?_
  by_cases ht : t = 0
  · subst ht
    simp
  · rw [flowAlpha_last]
    field_simp [ht]

/-- Limit `lim_{t → 0} β_j(x, t) = 0` for all `x` and `j`. -/
theorem tendsto_flowBeta_nhds_zero (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (j : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    Tendsto (fun t ↦ flowBeta f j x t) (𝓝 0) (𝓝 0) := by
  simpa [flowBeta_def] using
    (by fun_prop : Continuous fun t : ℝ ↦ t * partialDerivSlice f j x).tendsto 0

/-- Pointwise bound `|α_n(x, t) / t| ≤ |λ| |∂_n f(x)|` valid for all `x` and `t`. -/
theorem abs_flowAlpha_last_div_le (lam : ℝ) (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    |flowAlpha lam f (Fin.last d) x t / t| ≤
      |lam| * |partialDerivSlice f (Fin.last d) x| := by
  by_cases ht : t = 0
  · subst ht
    simp only [flowAlpha_zero_time, zero_div, abs_zero]
    positivity
  · have heq : flowAlpha lam f (Fin.last d) x t / t =
        lam * partialDerivSlice f (Fin.last d) x *
          (t * f x / Real.sqrt (‖sliceHoriz x‖ ^ 2 + (t * f x) ^ 2)) := by
      rw [flowAlpha_last, mul_pow]
      field_simp [ht]
    rw [heq, abs_mul, abs_mul]
    calc |lam| * |partialDerivSlice f (Fin.last d) x| *
          |t * f x / Real.sqrt (‖sliceHoriz x‖ ^ 2 + (t * f x) ^ 2)|
        ≤ |lam| * |partialDerivSlice f (Fin.last d) x| * 1 := by
          gcongr
          exact div_sqrt_add_sq_le_one ‖sliceHoriz x‖ (t * f x)
      _ = |lam| * |partialDerivSlice f (Fin.last d) x| := mul_one _

/-- Pointwise bound `|β_j(x, t) / t| ≤ |∂_j f(x)|` valid for all `x`, `j`, and `t`. -/
theorem abs_flowBeta_div_le (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (j : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    |flowBeta f j x t / t| ≤ |partialDerivSlice f j x| := by
  by_cases ht : t = 0
  · subst ht
    simp
  · rw [flowBeta_def, mul_div_cancel_left₀ _ ht]

/-- On `closure (coneSlice d lam)` outside `sliceSupport (coneProfile lam) f`, the remainder
`flowRemainder lam f x t` vanishes for all `t`. -/
theorem flowRemainder_eq_zero_of_notMem_sliceSupport (lam : ℝ)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx_clos : x ∈ closure (coneSlice d lam))
    (hx_supp : x ∉ sliceSupport (coneProfile lam) f) (t : ℝ) :
    flowRemainder lam f x t = 0 := by
  rw [coneSlice_def] at hx_clos
  exact flowRemainder_eq_zero_of_eq_zero lam (eq_zero_of_notMem_sliceSupport hx_clos hx_supp) t

/-- Support inclusion `spt(R[f](·, t)) ⊆ spt(f)` on `closure (coneSlice d lam)` for every
`t ∈ ℝ`. -/
theorem sliceSupport_flowRemainder_subset (lam : ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (t : ℝ) :
    sliceSupport (coneProfile lam) (fun x ↦ flowRemainder lam f x t) ⊆
      sliceSupport (coneProfile lam) f := by
  rw [sliceSupport_def, sliceSupport_def]
  refine image_mono (closure_mono ?_)
  intro z hz
  exact fun hfz ↦ hz (flowRemainder_eq_zero_of_eq_zero lam hfz t)

/-- Pointwise limit `lim_{t → 0} R[f](x, t) / t² = 0` at every point with `sliceHoriz x ≠ 0`. -/
theorem tendsto_flowRemainder_div_sq_nhds_zero (lam : ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx' : sliceHoriz x ≠ 0) :
    Tendsto (fun t ↦ flowRemainder lam f x t / t ^ 2) (𝓝 0) (𝓝 0) := by
  have hS0 : Real.sqrt (‖sliceHoriz x‖ ^ 2 + (0 : ℝ) ^ 2 * f x ^ 2) ≠ 0 := by
    simpa [Real.sqrt_sq (norm_nonneg (sliceHoriz x))] using norm_ne_zero_iff.2 hx'
  let fn := partialDerivSlice f (Fin.last d) x
  let fi : Fin d → ℝ := fun i ↦ partialDerivSlice f i.castSucc x
  let u : ℝ → ℝ := fun t ↦
    lam * (t * f x / Real.sqrt (‖sliceHoriz x‖ ^ 2 + t ^ 2 * f x ^ 2))
  let γ : ℝ → Fin d → ℝ := fun t i ↦
    lam * (sliceHoriz x i / Real.sqrt (‖sliceHoriz x‖ ^ 2 + t ^ 2 * f x ^ 2) -
      sliceHoriz x i / ‖sliceHoriz x‖)
  let Q : ℝ → ℝ := fun t ↦
    u t ^ 2 * fn ^ 2 + fn ^ 2 * (∑ i : Fin d, γ t i ^ 2) -
      2 * fn * ∑ i : Fin d, fi i * γ t i
  have hQ_cont : ContinuousAt Q 0 := by
    simp only [Q, u, γ]
    fun_prop (disch := assumption)
  have hQ0 : Q 0 = 0 := by
    simp [Q, u, γ, Real.sqrt_sq (norm_nonneg (sliceHoriz x))]
  have hQ : Tendsto Q (𝓝 0) (𝓝 0) := by
    simpa [hQ0] using hQ_cont.tendsto
  refine hQ.congr fun t ↦ ?_
  by_cases ht : t = 0
  · subst ht
    simp [hQ0]
  · rw [flowRemainder_eq_mul_sq, mul_div_cancel_left₀ _ (pow_ne_zero 2 ht)]

/-- Punctured-neighborhood limit `lim_{t → 0, t ≠ 0} R[f](x, t) / t² = 0` when
`sliceHoriz x ≠ 0`. -/
theorem tendsto_flowRemainder_div_sq_nhdsWithin_zero (lam : ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx' : sliceHoriz x ≠ 0) :
    Tendsto (fun t ↦ flowRemainder lam f x t / t ^ 2) (𝓝[≠] 0) (𝓝 0) :=
  (tendsto_flowRemainder_div_sq_nhds_zero lam f hx').mono_left nhdsWithin_le_nhds

/-- For `1 ≤ d`, `lim_{t → 0} R[f](x, t) / t² = 0` for almost every `x ∈ coneSlice d lam`. -/
theorem ae_tendsto_flowRemainder_div_sq (hd : 1 ≤ d) (lam : ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    ∀ᵐ x ∂volume.restrict (coneSlice d lam),
      Tendsto (fun t ↦ flowRemainder lam f x t / t ^ 2) (𝓝 0) (𝓝 0) := by
  have hae_axis : ∀ᵐ x ∂volume.restrict (coneSlice d lam), sliceHoriz x ≠ 0 := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simpa using volume_sliceHoriz_eq_zero hd
  filter_upwards [hae_axis] with x hx'
  exact tendsto_flowRemainder_div_sq_nhds_zero lam f hx'

private lemma sum_gamma_sq_le (lam : ℝ) (x' : EuclideanSpace ℝ (Fin d)) (a : ℝ) :
    (∑ i : Fin d, (lam * (x' i / Real.sqrt (‖x'‖ ^ 2 + a ^ 2) - x' i / ‖x'‖)) ^ 2) ≤
      lam ^ 2 := by
  by_cases hx' : x' = 0
  · subst hx'
    simp only [PiLp.zero_apply, zero_div, sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero]
    exact sq_nonneg lam
  · have hnorm_pos : 0 < ‖x'‖ := norm_pos_iff.2 hx'
    have hS_ge : ‖x'‖ ≤ Real.sqrt (‖x'‖ ^ 2 + a ^ 2) := by
      calc ‖x'‖ = Real.sqrt (‖x'‖ ^ 2) := (Real.sqrt_sq hnorm_pos.le).symm
        _ ≤ Real.sqrt (‖x'‖ ^ 2 + a ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg a])
    have hS_pos : 0 < Real.sqrt (‖x'‖ ^ 2 + a ^ 2) := lt_of_lt_of_le hnorm_pos hS_ge
    let q : ℝ := 1 / Real.sqrt (‖x'‖ ^ 2 + a ^ 2) - 1 / ‖x'‖
    have hfactor : ∀ i : Fin d,
        (lam * (x' i / Real.sqrt (‖x'‖ ^ 2 + a ^ 2) - x' i / ‖x'‖)) ^ 2 =
          lam ^ 2 * q ^ 2 * (x' i) ^ 2 := fun i ↦ by
      simp only [q]
      ring
    simp only [hfactor, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
    have hq_norm : q ^ 2 * ‖x'‖ ^ 2 = (‖x'‖ / Real.sqrt (‖x'‖ ^ 2 + a ^ 2) - 1) ^ 2 := by
      have h1 : q * ‖x'‖ = ‖x'‖ / Real.sqrt (‖x'‖ ^ 2 + a ^ 2) - 1 := by
        simp only [q]
        field_simp [hnorm_pos.ne']
      calc q ^ 2 * ‖x'‖ ^ 2 = (q * ‖x'‖) ^ 2 := by ring
        _ = (‖x'‖ / Real.sqrt (‖x'‖ ^ 2 + a ^ 2) - 1) ^ 2 := by rw [h1]
    rw [mul_assoc, hq_norm]
    have hratio_nonneg : 0 ≤ ‖x'‖ / Real.sqrt (‖x'‖ ^ 2 + a ^ 2) :=
      div_nonneg hnorm_pos.le hS_pos.le
    have hratio_le : ‖x'‖ / Real.sqrt (‖x'‖ ^ 2 + a ^ 2) ≤ 1 := (div_le_one hS_pos).2 hS_ge
    have hsq_le : (‖x'‖ / Real.sqrt (‖x'‖ ^ 2 + a ^ 2) - 1) ^ 2 ≤ 1 := by
      nlinarith
    calc lam ^ 2 * (‖x'‖ / Real.sqrt (‖x'‖ ^ 2 + a ^ 2) - 1) ^ 2
        ≤ lam ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq_le (sq_nonneg lam)
      _ = lam ^ 2 := mul_one _

/-- Global uniform bound `|R[f](x, t) / t²| ≤ (3 λ² + 1) L²` valid for all `t ∈ ℝ` and all
`x ∈ coneSlice d lam`. -/
theorem abs_flowRemainder_div_sq_le (lam : ℝ) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ coneSlice d lam) (t : ℝ) :
    |flowRemainder lam f x t / t ^ 2| ≤ (3 * lam ^ 2 + 1) * (L : ℝ) ^ 2 := by
  by_cases ht : t = 0
  · subst ht
    simp only [flowRemainder_zero_time, zero_div, abs_zero]
    positivity
  · have hnhds : closure (coneSlice d lam) ∈ 𝓝 x :=
      Filter.mem_of_superset ((isOpen_coneSlice d lam).mem_nhds hx) subset_closure
    have hgrad_le : ‖∇ f x‖ ≤ L := norm_gradient_le_of_lipschitzOnWith hnhds hf_lip
    have hgrad_sq : ‖∇ f x‖ ^ 2 ≤ (L : ℝ) ^ 2 :=
      sq_le_sq₀ (norm_nonneg _) L.coe_nonneg |>.2 hgrad_le
    let S := Real.sqrt (‖sliceHoriz x‖ ^ 2 + t ^ 2 * f x ^ 2)
    let u := lam * (t * f x / S)
    let γ : Fin d → ℝ := fun i ↦ lam * (sliceHoriz x i / S - sliceHoriz x i / ‖sliceHoriz x‖)
    let fn := partialDerivSlice f (Fin.last d) x
    let fi : Fin d → ℝ := fun i ↦ partialDerivSlice f i.castSucc x
    have hsplit_grad : (∑ i : Fin d, fi i ^ 2) + fn ^ 2 = ‖∇ f x‖ ^ 2 := by
      rw [norm_sq_gradient_eq_sum_partialDerivSlice_sq, Fin.sum_univ_castSucc]
    have hfn_sq : fn ^ 2 ≤ (L : ℝ) ^ 2 := by
      have h0 : 0 ≤ ∑ i : Fin d, fi i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      linarith
    have hfi_sq : ∑ i : Fin d, fi i ^ 2 ≤ (L : ℝ) ^ 2 := by
      linarith [sq_nonneg fn]
    have hu_sq : u ^ 2 ≤ lam ^ 2 := by
      have hle1 : |t * f x / S| ≤ 1 := by
        simpa only [S, mul_pow] using div_sqrt_add_sq_le_one ‖sliceHoriz x‖ (t * f x)
      have hsq1 : (t * f x / S) ^ 2 ≤ 1 := by
        have := sq_le_sq₀ (abs_nonneg _) zero_le_one |>.2 hle1
        simpa [sq_abs] using this
      calc u ^ 2 = lam ^ 2 * (t * f x / S) ^ 2 := by ring
        _ ≤ lam ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq1 (sq_nonneg lam)
        _ = lam ^ 2 := mul_one _
    have hγ_sq : ∑ i : Fin d, γ i ^ 2 ≤ lam ^ 2 := by
      simpa only [γ, S, mul_pow] using sum_gamma_sq_le lam (sliceHoriz x) (t * f x)
    have hcross : |2 * fn * ∑ i : Fin d, fi i * γ i| ≤
        fn ^ 2 * (∑ i : Fin d, γ i ^ 2) + ∑ i : Fin d, fi i ^ 2 := by
      have h1 : 2 * fn * (∑ i : Fin d, fi i * γ i) = ∑ i : Fin d, 2 * fn * (fi i * γ i) :=
        Finset.mul_sum _ _ _
      rw [h1]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h2 : fn ^ 2 * (∑ i : Fin d, γ i ^ 2) + ∑ i : Fin d, fi i ^ 2 =
          ∑ i : Fin d, (fn ^ 2 * γ i ^ 2 + fi i ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h2]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      refine abs_le.2 ⟨?_, ?_⟩
      · nlinarith [sq_nonneg (fn * γ i + fi i)]
      · nlinarith [sq_nonneg (fn * γ i - fi i)]
    have hquot : flowRemainder lam f x t / t ^ 2 =
        u ^ 2 * fn ^ 2 + fn ^ 2 * (∑ i : Fin d, γ i ^ 2) -
          2 * fn * ∑ i : Fin d, fi i * γ i := by
      rw [flowRemainder_eq_mul_sq, mul_div_cancel_left₀ _ (pow_ne_zero 2 ht)]
    rw [hquot]
    have hnonneg1 : 0 ≤ u ^ 2 * fn ^ 2 := by positivity
    have hnonneg2 : 0 ≤ fn ^ 2 * ∑ i : Fin d, γ i ^ 2 :=
      mul_nonneg (sq_nonneg fn) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    have hterm1 : u ^ 2 * fn ^ 2 ≤ lam ^ 2 * (L : ℝ) ^ 2 :=
      mul_le_mul hu_sq hfn_sq (sq_nonneg _) (sq_nonneg _)
    have hterm2 : fn ^ 2 * (∑ i : Fin d, γ i ^ 2) ≤ (L : ℝ) ^ 2 * lam ^ 2 :=
      mul_le_mul hfn_sq hγ_sq (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (sq_nonneg _)
    have habs_sub : |u ^ 2 * fn ^ 2 + fn ^ 2 * (∑ i : Fin d, γ i ^ 2) -
          2 * fn * ∑ i : Fin d, fi i * γ i| ≤
        (u ^ 2 * fn ^ 2 + fn ^ 2 * ∑ i : Fin d, γ i ^ 2) +
          |2 * fn * ∑ i : Fin d, fi i * γ i| :=
      (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (add_nonneg hnonneg1 hnonneg2)])
    linarith

end RemainderAsymptotics

section JacobianExpansion

variable {d : ℕ}

/-! ### Squared Jacobian expansion in `Ω_λ` and `s = t²` difference quotient -/

/-- Determinant formula for `J[f](x, t)²` on `flowDiffSet lam f` in terms of `flowAlpha` and
`flowBeta`. -/
theorem flowJacobian_sq_eq_det_cone {lam : ℝ} {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ flowDiffSet lam f) (t : ℝ) :
    flowJacobian (coneProfile lam) f x t ^ 2 =
      (1 + flowAlpha lam f (Fin.last d) x t) ^ 2 *
        (1 + ∑ i : Fin d, flowBeta f i.castSucc x t ^ 2) +
      flowBeta f (Fin.last d) x t ^ 2 *
        (1 + ∑ i : Fin d, flowAlpha lam f i.castSucc x t ^ 2) -
      2 * (1 + flowAlpha lam f (Fin.last d) x t) * flowBeta f (Fin.last d) x t *
        ∑ i : Fin d, flowAlpha lam f i.castSucc x t * flowBeta f i.castSucc x t := by
  rw [flowJacobian_def]
  exact clm_normDet_sq_eq_of_columns
    (fun j ↦ flowAlpha lam f j x t) (fun j ↦ flowBeta f j x t)
    (fderiv ℝ (fun y ↦ deformationFlow (coneProfile lam) f y t) x)
    (fderiv_deformationFlow_cone_of_mem_flowDiffSet hx t)

private theorem flowJacobian_sq_eq_of_columns_aux (lam : ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ)
    (hcol : ∀ j : Fin (d + 1),
      fderiv ℝ (fun y ↦ deformationFlow (coneProfile lam) f y t) x (EuclideanSpace.single j 1) =
        EuclideanSpace.single j.castSucc 1 +
          flowAlpha lam f j x t • EuclideanSpace.single (Fin.last d).castSucc 1 +
          flowBeta f j x t • EuclideanSpace.single (Fin.last (d + 1)) 1) :
    flowJacobian (coneProfile lam) f x t ^ 2 =
      1 + t ^ 2 * (‖∇ f x‖ ^ 2 +
        2 * lam * f x * partialDerivSlice f (Fin.last d) x /
          Real.sqrt (‖sliceHoriz x‖ ^ 2 + t ^ 2 * f x ^ 2)) +
      flowRemainder lam f x t := by
  rw [flowJacobian_def, clm_normDet_sq_eq_one_add_two_alpha_add_sum_sq_add_remainder
    (fun j ↦ flowAlpha lam f j x t) (fun j ↦ flowBeta f j x t)
    (fderiv ℝ (fun y ↦ deformationFlow (coneProfile lam) f y t) x) hcol,
    ← flowRemainder_def, flowAlpha_last]
  have hsum : ∑ j : Fin (d + 1), flowBeta f j x t ^ 2 = t ^ 2 * ‖∇ f x‖ ^ 2 := by
    rw [norm_sq_gradient_eq_sum_partialDerivSlice_sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [flowBeta_def]; ring
  rw [hsum]
  ring

/-- Quadratic expansion of `J[f](x, t)²` at any point where `sliceHoriz x ≠ 0` and `f` is
differentiable at `x`. -/
theorem flowJacobian_sq_eq_cone (lam : ℝ) {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx' : sliceHoriz x ≠ 0)
    (hf : DifferentiableAt ℝ f x) (t : ℝ) :
    flowJacobian (coneProfile lam) f x t ^ 2 =
      1 + t ^ 2 * (‖∇ f x‖ ^ 2 +
        2 * lam * f x * partialDerivSlice f (Fin.last d) x /
          Real.sqrt (‖sliceHoriz x‖ ^ 2 + t ^ 2 * f x ^ 2)) +
      flowRemainder lam f x t :=
  flowJacobian_sq_eq_of_columns_aux lam f x t (fderiv_deformationFlow_cone lam hx' hf t)

/-- Quadratic expansion of `J[f](x, t)²` across the entire differentiability locus
`flowDiffSet lam f`. -/
theorem flowJacobian_sq_eq_cone_of_mem_flowDiffSet {lam : ℝ}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : x ∈ flowDiffSet lam f) (t : ℝ) :
    flowJacobian (coneProfile lam) f x t ^ 2 =
      1 + t ^ 2 * (‖∇ f x‖ ^ 2 +
        2 * lam * f x * partialDerivSlice f (Fin.last d) x /
          Real.sqrt (‖sliceHoriz x‖ ^ 2 + t ^ 2 * f x ^ 2)) +
      flowRemainder lam f x t :=
  flowJacobian_sq_eq_of_columns_aux lam f x t (fderiv_deformationFlow_cone_of_mem_flowDiffSet hx t)

/-- For `1 ≤ d` and `f` Lipschitz on `closure (coneSlice d lam)`, the quadratic expansion of
`J[f](x, t)²` holds simultaneously for all `t ∈ ℝ` at almost every `x ∈ coneSlice d lam`. -/
theorem ae_flowJacobian_sq_eq_cone (hd : 1 ≤ d) (lam : ℝ) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam))) :
    ∀ᵐ x ∂volume.restrict (coneSlice d lam), ∀ t : ℝ,
      flowJacobian (coneProfile lam) f x t ^ 2 =
        1 + t ^ 2 * (‖∇ f x‖ ^ 2 +
          2 * lam * f x * partialDerivSlice f (Fin.last d) x /
            Real.sqrt (‖sliceHoriz x‖ ^ 2 + t ^ 2 * f x ^ 2)) +
        flowRemainder lam f x t := by
  filter_upwards [ae_differentiableAt_and_sliceHoriz_ne_zero hd lam hf_lip] with x ⟨hf, hx'⟩ t
  exact flowJacobian_sq_eq_cone lam hx' hf t

/-- Complete quadratic expansion of `J[f](x, t)²` together with the support, almost-everywhere
vanishing limit, and global `L^∞` bound of `R[f](x, t) / t²` for `f` Lipschitz on
`closure (coneSlice d lam)` (`1 ≤ d`). -/
theorem jacobian_sq_expansion (hd : 1 ≤ d) (lam : ℝ) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam))) :
    (∀ t : ℝ,
      sliceSupport (coneProfile lam) (fun x ↦ flowRemainder lam f x t) ⊆
        sliceSupport (coneProfile lam) f) ∧
    (∀ᵐ x ∂volume.restrict (coneSlice d lam),
      Tendsto (fun t ↦ flowRemainder lam f x t / t ^ 2) (𝓝 0) (𝓝 0)) ∧
    (∃ C ≥ 0, ∀ t : ℝ, ∀ x ∈ coneSlice d lam, |flowRemainder lam f x t / t ^ 2| ≤ C) ∧
    (∀ᵐ x ∂volume.restrict (coneSlice d lam), ∀ t : ℝ,
      flowJacobian (coneProfile lam) f x t ^ 2 =
        1 + t ^ 2 * (‖∇ f x‖ ^ 2 +
          2 * lam * f x * partialDerivSlice f (Fin.last d) x /
            Real.sqrt (‖sliceHoriz x‖ ^ 2 + t ^ 2 * f x ^ 2)) +
        flowRemainder lam f x t) :=
  ⟨sliceSupport_flowRemainder_subset lam f,
    ae_tendsto_flowRemainder_div_sq hd lam f,
    ⟨(3 * lam ^ 2 + 1) * (L : ℝ) ^ 2, by positivity,
      fun t x hx ↦ abs_flowRemainder_div_sq_le lam hf_lip hx t⟩,
    ae_flowJacobian_sq_eq_cone hd lam hf_lip⟩

/-- Difference quotient `G[f](x, s) = (J[f](x, √s)² - 1) / s` of the squared flow Jacobian with
respect to `s = t²`. -/
noncomputable def squaredJacobianSlope (lam : ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (s : ℝ) : ℝ :=
  (flowJacobian (coneProfile lam) f x (Real.sqrt s) ^ 2 - 1) / s

/-- Definitional equation for `squaredJacobianSlope`. -/
theorem squaredJacobianSlope_def (lam : ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (s : ℝ) :
    squaredJacobianSlope lam f x s =
      (flowJacobian (coneProfile lam) f x (Real.sqrt s) ^ 2 - 1) / s := by
  rfl

/-- `squaredJacobianSlope lam f · s` is Borel measurable for every function `f` and `s ∈ ℝ`. -/
@[fun_prop]
theorem measurable_squaredJacobianSlope (lam : ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (s : ℝ) :
    Measurable (fun x ↦ squaredJacobianSlope lam f x s) := by
  have hjac : Measurable (fun x ↦ flowJacobian (coneProfile lam) f x (Real.sqrt s)) := by
    rw [funext fun x ↦ flowJacobian_def (coneProfile lam) f x (Real.sqrt s)]
    exact ContinuousLinearMap.continuous_normDet.measurable.comp
      (measurable_fderiv ℝ (fun y ↦ deformationFlow (coneProfile lam) f y (Real.sqrt s)))
  simp only [squaredJacobianSlope_def]
  fun_prop

/-- When `f` is Lipschitz on `closure (coneSlice d lam)`, `flowRemainder lam f · t` is
`AEStronglyMeasurable` on every subset `s ⊆ closure (coneSlice d lam)`. -/
theorem aestronglyMeasurable_flowRemainder_restrict (lam : ℝ) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    {s : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hs : s ⊆ closure (coneSlice d lam)) (t : ℝ) :
    AEStronglyMeasurable (fun x ↦ flowRemainder lam f x t) (volume.restrict s) := by
  obtain ⟨f_ext, hf_ext_lip, hf_ext_eq⟩ := hf_lip.extend_real
  have hmeas : Measurable (fun x ↦ flowRemainder lam f_ext x t) :=
    measurable_flowRemainder lam hf_ext_lip.continuous.measurable t
  refine hmeas.aestronglyMeasurable.congr ?_
  have hnull : volume (s \ coneSlice d lam) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (volume_frontier_coneSlice d lam)
    have hclos : x ∈ closure (coneSlice d lam) := hs hx.1
    rw [closure_eq_self_union_frontier] at hclos
    exact hclos.resolve_left hx.2
  have hae_slice : ∀ᵐ x ∂volume.restrict s, x ∈ coneSlice d lam := by
    rw [ae_iff]
    change (volume.restrict s) (coneSlice d lam)ᶜ = 0
    rw [Measure.restrict_apply (isOpen_coneSlice d lam).measurableSet.compl]
    simpa [Set.sdiff_eq, inter_comm] using hnull
  filter_upwards [hae_slice] with x hx
  have hev : f_ext =ᶠ[𝓝 x] f := by
    filter_upwards [(isOpen_coneSlice d lam).mem_nhds hx] with y hy
    exact (hf_ext_eq (subset_closure hy)).symm
  have hfx : f_ext x = f x := hev.eq_of_nhds
  have hdf : ∀ j : Fin (d + 1), partialDerivSlice f_ext j x = partialDerivSlice f j x := fun j ↦ by
    rw [partialDerivSlice_def, partialDerivSlice_def, Filter.EventuallyEq.fderiv_eq hev]
  have hα : (fun j ↦ flowAlpha lam f_ext j x t) = fun j ↦ flowAlpha lam f j x t := by
    ext j
    induction j using Fin.lastCases with
    | last => simp [hfx, hdf]
    | cast i => simp [hfx, hdf]
  have hβ : (fun j ↦ flowBeta f_ext j x t) = fun j ↦ flowBeta f j x t := by
    ext j
    simp [flowBeta_def, hdf]
  rw [flowRemainder_def, flowRemainder_def, hα, hβ]

/-- For `s ≠ 0`, `J[f](x, √s)² = 1 + s G[f](x, s)` and `J[f](x, √s) = √(1 + s G[f](x, s))`. -/
theorem flowJacobian_sqrt_eq {lam : ℝ} {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (d + 1))} {s : ℝ} (hs : s ≠ 0) :
    flowJacobian (coneProfile lam) f x (Real.sqrt s) ^ 2 =
      1 + s * squaredJacobianSlope lam f x s ∧
    flowJacobian (coneProfile lam) f x (Real.sqrt s) =
      Real.sqrt (1 + s * squaredJacobianSlope lam f x s) := by
  have hsq : flowJacobian (coneProfile lam) f x (Real.sqrt s) ^ 2 =
      1 + s * squaredJacobianSlope lam f x s := by
    rw [squaredJacobianSlope_def, mul_div_cancel₀ _ hs]
    ring
  refine ⟨hsq, ?_⟩
  rw [← hsq, Real.sqrt_sq (flowJacobian_nonneg (coneProfile lam) f x (Real.sqrt s))]

/-- Outside `sliceSupport (coneProfile lam) f` inside `coneSlice d lam`,
`squaredJacobianSlope lam f x s = 0` for all `s`. -/
theorem squaredJacobianSlope_eq_zero_of_notMem_sliceSupport (lam : ℝ)
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : x ∈ coneSlice d lam \ sliceSupport (coneProfile lam) f) (s : ℝ) :
    squaredJacobianSlope lam f x s = 0 := by
  have hx_ax : x ∈ axialSlice (coneProfile lam) \ sliceSupport (coneProfile lam) f := by
    rwa [← coneSlice_def]
  rw [squaredJacobianSlope_def,
    flowJacobian_eq_one_of_notMem_sliceSupport (continuous_coneProfile lam) hx_ax (Real.sqrt s)]
  simp

/-- Explicit formula for `squaredJacobianSlope lam f x s` when `x ∈ flowDiffSet lam f` and
`0 < s`. -/
theorem squaredJacobianSlope_eq_of_mem_flowDiffSet {lam : ℝ}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : x ∈ flowDiffSet lam f) {s : ℝ} (hs : 0 < s) :
    squaredJacobianSlope lam f x s =
      ‖∇ f x‖ ^ 2 +
        2 * lam * f x * partialDerivSlice f (Fin.last d) x /
          Real.sqrt (‖sliceHoriz x‖ ^ 2 + s * f x ^ 2) +
        flowRemainder lam f x (Real.sqrt s) / s := by
  rw [squaredJacobianSlope_def, flowJacobian_sq_eq_cone_of_mem_flowDiffSet hx (Real.sqrt s),
    Real.sq_sqrt hs.le]
  field_simp [hs.ne']
  ring

/-- Pointwise bound `|R[f](x, √s) / s| ≤ (3 λ² + 1) L²` for `x ∈ coneSlice d lam` and `0 ≤ s`. -/
theorem abs_flowRemainder_sqrt_div_le (lam : ℝ) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ coneSlice d lam) {s : ℝ} (hs : 0 ≤ s) :
    |flowRemainder lam f x (Real.sqrt s) / s| ≤ (3 * lam ^ 2 + 1) * (L : ℝ) ^ 2 := by
  have h := abs_flowRemainder_div_sq_le lam hf_lip hx (Real.sqrt s)
  rwa [Real.sq_sqrt hs] at h

private theorem tendsto_sqrt_nhdsWithin_zero_right :
    Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (by simpa using Real.continuous_sqrt.tendsto 0 :
    Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds

/-- Almost-everywhere vanishing limit `lim_{s → 0⁺} R[f](x, √s) / s = 0` on `coneSlice d lam` for
`1 ≤ d`. -/
theorem ae_tendsto_flowRemainder_sqrt_div (hd : 1 ≤ d) (lam : ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    ∀ᵐ x ∂volume.restrict (coneSlice d lam),
      Tendsto (fun s ↦ flowRemainder lam f x (Real.sqrt s) / s) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [ae_tendsto_flowRemainder_div_sq hd lam f] with x hx
  refine (hx.comp tendsto_sqrt_nhdsWithin_zero_right).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  simp [Real.sq_sqrt hs.le]

/-- Uniform bound `|√s · G[f](x, s)| ≤ L² + 2 |λ| L + (3 λ² + 1) L²` for `x ∈ flowDiffSet lam f`
and `0 < s ≤ 1`. -/
theorem abs_sqrt_mul_squaredJacobianSlope_le {lam : ℝ} {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam)))
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ flowDiffSet lam f)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    |Real.sqrt s * squaredJacobianSlope lam f x s| ≤
      (L : ℝ) ^ 2 + 2 * |lam| * (L : ℝ) + (3 * lam ^ 2 + 1) * (L : ℝ) ^ 2 := by
  have hx_slice : x ∈ coneSlice d lam := flowDiffSet_subset_coneSlice lam f hx
  have hnhds : closure (coneSlice d lam) ∈ 𝓝 x :=
    Filter.mem_of_superset ((isOpen_coneSlice d lam).mem_nhds hx_slice) subset_closure
  have hgrad_sq : ‖∇ f x‖ ^ 2 ≤ (L : ℝ) ^ 2 :=
    sq_le_sq₀ (norm_nonneg _) L.coe_nonneg |>.2 (norm_gradient_le_of_lipschitzOnWith hnhds hf_lip)
  have hfn_le : |partialDerivSlice f (Fin.last d) x| ≤ L :=
    abs_partialDerivSlice_le_of_lipschitzOnWith hnhds hf_lip (Fin.last d)
  have hsqrt_le : Real.sqrt s ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hs1
  have hsqrt_pos : 0 ≤ Real.sqrt s := Real.sqrt_nonneg s
  rw [squaredJacobianSlope_eq_of_mem_flowDiffSet hx hs0, mul_add, mul_add]
  have h1 : |Real.sqrt s * ‖∇ f x‖ ^ 2| ≤ (L : ℝ) ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    calc Real.sqrt s * ‖∇ f x‖ ^ 2
        ≤ 1 * (L : ℝ) ^ 2 := mul_le_mul hsqrt_le hgrad_sq (sq_nonneg _) zero_le_one
      _ = (L : ℝ) ^ 2 := one_mul _
  have h2 : |Real.sqrt s * (2 * lam * f x * partialDerivSlice f (Fin.last d) x /
      Real.sqrt (‖sliceHoriz x‖ ^ 2 + s * f x ^ 2))| ≤ 2 * |lam| * (L : ℝ) := by
    have hrew : Real.sqrt s * (2 * lam * f x * partialDerivSlice f (Fin.last d) x /
          Real.sqrt (‖sliceHoriz x‖ ^ 2 + s * f x ^ 2)) =
        2 * lam * partialDerivSlice f (Fin.last d) x *
          (Real.sqrt s * f x /
            Real.sqrt (‖sliceHoriz x‖ ^ 2 + (Real.sqrt s * f x) ^ 2)) := by
      rw [mul_pow, Real.sq_sqrt hs0.le]
      ring
    rw [hrew, abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two]
    calc 2 * |lam| * |partialDerivSlice f (Fin.last d) x| *
          |Real.sqrt s * f x /
            Real.sqrt (‖sliceHoriz x‖ ^ 2 + (Real.sqrt s * f x) ^ 2)|
        ≤ 2 * |lam| * (L : ℝ) * 1 := by
          gcongr
          exact div_sqrt_add_sq_le_one ‖sliceHoriz x‖ (Real.sqrt s * f x)
      _ = 2 * |lam| * (L : ℝ) := mul_one _
  have h3 : |Real.sqrt s * (flowRemainder lam f x (Real.sqrt s) / s)| ≤
      (3 * lam ^ 2 + 1) * (L : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg hsqrt_pos]
    calc Real.sqrt s * |flowRemainder lam f x (Real.sqrt s) / s|
        ≤ 1 * ((3 * lam ^ 2 + 1) * (L : ℝ) ^ 2) :=
          mul_le_mul hsqrt_le (abs_flowRemainder_sqrt_div_le lam hf_lip hx_slice hs0.le)
            (abs_nonneg _) zero_le_one
      _ = (3 * lam ^ 2 + 1) * (L : ℝ) ^ 2 := one_mul _
  exact (abs_add_three _ _ _).trans (by linarith)

/-- Pointwise limit `lim_{s → 0⁺} √s · G[f](x, s) = 0` at every point `x ∈ flowDiffSet lam f` with
`sliceHoriz x ≠ 0`. -/
theorem tendsto_sqrt_mul_squaredJacobianSlope_nhdsWithin_zero {lam : ℝ}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : x ∈ flowDiffSet lam f) (hx' : sliceHoriz x ≠ 0) :
    Tendsto (fun s ↦ Real.sqrt s * squaredJacobianSlope lam f x s) (𝓝[>] 0) (𝓝 0) := by
  have hS0 : Real.sqrt (‖sliceHoriz x‖ ^ 2 + (0 : ℝ) * f x ^ 2) ≠ 0 := by
    simpa [Real.sqrt_sq (norm_nonneg (sliceHoriz x))] using norm_ne_zero_iff.2 hx'
  have hlead_cont : ContinuousAt (fun s : ℝ ↦
      Real.sqrt s * (‖∇ f x‖ ^ 2 +
        2 * lam * f x * partialDerivSlice f (Fin.last d) x /
          Real.sqrt (‖sliceHoriz x‖ ^ 2 + s * f x ^ 2))) 0 := by
    fun_prop (disch := assumption)
  have hlead0 : Tendsto (fun s : ℝ ↦
      Real.sqrt s * (‖∇ f x‖ ^ 2 +
        2 * lam * f x * partialDerivSlice f (Fin.last d) x /
          Real.sqrt (‖sliceHoriz x‖ ^ 2 + s * f x ^ 2))) (𝓝 0) (𝓝 0) := by
    simpa using hlead_cont.tendsto
  have hlead := hlead0.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hrem : Tendsto (fun s : ℝ ↦ Real.sqrt s * (flowRemainder lam f x (Real.sqrt s) / s))
      (𝓝[>] 0) (𝓝 0) := by
    have hR : Tendsto (fun s ↦ flowRemainder lam f x (Real.sqrt s) / s) (𝓝[>] 0) (𝓝 0) := by
      refine ((tendsto_flowRemainder_div_sq_nhds_zero lam f hx').comp
        tendsto_sqrt_nhdsWithin_zero_right).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      simp [Real.sq_sqrt hs.le]
    simpa using tendsto_sqrt_nhdsWithin_zero_right.mul hR
  have hsum : Tendsto (fun s : ℝ ↦
      Real.sqrt s * (‖∇ f x‖ ^ 2 +
        2 * lam * f x * partialDerivSlice f (Fin.last d) x /
          Real.sqrt (‖sliceHoriz x‖ ^ 2 + s * f x ^ 2)) +
      Real.sqrt s * (flowRemainder lam f x (Real.sqrt s) / s)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hlead.add hrem
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [squaredJacobianSlope_eq_of_mem_flowDiffSet hx hs]
  ring

/-- Almost-everywhere limit `lim_{s → 0⁺} √s · G[f](x, s) = 0` on `coneSlice d lam` when `1 ≤ d`
and `f` is Lipschitz on `closure (coneSlice d lam)`. -/
theorem ae_tendsto_sqrt_mul_squaredJacobianSlope (hd : 1 ≤ d) (lam : ℝ) {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (coneSlice d lam))) :
    ∀ᵐ x ∂volume.restrict (coneSlice d lam),
      Tendsto (fun s ↦ Real.sqrt s * squaredJacobianSlope lam f x s) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [ae_restrict_mem (isOpen_coneSlice d lam).measurableSet,
    ae_differentiableAt_and_sliceHoriz_ne_zero hd lam hf_lip] with x hx_slice ⟨hf, hx'⟩
  exact tendsto_sqrt_mul_squaredJacobianSlope_nhdsWithin_zero (Or.inl ⟨hx_slice, hx', hf⟩) hx'

end JacobianExpansion

section ErrataWitnesses

/-! ### Concrete witnesses for the `‖sliceHoriz x‖` vs `‖x‖` and `sliceHoriz x ≠ 0` distinctions -/

/-- For `0 < lam` and every `x ∈ coneSlice d lam` with `sliceHoriz x i ≠ 0`, `‖sliceHoriz x‖ < ‖x‖`
and therefore `sliceHoriz x i / ‖sliceHoriz x‖ ≠ sliceHoriz x i / ‖x‖`. -/
theorem sliceHoriz_div_norm_ne_div_norm_slice {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ coneSlice d lam)
    {i : Fin d} (hi : sliceHoriz x i ≠ 0) :
    sliceHoriz x i / ‖sliceHoriz x‖ ≠ sliceHoriz x i / ‖x‖ := by
  have hx' : sliceHoriz x ≠ 0 := fun h0 ↦ hi (by simp [h0])
  have hnorm_pos : 0 < ‖sliceHoriz x‖ := norm_pos_iff.2 hx'
  have hvert_pos : 0 < sliceVert x := by
    have hslice := (mem_coneSlice_iff lam x).1 hx
    linarith [mul_pos hlam hnorm_pos]
  have hlt_sq : ‖sliceHoriz x‖ ^ 2 < ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sliceHoriz_add_sliceVert]
    linarith [sq_pos_of_pos hvert_pos]
  have hlt_norm : ‖sliceHoriz x‖ < ‖x‖ := by
    nlinarith [norm_nonneg x]
  have hnorm_x_pos : 0 < ‖x‖ := lt_trans hnorm_pos hlt_norm
  intro heq
  have hmul : sliceHoriz x i * ‖x‖ = sliceHoriz x i * ‖sliceHoriz x‖ :=
    (div_eq_div_iff hnorm_pos.ne' hnorm_x_pos.ne').1 heq
  exact hlt_norm.ne' (mul_left_cancel₀ hi hmul)

/-- Concrete non-degenerate witness in `coneSlice 1 1` (`n = 2`, `λ = 1`) showing that for `f = 0`
at `x = (1, 2) ∈ Σ`, the actual axial component of `∂_1 Φ[f](x, t)` is `0`, whereas the literal
formula replacing `‖sliceHoriz x‖` by `‖x‖` in the subtracted term equals `1 - 1 / √5 ≠ 0`. -/
theorem cone_de_i_literal_norm_counterexample :
    let x : EuclideanSpace ℝ (Fin 2) := mkSlice (EuclideanSpace.single 0 1) 2
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := 0
    x ∈ coneSlice 1 1 ∧
      x ≠ 0 ∧
      LipschitzOnWith 0 f (closure (coneSlice 1 1)) ∧
      HasCompactSupport (fun y : closure (coneSlice 1 1) ↦ f y) ∧
      (∀ t : ℝ, ambientAxis
        (fderiv ℝ (fun y ↦ deformationFlow (coneProfile 1) f y t) x
          (EuclideanSpace.single 0 1)) = 0) ∧
      (∀ t : ℝ,
        (1 : ℝ) * (t ^ 2 * f x * partialDerivSlice f 0 x /
            Real.sqrt (‖sliceHoriz x‖ ^ 2 + t ^ 2 * f x ^ 2) +
          sliceHoriz x 0 / Real.sqrt (‖sliceHoriz x‖ ^ 2 + t ^ 2 * f x ^ 2) -
          sliceHoriz x 0 / ‖x‖) = 1 - 1 / Real.sqrt 5 ∧
        1 - 1 / Real.sqrt 5 ≠ 0) := by
  intro x f
  have hx_horiz : sliceHoriz x = EuclideanSpace.single 0 1 := sliceHoriz_mkSlice _ _
  have hx_vert : sliceVert x = 2 := sliceVert_mkSlice _ _
  have hnorm_horiz : ‖sliceHoriz x‖ = 1 := by rw [hx_horiz]; simp
  have hnorm_x : ‖x‖ = Real.sqrt 5 := by
    have hsq : ‖x‖ ^ 2 = 5 := by
      rw [norm_sq_eq_sliceHoriz_add_sliceVert, hnorm_horiz, hx_vert]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg x), hsq]
  have hx_mem : x ∈ coneSlice 1 1 := by
    rw [mem_coneSlice_iff, hnorm_horiz, hx_vert]
    norm_num
  have hx_ne : x ≠ 0 := by
    intro h0
    have : sliceVert x = 0 := by rw [h0]; simp
    linarith
  have hf_lip : LipschitzOnWith 0 f (closure (coneSlice 1 1)) := by
    refine LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ ?_
    simp [f]
  have hf_supp : HasCompactSupport (fun y : closure (coneSlice 1 1) ↦ f y) :=
    HasCompactSupport.zero
  have hx'_ne : sliceHoriz x ≠ 0 := by
    rw [ ← norm_ne_zero_iff, hnorm_horiz ]
    exact one_ne_zero
  refine ⟨hx_mem, hx_ne, hf_lip, hf_supp, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hf_diff : DifferentiableAt ℝ f x := differentiableAt_const (0 : ℝ)
    have hcol := fderiv_deformationFlow_cone 1 hx'_ne hf_diff t 0
    have hα0 : flowAlpha 1 f 0 x t = 0 := flowAlpha_eq_zero_of_eq_zero 1 rfl 0 t
    rw [hcol, hα0]
    simp [f, ambientAxis_def]
  · have hx0 : x 0 = 1 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hx_horiz
    have hsqrt5_gt1 : (1 : ℝ) < Real.sqrt 5 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    refine ⟨?_, ?_⟩
    · simp [f, hx0, hnorm_horiz, hnorm_x, one_div]
    · have hdiv_lt : 1 / Real.sqrt 5 < 1 := (div_lt_one (by linarith)).2 hsqrt5_gt1
      linarith

/-- Concrete non-degenerate witness in `coneSlice 1 1` (`n = 2`, `λ = 1`) showing that on the
vertical axis (`x = (0, 2) ∈ Σ`, so `x ≠ 0` while `sliceHoriz x = 0`), there exists a compactly
supported Lipschitz function `f` differentiable at `x` with `x ∈ sliceSupport (coneProfile 1) f`
for which `y ↦ Φ[f](y, 1)` is not differentiable at `x`. -/
theorem cone_not_differentiableAt_vertical_axis_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      x ∈ coneSlice 1 1 ∧
      x ≠ 0 ∧
      sliceHoriz x = 0 ∧
      LipschitzOnWith 2 f (closure (coneSlice 1 1)) ∧
      HasCompactSupport (fun y : closure (coneSlice 1 1) ↦ f y) ∧
      x ∈ sliceSupport (coneProfile 1) f ∧
      DifferentiableAt ℝ f x ∧
      ¬ DifferentiableAt ℝ (fun y ↦ deformationFlow (coneProfile 1) f y 1) x := by
  let x : EuclideanSpace ℝ (Fin 2) := mkSlice 0 2
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ min 1 (max 0 (2 - 2 * ‖y - x‖))
  have hf_ball : ∀ y : EuclideanSpace ℝ (Fin 2), ‖y - x‖ < 1 / 2 → f y = 1 := fun y hlt ↦ by
    have hge1 : 1 ≤ 2 - 2 * ‖y - x‖ := by linarith
    have hmax : max (0 : ℝ) (2 - 2 * ‖y - x‖) = 2 - 2 * ‖y - x‖ := max_eq_right (by linarith)
    simp [f, hmax, min_eq_left hge1]
  have hx_mem : x ∈ coneSlice 1 1 := by
    rw [mem_coneSlice_iff, sliceHoriz_mkSlice, sliceVert_mkSlice, norm_zero]
    norm_num
  refine ⟨f, x, hx_mem, ?_, sliceHoriz_mkSlice 0 2, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have : sliceVert x = 0 := by rw [h0]; simp
    rw [sliceVert_mkSlice] at this
    norm_num at this
  · refine LipschitzOnWith.of_dist_le_mul fun u _ v _ ↦ ?_
    simp only [f, Real.dist_eq, NNReal.coe_ofNat]
    have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b ↦ by
      rcases le_total 1 a <;> rcases le_total 1 b <;>
        simp only [min_eq_left, min_eq_right, *] <;>
        rw [abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
      rcases le_total 0 a <;> rcases le_total 0 b <;>
        simp only [max_eq_left, max_eq_right, *] <;>
        rw [abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    have hnorm : |‖u - x‖ - ‖v - x‖| ≤ dist u v := by
      simpa [sub_sub_sub_cancel_right, dist_eq_norm] using abs_norm_sub_norm_le (u - x) (v - x)
    calc |min 1 (max 0 (2 - 2 * ‖u - x‖)) - min 1 (max 0 (2 - 2 * ‖v - x‖))|
        ≤ |max 0 (2 - 2 * ‖u - x‖) - max 0 (2 - 2 * ‖v - x‖)| := hmin _ _
      _ ≤ |(2 - 2 * ‖u - x‖) - (2 - 2 * ‖v - x‖)| := hmax _ _
      _ = 2 * |‖u - x‖ - ‖v - x‖| := by
            rw [show (2 - 2 * ‖u - x‖) - (2 - 2 * ‖v - x‖) =
              -(2 * (‖u - x‖ - ‖v - x‖)) by ring, abs_neg, abs_mul, abs_of_pos zero_lt_two]
      _ ≤ 2 * dist u v := mul_le_mul_of_nonneg_left hnorm zero_le_two
  · refine HasCompactSupport.intro (K := Subtype.val ⁻¹' Metric.closedBall x 1)
      (isClosed_closure.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall x 1))
      fun z hz ↦ ?_
    have hgt : 1 < ‖(z : EuclideanSpace ℝ (Fin 2)) - x‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hz
    simp [f, max_eq_left (by linarith : 2 - 2 * ‖(z : EuclideanSpace ℝ (Fin 2)) - x‖ ≤ 0)]
  · rw [sliceSupport_def]
    refine ⟨⟨x, subset_closure (coneSlice_def 1 1 ▸ hx_mem)⟩, subset_tsupport _ ?_, rfl⟩
    simp [Function.mem_support, hf_ball x (by simp)]
  · refine (differentiableAt_const (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    exact hf_ball y (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
  · intro hdiff
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ mkSlice (EuclideanSpace.single 0 s) 2
    have hγ_eq : γ = fun s ↦ x + s • EuclideanSpace.single 0 1 := by
      ext s j
      fin_cases j <;> simp [γ, x, mkSlice_def, Fin.snoc]
    have hγ_diff : DifferentiableAt ℝ γ 0 := by
      rw [hγ_eq]
      exact (differentiableAt_const x).add (differentiableAt_id.smul_const _)
    have hγ0 : γ 0 = x := by rw [hγ_eq]; simp
    have hdiff0 : DifferentiableAt ℝ (fun y ↦ deformationFlow (coneProfile 1) f y 1) (γ 0) :=
      hγ0.symm ▸ hdiff
    have hcomp_diff := (ambientAxisL 1).differentiableAt.comp 0 (hdiff0.comp 0 hγ_diff)
    have hev_s : (fun s : ℝ ↦ ambientAxisL 1 (deformationFlow (coneProfile 1) f (γ s) 1)) =ᶠ[𝓝 0]
        fun s : ℝ ↦ 2 + Real.sqrt (s ^ 2 + 1) - |s| := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
      have hslt : |s| < 1 / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      have hnorm_sub : ‖γ s - x‖ = |s| := by
        rw [hγ_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]; simp
      simp [ambientAxisL_apply, hf_ball (γ s) (hnorm_sub.trans_lt hslt), coneProfile_def, γ,
        Real.sqrt_sq_eq_abs]
    have hdiff_sub := hcomp_diff.congr_of_eventuallyEq hev_s.symm
    have hdiff_smooth : DifferentiableAt ℝ (fun s : ℝ ↦ 2 + Real.sqrt (s ^ 2 + 1)) 0 :=
      (differentiableAt_const (2 : ℝ)).add
        (((differentiableAt_id.pow 2).add_const 1).sqrt (by norm_num))
    have hdiff_abs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
      refine (hdiff_smooth.sub hdiff_sub).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
      simp
    exact not_differentiableAt_abs_zero hdiff_abs

end ErrataWitnesses

end Papers.arxiv_2502_21205

end
