module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail N. Kolountzakis, Sha Wu,
   "Spectrality of a measure consisting of two line segments", arXiv:2501.11367,
   https://arxiv.org/abs/2501.11367, DOI: https://doi.org/10.1007/s00041-025-10212-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.SpectralMeasure.Basic
public import PaperLib.Analysis.SpecialFunctions.ComplexSinc
public import Mathlib.MeasureTheory.Measure.Support

import PaperLib.Analysis.Fourier.BandLimited

/-!
# Foundations for Symmetric Additive Measures and Two-Segment Fourier Calculus

Foundational definitions and analytic calculus for M. N. Kolountzakis and S. Wu,
*Spectrality of a measure consisting of two line segments* (`arXiv:2501.11367`), covering the
2D Euclidean coordinate embeddings, symmetric additive measures, the two-segment probability measure
$\rho_t$, the normalized sinc function, and exact Fourier transform and zero-set formulas.

## Main declarations

* **2D coordinate embeddings**: `prodEquivEuclideanFinTwo`, `swapEuclideanFinTwo`, `horizEmbed`,
  `vertEmbed`, along with `@[simp]` coordinate evaluations, inner product identities, swap
  actions, injectivity, continuity, measurability, and `MeasurableEmbedding`.
* **Symmetric additive measures**: `symmAdditiveMeasure`, `symmAdditiveMeasure_def`,
  `symmAdditiveMeasure_eq_prod`, `isFiniteMeasure_symmAdditiveMeasure`,
  `isProbabilityMeasure_symmAdditiveMeasure`, `noAtoms_symmAdditiveMeasure`,
  `symmAdditiveMeasure_map_swap`, `integral_symmAdditiveMeasure`,
  `fourierMeasure_symmAdditiveMeasure`.
* **Two-segment probability measure**: `halfLebesgueIcc`, `twoSegmentMeasure`,
  `isProbabilityMeasure_twoSegmentMeasure`, `noAtoms_halfLebesgueIcc`, `noAtoms_twoSegmentMeasure`,
  `twoSegmentMeasure_map_swap`, `isSpectralPair_swap_iff`, `integral_twoSegmentMeasure`,
  `integral_horiz_twoSegmentMeasure`, `integral_vert_twoSegmentMeasure`,
  `support_twoSegmentMeasure`, `horizEmbed_mem_support_twoSegmentMeasure`,
  `vertEmbed_mem_support_twoSegmentMeasure`.
* **Normalized sinc**: `unitSinc`, `unitSinc_def`, `unitSinc_zero`, `unitSinc_of_ne_zero`,
  `unitSinc_neg`, `complex_sinc_pi_mul_ofReal`, `abs_unitSinc_le_one`,
  `abs_unitSinc_lt_one_of_ne_zero`, `abs_unitSinc_le_inv_pi_mul_abs`, `unitSinc_eq_zero_iff`,
  `unitSinc_int`, `continuous_unitSinc`, `contDiff_unitSinc`, `integrable_unitSinc_sq`,
  `integral_unitSinc_sq_eq_one`.
* **Exact Fourier formulas for `twoSegmentMeasure`**: `integral_exp_Icc_unit`,
  `fourierMeasure_twoSegmentMeasure`, `fourierMeasure_twoSegmentMeasure_eq_zero_iff`,
  `fourierMeasure_twoSegmentMeasure_eq_zero_iff_neg`,
  `abs_unitSinc_eq_of_fourierMeasure_twoSegmentMeasure_eq_zero`,
  `fourierMeasure_twoSegmentMeasure_diag_eq_zero_iff`.

## Source correspondence

* `sticks.tex`:
  * Section 1.2 (`\label{ss:measures}`, lines 243–278): `symmAdditiveMeasure`,
    `symmAdditiveMeasure_eq_prod`, `halfLebesgueIcc`, `twoSegmentMeasure`,
    `isProbabilityMeasure_twoSegmentMeasure`, `noAtoms_twoSegmentMeasure`,
    `twoSegmentMeasure_map_swap`, `support_twoSegmentMeasure`.
  * Section 2 (`\label{s:zero-set}`, `\eqref{zero-set}`, lines 329–373): `unitSinc`,
    `integral_exp_Icc_unit`, `fourierMeasure_twoSegmentMeasure`,
    `fourierMeasure_twoSegmentMeasure_eq_zero_iff`,
    `fourierMeasure_twoSegmentMeasure_eq_zero_iff_neg`, `integral_horiz_twoSegmentMeasure`.
  * Section 5 (`\eqref{sizes}`, line 541; `\eqref{0-line}`, line 675):
    `abs_unitSinc_eq_of_fourierMeasure_twoSegmentMeasure_eq_zero`,
    `fourierMeasure_twoSegmentMeasure_diag_eq_zero_iff`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2501_11367

/-! ### 1. Two-dimensional coordinate embeddings -/

section Embeddings

/-- Continuous linear equivalence identifying `ℝ × ℝ` with `EuclideanSpace ℝ (Fin 2)`. -/
def prodEquivEuclideanFinTwo : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![p.1, p.2]
  invFun v := (v 0, v 1)
  left_inv p := by ext <;> rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' p q := by
    ext i
    fin_cases i <;> simp
  map_smul' c p := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp ?_
    exact continuous_pi fun i ↦ by fin_cases i <;> fun_prop
  continuous_invFun :=
    Continuous.prodMk (PiLp.continuous_apply 2 _ 0) (PiLp.continuous_apply 2 _ 1)

@[simp, grind =]
theorem prodEquivEuclideanFinTwo_apply (p : ℝ × ℝ) :
    prodEquivEuclideanFinTwo p = WithLp.toLp 2 ![p.1, p.2] := rfl

@[simp, grind =]
theorem prodEquivEuclideanFinTwo_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    prodEquivEuclideanFinTwo.symm v = (v 0, v 1) := rfl

/-- First coordinate of `prodEquivEuclideanFinTwo p`. -/
theorem prodEquivEuclideanFinTwo_apply_zero (p : ℝ × ℝ) :
    prodEquivEuclideanFinTwo p 0 = p.1 := rfl

/-- Second coordinate of `prodEquivEuclideanFinTwo p`. -/
theorem prodEquivEuclideanFinTwo_apply_one (p : ℝ × ℝ) :
    prodEquivEuclideanFinTwo p 1 = p.2 := rfl

/-- Continuity of `prodEquivEuclideanFinTwo`. -/
@[fun_prop]
theorem continuous_prodEquivEuclideanFinTwo : Continuous prodEquivEuclideanFinTwo :=
  prodEquivEuclideanFinTwo.continuous

/-- Measurability of `prodEquivEuclideanFinTwo`. -/
@[fun_prop]
theorem measurable_prodEquivEuclideanFinTwo : Measurable prodEquivEuclideanFinTwo :=
  continuous_prodEquivEuclideanFinTwo.measurable

/-- `prodEquivEuclideanFinTwo` is a measurable embedding. -/
theorem measurableEmbedding_prodEquivEuclideanFinTwo :
    MeasurableEmbedding prodEquivEuclideanFinTwo :=
  prodEquivEuclideanFinTwo.toHomeomorph.isClosedEmbedding.measurableEmbedding

/-- The coordinate-swapping linear isometry `(x₀, x₁) ↦ (x₁, x₀)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def swapEuclideanFinTwo : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![v 1, v 0]
  invFun v := WithLp.toLp 2 ![v 1, v 0]
  left_inv v := by
    ext i
    fin_cases i <;> rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [PiLp.toLp_apply, add_comm]

/-- Definitional unfolding of `swapEuclideanFinTwo`. -/
theorem swapEuclideanFinTwo_def (v : EuclideanSpace ℝ (Fin 2)) :
    swapEuclideanFinTwo v = WithLp.toLp 2 ![v 1, v 0] := rfl

@[simp, grind =]
theorem swapEuclideanFinTwo_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    swapEuclideanFinTwo v 0 = v 1 := rfl

@[simp, grind =]
theorem swapEuclideanFinTwo_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    swapEuclideanFinTwo v 1 = v 0 := rfl

/-- `swapEuclideanFinTwo` is an involution. -/
theorem swapEuclideanFinTwo_involutive : Function.Involutive swapEuclideanFinTwo := by
  intro v
  ext i
  fin_cases i <;> simp

@[simp]
theorem swapEuclideanFinTwo_swapEuclideanFinTwo (v : EuclideanSpace ℝ (Fin 2)) :
    swapEuclideanFinTwo (swapEuclideanFinTwo v) = v :=
  swapEuclideanFinTwo_involutive v

@[simp]
theorem swapEuclideanFinTwo_symm : swapEuclideanFinTwo.symm = swapEuclideanFinTwo :=
  LinearIsometryEquiv.ext fun v ↦
    swapEuclideanFinTwo.symm_apply_eq.mpr (swapEuclideanFinTwo_swapEuclideanFinTwo v).symm

/-- `swapEuclideanFinTwo` preserves the Euclidean inner product. -/
theorem inner_swapEuclideanFinTwo (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪swapEuclideanFinTwo u, swapEuclideanFinTwo v⟫_ℝ = ⟪u, v⟫_ℝ :=
  swapEuclideanFinTwo.inner_map_map u v

/-- Moving `swapEuclideanFinTwo` across the inner product from left to right. -/
theorem inner_swapEuclideanFinTwo_left (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪swapEuclideanFinTwo u, v⟫_ℝ = ⟪u, swapEuclideanFinTwo v⟫_ℝ := by
  simpa using inner_swapEuclideanFinTwo u (swapEuclideanFinTwo v)

/-- Moving `swapEuclideanFinTwo` across the inner product from right to left. -/
theorem inner_swapEuclideanFinTwo_right (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, swapEuclideanFinTwo v⟫_ℝ = ⟪swapEuclideanFinTwo u, v⟫_ℝ :=
  (inner_swapEuclideanFinTwo_left u v).symm

/-- `swapEuclideanFinTwo` is self-adjoint as a continuous linear map. -/
theorem adjoint_swapEuclideanFinTwo :
    ContinuousLinearMap.adjoint swapEuclideanFinTwo.toContinuousLinearMap =
      swapEuclideanFinTwo.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact inner_swapEuclideanFinTwo_right u v

/-- Continuity of `swapEuclideanFinTwo`. -/
@[fun_prop]
theorem continuous_swapEuclideanFinTwo : Continuous swapEuclideanFinTwo :=
  swapEuclideanFinTwo.continuous

/-- Measurability of `swapEuclideanFinTwo`. -/
@[fun_prop]
theorem measurable_swapEuclideanFinTwo : Measurable swapEuclideanFinTwo :=
  continuous_swapEuclideanFinTwo.measurable

/-- `swapEuclideanFinTwo` is a measurable embedding. -/
theorem measurableEmbedding_swapEuclideanFinTwo :
    MeasurableEmbedding swapEuclideanFinTwo :=
  swapEuclideanFinTwo.toHomeomorph.isClosedEmbedding.measurableEmbedding

/-- Embedding of `ℝ` onto the horizontal coordinate axis of `EuclideanSpace ℝ (Fin 2)`. -/
def horizEmbed (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, 0]

/-- Embedding of `ℝ` onto the vertical coordinate axis of `EuclideanSpace ℝ (Fin 2)`. -/
def vertEmbed (y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, y]

/-- Definitional unfolding of `horizEmbed`. -/
theorem horizEmbed_def (x : ℝ) : horizEmbed x = WithLp.toLp 2 ![x, 0] := rfl

/-- Definitional unfolding of `vertEmbed`. -/
theorem vertEmbed_def (y : ℝ) : vertEmbed y = WithLp.toLp 2 ![0, y] := rfl

@[simp, grind =]
theorem horizEmbed_apply_zero (x : ℝ) : horizEmbed x 0 = x := rfl

@[simp, grind =]
theorem horizEmbed_apply_one (x : ℝ) : horizEmbed x 1 = 0 := rfl

@[simp, grind =]
theorem vertEmbed_apply_zero (y : ℝ) : vertEmbed y 0 = 0 := rfl

@[simp, grind =]
theorem vertEmbed_apply_one (y : ℝ) : vertEmbed y 1 = y := rfl

@[simp]
theorem horizEmbed_zero : horizEmbed 0 = 0 := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem vertEmbed_zero : vertEmbed 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Additivity of `horizEmbed`. -/
theorem horizEmbed_add (x y : ℝ) : horizEmbed (x + y) = horizEmbed x + horizEmbed y := by
  ext i
  fin_cases i <;> simp

/-- Subtractivity of `horizEmbed`. -/
theorem horizEmbed_sub (x y : ℝ) : horizEmbed (x - y) = horizEmbed x - horizEmbed y := by
  ext i
  fin_cases i <;> simp

/-- Negation under `horizEmbed`. -/
theorem horizEmbed_neg (x : ℝ) : horizEmbed (-x) = -horizEmbed x := by
  ext i
  fin_cases i <;> simp

/-- Scalar multiplication under `horizEmbed`. -/
theorem horizEmbed_smul (c x : ℝ) : horizEmbed (c * x) = c • horizEmbed x := by
  ext i
  fin_cases i <;> simp

/-- Additivity of `vertEmbed`. -/
theorem vertEmbed_add (x y : ℝ) : vertEmbed (x + y) = vertEmbed x + vertEmbed y := by
  ext i
  fin_cases i <;> simp

/-- Subtractivity of `vertEmbed`. -/
theorem vertEmbed_sub (x y : ℝ) : vertEmbed (x - y) = vertEmbed x - vertEmbed y := by
  ext i
  fin_cases i <;> simp

/-- Negation under `vertEmbed`. -/
theorem vertEmbed_neg (y : ℝ) : vertEmbed (-y) = -vertEmbed y := by
  ext i
  fin_cases i <;> simp

/-- Scalar multiplication under `vertEmbed`. -/
theorem vertEmbed_smul (c y : ℝ) : vertEmbed (c * y) = c • vertEmbed y := by
  ext i
  fin_cases i <;> simp

/-- Compatibility of `prodEquivEuclideanFinTwo` on `(x, 0)` with `horizEmbed`. -/
theorem prodEquivEuclideanFinTwo_mk_zero (x : ℝ) :
    prodEquivEuclideanFinTwo (x, 0) = horizEmbed x := rfl

/-- Compatibility of `prodEquivEuclideanFinTwo` on `(0, y)` with `vertEmbed`. -/
theorem prodEquivEuclideanFinTwo_zero_mk (y : ℝ) :
    prodEquivEuclideanFinTwo (0, y) = vertEmbed y := rfl

@[simp, grind =]
theorem inner_horizEmbed_right (ξ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    ⟪ξ, horizEmbed x⟫_ℝ = ξ 0 * x := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

@[simp, grind =]
theorem inner_horizEmbed_left (x : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ⟪horizEmbed x, ξ⟫_ℝ = x * ξ 0 := by
  rw [real_inner_comm, inner_horizEmbed_right, mul_comm]

@[simp, grind =]
theorem inner_vertEmbed_right (ξ : EuclideanSpace ℝ (Fin 2)) (y : ℝ) :
    ⟪ξ, vertEmbed y⟫_ℝ = ξ 1 * y := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

@[simp, grind =]
theorem inner_vertEmbed_left (y : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ⟪vertEmbed y, ξ⟫_ℝ = y * ξ 1 := by
  rw [real_inner_comm, inner_vertEmbed_right, mul_comm]

@[simp, grind =]
theorem swapEuclideanFinTwo_horizEmbed (x : ℝ) :
    swapEuclideanFinTwo (horizEmbed x) = vertEmbed x := by
  ext i
  fin_cases i <;> simp

@[simp, grind =]
theorem swapEuclideanFinTwo_vertEmbed (y : ℝ) :
    swapEuclideanFinTwo (vertEmbed y) = horizEmbed y := by
  ext i
  fin_cases i <;> simp

/-- Injectivity of `horizEmbed`. -/
theorem horizEmbed_injective : Function.Injective horizEmbed := fun x y h ↦ by
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h

/-- Injectivity of `vertEmbed`. -/
theorem vertEmbed_injective : Function.Injective vertEmbed := fun x y h ↦ by
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h

@[simp]
theorem horizEmbed_inj {x y : ℝ} : horizEmbed x = horizEmbed y ↔ x = y :=
  horizEmbed_injective.eq_iff

@[simp]
theorem vertEmbed_inj {x y : ℝ} : vertEmbed x = vertEmbed y ↔ x = y :=
  vertEmbed_injective.eq_iff

/-- `horizEmbed x` and `vertEmbed y` coincide only at the origin. -/
theorem horizEmbed_eq_vertEmbed_iff {x y : ℝ} :
    horizEmbed x = vertEmbed y ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp only [horizEmbed_apply_zero, vertEmbed_apply_zero, horizEmbed_apply_one,
      vertEmbed_apply_one] at h0 h1
    exact ⟨h0, h1.symm⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Continuity of `horizEmbed`. -/
@[fun_prop]
theorem continuous_horizEmbed : Continuous horizEmbed := by
  have hcomp : horizEmbed = fun x : ℝ ↦ prodEquivEuclideanFinTwo (x, 0) :=
    funext fun _ ↦ rfl
  rw [hcomp]
  exact prodEquivEuclideanFinTwo.continuous.comp (continuous_id.prodMk continuous_const)

/-- Continuity of `vertEmbed`. -/
@[fun_prop]
theorem continuous_vertEmbed : Continuous vertEmbed := by
  have hcomp : vertEmbed = fun y : ℝ ↦ prodEquivEuclideanFinTwo (0, y) :=
    funext fun _ ↦ rfl
  rw [hcomp]
  exact prodEquivEuclideanFinTwo.continuous.comp (continuous_const.prodMk continuous_id)

/-- Measurability of `horizEmbed`. -/
@[fun_prop]
theorem measurable_horizEmbed : Measurable horizEmbed :=
  continuous_horizEmbed.measurable

/-- Measurability of `vertEmbed`. -/
@[fun_prop]
theorem measurable_vertEmbed : Measurable vertEmbed :=
  continuous_vertEmbed.measurable

/-- `horizEmbed` is a closed topological embedding. -/
theorem isClosedEmbedding_horizEmbed : Topology.IsClosedEmbedding horizEmbed := by
  have hid : (fun f : EuclideanSpace ℝ (Fin 2) ↦ f 0) ∘ horizEmbed = id := funext fun _ ↦ rfl
  have hInd : Topology.IsInducing horizEmbed :=
    Topology.IsInducing.of_comp continuous_horizEmbed (PiLp.continuous_apply 2 _ 0)
      (by rw [hid]; exact Topology.IsInducing.id)
  have hRange : Set.range horizEmbed = {v : EuclideanSpace ℝ (Fin 2) | v 1 = 0} := by
    ext v
    refine ⟨?_, fun hv ↦ ⟨v 0, ?_⟩⟩
    · rintro ⟨x, rfl⟩
      simp
    · ext i
      fin_cases i
      · simp
      · simpa using hv.symm
  refine ⟨⟨hInd, horizEmbed_injective⟩, ?_⟩
  rw [hRange]
  exact isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const

/-- `vertEmbed` is a closed topological embedding. -/
theorem isClosedEmbedding_vertEmbed : Topology.IsClosedEmbedding vertEmbed := by
  have hcomp : vertEmbed = swapEuclideanFinTwo ∘ horizEmbed := by
    ext y i
    fin_cases i <;> simp
  rw [hcomp]
  exact swapEuclideanFinTwo.toHomeomorph.isClosedEmbedding.comp isClosedEmbedding_horizEmbed

/-- `horizEmbed` is a measurable embedding. -/
theorem measurableEmbedding_horizEmbed : MeasurableEmbedding horizEmbed :=
  isClosedEmbedding_horizEmbed.measurableEmbedding

/-- `vertEmbed` is a measurable embedding. -/
theorem measurableEmbedding_vertEmbed : MeasurableEmbedding vertEmbed :=
  isClosedEmbedding_vertEmbed.measurableEmbedding

/-- Evaluation of `expChar ξ` along `horizEmbed`. -/
theorem expChar_horizEmbed (ξ : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    expChar ξ (horizEmbed x) = Complex.exp (-(2 * Real.pi * Complex.I) * (ξ 0 * x : ℂ)) := by
  rw [expChar_def, inner_horizEmbed_right]
  push_cast
  rfl

/-- Evaluation of `expChar ξ` along `vertEmbed`. -/
theorem expChar_vertEmbed (ξ : EuclideanSpace ℝ (Fin 2)) (y : ℝ) :
    expChar ξ (vertEmbed y) = Complex.exp (-(2 * Real.pi * Complex.I) * (ξ 1 * y : ℂ)) := by
  rw [expChar_def, inner_vertEmbed_right]
  push_cast
  rfl

end Embeddings

/-! ### 2. Symmetric additive measures -/

section SymmAdditiveMeasure

/-- The symmetric additive measure on `EuclideanSpace ℝ (Fin 2)` associated to a Borel measure
`μ` on `ℝ`, given by pushing `μ` forward onto the horizontal and vertical coordinate axes and
summing. -/
def symmAdditiveMeasure (μ : Measure ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  μ.map horizEmbed + μ.map vertEmbed

/-- Definitional unfolding of `symmAdditiveMeasure`. -/
theorem symmAdditiveMeasure_def (μ : Measure ℝ) :
    symmAdditiveMeasure μ = μ.map horizEmbed + μ.map vertEmbed := rfl

/-- Evaluation of `symmAdditiveMeasure μ` on a measurable set `s`. -/
theorem symmAdditiveMeasure_apply (μ : Measure ℝ) {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : MeasurableSet s) :
    symmAdditiveMeasure μ s = μ (horizEmbed ⁻¹' s) + μ (vertEmbed ⁻¹' s) := by
  rw [symmAdditiveMeasure_def, add_apply,
    Measure.map_apply measurable_horizEmbed hs, Measure.map_apply measurable_vertEmbed hs]

@[simp]
theorem symmAdditiveMeasure_univ (μ : Measure ℝ) :
    symmAdditiveMeasure μ Set.univ = μ Set.univ + μ Set.univ := by
  rw [symmAdditiveMeasure_apply μ MeasurableSet.univ, Set.preimage_univ, Set.preimage_univ]

/-- Product-measure form of `symmAdditiveMeasure` for any `SFinite` Borel measure `μ` on `ℝ`:
`symmAdditiveMeasure μ = (μ × δ₀ + δ₀ × μ)` transferred along `prodEquivEuclideanFinTwo`. -/
theorem symmAdditiveMeasure_eq_prod (μ : Measure ℝ) [SFinite μ] :
    symmAdditiveMeasure μ =
      (μ.prod (Measure.dirac 0)).map prodEquivEuclideanFinTwo +
        ((Measure.dirac 0).prod μ).map prodEquivEuclideanFinTwo := by
  rw [Measure.prod_dirac, Measure.dirac_prod,
    Measure.map_map measurable_prodEquivEuclideanFinTwo (by fun_prop),
    Measure.map_map measurable_prodEquivEuclideanFinTwo (by fun_prop),
    symmAdditiveMeasure_def]
  rfl

/-- `symmAdditiveMeasure μ` is finite whenever `μ` is finite. -/
theorem isFiniteMeasure_symmAdditiveMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (symmAdditiveMeasure μ) := by
  rw [symmAdditiveMeasure_def]
  infer_instance

/-- `IsFiniteMeasure` instance for `symmAdditiveMeasure μ` when `μ` is finite. -/
instance instIsFiniteMeasureSymmAdditiveMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (symmAdditiveMeasure μ) :=
  isFiniteMeasure_symmAdditiveMeasure μ

/-- `symmAdditiveMeasure μ` is a probability measure whenever `μ Set.univ = 1 / 2`. -/
theorem isProbabilityMeasure_symmAdditiveMeasure {μ : Measure ℝ} (hμ : μ Set.univ = 1 / 2) :
    IsProbabilityMeasure (symmAdditiveMeasure μ) := by
  refine ⟨?_⟩
  rw [symmAdditiveMeasure_univ, hμ, ENNReal.add_halves]

/-- `symmAdditiveMeasure μ` has no atoms (`NullSingletonClass`) whenever `μ` has no atoms. -/
theorem noAtoms_symmAdditiveMeasure (μ : Measure ℝ) [NullSingletonClass μ] :
    NullSingletonClass (symmAdditiveMeasure μ) := by
  refine ⟨fun p ↦ ?_⟩
  rw [symmAdditiveMeasure_apply μ (MeasurableSet.singleton p)]
  have hh : (horizEmbed ⁻¹' {p}).Subsingleton :=
    Set.subsingleton_singleton.preimage horizEmbed_injective
  have hv : (vertEmbed ⁻¹' {p}).Subsingleton :=
    Set.subsingleton_singleton.preimage vertEmbed_injective
  rw [hh.measure_zero μ, hv.measure_zero μ, add_zero]

/-- `NullSingletonClass` instance for `symmAdditiveMeasure μ` when `μ` has no atoms. -/
instance instNullSingletonClassSymmAdditiveMeasure (μ : Measure ℝ) [NullSingletonClass μ] :
    NullSingletonClass (symmAdditiveMeasure μ) :=
  noAtoms_symmAdditiveMeasure μ

/-- `symmAdditiveMeasure μ` is invariant under pushing forward by `swapEuclideanFinTwo`. -/
theorem symmAdditiveMeasure_map_swap (μ : Measure ℝ) :
    (symmAdditiveMeasure μ).map swapEuclideanFinTwo = symmAdditiveMeasure μ := by
  rw [symmAdditiveMeasure_def, Measure.map_add _ _ measurable_swapEuclideanFinTwo,
    Measure.map_map measurable_swapEuclideanFinTwo measurable_horizEmbed,
    Measure.map_map measurable_swapEuclideanFinTwo measurable_vertEmbed]
  have h1 : swapEuclideanFinTwo ∘ horizEmbed = vertEmbed :=
    funext swapEuclideanFinTwo_horizEmbed
  have h2 : swapEuclideanFinTwo ∘ vertEmbed = horizEmbed :=
    funext swapEuclideanFinTwo_vertEmbed
  rw [h1, h2, add_comm]

/-- Integrability characterization for `symmAdditiveMeasure μ`. -/
theorem integrable_symmAdditiveMeasure_iff {G : Type*} [NormedAddCommGroup G]
    {μ : Measure ℝ} {f : EuclideanSpace ℝ (Fin 2) → G} :
    Integrable f (symmAdditiveMeasure μ) ↔
      Integrable (fun x ↦ f (horizEmbed x)) μ ∧ Integrable (fun y ↦ f (vertEmbed y)) μ := by
  rw [symmAdditiveMeasure_def, integrable_add_measure,
    measurableEmbedding_horizEmbed.integrable_map_iff,
    measurableEmbedding_vertEmbed.integrable_map_iff]
  rfl

/-- Bochner integral with respect to `symmAdditiveMeasure μ`. -/
theorem integral_symmAdditiveMeasure {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure ℝ} {f : EuclideanSpace ℝ (Fin 2) → G}
    (hf : Integrable f (symmAdditiveMeasure μ)) :
    ∫ p, f p ∂(symmAdditiveMeasure μ) =
      ∫ x, f (horizEmbed x) ∂μ + ∫ y, f (vertEmbed y) ∂μ := by
  have hf_add : Integrable f (μ.map horizEmbed + μ.map vertEmbed) := by
    simpa [symmAdditiveMeasure_def] using hf
  rw [symmAdditiveMeasure_def,
    integral_add_measure ((integrable_add_measure.mp hf_add).1)
      ((integrable_add_measure.mp hf_add).2),
    measurableEmbedding_horizEmbed.integral_map,
    measurableEmbedding_vertEmbed.integral_map]

/-- Fourier transform of `symmAdditiveMeasure μ` for any finite Borel measure `μ` on `ℝ`. -/
theorem fourierMeasure_symmAdditiveMeasure (μ : Measure ℝ) [IsFiniteMeasure μ]
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    fourierMeasure (symmAdditiveMeasure μ) ξ =
      ∫ x, Complex.exp (-(2 * Real.pi * Complex.I) * (ξ 0 * x : ℂ)) ∂μ +
        ∫ y, Complex.exp (-(2 * Real.pi * Complex.I) * (ξ 1 * y : ℂ)) ∂μ := by
  rw [fourierMeasure_def, integral_symmAdditiveMeasure (integrable_expChar ξ)]
  simp only [expChar_horizEmbed, expChar_vertEmbed]

end SymmAdditiveMeasure

/-! ### 3. Two-segment probability measure -/

section TwoSegmentMeasure

/-- One-half of Lebesgue measure restricted to `[t, t + 1]`. -/
def halfLebesgueIcc (t : ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc t (t + 1))

/-- Definitional unfolding of `halfLebesgueIcc`. -/
theorem halfLebesgueIcc_def (t : ℝ) :
    halfLebesgueIcc t = (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc t (t + 1)) := rfl

/-- Total mass of `halfLebesgueIcc t` is `1 / 2`. -/
@[simp]
theorem halfLebesgueIcc_univ (t : ℝ) : halfLebesgueIcc t Set.univ = 1 / 2 := by
  rw [halfLebesgueIcc_def, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc,
    add_sub_cancel_left, ENNReal.ofReal_one, smul_eq_mul, mul_one]

/-- `halfLebesgueIcc t` is a finite measure. -/
theorem isFiniteMeasure_halfLebesgueIcc (t : ℝ) : IsFiniteMeasure (halfLebesgueIcc t) :=
  ⟨by rw [halfLebesgueIcc_univ]; exact ENNReal.div_lt_top ENNReal.one_ne_top (by norm_num)⟩

/-- `IsFiniteMeasure` instance for `halfLebesgueIcc t`. -/
instance instIsFiniteMeasureHalfLebesgueIcc (t : ℝ) : IsFiniteMeasure (halfLebesgueIcc t) :=
  isFiniteMeasure_halfLebesgueIcc t

/-- `halfLebesgueIcc t` has no atoms (`NullSingletonClass`). -/
theorem noAtoms_halfLebesgueIcc (t : ℝ) : NullSingletonClass (halfLebesgueIcc t) := by
  refine ⟨fun x ↦ ?_⟩
  rw [halfLebesgueIcc_def, smul_apply, measure_singleton, smul_zero]

/-- `NullSingletonClass` instance for `halfLebesgueIcc t`. -/
instance instNullSingletonClassHalfLebesgueIcc (t : ℝ) : NullSingletonClass (halfLebesgueIcc t) :=
  noAtoms_halfLebesgueIcc t

private lemma integrable_halfLebesgueIcc_iff {G : Type*} [NormedAddCommGroup G]
    (t : ℝ) (g : ℝ → G) :
    Integrable g (halfLebesgueIcc t) ↔ IntervalIntegrable g volume t (t + 1) := by
  rw [halfLebesgueIcc_def,
    integrable_smul_measure (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0)
      (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)),
    ← IntegrableOn, ← intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]

/-- Bochner integral with respect to `halfLebesgueIcc t`. -/
theorem integral_halfLebesgueIcc {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (t : ℝ) (g : ℝ → G) :
    ∫ x, g x ∂(halfLebesgueIcc t) = (1 / 2 : ℝ) • ∫ x in t..(t + 1), g x := by
  rw [halfLebesgueIcc_def, integral_smul_measure,
    show (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by rw [ENNReal.toReal_div]; norm_num,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]

/-- The two-segment symmetric additive probability measure on `EuclideanSpace ℝ (Fin 2)`
consisting of one-half normalized Lebesgue measure on `[t, t + 1] × {0}` and `{0} × [t, t + 1]`. -/
def twoSegmentMeasure (t : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  symmAdditiveMeasure (halfLebesgueIcc t)

/-- Definitional unfolding of `twoSegmentMeasure`. -/
theorem twoSegmentMeasure_def (t : ℝ) :
    twoSegmentMeasure t = symmAdditiveMeasure (halfLebesgueIcc t) := rfl

/-- `twoSegmentMeasure t` is a probability measure for every `t : ℝ`. -/
theorem isProbabilityMeasure_twoSegmentMeasure (t : ℝ) :
    IsProbabilityMeasure (twoSegmentMeasure t) := by
  rw [twoSegmentMeasure_def]
  exact isProbabilityMeasure_symmAdditiveMeasure (halfLebesgueIcc_univ t)

/-- `IsProbabilityMeasure` instance for `twoSegmentMeasure t`. -/
instance instIsProbabilityMeasureTwoSegmentMeasure (t : ℝ) :
    IsProbabilityMeasure (twoSegmentMeasure t) :=
  isProbabilityMeasure_twoSegmentMeasure t

/-- `twoSegmentMeasure t` has no atoms (`NullSingletonClass`) for every `t : ℝ`. -/
theorem noAtoms_twoSegmentMeasure (t : ℝ) : NullSingletonClass (twoSegmentMeasure t) := by
  rw [twoSegmentMeasure_def]
  exact noAtoms_symmAdditiveMeasure (halfLebesgueIcc t)

/-- `NullSingletonClass` instance for `twoSegmentMeasure t`. -/
instance instNullSingletonClassTwoSegmentMeasure (t : ℝ) :
    NullSingletonClass (twoSegmentMeasure t) :=
  noAtoms_twoSegmentMeasure t

/-- `twoSegmentMeasure t` is invariant under coordinate swap `swapEuclideanFinTwo`. -/
theorem twoSegmentMeasure_map_swap (t : ℝ) :
    (twoSegmentMeasure t).map swapEuclideanFinTwo = twoSegmentMeasure t :=
  symmAdditiveMeasure_map_swap (halfLebesgueIcc t)

/-- Fourier transform of a pushforward under `swapEuclideanFinTwo`. -/
theorem fourierMeasure_map_swapEuclideanFinTwo (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    fourierMeasure (μ.map swapEuclideanFinTwo) ξ = fourierMeasure μ (swapEuclideanFinTwo ξ) := by
  change fourierMeasure (μ.map swapEuclideanFinTwo.toContinuousLinearMap) ξ = _
  rw [fourierMeasure_map_continuousLinearMap, adjoint_swapEuclideanFinTwo]
  rfl

/-- Transfer of `IsSpectralPair` under pushing forward by `swapEuclideanFinTwo`. -/
theorem isSpectralPair_map_swapEuclideanFinTwo_iff
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) (Λ : Set (EuclideanSpace ℝ (Fin 2))) :
    IsSpectralPair (μ.map swapEuclideanFinTwo) Λ ↔
      IsSpectralPair μ (swapEuclideanFinTwo '' Λ) := by
  rw [isSpectralPair_iff_isProbabilityMeasure_and_spectralSum_eq_one,
    isSpectralPair_iff_isProbabilityMeasure_and_spectralSum_eq_one,
    Measure.isProbabilityMeasure_map_iff measurable_swapEuclideanFinTwo.aemeasurable]
  refine and_congr_right fun _ ↦ ?_
  have hsum : ∀ ξ, spectralSum (μ.map swapEuclideanFinTwo) Λ ξ =
      spectralSum μ (swapEuclideanFinTwo '' Λ) (swapEuclideanFinTwo ξ) := fun ξ ↦ by
    rw [spectralSum_def, spectralSum_def]
    let e : Λ ≃ (swapEuclideanFinTwo '' Λ) :=
      Equiv.Set.image swapEuclideanFinTwo Λ swapEuclideanFinTwo.injective
    rw [← e.tsum_eq]
    refine tsum_congr fun l ↦ ?_
    change ‖fourierMeasure (μ.map swapEuclideanFinTwo) (ξ + l.1)‖ ^ 2 =
      ‖fourierMeasure μ (swapEuclideanFinTwo ξ + swapEuclideanFinTwo l.1)‖ ^ 2
    rw [fourierMeasure_map_swapEuclideanFinTwo, map_add]
  refine ⟨fun h η ↦ ?_, fun h ξ ↦ ?_⟩
  · have hη := h (swapEuclideanFinTwo η)
    rw [hsum, swapEuclideanFinTwo_swapEuclideanFinTwo] at hη
    exact hη
  · rw [hsum]
    exact h (swapEuclideanFinTwo ξ)

/-- Symmetry of spectral pairs for `twoSegmentMeasure t` under coordinate swap. -/
theorem isSpectralPair_swap_iff (t : ℝ) (Λ : Set (EuclideanSpace ℝ (Fin 2))) :
    IsSpectralPair (twoSegmentMeasure t) (swapEuclideanFinTwo '' Λ) ↔
      IsSpectralPair (twoSegmentMeasure t) Λ := by
  rw [← isSpectralPair_map_swapEuclideanFinTwo_iff, twoSegmentMeasure_map_swap]

/-- Integrability characterization for `twoSegmentMeasure t`. -/
theorem integrable_twoSegmentMeasure_iff {G : Type*} [NormedAddCommGroup G]
    (t : ℝ) {f : EuclideanSpace ℝ (Fin 2) → G} :
    Integrable f (twoSegmentMeasure t) ↔
      IntervalIntegrable (fun x ↦ f (horizEmbed x)) volume t (t + 1) ∧
        IntervalIntegrable (fun y ↦ f (vertEmbed y)) volume t (t + 1) := by
  rw [twoSegmentMeasure_def, integrable_symmAdditiveMeasure_iff,
    integrable_halfLebesgueIcc_iff, integrable_halfLebesgueIcc_iff]

/-- Bochner integral with respect to `twoSegmentMeasure t`. -/
theorem integral_twoSegmentMeasure {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (t : ℝ) {f : EuclideanSpace ℝ (Fin 2) → G} (hf : Integrable f (twoSegmentMeasure t)) :
    ∫ p, f p ∂(twoSegmentMeasure t) =
      ((1 / 2 : ℝ) • ∫ x in t..(t + 1), f (horizEmbed x)) +
        ((1 / 2 : ℝ) • ∫ y in t..(t + 1), f (vertEmbed y)) := by
  have hf' : Integrable f (symmAdditiveMeasure (halfLebesgueIcc t)) := by
    simpa [twoSegmentMeasure_def] using hf
  rw [twoSegmentMeasure_def, integral_symmAdditiveMeasure hf',
    integral_halfLebesgueIcc, integral_halfLebesgueIcc]

private lemma ae_zero_halfLebesgueIcc_of_ne_zero {G : Type*} [Zero G] (t : ℝ) (g : ℝ → G)
    (hg : ∀ x ∈ Set.Icc t (t + 1), x ≠ 0 → g x = 0) :
    g =ᵐ[halfLebesgueIcc t] 0 := by
  rw [Filter.EventuallyEq, ae_iff]
  simp only [Pi.zero_apply]
  have hsub : {x : ℝ | ¬ g x = 0} ∩ Set.Icc t (t + 1) ⊆ {0} := fun x ⟨hxg, hxI⟩ ↦ by
    by_contra hx0
    exact hxg (hg x hxI hx0)
  rw [halfLebesgueIcc_def, smul_apply, Measure.restrict_apply' measurableSet_Icc]
  have hv0 : volume ({x : ℝ | ¬ g x = 0} ∩ Set.Icc t (t + 1)) = 0 :=
    measure_mono_null hsub (measure_singleton 0)
  rw [hv0, smul_zero]

/-- Bochner integral against `twoSegmentMeasure t` for a function vanishing off the origin on the
vertical segment. -/
theorem integral_horiz_twoSegmentMeasure {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (t : ℝ) {f : EuclideanSpace ℝ (Fin 2) → G}
    (hh : IntervalIntegrable (fun x ↦ f (horizEmbed x)) volume t (t + 1))
    (hv : ∀ y ∈ Set.Icc t (t + 1), y ≠ 0 → f (vertEmbed y) = 0) :
    ∫ p, f p ∂(twoSegmentMeasure t) = (1 / 2 : ℝ) • ∫ x in t..(t + 1), f (horizEmbed x) := by
  have hae : (fun y ↦ f (vertEmbed y)) =ᵐ[halfLebesgueIcc t] 0 :=
    ae_zero_halfLebesgueIcc_of_ne_zero t _ hv
  have hint_v : Integrable (fun y ↦ f (vertEmbed y)) (halfLebesgueIcc t) :=
    (integrable_zero ℝ G (halfLebesgueIcc t)).congr hae.symm
  have hf : Integrable f (twoSegmentMeasure t) :=
    (integrable_twoSegmentMeasure_iff t).mpr ⟨hh, (integrable_halfLebesgueIcc_iff t _).mp hint_v⟩
  have hv0 : (1 / 2 : ℝ) • ∫ y in t..(t + 1), f (vertEmbed y) = 0 := by
    rw [← integral_halfLebesgueIcc, integral_congr_ae hae]
    simp
  rw [integral_twoSegmentMeasure t hf, hv0, add_zero]

/-- Bochner integral against `twoSegmentMeasure t` for a function vanishing off the origin on the
horizontal segment. -/
theorem integral_vert_twoSegmentMeasure {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (t : ℝ) {f : EuclideanSpace ℝ (Fin 2) → G}
    (hh : ∀ x ∈ Set.Icc t (t + 1), x ≠ 0 → f (horizEmbed x) = 0)
    (hv : IntervalIntegrable (fun y ↦ f (vertEmbed y)) volume t (t + 1)) :
    ∫ p, f p ∂(twoSegmentMeasure t) = (1 / 2 : ℝ) • ∫ y in t..(t + 1), f (vertEmbed y) := by
  have hae : (fun x ↦ f (horizEmbed x)) =ᵐ[halfLebesgueIcc t] 0 :=
    ae_zero_halfLebesgueIcc_of_ne_zero t _ hh
  have hint_h : Integrable (fun x ↦ f (horizEmbed x)) (halfLebesgueIcc t) :=
    (integrable_zero ℝ G (halfLebesgueIcc t)).congr hae.symm
  have hf : Integrable f (twoSegmentMeasure t) :=
    (integrable_twoSegmentMeasure_iff t).mpr ⟨(integrable_halfLebesgueIcc_iff t _).mp hint_h, hv⟩
  have hh0 : (1 / 2 : ℝ) • ∫ x in t..(t + 1), f (horizEmbed x) = 0 := by
    rw [← integral_halfLebesgueIcc, integral_congr_ae hae]
    simp
  rw [integral_twoSegmentMeasure t hf, hh0, zero_add]

private lemma support_map_of_isClosedEmbedding {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (hf : Topology.IsClosedEmbedding f) (μ : Measure X) :
    (μ.map f).support = f '' μ.support := by
  ext y
  constructor
  · intro hy
    have hy_range : y ∈ Set.range f := by
      by_contra hnot
      have hopen : IsOpen (Set.range f)ᶜ := hf.isClosed_range.isOpen_compl
      have hmem : (Set.range f)ᶜ ∈ 𝓝 y := hopen.mem_nhds hnot
      have hpos := (Measure.mem_support_iff_forall y).mp hy _ hmem
      rw [Measure.map_apply hf.measurable hopen.measurableSet, Set.preimage_compl,
        Set.preimage_range, Set.compl_univ, measure_empty] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨x, rfl⟩ := hy_range
    refine ⟨x, (Measure.mem_support_iff_forall x).mpr fun W hW ↦ ?_, rfl⟩
    obtain ⟨V, hVW, hVopen, hxV⟩ := mem_nhds_iff.mp hW
    obtain ⟨U, hUopen, rfl⟩ := hf.isInducing.isOpen_iff.mp hVopen
    have hUpos := (Measure.mem_support_iff_forall (f x)).mp hy U (hUopen.mem_nhds hxV)
    rw [Measure.map_apply hf.measurable hUopen.measurableSet] at hUpos
    exact hUpos.trans_le (measure_mono hVW)
  · rintro ⟨x, hx, rfl⟩
    refine (Measure.mem_support_iff_forall (f x)).mpr fun U hU ↦ ?_
    obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
    have hpre : f ⁻¹' V ∈ 𝓝 x := (hVopen.preimage hf.continuous).mem_nhds hxV
    have hpos := (Measure.mem_support_iff_forall x).mp hx _ hpre
    calc
      0 < μ (f ⁻¹' V) := hpos
      _ = (μ.map f) V := (Measure.map_apply hf.measurable hVopen.measurableSet).symm
      _ ≤ (μ.map f) U := measure_mono hVU

private lemma support_smul_of_ne_zero {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {c : ℝ≥0∞} (hc : c ≠ 0) (μ : Measure X) : (c • μ).support = μ.support := by
  ext x
  simp only [Measure.mem_support_iff_forall, smul_apply, smul_eq_mul]
  exact forall_congr' fun U ↦ forall_congr' fun _ ↦
    ENNReal.mul_pos_iff.trans (and_iff_right (pos_iff_ne_zero.mpr hc))

private lemma support_volume_Icc (t : ℝ) :
    (volume.restrict (Set.Icc t (t + 1))).support = Set.Icc t (t + 1) := by
  refine subset_antisymm ?_ ?_
  · refine Measure.support_restrict_subset.trans ?_
    rw [isClosed_Icc.closure_eq]
    exact Set.inter_subset_left
  · have h1 : Set.Ioo t (t + 1) ⊆ (volume.restrict (Set.Icc t (t + 1))).support := by
      simpa [interior_Icc, Measure.support_eq_univ] using
        Measure.interior_inter_support (μ := volume) (s := Set.Icc t (t + 1))
    have h2 := Measure.isClosed_support.closure_subset_iff.mpr h1
    rwa [closure_Ioo (by linarith : t ≠ t + 1)] at h2

private lemma image_horizEmbed_Icc (t : ℝ) :
    horizEmbed '' Set.Icc t (t + 1) = segment ℝ (horizEmbed t) (horizEmbed (t + 1)) := by
  rw [segment_eq_image]
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x - t, ⟨sub_nonneg.mpr hx.1, sub_le_iff_le_add'.mpr hx.2⟩, ?_⟩
    dsimp only
    rw [← horizEmbed_smul, ← horizEmbed_smul, ← horizEmbed_add]
    congr 1
    ring
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨t + θ, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
    dsimp only
    rw [← horizEmbed_smul, ← horizEmbed_smul, ← horizEmbed_add]
    congr 1
    ring

private lemma image_vertEmbed_Icc (t : ℝ) :
    vertEmbed '' Set.Icc t (t + 1) = segment ℝ (vertEmbed t) (vertEmbed (t + 1)) := by
  rw [segment_eq_image]
  ext v
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y - t, ⟨sub_nonneg.mpr hy.1, sub_le_iff_le_add'.mpr hy.2⟩, ?_⟩
    dsimp only
    rw [← vertEmbed_smul, ← vertEmbed_smul, ← vertEmbed_add]
    congr 1
    ring
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨t + θ, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
    dsimp only
    rw [← vertEmbed_smul, ← vertEmbed_smul, ← vertEmbed_add]
    congr 1
    ring

/-- The topological support of `twoSegmentMeasure t` is the union of the horizontal and vertical
unit segments `[t, t + 1] × {0}` and `{0} × [t, t + 1]`. -/
theorem support_twoSegmentMeasure (t : ℝ) :
    (twoSegmentMeasure t).support =
      segment ℝ (horizEmbed t) (horizEmbed (t + 1)) ∪
        segment ℝ (vertEmbed t) (vertEmbed (t + 1)) := by
  rw [twoSegmentMeasure_def, symmAdditiveMeasure_def, Measure.support_add,
    support_map_of_isClosedEmbedding isClosedEmbedding_horizEmbed,
    support_map_of_isClosedEmbedding isClosedEmbedding_vertEmbed,
    halfLebesgueIcc_def, support_smul_of_ne_zero (by norm_num),
    support_volume_Icc, image_horizEmbed_Icc, image_vertEmbed_Icc]

/-- Every point on the horizontal segment `[t, t + 1] × {0}` belongs to the support of
`twoSegmentMeasure t`. -/
theorem horizEmbed_mem_support_twoSegmentMeasure {t x : ℝ} (hx : x ∈ Set.Icc t (t + 1)) :
    horizEmbed x ∈ (twoSegmentMeasure t).support := by
  rw [support_twoSegmentMeasure, ← image_horizEmbed_Icc]
  exact Or.inl (Set.mem_image_of_mem horizEmbed hx)

/-- Every point on the vertical segment `{0} × [t, t + 1]` belongs to the support of
`twoSegmentMeasure t`. -/
theorem vertEmbed_mem_support_twoSegmentMeasure {t y : ℝ} (hy : y ∈ Set.Icc t (t + 1)) :
    vertEmbed y ∈ (twoSegmentMeasure t).support := by
  rw [support_twoSegmentMeasure, ← image_vertEmbed_Icc]
  exact Or.inr (Set.mem_image_of_mem vertEmbed hy)

end TwoSegmentMeasure

/-! ### 4. Normalized sinc function -/

section UnitSinc

/-- The normalized real sinc function `unitSinc x = Real.sinc (π * x)`. -/
def unitSinc (x : ℝ) : ℝ :=
  Real.sinc (Real.pi * x)

/-- Definitional unfolding of `unitSinc`. -/
theorem unitSinc_def (x : ℝ) : unitSinc x = Real.sinc (Real.pi * x) := rfl

@[simp, grind =]
theorem unitSinc_zero : unitSinc 0 = 1 := by
  simp [unitSinc_def]

/-- Away from `0`, `unitSinc x` equals `sin (π * x) / (π * x)`. -/
theorem unitSinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    unitSinc x = Real.sin (Real.pi * x) / (Real.pi * x) := by
  rw [unitSinc_def, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hx)]

@[simp]
theorem unitSinc_neg (x : ℝ) : unitSinc (-x) = unitSinc x := by
  simp [unitSinc_def]

@[simp]
theorem complex_sinc_pi_mul_ofReal (x : ℝ) :
    Complex.sinc (Real.pi * (x : ℂ)) = (unitSinc x : ℂ) := by
  rw [← Complex.ofReal_mul, Complex.sinc_ofReal, unitSinc_def]

/-- Global uniform bound `|unitSinc x| ≤ 1`. -/
theorem abs_unitSinc_le_one (x : ℝ) : |unitSinc x| ≤ 1 :=
  Real.abs_sinc_le_one (Real.pi * x)

/-- Strict bound `|unitSinc x| < 1` away from `0`. -/
theorem abs_unitSinc_lt_one_of_ne_zero {x : ℝ} (hx : x ≠ 0) : |unitSinc x| < 1 := by
  have hpi : Real.pi * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
  rw [unitSinc_of_ne_zero hx, abs_div]
  exact (div_lt_one (abs_pos.mpr hpi)).mpr (Real.abs_sin_lt_abs hpi)

/-- Decay bound `|unitSinc x| ≤ (π * |x|)⁻¹` for `x ≠ 0`. -/
theorem abs_unitSinc_le_inv_pi_mul_abs {x : ℝ} (hx : x ≠ 0) :
    |unitSinc x| ≤ (Real.pi * |x|)⁻¹ := by
  rw [unitSinc_of_ne_zero hx, abs_div, abs_mul, abs_of_pos Real.pi_pos, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (mul_nonneg Real.pi_pos.le (abs_nonneg x)))
    (Real.abs_sin_le_one _)

/-- Zeros of `unitSinc` are precisely the nonzero integers. -/
theorem unitSinc_eq_zero_iff {x : ℝ} :
    unitSinc x = 0 ↔ ∃ n : ℤ, n ≠ 0 ∧ x = n := by
  constructor
  · intro h
    have hx : x ≠ 0 := by
      rintro rfl
      simp at h
    rw [unitSinc_of_ne_zero hx, div_eq_zero_iff] at h
    have hsin : Real.sin (Real.pi * x) = 0 :=
      h.resolve_right (mul_ne_zero Real.pi_ne_zero hx)
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
    have hxn : x = n := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    refine ⟨n, ?_, hxn⟩
    rintro rfl
    exact hx (by simpa using hxn)
  · rintro ⟨n, hn, rfl⟩
    have hx : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    rw [unitSinc_of_ne_zero hx, mul_comm, Real.sin_int_mul_pi, zero_div]

/-- Evaluation of `unitSinc` at integers. -/
@[simp]
theorem unitSinc_int (n : ℤ) : unitSinc n = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn
    simp
  · exact unitSinc_eq_zero_iff.mpr ⟨n, hn, rfl⟩

/-- Continuity of `unitSinc`. -/
@[fun_prop]
theorem continuous_unitSinc : Continuous unitSinc :=
  Real.continuous_sinc.comp (continuous_const_mul Real.pi)

/-- Smoothness (`C^∞`) of `unitSinc`. -/
@[fun_prop]
theorem contDiff_unitSinc : ContDiff ℝ ⊤ unitSinc :=
  Real.contDiff_sinc.comp (contDiff_const.mul contDiff_id)

/-- Square-integrability of `unitSinc` on `ℝ`. -/
theorem integrable_unitSinc_sq : Integrable (fun x : ℝ ↦ unitSinc x ^ 2) volume := by
  have hsq : Integrable (fun x : ℝ ↦ Real.sinc x ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using MeasureTheory.memLp_two_sinc.integrable_sq
  have hcomp := (MeasureTheory.integrable_comp_mul_left_iff
    (fun x : ℝ ↦ Real.sinc x ^ 2) Real.pi_ne_zero).mpr hsq
  simpa [unitSinc_def] using hcomp

/-- Exact $L^2$ energy of `unitSinc`: `∫ x, (unitSinc x) ^ 2 = 1`. -/
theorem integral_unitSinc_sq_eq_one : ∫ x : ℝ, unitSinc x ^ 2 = 1 := by
  have h : ∫ x : ℝ, unitSinc x ^ 2 =
      |(Real.pi)⁻¹| * ∫ y : ℝ, Real.sinc y ^ 2 := by
    simpa [unitSinc_def, smul_eq_mul] using
      MeasureTheory.Measure.integral_comp_mul_left (fun y : ℝ ↦ Real.sinc y ^ 2) Real.pi
  rw [h, abs_of_pos (inv_pos.mpr Real.pi_pos), MeasureTheory.integral_sinc_sq,
    inv_mul_cancel₀ Real.pi_ne_zero]

end UnitSinc

/-! ### 5. Exact Fourier formulas for `twoSegmentMeasure` -/

section FourierTwoSegment

/-- Exact Fourier integral of the character `s ↦ exp (-2πi u s)` over `[t, t + 1]`. -/
theorem integral_exp_Icc_unit (t u : ℝ) :
    ∫ s in t..(t + 1), Complex.exp (-(2 * Real.pi * Complex.I) * (u * s : ℂ)) =
      Complex.exp (-(Real.pi * Complex.I) * (u * (2 * t + 1) : ℂ)) * (unitSinc u : ℂ) := by
  by_cases hu : u = 0
  · subst hu
    simp
  · let c : ℂ := -(2 * Real.pi * Complex.I) * (u : ℂ)
    have hc : c ≠ 0 := by
      refine mul_ne_zero (neg_ne_zero.mpr ?_) (Complex.ofReal_ne_zero.mpr hu)
      exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    let F : ℝ → ℂ := fun s ↦ Complex.exp (c * s) / c
    have hderiv : ∀ s ∈ Set.uIcc t (t + 1),
        HasDerivAt F (Complex.exp (-(2 * Real.pi * Complex.I) * (u * s : ℂ))) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul c
      have hexp : HasDerivAt F (Complex.exp (c * s)) s := by
        simpa [F, mul_div_cancel_right₀ _ hc] using (hlin.cexp).div_const c
      refine hexp.congr_deriv ?_
      congr 1
      dsimp [c]
      ring
    have hint : IntervalIntegrable
        (fun s : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I) * (u * s : ℂ))) volume t (t + 1) :=
      (Continuous.intervalIntegrable (by fun_prop) t (t + 1))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : c * ((t + 1 : ℝ) : ℂ) =
        -(Real.pi * Complex.I) * (u * (2 * t + 1) : ℂ) +
          (-((Real.pi * u : ℝ) : ℂ) * Complex.I) := by
      dsimp [c]
      push_cast
      ring
    have h0 : c * (t : ℂ) =
        -(Real.pi * Complex.I) * (u * (2 * t + 1) : ℂ) +
          (((Real.pi * u : ℝ) : ℂ) * Complex.I) := by
      dsimp [c]
      push_cast
      ring
    have hdiff : Complex.exp (-((Real.pi * u : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((Real.pi * u : ℝ) : ℂ) * Complex.I) =
        -(2 * Complex.I) * (Real.sin (Real.pi * u) : ℂ) := by
      rw [show -((Real.pi * u : ℝ) : ℂ) * Complex.I =
        ((-(Real.pi * u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
      ring
    dsimp [F]
    rw [← sub_div, h1, h0, Complex.exp_add, Complex.exp_add, ← mul_sub, hdiff,
      mul_div_assoc, unitSinc_of_ne_zero hu]
    congr 1
    push_cast
    dsimp [c]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr hu,
      Complex.I_ne_zero]

/-- Exact formula for `fourierMeasure (twoSegmentMeasure t) ξ`. -/
theorem fourierMeasure_twoSegmentMeasure (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    fourierMeasure (twoSegmentMeasure t) ξ =
      (1 / 2 : ℂ) *
        (Complex.exp (-(Real.pi * Complex.I) * (ξ 0 * (2 * t + 1) : ℂ)) * (unitSinc (ξ 0) : ℂ) +
          Complex.exp (-(Real.pi * Complex.I) * (ξ 1 * (2 * t + 1) : ℂ)) *
            (unitSinc (ξ 1) : ℂ)) := by
  rw [twoSegmentMeasure_def, fourierMeasure_symmAdditiveMeasure,
    integral_halfLebesgueIcc, integral_halfLebesgueIcc]
  simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    integral_exp_Icc_unit]
  ring

/-- Zero-set characterization of `fourierMeasure (twoSegmentMeasure t)` in negative-phase form. -/
theorem fourierMeasure_twoSegmentMeasure_eq_zero_iff_neg (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    fourierMeasure (twoSegmentMeasure t) ξ = 0 ↔
      Complex.exp (-(Real.pi * Complex.I) * ((ξ 0 - ξ 1) * (2 * t + 1) : ℂ)) *
        (unitSinc (ξ 0) : ℂ) = -(unitSinc (ξ 1) : ℂ) := by
  rw [fourierMeasure_twoSegmentMeasure]
  have hhalf : (1 / 2 : ℂ) ≠ 0 := by norm_num
  rw [mul_eq_zero, or_iff_right hhalf, add_eq_zero_iff_eq_neg]
  constructor
  · intro h
    have hm := congrArg (Complex.exp ((Real.pi * Complex.I) * (ξ 1 * (2 * t + 1) : ℂ)) * ·) h
    have hL : Complex.exp ((Real.pi * Complex.I) * (ξ 1 * (2 * t + 1) : ℂ)) *
        (Complex.exp (-(Real.pi * Complex.I) * (ξ 0 * (2 * t + 1) : ℂ)) *
          (unitSinc (ξ 0) : ℂ)) =
        Complex.exp (-(Real.pi * Complex.I) * ((ξ 0 - ξ 1) * (2 * t + 1) : ℂ)) *
          (unitSinc (ξ 0) : ℂ) := by
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hR : Complex.exp ((Real.pi * Complex.I) * (ξ 1 * (2 * t + 1) : ℂ)) *
        -(Complex.exp (-(Real.pi * Complex.I) * (ξ 1 * (2 * t + 1) : ℂ)) *
          (unitSinc (ξ 1) : ℂ)) = -(unitSinc (ξ 1) : ℂ) := by
      rw [mul_neg, ← mul_assoc, ← Complex.exp_add]
      simp
    rwa [hL, hR] at hm
  · intro h
    have hm := congrArg (Complex.exp (-(Real.pi * Complex.I) * (ξ 1 * (2 * t + 1) : ℂ)) * ·) h
    have hL : Complex.exp (-(Real.pi * Complex.I) * (ξ 1 * (2 * t + 1) : ℂ)) *
        (Complex.exp (-(Real.pi * Complex.I) * ((ξ 0 - ξ 1) * (2 * t + 1) : ℂ)) *
          (unitSinc (ξ 0) : ℂ)) =
        Complex.exp (-(Real.pi * Complex.I) * (ξ 0 * (2 * t + 1) : ℂ)) *
          (unitSinc (ξ 0) : ℂ) := by
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hR : Complex.exp (-(Real.pi * Complex.I) * (ξ 1 * (2 * t + 1) : ℂ)) *
        (-(unitSinc (ξ 1) : ℂ)) =
        -(Complex.exp (-(Real.pi * Complex.I) * (ξ 1 * (2 * t + 1) : ℂ)) *
          (unitSinc (ξ 1) : ℂ)) := by ring
    rwa [hL, hR] at hm

/-- Zero-set characterization of `fourierMeasure (twoSegmentMeasure t)` in positive-phase form. -/
theorem fourierMeasure_twoSegmentMeasure_eq_zero_iff (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    fourierMeasure (twoSegmentMeasure t) ξ = 0 ↔
      Complex.exp (Real.pi * Complex.I * ((ξ 0 - ξ 1) * (2 * t + 1) : ℂ)) *
        (unitSinc (ξ 0) : ℂ) = -(unitSinc (ξ 1) : ℂ) := by
  rw [fourierMeasure_twoSegmentMeasure_eq_zero_iff_neg]
  have hconj :
      star (Complex.exp (-(Real.pi * Complex.I) * ((ξ 0 - ξ 1) * (2 * t + 1) : ℂ)) *
        (unitSinc (ξ 0) : ℂ)) =
        Complex.exp (Real.pi * Complex.I * ((ξ 0 - ξ 1) * (2 * t + 1) : ℂ)) *
          (unitSinc (ξ 0) : ℂ) := by
    rw [star_mul, mul_comm]
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_sub, map_add,
      map_ofNat, map_one]
    congr 2
    ring
  have hconjR : star (-(unitSinc (ξ 1) : ℂ)) = -(unitSinc (ξ 1) : ℂ) := by
    simp
  constructor
  · intro h
    have hs := congrArg star h
    rwa [hconj, hconjR] at hs
  · intro h
    rw [← hconj, ← hconjR] at h
    exact star_injective h

/-- Equal-magnitude identity `|unitSinc (ξ 0)| = |unitSinc (ξ 1)|` at every zero of
`fourierMeasure (twoSegmentMeasure t)`. -/
theorem abs_unitSinc_eq_of_fourierMeasure_twoSegmentMeasure_eq_zero {t : ℝ}
    {ξ : EuclideanSpace ℝ (Fin 2)} (h : fourierMeasure (twoSegmentMeasure t) ξ = 0) :
    |unitSinc (ξ 0)| = |unitSinc (ξ 1)| := by
  have hz := (fourierMeasure_twoSegmentMeasure_eq_zero_iff t ξ).mp h
  have hnorm := congrArg (‖·‖) hz
  have hexp :
      ‖Complex.exp (Real.pi * Complex.I * ((ξ 0 - ξ 1) * (2 * t + 1) : ℂ))‖ = 1 := by
    rw [show Real.pi * Complex.I * (((ξ 0 : ℂ) - (ξ 1 : ℂ)) * (2 * (t : ℂ) + 1)) =
      ((Real.pi * ((ξ 0 - ξ 1) * (2 * t + 1)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hexp, one_mul, norm_neg, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
  exact hnorm

/-- Zeros of `fourierMeasure (twoSegmentMeasure t)` on the diagonal `{ξ | ξ 0 = ξ 1}` are
precisely the nonzero integer lattice points `(n, n)`. -/
theorem fourierMeasure_twoSegmentMeasure_diag_eq_zero_iff (t x : ℝ) :
    fourierMeasure (twoSegmentMeasure t) (WithLp.toLp 2 ![x, x]) = 0 ↔
      ∃ n : ℤ, n ≠ 0 ∧ x = n := by
  rw [fourierMeasure_twoSegmentMeasure_eq_zero_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, zero_mul, mul_zero,
    Complex.exp_zero, one_mul]
  rw [← unitSinc_eq_zero_iff]
  constructor
  · intro h
    have h2 : (2 : ℂ) * (unitSinc x : ℂ) = 0 := by linear_combination h
    have hC : (unitSinc x : ℂ) = 0 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
    exact Complex.ofReal_eq_zero.mp hC
  · intro h
    simp [h]

/-- Zeros of `fourierMeasure (twoSegmentMeasure t)` with equal coordinates `ξ 0 = ξ 1`. -/
theorem fourierMeasure_twoSegmentMeasure_eq_zero_iff_of_coord_eq {t : ℝ}
    {ξ : EuclideanSpace ℝ (Fin 2)} (hdiag : ξ 0 = ξ 1) :
    fourierMeasure (twoSegmentMeasure t) ξ = 0 ↔ ∃ n : ℤ, n ≠ 0 ∧ ξ 0 = n := by
  have hξ : ξ = WithLp.toLp 2 ![ξ 0, ξ 0] := by
    ext i
    fin_cases i
    · rfl
    · exact hdiag.symm
  conv_lhs => rw [hξ]
  exact fourierMeasure_twoSegmentMeasure_diag_eq_zero_iff t (ξ 0)

end FourierTwoSegment

end Papers.arxiv_2501_11367
