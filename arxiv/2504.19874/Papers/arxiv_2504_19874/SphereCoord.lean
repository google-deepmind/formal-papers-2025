/-
Copyright (c) 2026 Marcio Diaz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Zandieh, Majid Daliri, Majid Hadian,
   Vahab Mirrokni, "TurboQuant: Online Vector Quantization with Near-optimal Distortion Rate",
   arXiv:2504.19874 (v1), https://arxiv.org/abs/2504.19874. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Probability.RandomMatrix.HaarOrthogonalMinors
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PaperLib.Probability.Moments.SphericalKhinchin.IsotropicGaussian
import PaperLib.Probability.Moments.UniformSphere
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.PDF
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Coordinate Distribution on the Unit Hypersphere and Haar Random Rotations

Formalizes Section 2 (Preliminaries) and Lemma 1 (`lem_coordinate_distribution`) of
`arXiv:2504.19874v1` (*TurboQuant: Online Vector Quantization with Near-optimal Distortion Rate*),
together with the distributional identity that rotating any unit vector `x ∈ S^{d-1}` by a
Haar-random orthogonal matrix `Q ∈ O(d)` produces a uniformly distributed vector on `S^{d-1}`.

## Main declarations

- `sphereCoordConst`, `sphereCoordPDF`: normalizing constant and density
  `f_X(x) = (Γ(d/2) / (√π Γ((d-1)/2))) (1 - x^2)^((d-3)/2)` on `(-1, 1)`.
- `lemma_coordinate_distribution`: exact coordinate pushforward law on `S^{d-1}` for `2 ≤ d`
  (Lemma 1, part 1).
- `tendsto_rescaled_sphereCoordPDF_gaussian`, `tendsto_l1_sphereCoordPDF_gaussian`:
  pointwise rescaled and `L^1` (total-variation) convergence of `f_X` to `𝒩(0, 1/d)` as `d → ∞`
  (Lemma 1, part 2).
- `rotateUnitVec`, `map_rotateUnitVec_haarOrthogonalMeasure`,
  `map_coord_rotateUnitVec_haarOrthogonalMeasure`: Haar-random orthogonal rotation sends any
  unit vector `x ∈ S^{d-1}` to `uniformSphereMeasure`, and every coordinate has density `f_X`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_19874

/-! ### Section 1: Sphere coordinate Beta density `f_X` -/

/-- Normalizing constant `Γ(d/2) / (√π * Γ((d-1)/2))` of the marginal coordinate density on
`S^{d-1}` (Lemma 1 of `arXiv:2504.19874v1`). -/
def sphereCoordConst (d : ℕ) : ℝ :=
  Real.Gamma ((d : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 1) / 2))

/-- Marginal probability density function of a single coordinate of a uniform random vector on
`S^{d-1}`: `f_X(x) = sphereCoordConst d * (1 - x^2)^((d-3)/2)` for `x ∈ (-1, 1)`, and `0`
elsewhere (Lemma 1 of `arXiv:2504.19874v1`). -/
def sphereCoordPDF (d : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Ioo (-1 : ℝ) 1 then
    sphereCoordConst d * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2)
  else
    0

theorem sphereCoordConst_eq (d : ℕ) :
    sphereCoordConst d =
      Real.Gamma ((d : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 1) / 2)) := by
  rfl

theorem sphereCoordPDF_of_mem {d : ℕ} {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    sphereCoordPDF d x = sphereCoordConst d * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2) := by
  unfold sphereCoordPDF
  rw [ite_eq_left hx]

theorem sphereCoordConst_pos {d : ℕ} (hd : 2 ≤ d) : 0 < sphereCoordConst d := by
  unfold sphereCoordConst
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hd1_pos : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  exact div_pos (Real.Gamma_pos_of_pos hd_pos)
    (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos hd1_pos))

theorem sphereCoordPDF_nonneg {d : ℕ} (hd : 2 ≤ d) (x : ℝ) : 0 ≤ sphereCoordPDF d x := by
  unfold sphereCoordPDF
  split_ifs with hx
  · have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    exact mul_nonneg (sphereCoordConst_pos hd).le (Real.rpow_nonneg h1.le _)
  · exact le_rfl

theorem sphereCoordPDF_pos {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    0 < sphereCoordPDF d x := by
  unfold sphereCoordPDF
  rw [ite_eq_left hx]
  have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  exact mul_pos (sphereCoordConst_pos hd) (Real.rpow_pos_of_pos h1 _)

theorem sphereCoordPDF_eq_zero_of_not_mem {d : ℕ} {x : ℝ} (hx : x ∉ Ioo (-1 : ℝ) 1) :
    sphereCoordPDF d x = 0 := by
  unfold sphereCoordPDF
  rw [ite_eq_right hx]

theorem sphereCoordPDF_even (d : ℕ) (x : ℝ) : sphereCoordPDF d (-x) = sphereCoordPDF d x := by
  unfold sphereCoordPDF
  have hmem : -x ∈ Ioo (-1 : ℝ) 1 ↔ x ∈ Ioo (-1 : ℝ) 1 := by
    simp only [mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases hx : x ∈ Ioo (-1 : ℝ) 1
  · rw [ite_eq_left (hmem.mpr hx), ite_eq_left hx, neg_sq]
  · rw [ite_eq_right (mt hmem.mp hx), ite_eq_right hx]

@[fun_prop]
theorem measurable_sphereCoordPDF (d : ℕ) : Measurable (sphereCoordPDF d) := by
  unfold sphereCoordPDF
  exact Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const

/-- Algebra bridging the affine-transported symmetric Beta density
`(1/2) * betaPDFReal ((d-1)/2) ((d-1)/2) ((x+1)/2)` to `sphereCoordPDF d x` via Legendre's
Gamma duplication formula. -/
private lemma half_betaPDFReal_eq_sphereCoordPDF {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    (2 : ℝ)⁻¹ * betaPDFReal (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2) ((x + 1) / 2) =
      sphereCoordPDF d x := by
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hs_pos : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
  have hmem : (0 < (x + 1) / 2 ∧ (x + 1) / 2 < 1) ↔ x ∈ Ioo (-1 : ℝ) 1 := by
    simp only [mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  unfold betaPDFReal sphereCoordPDF
  by_cases hx : x ∈ Ioo (-1 : ℝ) 1
  · rw [ite_eq_left (hmem.mpr hx), ite_eq_left hx]
    have hdup := Real.Gamma_mul_Gamma_add_half_of_pos hs_pos
    have h2s : 2 * (((d : ℝ) - 1) / 2) = (d : ℝ) - 1 := by ring
    have hsh : ((d : ℝ) - 1) / 2 + 1 / 2 = (d : ℝ) / 2 := by ring
    have hsum : ((d : ℝ) - 1) / 2 + ((d : ℝ) - 1) / 2 = (d : ℝ) - 1 := by ring
    rw [h2s, hsh] at hdup
    have h1x : 0 < (x + 1) / 2 := by linarith [hx.1]
    have h2x : 0 < 1 - (x + 1) / 2 := by linarith [hx.2]
    have hprod : ((x + 1) / 2) * (1 - (x + 1) / 2) = (1 - x ^ 2) / 4 := by ring
    have hexp : ((d : ℝ) - 1) / 2 - 1 = ((d : ℝ) - 3) / 2 := by ring
    have hpow :
        ((x + 1) / 2) ^ (((d : ℝ) - 1) / 2 - 1) * (1 - (x + 1) / 2) ^ (((d : ℝ) - 1) / 2 - 1) =
          (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2) * (4 : ℝ) ^ (-(((d : ℝ) - 3) / 2)) := by
      rw [← Real.mul_rpow h1x.le h2x.le, hprod, hexp, div_eq_mul_inv,
        Real.mul_rpow (by nlinarith [hx.1, hx.2]) (by positivity),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    have h4pow : (4 : ℝ) ^ (-(((d : ℝ) - 3) / 2)) = (2 : ℝ) ^ (3 - (d : ℝ)) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hbeta : beta (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2) =
        Real.Gamma (((d : ℝ) - 1) / 2) ^ 2 / Real.Gamma ((d : ℝ) - 1) := by
      unfold beta; rw [hsum, sq]
    have hG1 : Real.Gamma (((d : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hs_pos).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hG3_eq :
        Real.Gamma ((d : ℝ) - 1) =
          Real.Gamma (((d : ℝ) - 1) / 2) * Real.Gamma ((d : ℝ) / 2) /
            ((2 : ℝ) ^ (2 - (d : ℝ)) * Real.sqrt Real.pi) := by
      have h2ne : (2 : ℝ) ^ (2 - (d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
      have h12 : 1 - ((d : ℝ) - 1) = 2 - (d : ℝ) := by ring
      rw [h12] at hdup
      rw [eq_div_iff (mul_ne_zero h2ne hpi)]
      linarith
    rw [mul_assoc, hpow, h4pow, hbeta, one_div_div, hG3_eq]
    unfold sphereCoordConst
    have hpow_cancel : (2 : ℝ)⁻¹ * (2 : ℝ) ^ (3 - (d : ℝ)) = (2 : ℝ) ^ (2 - (d : ℝ)) := by
      rw [show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add (by positivity)]
      congr 1; ring
    have h2ne : (2 : ℝ) ^ (2 - (d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    calc
      (2 : ℝ)⁻¹ * (Real.Gamma (((d : ℝ) - 1) / 2) * Real.Gamma ((d : ℝ) / 2) /
          ((2 : ℝ) ^ (2 - (d : ℝ)) * Real.sqrt Real.pi) /
          Real.Gamma (((d : ℝ) - 1) / 2) ^ 2 *
          ((1 - x ^ 2) ^ (((d : ℝ) - 3) / 2) * (2 : ℝ) ^ (3 - (d : ℝ))))
        = ((2 : ℝ)⁻¹ * (2 : ℝ) ^ (3 - (d : ℝ))) / (2 : ℝ) ^ (2 - (d : ℝ)) *
          (Real.Gamma (((d : ℝ) - 1) / 2) * Real.Gamma ((d : ℝ) / 2) /
            (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 1) / 2) ^ 2)) *
          (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2) := by ring
      _ = 1 * (Real.Gamma ((d : ℝ) / 2) /
            (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 1) / 2))) *
          (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2) := by
          rw [hpow_cancel, div_self h2ne]
          congr 1
          field_simp [hG1, hpi]
      _ = Real.Gamma ((d : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 1) / 2)) *
          (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2) := by rw [one_mul]
  · rw [ite_eq_right (mt hmem.mp hx), ite_eq_right hx, mul_zero]

/-- **Lemma 1 (`lem_coordinate_distribution`, part 1) of `arXiv:2504.19874v1`**:
For every `d ≥ 2` and every coordinate `j : Fin d`, the `j`-th coordinate of a uniformly
distributed random point on `S^{d-1}` has Lebesgue probability density `sphereCoordPDF d`. -/
theorem lemma_coordinate_distribution {d : ℕ} (hd : 2 ≤ d) (j : Fin d) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map (fun u ↦ u.val j) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (sphereCoordPDF d x)) := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  rw [TauCeti.Probability.map_eval_uniformSphereMeasure j]
  simp only [Fintype.card_fin]
  have hmeas_b : Measurable (betaPDF (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2)) :=
    TauCeti.Probability.measurable_betaPDF _ _
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, withDensity_apply _ hs]
  rw [betaMeasure, withDensity_apply _ ((by fun_prop : Measurable fun x : ℝ ↦ -1 + 2 * x) hs)]
  have hcomp :
      ∫⁻ x in (fun x : ℝ ↦ -1 + 2 * x) ⁻¹' s,
          betaPDF (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2) x =
        ∫⁻ y in s, ENNReal.ofReal (2 : ℝ)⁻¹ *
          betaPDF (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2) ((y + 1) / 2) := by
    have hmap :
        (volume : Measure ℝ).map (fun x : ℝ ↦ -1 + 2 * x) =
          ENNReal.ofReal |(2 : ℝ)⁻¹| • (volume : Measure ℝ) := by
      have h1 : (volume : Measure ℝ).map (fun y : ℝ ↦ -1 + y) = volume :=
        map_add_left_eq_self volume (-1 : ℝ)
      have h2 := Real.map_volume_mul_left (a := (2 : ℝ)) (by norm_num)
      have heq : (fun x : ℝ ↦ -1 + 2 * x) = (fun y : ℝ ↦ -1 + y) ∘ (fun x : ℝ ↦ 2 * x) := rfl
      rw [heq, ← Measure.map_map (by fun_prop) (by fun_prop), h2, Measure.map_smul, h1]
      exact (by fun_prop)
    have hmeas_comp :
        Measurable fun y : ℝ ↦ betaPDF (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2) ((y + 1) / 2) :=
      hmeas_b.comp (by fun_prop)
    have hsub :
        ∫⁻ y in s, betaPDF (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2) ((y + 1) / 2)
            ∂((volume : Measure ℝ).map (fun x : ℝ ↦ -1 + 2 * x)) =
          ∫⁻ x in (fun x : ℝ ↦ -1 + 2 * x) ⁻¹' s,
            betaPDF (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2) x := by
      rw [setLIntegral_map hs hmeas_comp (by fun_prop)]
      refine setLIntegral_congr_fun ((by fun_prop : Measurable fun x : ℝ ↦ -1 + 2 * x) hs) ?_
      intro x _
      dsimp only
      have hx_alg : (-1 + 2 * x + 1) / 2 = x := by ring
      rw [hx_alg]
    rw [← hsub, hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
      ← lintegral_const_mul _ hmeas_comp]
    congr 1
    ext y
    have h2abs : |(2 : ℝ)⁻¹| = (2 : ℝ)⁻¹ := by norm_num
    rw [h2abs]
  rw [hcomp]
  refine setLIntegral_congr_fun hs ?_
  intro y _
  dsimp only
  rw [show betaPDF (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2) ((y + 1) / 2) =
      ENNReal.ofReal (betaPDFReal (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2) ((y + 1) / 2)) from rfl,
    ← ENNReal.ofReal_mul (by positivity), half_betaPDFReal_eq_sphereCoordPDF hd y]

/-- `sphereCoordPDF d` is Lebesgue integrable for every `d ≥ 2`. -/
theorem integrable_sphereCoordPDF {d : ℕ} (hd : 2 ≤ d) :
    Integrable (sphereCoordPDF d) volume := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hlaw := lemma_coordinate_distribution hd ⟨0, by omega⟩
  have h1 : ∫⁻ x, ENNReal.ofReal (sphereCoordPDF d x) = 1 := by
    have hu : ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        (fun u ↦ u.val ⟨0, by omega⟩)) univ = 1 := by
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]
    rw [hlaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    exact hu
  refine ⟨(measurable_sphereCoordPDF d).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun x ↦ ‖sphereCoordPDF d x‖ₑ) = fun x ↦ ENNReal.ofReal (sphereCoordPDF d x) := by
    ext x
    rw [Real.eNorm_eq_ofReal (sphereCoordPDF_nonneg hd x)]
  rw [heq, h1]
  exact ENNReal.one_lt_top

/-- `sphereCoordPDF d` integrates to `1` over `ℝ` for every `d ≥ 2`. -/
theorem integral_sphereCoordPDF {d : ℕ} (hd : 2 ≤ d) :
    ∫ x, sphereCoordPDF d x = 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hlaw := lemma_coordinate_distribution hd ⟨0, by omega⟩
  have h1 : ∫⁻ x, ENNReal.ofReal (sphereCoordPDF d x) = 1 := by
    have hu : ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        (fun u ↦ u.val ⟨0, by omega⟩)) univ = 1 := by
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]
    rw [hlaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
    exact hu
  rw [← ENNReal.toReal_one, ← h1]
  exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (sphereCoordPDF_nonneg hd))
    (measurable_sphereCoordPDF d).aestronglyMeasurable

/-- Any measurable function `g : ℝ → ℝ` integrates against `sphereCoordPDF d` the same as against
the `j`-th coordinate of `uniformSphereMeasure`. -/
theorem integral_mul_sphereCoordPDF_eq_uniformSphere {d : ℕ} (hd : 2 ≤ d) (j : Fin d)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g
      (volume.withDensity (fun x ↦ ENNReal.ofReal (sphereCoordPDF d x)))) :
    ∫ u, g (u.val j) ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      ∫ x, sphereCoordPDF d x * g x := by
  have hlaw := lemma_coordinate_distribution hd j
  have h1 : ∫ u, g (u.val j)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      ∫ x, g x ∂((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        (fun u ↦ u.val j)) :=
    (integral_map (by fun_prop) (by rwa [hlaw])).symm
  rw [h1, hlaw, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (sphereCoordPDF_nonneg hd x), smul_eq_mul]

/-- The second moment of `sphereCoordPDF d` equals `1 / d`. -/
theorem integral_sq_mul_sphereCoordPDF {d : ℕ} (hd : 2 ≤ d) :
    ∫ x, x ^ 2 * sphereCoordPDF d x = 1 / (d : ℝ) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have h := integral_mul_sphereCoordPDF_eq_uniformSphere hd ⟨0, by omega⟩ (g := fun x ↦ x ^ 2)
    (by fun_prop)
  have hmom := ProbabilityTheory.integral_sq_eval_uniformSphereMeasure (ι := Fin d) ⟨0, by omega⟩
  simp only [Fintype.card_fin] at hmom
  have hcomm : ∫ x, x ^ 2 * sphereCoordPDF d x = ∫ x, sphereCoordPDF d x * x ^ 2 := by
    congr 1; ext x; ring
  rw [hcomm, ← h, hmom]

/-- The first absolute moment of `sphereCoordPDF d` equals
`2 * Γ(d/2) / (√π * (d - 1) * Γ((d - 1)/2))`. -/
theorem integral_abs_mul_sphereCoordPDF {d : ℕ} (hd : 2 ≤ d) :
    ∫ x, |x| * sphereCoordPDF d x = 2 * sphereCoordConst d / ((d : ℝ) - 1) := by
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hsplit :
      ∫ x, |x| * sphereCoordPDF d x = ∫ x in Ioo (-1 : ℝ) 1, |x| * sphereCoordPDF d x := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
    intro x hx
    rw [sphereCoordPDF_eq_zero_of_not_mem hx, mul_zero]
  rw [hsplit]
  have hsymm :
      ∫ x in Ioo (-1 : ℝ) 1, |x| * sphereCoordPDF d x =
        2 * ∫ x in Ioo (0 : ℝ) 1, x * sphereCoordPDF d x := by
    have hunion : Ioo (-1 : ℝ) 1 = Ioo (-1 : ℝ) 0 ∪ ({0} ∪ Ioo (0 : ℝ) 1) := by
      ext x; simp only [mem_Ioo, mem_union, mem_singleton_iff]
      constructor
      · intro ⟨h1, h2⟩
        rcases lt_trichotomy x 0 with h | rfl | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨h, h2⟩)
      · rintro (⟨h1, h2⟩ | rfl | ⟨h1, h2⟩)
        · exact ⟨h1, by linarith⟩
        · exact ⟨by norm_num, by norm_num⟩
        · exact ⟨by linarith, h2⟩
    have hint_all : IntegrableOn (fun x ↦ |x| * sphereCoordPDF d x) (Ioo (-1 : ℝ) 1) volume := by
      refine (integrable_sphereCoordPDF hd).integrableOn.mono' ?_ ?_
      · exact (continuous_abs.measurable.mul (measurable_sphereCoordPDF d)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (sphereCoordPDF_nonneg hd x)]
        have habs : |x| ≤ 1 := by rw [abs_le]; exact ⟨hx.1.le, hx.2.le⟩
        nlinarith [sphereCoordPDF_nonneg hd x]
    have hdisj1 : Disjoint (Ioo (-1 : ℝ) 0) ({0} ∪ Ioo (0 : ℝ) 1) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rcases hx2 with rfl | hx2
      · exact hx1.2.ne rfl
      · linarith [hx1.2, hx2.1]
    have hdisj2 : Disjoint ({0} : Set ℝ) (Ioo (0 : ℝ) 1) := by
      rw [Set.disjoint_left]; intro x hx1 hx2; rw [mem_singleton_iff] at hx1; linarith [hx2.1]
    rw [hunion, setIntegral_union hdisj1 ((measurableSet_singleton (0 : ℝ)).union measurableSet_Ioo)
        (hint_all.mono_set (by rw [hunion]; exact subset_union_left))
        (hint_all.mono_set (by rw [hunion]; exact subset_union_right)),
      setIntegral_union hdisj2 measurableSet_Ioo
        (hint_all.mono_set (by
          rw [hunion]; exact subset_union_right.trans' subset_union_left))
        (hint_all.mono_set (by
          rw [hunion]; exact subset_union_right.trans' subset_union_right)),
      MeasureTheory.integral_singleton]
    simp only [Measure.real, Real.volume_singleton, ENNReal.toReal_zero, zero_smul, zero_add]
    have hneg :
        ∫ x in Ioo (-1 : ℝ) 0, |x| * sphereCoordPDF d x =
          ∫ x in Ioo (0 : ℝ) 1, |x| * sphereCoordPDF d x := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      have hneg1 := Measure.integral_comp_mul_left
        (fun x ↦ (Ioo (0 : ℝ) 1).indicator (fun y ↦ |y| * sphereCoordPDF d y) x) (a := (-1 : ℝ))
      simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hneg1
      rw [← hneg1]
      congr 1; ext x
      simp only [Set.indicator]
      have hmem : -x ∈ Ioo (0 : ℝ) 1 ↔ x ∈ Ioo (-1 : ℝ) 0 := by
        simp only [mem_Ioo]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
      by_cases hx : x ∈ Ioo (-1 : ℝ) 0
      · rw [ite_eq_left hx, ite_eq_left (hmem.mpr hx), abs_neg, sphereCoordPDF_even]
      · rw [ite_eq_right hx, ite_eq_right (mt hmem.mp hx)]
    rw [hneg, ← two_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [abs_of_pos hx.1]
  rw [hsymm]
  have hval :
      ∫ x in Ioo (0 : ℝ) 1, x * sphereCoordPDF d x = sphereCoordConst d / ((d : ℝ) - 1) := by
    have hcongr :
        ∫ x in Ioo (0 : ℝ) 1, x * sphereCoordPDF d x =
          sphereCoordConst d * ∫ x in Ioo (0 : ℝ) 1, x * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      unfold sphereCoordPDF
      rw [ite_eq_left ⟨by linarith [hx.1], hx.2⟩]
      ring
    rw [hcongr]
    let F : ℝ → ℝ := fun x ↦ -((1 - x ^ 2) ^ (((d : ℝ) - 1) / 2)) / ((d : ℝ) - 1)
    have hF_cont : ContinuousOn F (Icc 0 1) := by
      refine ContinuousOn.div_const ?_ _
      refine ContinuousOn.neg ?_
      refine ContinuousOn.rpow_const (by fun_prop) ?_
      intro x _; right; linarith
    have hF_deriv :
        ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (x * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2)) x := by
      intro x hx
      have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hinner : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * x)) x := by
        have h1 := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
        convert h1 using 1
        ring
      have hrpow := HasDerivAt.rpow_const hinner (p := ((d : ℝ) - 1) / 2) (Or.inl h1x.ne')
      have hneg := hrpow.neg.div_const ((d : ℝ) - 1)
      convert hneg using 1
      have hexp : ((d : ℝ) - 1) / 2 - 1 = ((d : ℝ) - 3) / 2 := by ring
      rw [hexp]
      field_simp [hd1_pos.ne']
    have hint_g :
        IntervalIntegrable (fun x ↦ x * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2)) volume 0 1 := by
      have hint_all := (integrable_sphereCoordPDF hd).integrableOn (s := Ioo (0 : ℝ) 1)
      have h1 : IntegrableOn (fun x ↦ x * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2)) (Ioo (0 : ℝ) 1)
          volume := by
        refine (hint_all.const_mul (sphereCoordConst d)⁻¹).mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        have hpos : 0 ≤ (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2) := Real.rpow_nonneg h1x.le _
        have hval_pdf : sphereCoordPDF d x =
            sphereCoordConst d * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2) := by
          unfold sphereCoordPDF; rw [ite_eq_left ⟨by linarith [hx.1], hx.2⟩]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.1.le hpos),
          hval_pdf, inv_mul_cancel_left₀ (sphereCoordConst_pos hd).ne']
        nlinarith [hx.2]
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
      exact h1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
      hF_cont hF_deriv hint_g
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
    rw [hftc]
    simp only [F, one_pow, sub_self, zero_pow (by norm_num : 2 ≠ 0), sub_zero]
    rw [Real.zero_rpow (by linarith), Real.one_rpow]
    ring
  rw [hval]
  ring

/-! ### Section 2: High-dimensional convergence to `𝒩(0, 1/d)` (Lemma 1, part 2) -/

/-- Rescaled coordinate density `g_d(t) = (1/√d) f_X(t/√d)` of `√d * X_j`. -/
def rescaledSphereCoordPDF (d : ℕ) (t : ℝ) : ℝ :=
  (Real.sqrt (d : ℝ))⁻¹ * sphereCoordPDF d (t / Real.sqrt (d : ℝ))

@[fun_prop]
theorem measurable_rescaledSphereCoordPDF (d : ℕ) : Measurable (rescaledSphereCoordPDF d) := by
  unfold rescaledSphereCoordPDF
  exact measurable_const.mul ((measurable_sphereCoordPDF d).comp (measurable_id.div_const _))

/-- Asymptotic normalization: `sphereCoordConst d / √d → 1 / √(2π)` as `d → ∞`. -/
theorem tendsto_sphereCoordConst_div_sqrt :
    Tendsto (fun d : ℕ ↦ sphereCoordConst d / Real.sqrt (d : ℝ)) atTop
      (𝓝 ((Real.sqrt (2 * Real.pi))⁻¹)) := by
  have hlo_bound : ∀ᶠ d : ℕ in atTop,
      (((d : ℝ) - 1) / (d : ℝ)) * (Real.sqrt (2 * Real.pi))⁻¹ ≤
        sphereCoordConst d / Real.sqrt (d : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with d hd
    have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hx : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have hlo := Real.Gamma_add_one_le_rpow_mul_Gamma_add hx (s := 1 / 2) (by norm_num)
      (by norm_num)
    have hsh : ((d : ℝ) - 1) / 2 + 1 / 2 = (d : ℝ) / 2 := by ring
    have h1s : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hsh, h1s, Real.Gamma_add_one hx.ne', ← Real.sqrt_eq_rpow] at hlo
    have hG_pos : 0 < Real.Gamma (((d : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos hx
    have hratio_lo :
        (((d : ℝ) - 1) / 2) / Real.sqrt ((d : ℝ) / 2) ≤
          Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) - 1) / 2) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) hG_pos]
      linarith
    have hden_pos : 0 < Real.sqrt Real.pi * Real.sqrt (d : ℝ) :=
      mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.sqrt_pos.mpr hd_pos)
    have hrew : sphereCoordConst d / Real.sqrt (d : ℝ) =
        (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) - 1) / 2)) /
          (Real.sqrt Real.pi * Real.sqrt (d : ℝ)) := by
      unfold sphereCoordConst; ring
    have hsimp :
        (((d : ℝ) - 1) / 2 / Real.sqrt ((d : ℝ) / 2)) /
            (Real.sqrt Real.pi * Real.sqrt (d : ℝ)) =
          (((d : ℝ) - 1) / (d : ℝ)) * (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [Real.sqrt_div hd_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsd : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hsd0 : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
      have hs20 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hsp, hsd0, hs20]
      rw [hsd, hs2]
      ring
    rw [hrew, ← hsimp]
    exact div_le_div_of_nonneg_right hratio_lo hden_pos.le
  have hup_bound : ∀ᶠ d : ℕ in atTop,
      sphereCoordConst d / Real.sqrt (d : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    filter_upwards [eventually_ge_atTop 2] with d hd
    have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hx : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by linarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have hup := Real.Gamma_add_le_rpow_mul_Gamma hx (s := 1 / 2) (by norm_num) (by norm_num)
    have hsh : ((d : ℝ) - 1) / 2 + 1 / 2 = (d : ℝ) / 2 := by ring
    rw [hsh, ← Real.sqrt_eq_rpow] at hup
    have hG_pos : 0 < Real.Gamma (((d : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos hx
    have hratio_up :
        Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) - 1) / 2) ≤
          Real.sqrt ((d : ℝ) / 2) := by
      refine ((div_le_iff₀ hG_pos).mpr hup).trans ?_
      exact Real.sqrt_le_sqrt (by linarith)
    have hden_pos : 0 < Real.sqrt Real.pi * Real.sqrt (d : ℝ) :=
      mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.sqrt_pos.mpr hd_pos)
    have hrew : sphereCoordConst d / Real.sqrt (d : ℝ) =
        (Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) - 1) / 2)) /
          (Real.sqrt Real.pi * Real.sqrt (d : ℝ)) := by
      unfold sphereCoordConst; ring
    have hsimp :
        Real.sqrt ((d : ℝ) / 2) / (Real.sqrt Real.pi * Real.sqrt (d : ℝ)) =
          (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [Real.sqrt_div hd_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hsd0 : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
      have hs20 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hsp, hsd0, hs20]
    rw [hrew, ← hsimp]
    exact div_le_div_of_nonneg_right hratio_up hden_pos.le
  have hlim_lo :
      Tendsto (fun d : ℕ ↦ (((d : ℝ) - 1) / (d : ℝ)) * (Real.sqrt (2 * Real.pi))⁻¹)
        atTop (𝓝 ((Real.sqrt (2 * Real.pi))⁻¹)) := by
    have hinv : Tendsto (fun d : ℕ ↦ (1 : ℝ) - (d : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hmul := hinv.mul (tendsto_const_nhds (x := (Real.sqrt (2 * Real.pi))⁻¹))
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    field_simp [hd0]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds hlo_bound hup_bound

/-- **Lemma 1 (`lem_coordinate_distribution`, part 2a) of `arXiv:2504.19874v1`**:
Pointwise convergence of the rescaled coordinate density `(1/√d) f_X(t/√d)` to the standard
normal density `𝒩(0, 1)`. -/
theorem tendsto_rescaled_sphereCoordPDF_gaussian (t : ℝ) :
    Tendsto (fun d : ℕ ↦ rescaledSphereCoordPDF d t) atTop
      (𝓝 (ProbabilityTheory.gaussianPDFReal 0 1 t)) := by
  have hgauss : ProbabilityTheory.gaussianPDFReal 0 1 t =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)) := by
    rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]
  rw [hgauss]
  have hpow_lim :
      Tendsto (fun d : ℕ ↦ (1 - t ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 3) / 2)) atTop
        (𝓝 (Real.exp (-(t ^ 2 / 2)))) := by
    have hlog_lim :
        Tendsto (fun d : ℕ ↦ (((d : ℝ) - 3) / 2) * Real.log (1 - t ^ 2 / (d : ℝ))) atTop
          (𝓝 (-(t ^ 2 / 2))) := by
      have hderiv : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) 1 0 := by
        have h1 : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) + u) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
        simpa using h1.log (by norm_num)
      have hslope : Tendsto (fun u : ℝ ↦ Real.log (1 + u) / u) (𝓝[≠] 0) (𝓝 1) := by
        have h := hderiv.tendsto_slope_zero
        refine h.congr fun u ↦ ?_
        simp [div_eq_inv_mul]
      by_cases ht : t = 0
      · subst ht
        simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, Real.log_one, mul_zero,
          neg_zero]
        exact tendsto_const_nhds
      · have hu_lim : Tendsto (fun d : ℕ ↦ -(t ^ 2 / (d : ℝ))) atTop (𝓝[≠] 0) := by
          rw [tendsto_nhdsWithin_iff]
          constructor
          · have h0 : Tendsto (fun d : ℕ ↦ t ^ 2 / (d : ℝ)) atTop (𝓝 0) := by
              simpa [div_eq_mul_inv] using
                (tendsto_const_nhds (x := t ^ 2)).mul
                  (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
            simpa using h0.neg
          · filter_upwards [eventually_ge_atTop 1] with d hd
            have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
            have hd0 : (d : ℝ) ≠ 0 := by positivity
            exact neg_ne_zero.mpr (div_ne_zero ht2 hd0)
        have hcomp := hslope.comp hu_lim
        have hratio : Tendsto (fun d : ℕ ↦ (((d : ℝ) - 3) / (d : ℝ)) * (-(t ^ 2 / 2)))
            atTop (𝓝 (-(t ^ 2 / 2))) := by
          have h1 : Tendsto (fun d : ℕ ↦ (1 : ℝ) - 3 * (d : ℝ)⁻¹) atTop (𝓝 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
              ((tendsto_const_nhds (x := (3 : ℝ))).mul
                (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
          have hm := h1.mul (tendsto_const_nhds (x := -(t ^ 2 / 2)))
          rw [one_mul] at hm
          refine hm.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with d hd
          have hd0 : (d : ℝ) ≠ 0 := by positivity
          field_simp [hd0]
        have hprod := hratio.mul hcomp
        rw [mul_one] at hprod
        refine hprod.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with d hd
        have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
        have hd0 : (d : ℝ) ≠ 0 := by positivity
        simp only [Function.comp_apply]
        have hadd : (1 : ℝ) + -(t ^ 2 / (d : ℝ)) = 1 - t ^ 2 / (d : ℝ) := by ring
        rw [hadd]
        field_simp [ht2, hd0]
    refine (Real.continuous_exp.continuousAt.tendsto.comp hlog_lim).congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (t ^ 2)
    filter_upwards [eventually_ge_atTop (max N 1)] with d hd
    have hlt : t ^ 2 < (d : ℝ) := hN.trans_le (by exact_mod_cast (le_of_max_le_left hd))
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have : 1 ≤ d := le_of_max_le_right hd
      positivity
    have hpos : 0 < 1 - t ^ 2 / (d : ℝ) := by
      rw [sub_pos, div_lt_one hd_pos]; exact hlt
    simp only [Function.comp_apply]
    rw [Real.rpow_def_of_pos hpos, mul_comm]
  have hmul := tendsto_sphereCoordConst_div_sqrt.mul hpow_lim
  refine hmul.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (t ^ 2)
  filter_upwards [eventually_ge_atTop (max N 2)] with d hd
  have hlt : t ^ 2 < (d : ℝ) := hN.trans_le (by exact_mod_cast (le_of_max_le_left hd))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 2 ≤ d := le_of_max_le_right hd
    positivity
  have hmem : t / Real.sqrt (d : ℝ) ∈ Ioo (-1 : ℝ) 1 := by
    have hsq : (t / Real.sqrt (d : ℝ)) ^ 2 < 1 := by
      rw [div_pow, Real.sq_sqrt hd_pos.le, div_lt_one hd_pos]
      exact hlt
    have habs : |t / Real.sqrt (d : ℝ)| < 1 := by nlinarith [sq_abs (t / Real.sqrt (d : ℝ))]
    exact abs_lt.mp habs
  unfold rescaledSphereCoordPDF sphereCoordPDF
  rw [ite_eq_left hmem, div_pow, Real.sq_sqrt hd_pos.le]
  ring

/-- **Lemma 1 (`lem_coordinate_distribution`, part 2b) of `arXiv:2504.19874v1`**:
Total-variation (`L^1`) convergence of the coordinate density `f_X` to `𝒩(0, 1/d)` as `d → ∞`
via Scheffé's lemma. -/
theorem tendsto_l1_sphereCoordPDF_gaussian :
    Tendsto
      (fun d : ℕ ↦ ∫ x, |sphereCoordPDF d x -
        ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ((d : ℝ)⁻¹)) x|)
      atTop (𝓝 0) := by
  have hphi_int : Integrable (ProbabilityTheory.gaussianPDFReal 0 1) volume :=
    ProbabilityTheory.integrable_gaussianPDFReal 0 1
  have hphi_one : ∫ t, ProbabilityTheory.gaussianPDFReal 0 1 t = 1 :=
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 (by norm_num)
  have hpos_lim :
      Tendsto (fun d : ℕ ↦
        ∫ t, max (ProbabilityTheory.gaussianPDFReal 0 1 t - rescaledSphereCoordPDF d t) 0)
        atTop (𝓝 0) := by
    have hlim := MeasureTheory.tendsto_integral_of_dominated_convergence
      (F := fun d t ↦ max (ProbabilityTheory.gaussianPDFReal 0 1 t - rescaledSphereCoordPDF d t) 0)
      (f := fun _ : ℝ ↦ (0 : ℝ))
      (ProbabilityTheory.gaussianPDFReal 0 1)
      (fun d ↦ (((ProbabilityTheory.measurable_gaussianPDFReal 0 1).sub
        (measurable_rescaledSphereCoordPDF d)).max measurable_const).aestronglyMeasurable)
      hphi_int
      (fun d ↦ Eventually.of_forall fun t ↦ by
        have hphi_nn : 0 ≤ ProbabilityTheory.gaussianPDFReal 0 1 t :=
          ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t
        have hg_nn : 0 ≤ rescaledSphereCoordPDF d t := by
          unfold rescaledSphereCoordPDF
          by_cases hd : 2 ≤ d
          · exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (sphereCoordPDF_nonneg hd _)
          · interval_cases d
            · simp
            · unfold sphereCoordPDF sphereCoordConst
              simp
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith) hphi_nn)
      (Eventually.of_forall fun t ↦ by
        have ht := (tendsto_const_nhds (x := ProbabilityTheory.gaussianPDFReal 0 1 t)).sub
          (tendsto_rescaled_sphereCoordPDF_gaussian t)
        have hm := ht.max (tendsto_const_nhds (x := (0 : ℝ)))
        simpa [sub_self, max_self] using hm)
    simpa using hlim
  have h2_lim : Tendsto
      (fun d : ℕ ↦ 2 *
        ∫ t, max (ProbabilityTheory.gaussianPDFReal 0 1 t - rescaledSphereCoordPDF d t) 0)
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hpos_lim
  refine h2_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with d hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hgauss_scale : ∀ t : ℝ,
      (Real.sqrt (d : ℝ))⁻¹ *
        ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ((d : ℝ)⁻¹)) (t / Real.sqrt (d : ℝ)) =
      ProbabilityTheory.gaussianPDFReal 0 1 t := by
    intro t
    rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, Real.coe_toNNReal _ (inv_nonneg.mpr hd_pos.le)]
    have hsq : -(t / Real.sqrt (d : ℝ)) ^ 2 / (2 * (d : ℝ)⁻¹) = -t ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt hd_pos.le]
      field_simp [hd_pos.ne']
    have hroot : Real.sqrt (2 * Real.pi * (d : ℝ)⁻¹) =
        Real.sqrt (2 * Real.pi) * (Real.sqrt (d : ℝ))⁻¹ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_inv]
    rw [hsq, hroot]
    have hsd0 : Real.sqrt (d : ℝ) ≠ 0 := hsd_pos.ne'
    have hsp0 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsd0, hsp0]
  have hchange :
      ∫ x, |sphereCoordPDF d x -
          ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ((d : ℝ)⁻¹)) x| =
        ∫ t, |rescaledSphereCoordPDF d t - ProbabilityTheory.gaussianPDFReal 0 1 t| := by
    have hsub := Measure.integral_comp_mul_left
      (fun x : ℝ ↦ |sphereCoordPDF d x -
        ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ((d : ℝ)⁻¹)) x|)
      (a := (Real.sqrt (d : ℝ))⁻¹)
    rw [inv_inv, abs_of_pos hsd_pos, smul_eq_mul] at hsub
    have hmul_eq :
        ∫ x, |sphereCoordPDF d x -
            ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ((d : ℝ)⁻¹)) x| =
          (Real.sqrt (d : ℝ))⁻¹ * ∫ t, |sphereCoordPDF d ((Real.sqrt (d : ℝ))⁻¹ * t) -
            ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ((d : ℝ)⁻¹))
              ((Real.sqrt (d : ℝ))⁻¹ * t)| := by
      rw [hsub, inv_mul_cancel_left₀ hsd_pos.ne']
    rw [hmul_eq, ← integral_const_mul]
    congr 1; ext t
    have hdiv : (Real.sqrt (d : ℝ))⁻¹ * t = t / Real.sqrt (d : ℝ) := by ring
    rw [hdiv]
    calc
      (Real.sqrt (d : ℝ))⁻¹ * |sphereCoordPDF d (t / Real.sqrt (d : ℝ)) -
          ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ((d : ℝ)⁻¹)) (t / Real.sqrt (d : ℝ))|
        = |(Real.sqrt (d : ℝ))⁻¹| * |sphereCoordPDF d (t / Real.sqrt (d : ℝ)) -
            ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ((d : ℝ)⁻¹))
              (t / Real.sqrt (d : ℝ))| := by
            rw [abs_of_pos (inv_pos.mpr hsd_pos)]
      _ = |(Real.sqrt (d : ℝ))⁻¹ * (sphereCoordPDF d (t / Real.sqrt (d : ℝ)) -
            ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal ((d : ℝ)⁻¹))
              (t / Real.sqrt (d : ℝ)))| := (abs_mul _ _).symm
      _ = |rescaledSphereCoordPDF d t - ProbabilityTheory.gaussianPDFReal 0 1 t| := by
            rw [mul_sub, hgauss_scale t]; rfl
  have hg_int : Integrable (rescaledSphereCoordPDF d) volume := by
    have h1 := (integrable_sphereCoordPDF hd).comp_mul_left' (inv_ne_zero hsd_pos.ne')
    have h2 := h1.const_mul (Real.sqrt (d : ℝ))⁻¹
    refine h2.congr (Eventually.of_forall fun t ↦ ?_)
    unfold rescaledSphereCoordPDF
    rw [div_eq_inv_mul]
  have hg_one : ∫ t, rescaledSphereCoordPDF d t = 1 := by
    have hsub := Measure.integral_comp_mul_left (sphereCoordPDF d) (a := (Real.sqrt (d : ℝ))⁻¹)
    rw [inv_inv, abs_of_pos hsd_pos, smul_eq_mul] at hsub
    have heq : (fun t : ℝ ↦ rescaledSphereCoordPDF d t) =
        fun t ↦ (Real.sqrt (d : ℝ))⁻¹ * sphereCoordPDF d ((Real.sqrt (d : ℝ))⁻¹ * t) := by
      ext t; unfold rescaledSphereCoordPDF; rw [div_eq_inv_mul]
    rw [heq, integral_const_mul, hsub, inv_mul_cancel_left₀ hsd_pos.ne',
      integral_sphereCoordPDF hd]
  have hscheffe :
      ∫ t, |rescaledSphereCoordPDF d t - ProbabilityTheory.gaussianPDFReal 0 1 t| =
        2 * ∫ t, max (ProbabilityTheory.gaussianPDFReal 0 1 t - rescaledSphereCoordPDF d t) 0 := by
    have hpw : ∀ t : ℝ,
        |rescaledSphereCoordPDF d t - ProbabilityTheory.gaussianPDFReal 0 1 t| =
          2 * max (ProbabilityTheory.gaussianPDFReal 0 1 t - rescaledSphereCoordPDF d t) 0 +
            (rescaledSphereCoordPDF d t - ProbabilityTheory.gaussianPDFReal 0 1 t) := by
      intro t
      rcases le_total (rescaledSphereCoordPDF d t) (ProbabilityTheory.gaussianPDFReal 0 1 t) with
        hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle)]; ring
    have hmax_int :
        Integrable (fun t ↦
          max (ProbabilityTheory.gaussianPDFReal 0 1 t - rescaledSphereCoordPDF d t) 0) volume := by
      refine hphi_int.mono'
        ((((ProbabilityTheory.measurable_gaussianPDFReal 0 1).sub
          (measurable_rescaledSphereCoordPDF d)).max measurable_const).aestronglyMeasurable) ?_
      refine Eventually.of_forall fun t ↦ ?_
      have hphi_nn := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t
      have hg_nn : 0 ≤ rescaledSphereCoordPDF d t :=
        mul_nonneg (inv_nonneg.mpr hsd_pos.le) (sphereCoordPDF_nonneg hd _)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith) hphi_nn
    simp_rw [hpw]
    have hsub_int :
        Integrable (fun t ↦ rescaledSphereCoordPDF d t - ProbabilityTheory.gaussianPDFReal 0 1 t)
          volume := hg_int.sub hphi_int
    rw [integral_add (hmax_int.const_mul 2) hsub_int,
      integral_const_mul, integral_sub hg_int hphi_int, hg_one, hphi_one, sub_self, add_zero]
  rw [hchange, hscheffe]

/-! ### Section 3: Haar-random orthogonal rotation of any unit vector -/

/-- Action of an orthogonal matrix `Q ∈ O(d)` on a unit vector `x ∈ S^{d-1}`. -/
def rotateUnitVec {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨Matrix.UnitaryGroup.toLinearIsometryEquiv Q x.1, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp x.2⟩

@[simp]
theorem coe_rotateUnitVec {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (rotateUnitVec Q x : EuclideanSpace ℝ (Fin d)) =
      Matrix.UnitaryGroup.toLinearIsometryEquiv Q x.1 := by
  rfl

@[fun_prop]
theorem continuous_rotateUnitVec {d : ℕ} (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Continuous (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦ rotateUnitVec Q x) := by
  refine Continuous.subtype_mk ?_ _
  simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)

/-- Rotating any fixed unit vector `x ∈ S^{d-1}` by a Haar-random orthogonal matrix `Q ∈ O(d)`
produces a uniformly distributed point on `S^{d-1}` (Section 3.1 of `arXiv:2504.19874v1`). -/
theorem map_rotateUnitVec_haarOrthogonalMeasure {d : ℕ} (hd : 1 ≤ d)
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (ProbabilityTheory.haarOrthogonalMeasure d).map (fun Q ↦ rotateUnitVec Q x) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨R, hR⟩ := TauCeti.orthogonalGroupLastColumn_surjective n x
  have hcomp :
      (fun Q : Matrix.orthogonalGroup (Fin (n + 1)) ℝ ↦ rotateUnitVec Q x) =
        (TauCeti.orthogonalGroupLastColumn n) ∘ (fun Q ↦ Q * R) := by
    ext Q i
    simp only [Function.comp_apply, coe_rotateUnitVec, TauCeti.coe_orthogonalGroupLastColumn]
    rw [← hR, TauCeti.coe_orthogonalGroupLastColumn,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply]
  rw [hcomp, ← Measure.map_map (TauCeti.continuous_orthogonalGroupLastColumn n).measurable
      (by fun_prop),
    map_mul_right_eq_self (ProbabilityTheory.haarOrthogonalMeasure (n + 1)) R]
  rw [ProbabilityTheory.haarOrthogonalMeasure_def, Measure.map_smul,
    TauCeti.map_orthogonalGroupLastColumn_orthogonalGroupMeasure n,
    TauCeti.orthogonalGroupMeasure_univ_succ n, TauCeti.Probability.uniformSphereMeasure_def,
    smul_smul]
  · congr 1
    have hS0 : (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere univ ≠ 0 := by
      rw [TauCeti.toSphere_volume_apply_univ]
      have : 0 < 2 * Real.pi ^ (((n + 1 : ℕ) : ℝ) / 2) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2) := by
        positivity
      simpa [finrank_euclideanSpace_fin] using (ENNReal.ofReal_pos.mpr this).ne'
    have hO0 : TauCeti.orthogonalGroupMeasure n univ ≠ 0 := by
      intro h0
      have hprob := (ProbabilityTheory.instIsProbabilityMeasureHaarOrthogonalMeasure n).measure_univ
      rw [ProbabilityTheory.haarOrthogonalMeasure_def, smul_apply, smul_eq_mul, h0,
        mul_zero] at hprob
      exact zero_ne_one hprob
    rw [ENNReal.mul_inv (Or.inl hS0) (Or.inl (measure_ne_top _ _)), mul_assoc,
      ENNReal.inv_mul_cancel hO0 (measure_ne_top _ _), mul_one]
  · exact (TauCeti.continuous_orthogonalGroupLastColumn n).aemeasurable

/-- Every coordinate `(Q · x)_j` of a Haar-rotated unit vector `x ∈ S^{d-1}` has density
`sphereCoordPDF d` (for `d ≥ 2`). -/
theorem map_coord_rotateUnitVec_haarOrthogonalMeasure {d : ℕ} (hd : 2 ≤ d)
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (j : Fin d) :
    (ProbabilityTheory.haarOrthogonalMeasure d).map (fun Q ↦ (rotateUnitVec Q x).1 j) =
      volume.withDensity (fun t ↦ ENNReal.ofReal (sphereCoordPDF d t)) := by
  have h1 : (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦ (rotateUnitVec Q x).1 j) =
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ u.1 j) ∘ (fun Q ↦ rotateUnitVec Q x) := rfl
  rw [h1, ← Measure.map_map (by fun_prop) (continuous_rotateUnitVec x).measurable,
    map_rotateUnitVec_haarOrthogonalMeasure (by omega) x, lemma_coordinate_distribution hd j]

end Papers.arxiv_2504_19874
