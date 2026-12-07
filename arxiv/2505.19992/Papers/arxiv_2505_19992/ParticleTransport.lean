module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Giacomo Dimarco, Federica
   Ferrarese, Lorenzo Pareschi, "Robust feedback control of collisional plasma dynamics in
   presence of uncertainties", arXiv:2505.19992 (v2), https://arxiv.org/abs/2505.19992. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2505_19992.VlasovBGKModel

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# PIC/DSMC Discrete Cell Moments, Jump Collisions, and Filbet–Jin Transport

Formalization of the particle discretization, Direct Simulation Monte Carlo (DSMC) relaxation
law, characteristic curves, and semi-implicit Filbet–Jin Lorentz transport scheme in Section 2.2
(`\label{sec:num_methods}`) of Albi, Dimarco, Ferrarese, and Pareschi (`arXiv:2505.19992v2`):

1. **PIC/DSMC empirical measures and cell moments**: full phase-space empirical measure
   `empiricalPhaseMeasure` (`\eqref{eq:PIC}`, `\eqref{eq:approx_density}`), discrete cell density,
   mean velocity, and temperature (`\eqref{eq:discr_moments}`), centered momentum cancellation,
   and empirical Dirac velocity measure equivalence `discrCellMoments_eq_integral`.
2. **Stochastic DSMC jump collision law**: jump update `dsmcCollisionVel`
   (`\eqref{eq:discr_collision_step}`) whose pushforward expectation matches the convex mixture
   of Dirac and local Maxwellian in `relaxationStep` (`\eqref{eq:collision_step}`).
3. **Characteristic curves and semi-implicit Filbet–Jin transport**: Lorentz characteristic ODEs
   `IsLorentzCharacteristic` (`\eqref{eq:char_curves}`) with kinetic-energy power identity,
   unique closed-form inversion of `\eqref{eq:filbet_scheme}` (determinant `1 + h^2 B^2 ≥ 1`),
   discrete kinetic-energy identity and non-increase for `E = 0`, and `O(h^2)` deviation from
   the modified explicit step.

## Main declarations

* `Papers.«arxiv-2505.19992».empiricalPhaseMeasure`,
  `Papers.«arxiv-2505.19992».integral_empiricalPhaseMeasure`,
  `Papers.«arxiv-2505.19992».discrCellDensity`,
  `Papers.«arxiv-2505.19992».discrCellMeanVelocity`,
  `Papers.«arxiv-2505.19992».discrCellTemperature`,
  `Papers.«arxiv-2505.19992».discrCell_centered_momentum_eq_zero`,
  `Papers.«arxiv-2505.19992».empiricalCellVelMeasure`,
  `Papers.«arxiv-2505.19992».discrCellMoments_eq_integral`
* `Papers.«arxiv-2505.19992».dsmcCollisionVel`,
  `Papers.«arxiv-2505.19992».dsmcCollisionVel_expectation_eq_relaxation`
* `Papers.«arxiv-2505.19992».IsLorentzCharacteristic`,
  `Papers.«arxiv-2505.19992».hasDerivAt_kineticEnergy_of_isLorentzCharacteristic`,
  `Papers.«arxiv-2505.19992».IsFilbetStep`, `Papers.«arxiv-2505.19992».filbetVel`,
  `Papers.«arxiv-2505.19992».filbetPos`,
  `Papers.«arxiv-2505.19992».isFilbetStep_iff`,
  `Papers.«arxiv-2505.19992».filbetVel_norm_sq_add_diff`,
  `Papers.«arxiv-2505.19992».filbetVel_norm_le_of_zero_field`,
  `Papers.«arxiv-2505.19992».filbetVel_sub_explicit_norm_le`

## Source correspondence

* `ADFP.tex` (`arXiv:2505.19992v2`):
  `\label{sec:num_methods}` (`\eqref{eq:PIC}`–`\eqref{eq:filbet_scheme}`).
-/

public section

namespace Papers.arxiv_2505_19992

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

local notation "Ed2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. PIC/DSMC discrete moments and jump collision law -/

section PICMomentsAndDSMC

/-- Full phase-space PIC empirical measure `∑ m, ω_m • δ_{(x_m, v_m)}` on `Ed2 × Ed2`. -/
noncomputable def empiricalPhaseMeasure {N : ℕ} (ω : Fin N → ℝ) (x v : Fin N → Ed2) :
    Measure (Ed2 × Ed2) :=
  Measure.sum fun m : Fin N ↦ ENNReal.ofReal (ω m) • Measure.dirac (x m, v m)

lemma empiricalPhaseMeasure_def {N : ℕ} (ω : Fin N → ℝ) (x v : Fin N → Ed2) :
    empiricalPhaseMeasure ω x v =
      Measure.sum fun m : Fin N ↦ ENNReal.ofReal (ω m) • Measure.dirac (x m, v m) := by rfl

/-- Integration of any phase-space observable against `empiricalPhaseMeasure` recovers the
weighted particle sum `∑ m, ω_m * g (x_m, v_m)` for nonnegative weights `ω`. -/
theorem integral_empiricalPhaseMeasure {N : ℕ} {ω : Fin N → ℝ} (hω : ∀ m, 0 ≤ ω m)
    (x v : Fin N → Ed2) (g : Ed2 × Ed2 → ℝ) :
    ∫ p : Ed2 × Ed2, g p ∂(empiricalPhaseMeasure ω x v) =
      ∑ m : Fin N, ω m * g (x m, v m) := by
  have hint_m : ∀ m : Fin N,
      Integrable g (ENNReal.ofReal (ω m) • Measure.dirac (x m, v m)) :=
    fun _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint_sum : Integrable g (empiricalPhaseMeasure ω x v) :=
    integrable_sum_measure hint_m (hasSum_fintype _).summable
  rw [empiricalPhaseMeasure_def, integral_sum_measure hint_sum, tsum_fintype]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [integral_smul_measure, ENNReal.toReal_ofReal (hω m)]

/-- Local cell density `∑ m, if inCell m then ω m else 0`. -/
def discrCellDensity {N : ℕ} (ω : Fin N → ℝ) (inCell : Fin N → Bool) : ℝ :=
  ∑ m : Fin N, if inCell m then ω m else 0

lemma discrCellDensity_def {N : ℕ} (ω : Fin N → ℝ) (inCell : Fin N → Bool) :
    discrCellDensity ω inCell = ∑ m : Fin N, if inCell m then ω m else 0 := by rfl

/-- Local cell mean velocity `(discrCellDensity ω inCell)⁻¹ • ∑ m, if inCell m then ω m • v m`. -/
noncomputable def discrCellMeanVelocity {N : ℕ} (ω : Fin N → ℝ) (v : Fin N → Ed2)
    (inCell : Fin N → Bool) : Ed2 :=
  (discrCellDensity ω inCell)⁻¹ • ∑ m : Fin N, if inCell m then ω m • v m else 0

lemma discrCellMeanVelocity_def {N : ℕ} (ω : Fin N → ℝ) (v : Fin N → Ed2)
    (inCell : Fin N → Bool) :
    discrCellMeanVelocity ω v inCell =
      (discrCellDensity ω inCell)⁻¹ • ∑ m : Fin N, if inCell m then ω m • v m else 0 := by rfl

/-- Local cell kinetic temperature `(2 * ρ_cell)⁻¹ * ∑ m, ω_m * ‖v_m - U_cell‖^2` on cell
particles. -/
noncomputable def discrCellTemperature {N : ℕ} (ω : Fin N → ℝ) (v : Fin N → Ed2)
    (inCell : Fin N → Bool) : ℝ :=
  (2 * discrCellDensity ω inCell)⁻¹ *
    ∑ m : Fin N, if inCell m then ω m * ‖v m - discrCellMeanVelocity ω v inCell‖ ^ 2 else 0

lemma discrCellTemperature_def {N : ℕ} (ω : Fin N → ℝ) (v : Fin N → Ed2)
    (inCell : Fin N → Bool) :
    discrCellTemperature ω v inCell =
      (2 * discrCellDensity ω inCell)⁻¹ *
        ∑ m : Fin N, if inCell m then ω m * ‖v m - discrCellMeanVelocity ω v inCell‖ ^ 2
          else 0 := by rfl

lemma discrCellDensity_nonneg {N : ℕ} {ω : Fin N → ℝ} (hω : ∀ m, 0 ≤ ω m)
    (inCell : Fin N → Bool) : 0 ≤ discrCellDensity ω inCell := by
  refine Finset.sum_nonneg fun m _ ↦ ?_
  split_ifs <;> [exact hω m; exact le_rfl]

lemma discrCellTemperature_nonneg {N : ℕ} {ω : Fin N → ℝ} (hω : ∀ m, 0 ≤ ω m)
    (v : Fin N → Ed2) (inCell : Fin N → Bool) : 0 ≤ discrCellTemperature ω v inCell := by
  rw [discrCellTemperature_def]
  refine mul_nonneg (inv_nonneg.mpr (mul_nonneg zero_le_two (discrCellDensity_nonneg hω inCell))) ?_
  refine Finset.sum_nonneg fun m _ ↦ ?_
  split_ifs <;> [exact mul_nonneg (hω m) (sq_nonneg _); exact le_rfl]

/-- Centered momentum cancellation in each spatial cell when `discrCellDensity ω inCell ≠ 0`. -/
theorem discrCell_centered_momentum_eq_zero {N : ℕ} {ω : Fin N → ℝ} (v : Fin N → Ed2)
    {inCell : Fin N → Bool} (hρ : discrCellDensity ω inCell ≠ 0) :
    ∑ m : Fin N, (if inCell m then ω m else 0) •
        (v m - discrCellMeanVelocity ω v inCell) = 0 := by
  have heq : (fun m : Fin N ↦ (if inCell m then ω m else 0) •
      (v m - discrCellMeanVelocity ω v inCell)) =
      fun m : Fin N ↦ (if inCell m then ω m • v m else 0) -
        (if inCell m then ω m else 0) • discrCellMeanVelocity ω v inCell := by
    funext m
    split_ifs <;> simp [smul_sub]
  simp_rw [heq, Finset.sum_sub_distrib, ← Finset.sum_smul]
  change (∑ m : Fin N, if inCell m then ω m • v m else 0) -
      discrCellDensity ω inCell • discrCellMeanVelocity ω v inCell = 0
  rw [discrCellMeanVelocity_def, smul_inv_smul₀ hρ, sub_self]

/-- Empirical velocity measure inside a cell: `Measure.sum` of weighted Dirac masses on cell
particles. -/
noncomputable def empiricalCellVelMeasure {N : ℕ} (ω : Fin N → ℝ) (v : Fin N → Ed2)
    (inCell : Fin N → Bool) : Measure Ed2 :=
  Measure.sum fun m : Fin N ↦ if inCell m then ENNReal.ofReal (ω m) • Measure.dirac (v m) else 0

/-- Integration against `empiricalCellVelMeasure` recovers the weighted sum over particles inside
the cell. -/
theorem discrCellMoments_eq_integral {N : ℕ} {ω : Fin N → ℝ} (hω : ∀ m, 0 ≤ ω m)
    (v : Fin N → Ed2) (inCell : Fin N → Bool) (g : Ed2 → ℝ) :
    ∫ u : Ed2, g u ∂(empiricalCellVelMeasure ω v inCell) =
      ∑ m : Fin N, if inCell m then ω m * g (v m) else 0 := by
  have hint_m : ∀ m : Fin N,
      Integrable g (if inCell m then ENNReal.ofReal (ω m) • Measure.dirac (v m) else 0) := by
    intro m
    split_ifs
    · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    · exact integrable_zero_measure
  have hint_sum : Integrable g (empiricalCellVelMeasure ω v inCell) :=
    integrable_sum_measure hint_m (hasSum_fintype _).summable
  rw [empiricalCellVelMeasure, integral_sum_measure hint_sum, tsum_fintype]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs <;> simp [integral_smul_measure, ENNReal.toReal_ofReal (hω m)]

/-- Stochastic DSMC jump collision update: keeps `v` when `η < pStay` (representing `exp (-ν * h)`),
and resamples `U + √T • ξ` otherwise. -/
noncomputable def dsmcCollisionVel (v U : Ed2) (T η : ℝ) (ξ : Ed2) (pStay : ℝ) : Ed2 :=
  if η < pStay then v else U + Real.sqrt T • ξ

lemma dsmcCollisionVel_def (v U : Ed2) (T η : ℝ) (ξ : Ed2) (pStay : ℝ) :
    dsmcCollisionVel v U T η ξ pStay = if η < pStay then v else U + Real.sqrt T • ξ := by rfl

private lemma volume_Icc_inter_Iio_real {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (volume (Set.Icc (0 : ℝ) 1 ∩ Set.Iio p)).toReal = p := by
  have heq : Set.Icc (0 : ℝ) 1 ∩ Set.Iio p = Set.Ico (0 : ℝ) p := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iio, Set.mem_Ico]
    constructor
    · rintro ⟨⟨ht0, _⟩, htp⟩; exact ⟨ht0, htp⟩
    · rintro ⟨ht0, htp⟩; exact ⟨⟨ht0, htp.le.trans hp1⟩, htp⟩
  rw [heq, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith), sub_zero]

private lemma ed2_scale_shift_eq (U : Ed2) (s x₀ x₁ : ℝ) :
    U + s • (WithLp.toLp 2 ![x₀, x₁] : Ed2) =
      WithLp.toLp 2 ![U 0 + s * x₀, U 1 + s * x₁] := by
  ext i
  fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma localMaxwellian_integral_eq_gaussianReal_prod (U : Ed2) {T : ℝ} (hT : 0 < T)
    {g : Ed2 → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ C, ∀ u, |g u| ≤ C) :
    ∫ p : ℝ × ℝ, g (U + Real.sqrt T • (WithLp.toLp 2 ![p.1, p.2] : Ed2))
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ w : Ed2, g w * localMaxwellian 1 U T w := by
  let vT : ℝ≥0 := ⟨T, hT.le⟩
  have hvT : vT ≠ 0 := fun h ↦ hT.ne' (congrArg Subtype.val h)
  have hvT_coe : (vT : ℝ) = T := rfl
  let Tmap : ℝ × ℝ → Ed2 := fun p ↦ U + Real.sqrt T • (WithLp.toLp 2 ![p.1, p.2] : Ed2)
  have hTmap_meas : Measurable Tmap := by
    have htoLp : Continuous (fun p : ℝ × ℝ ↦ (WithLp.toLp 2 ![p.1, p.2] : Ed2)) := by
      refine Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)) ?_
      rw [continuous_pi_iff]
      intro i
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
    exact (continuous_const.add ((continuous_const (y := Real.sqrt T)).smul htoLp)).measurable
  have hphi_int : Integrable (fun p : ℝ × ℝ ↦ g (Tmap p))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    obtain ⟨C, hC⟩ := hg_bdd
    refine Integrable.of_bound (hg_meas.comp hTmap_meas).aestronglyMeasurable C
      (ae_of_all _ fun p ↦ ?_)
    simpa [Real.norm_eq_abs] using hC (Tmap p)
  have hTmap_prod :
      ∫ p : ℝ × ℝ, g (Tmap p) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
        ∫ x : ℝ, (∫ y : ℝ, g (WithLp.toLp 2 ![U 0 + Real.sqrt T * x, U 1 + Real.sqrt T * y])
          ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1) := by
    rw [integral_prod _ hphi_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp [Tmap, ed2_scale_shift_eq]
  have hmap_law : ∀ u : ℝ,
      (gaussianReal 0 1).map (fun t : ℝ ↦ u + Real.sqrt T * t) = gaussianReal u vT := by
    intro u
    have h1 := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (Real.sqrt T)
    have h2 := gaussianReal_map_const_add (μ := (Real.sqrt T * 0 : ℝ))
      (v := NNReal.mk (Real.sqrt T ^ 2) (sq_nonneg _) * 1) u
    have hfun : (fun t : ℝ ↦ u + Real.sqrt T * t) =
        (fun z ↦ u + z) ∘ (fun t ↦ Real.sqrt T * t) := rfl
    rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop), h1, h2]
    simp only [mul_zero, zero_add, mul_one]
    congr 1
    apply Subtype.ext
    simpa [vT] using Real.sq_sqrt hT.le
  have hlaw_outer :
      ∫ x : ℝ, (∫ y : ℝ, g (WithLp.toLp 2 ![U 0 + Real.sqrt T * x, U 1 + Real.sqrt T * y])
          ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1) =
        ∫ x : ℝ, (∫ y : ℝ, g (WithLp.toLp 2 ![x, y]) ∂(gaussianReal (U 1) vT))
          ∂(gaussianReal (U 0) vT) := by
    have hinner : ∀ x : ℝ,
        (∫ y : ℝ, g (WithLp.toLp 2 ![U 0 + Real.sqrt T * x, U 1 + Real.sqrt T * y])
          ∂(gaussianReal 0 1)) =
          ∫ y : ℝ, g (WithLp.toLp 2 ![U 0 + Real.sqrt T * x, y]) ∂(gaussianReal (U 1) vT) := by
      intro x
      rw [← hmap_law (U 1), integral_map (by fun_prop)]
      have hm2 : Measurable (fun y : ℝ ↦ (WithLp.toLp 2 ![U 0 + Real.sqrt T * x, y] : Ed2)) := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp ?_
        rw [measurable_pi_iff]
        intro i
        fin_cases i <;> [exact measurable_const; exact measurable_id]
      exact (hg_meas.comp hm2).aemeasurable.aestronglyMeasurable
    simp_rw [hinner]
    rw [← hmap_law (U 0), integral_map (by fun_prop)]
    have hmprod : Measurable (fun p : ℝ × ℝ ↦ g (WithLp.toLp 2 ![p.1, p.2])) := by
      refine hg_meas.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp ?_)
      rw [measurable_pi_iff]
      intro i
      fin_cases i <;> [exact measurable_fst; exact measurable_snd]
    exact hmprod.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hprod_to_ed2 :
      ∫ x : ℝ, (∫ y : ℝ, g (WithLp.toLp 2 ![x, y]) ∂(gaussianReal (U 1) vT))
          ∂(gaussianReal (U 0) vT) =
        ∫ w : Ed2, g w * localMaxwellian 1 U T w := by
    have hpdf_eq : ∀ x y : ℝ,
        localMaxwellian 1 U T (WithLp.toLp 2 ![x, y]) =
          gaussianPDFReal (U 0) vT x * gaussianPDFReal (U 1) vT y := by
      intro x y
      rw [localMaxwellian_apply]
      have hnorm : ‖(WithLp.toLp 2 ![x, y] : Ed2) - U‖ ^ 2 = (x - U 0) ^ 2 + (y - U 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hnorm]
      have hsqrt : √(2 * Real.pi * T) ^ 2 = 2 * Real.pi * T := Real.sq_sqrt (by positivity)
      have hexp :
          Real.exp (-((x - U 0) ^ 2 + (y - U 1) ^ 2) / (2 * T)) =
            Real.exp (-(x - U 0) ^ 2 / (2 * T)) * Real.exp (-(y - U 1) ^ 2 / (2 * T)) := by
        rw [← Real.exp_add]
        congr 1; ring
      have hpiT : 2 * Real.pi * T ≠ 0 := by positivity
      have hsq : √(2 * Real.pi * T) ≠ 0 := by positivity
      rw [hexp, gaussianPDFReal_def, gaussianPDFReal_def, hvT_coe]
      field_simp [hpiT, hsq]
      rw [hsqrt]
    let e : Ed2 ≃ᵐ ℝ × ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
    have hmp : MeasurePreserving e volume volume :=
      (volume_preserving_finTwoArrow ℝ).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
    have he_symm : ∀ p : ℝ × ℝ, e.symm p = (WithLp.toLp 2 ![p.1, p.2] : Ed2) := fun p ↦ by
      ext i; fin_cases i <;> simp [e]
    rw [← hmp.symm.integral_comp' (fun w : Ed2 ↦ g w * localMaxwellian 1 U T w)]
    simp_rw [he_symm]
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦
        g (WithLp.toLp 2 ![p.1, p.2]) * (gaussianPDFReal (U 0) vT p.1 *
          gaussianPDFReal (U 1) vT p.2)) (volume.prod volume) := by
      obtain ⟨C, hC⟩ := hg_bdd
      have hbound : Integrable (fun p : ℝ × ℝ ↦
          C * (gaussianPDFReal (U 0) vT p.1 * gaussianPDFReal (U 1) vT p.2)) :=
        ((integrable_gaussianPDFReal (U 0) vT).mul_prod
          (integrable_gaussianPDFReal (U 1) vT)).const_mul C
      refine hbound.mono' ?_ (ae_of_all _ fun p ↦ ?_)
      · have hm_g : Measurable (fun p : ℝ × ℝ ↦ g (WithLp.toLp 2 ![p.1, p.2])) := by
          refine hg_meas.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp ?_)
          rw [measurable_pi_iff]
          intro i; fin_cases i <;> [exact measurable_fst; exact measurable_snd]
        exact (hm_g.mul ((measurable_gaussianPDFReal _ _).comp measurable_fst |>.mul
          ((measurable_gaussianPDFReal _ _).comp measurable_snd))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
          (gaussianPDFReal_nonneg _ _ _))]
        exact mul_le_mul_of_nonneg_right (hC _) (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
          (gaussianPDFReal_nonneg _ _ _))
    have hstep1 :
        ∫ x : ℝ, (∫ y : ℝ, g (WithLp.toLp 2 ![x, y]) ∂(gaussianReal (U 1) vT))
            ∂(gaussianReal (U 0) vT) =
          ∫ x : ℝ, gaussianPDFReal (U 0) vT x *
            (∫ y : ℝ, g (WithLp.toLp 2 ![x, y]) * gaussianPDFReal (U 1) vT y) := by
      rw [integral_gaussianReal_eq_integral_smul hvT]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [integral_gaussianReal_eq_integral_smul hvT, smul_eq_mul]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [smul_eq_mul, mul_comm]
    have hstep2 :
        (∫ x : ℝ, gaussianPDFReal (U 0) vT x *
            (∫ y : ℝ, g (WithLp.toLp 2 ![x, y]) * gaussianPDFReal (U 1) vT y)) =
          ∫ x : ℝ, ∫ y : ℝ, g (WithLp.toLp 2 ![x, y]) *
            (gaussianPDFReal (U 0) vT x * gaussianPDFReal (U 1) vT y) := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      ring
    have hstep3 :
        (∫ x : ℝ, ∫ y : ℝ, g (WithLp.toLp 2 ![x, y]) *
            (gaussianPDFReal (U 0) vT x * gaussianPDFReal (U 1) vT y)) =
          ∫ p : ℝ × ℝ, g (WithLp.toLp 2 ![p.1, p.2]) *
            (gaussianPDFReal (U 0) vT p.1 * gaussianPDFReal (U 1) vT p.2) := by
      rw [Measure.volume_eq_prod, integral_prod _ hprod_int]
    have hstep4 :
        (∫ p : ℝ × ℝ, g (WithLp.toLp 2 ![p.1, p.2]) *
            (gaussianPDFReal (U 0) vT p.1 * gaussianPDFReal (U 1) vT p.2)) =
          ∫ p : ℝ × ℝ, g (WithLp.toLp 2 ![p.1, p.2]) *
            localMaxwellian 1 U T (WithLp.toLp 2 ![p.1, p.2]) := by
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      dsimp only
      rw [hpdf_eq p.1 p.2]
    exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))
  exact hTmap_prod.trans (hlaw_outer.trans hprod_to_ed2)

/-- **Probabilistic consistency of DSMC jump collisions with `relaxationStep`**: if `η` is uniform
on `[0, 1]`, `ξ₀, ξ₁` are independent standard normals `𝒩(0, 1)` independent of `η`, and
`0 ≤ pStay ≤ 1`, then for every bounded measurable observable `g : Ed2 → ℝ`,
`𝔼[g(dsmcCollisionVel v U T η (ξ₀, ξ₁) pStay)] =`
`pStay * g v + (1 - pStay) * ∫ u, g u * M[1, U, T](u)`
(matching `relaxationStep` at `pStay = exp (-ν * h)`). -/
theorem dsmcCollisionVel_expectation_eq_relaxation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η ξ₀ ξ₁ : Ω → ℝ}
    (hη : pdf.IsUniform η (Set.Icc (0 : ℝ) 1) P)
    (hξ₀ : HasLaw ξ₀ (gaussianReal 0 1) P) (hξ₁ : HasLaw ξ₁ (gaussianReal 0 1) P)
    (hξ_indep : ξ₀ ⟂ᵢ[P] ξ₁) (hηξ_indep : η ⟂ᵢ[P] (fun ω ↦ (ξ₀ ω, ξ₁ ω)))
    {v U : Ed2} {T pStay : ℝ} (hT : 0 < T) (hp0 : 0 ≤ pStay) (hp1 : pStay ≤ 1)
    {g : Ed2 → ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ C, ∀ u, |g u| ≤ C) :
    ∫ ω, g (dsmcCollisionVel v U T (η ω) (WithLp.toLp 2 ![ξ₀ ω, ξ₁ ω]) pStay) ∂P =
      pStay * g v + (1 - pStay) * ∫ u : Ed2, g u * localMaxwellian 1 U T u := by
  let μ_η : Measure ℝ := ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 1)
  let μ_ξ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hlaw_η : HasLaw η μ_η P := hη
  have hlaw_ξ : HasLaw (fun ω ↦ (ξ₀ ω, ξ₁ ω)) μ_ξ P := hξ_indep.hasLaw_prod hξ₀ hξ₁
  have hlaw_pair : HasLaw (fun ω ↦ (η ω, (ξ₀ ω, ξ₁ ω))) (μ_η.prod μ_ξ) P :=
    hηξ_indep.hasLaw_prod hlaw_η hlaw_ξ
  let φ : ℝ × (ℝ × ℝ) → ℝ := fun q ↦
    g (dsmcCollisionVel v U T q.1 (WithLp.toLp 2 ![q.2.1, q.2.2]) pStay)
  have hφ_meas : Measurable φ := by
    have htoLp : Continuous (fun p : ℝ × ℝ ↦ (WithLp.toLp 2 ![p.1, p.2] : Ed2)) := by
      refine Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)) ?_
      rw [continuous_pi_iff]; intro i; fin_cases i <;> [exact continuous_fst; exact continuous_snd]
    have hconst_smul : Measurable (fun q : ℝ × (ℝ × ℝ) ↦
        Real.sqrt T • (WithLp.toLp 2 ![q.2.1, q.2.2] : Ed2)) :=
      ((continuous_const (y := Real.sqrt T)).smul (htoLp.comp continuous_snd)).measurable
    have hif : Measurable (fun q : ℝ × (ℝ × ℝ) ↦
        dsmcCollisionVel v U T q.1 (WithLp.toLp 2 ![q.2.1, q.2.2]) pStay) := by
      simp only [dsmcCollisionVel_def]
      exact Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const
        (measurable_const.add hconst_smul)
    exact hg_meas.comp hif
  have hprob1 : IsProbabilityMeasure μ_η :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by simp) (by simp)
  have hprob2 : IsProbabilityMeasure μ_ξ := inferInstance
  have hφ_int : Integrable φ (μ_η.prod μ_ξ) := by
    obtain ⟨C, hC⟩ := hg_bdd
    refine Integrable.of_bound hφ_meas.aestronglyMeasurable C (ae_of_all _ fun q ↦ ?_)
    simpa [Real.norm_eq_abs] using hC _
  rw [show (fun ω ↦ g (dsmcCollisionVel v U T (η ω) (WithLp.toLp 2 ![ξ₀ ω, ξ₁ ω]) pStay)) =
      φ ∘ (fun ω ↦ (η ω, (ξ₀ ω, ξ₁ ω))) from rfl,
    hlaw_pair.integral_comp hφ_meas.aestronglyMeasurable, integral_prod _ hφ_int]
  set M_int : ℝ := ∫ p : ℝ × ℝ, g (U + Real.sqrt T • (WithLp.toLp 2 ![p.1, p.2] : Ed2)) ∂μ_ξ
  have hinner : ∀ t : ℝ, (∫ p : ℝ × ℝ, φ (t, p) ∂μ_ξ) =
      if t < pStay then g v else M_int := by
    intro t
    by_cases ht : t < pStay
    · simp only [φ, dsmcCollisionVel_def, ht, ↓reduceIte, integral_const, probReal_univ, one_smul]
    · simp only [φ, dsmcCollisionVel_def, ht, ↓reduceIte, M_int]
  simp_rw [hinner]
  have hsplit : (fun t : ℝ ↦ if t < pStay then g v else M_int) =
      fun t ↦ (Set.Iio pStay).indicator (fun _ ↦ g v) t +
        (Set.Ici pStay).indicator (fun _ ↦ M_int) t := by
    funext t
    by_cases ht : t < pStay
    · simp [ht, Set.indicator_of_mem, Set.indicator_of_notMem, not_le.mpr ht]
    · simp [ht, Set.indicator_of_mem, Set.indicator_of_notMem, not_lt.mp ht]
  rw [hsplit,
    integral_add (IntegrableOn.integrable_indicator (integrable_const _) measurableSet_Iio)
      (IntegrableOn.integrable_indicator (integrable_const _) measurableSet_Ici),
    integral_indicator measurableSet_Iio, integral_indicator measurableSet_Ici,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  have hvol : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  have hmeas_lt : μ_η.real (Set.Iio pStay) = pStay := by
    rw [Measure.real, ProbabilityTheory.cond_apply measurableSet_Icc, hvol, inv_one, one_mul]
    exact volume_Icc_inter_Iio_real hp0 hp1
  have hmeas_ge : μ_η.real (Set.Ici pStay) = 1 - pStay := by
    have hcomp : Set.Ici pStay = (Set.Iio pStay)ᶜ := by ext t; simp
    rw [hcomp, measureReal_compl measurableSet_Iio, probReal_univ, hmeas_lt]
  rw [hmeas_lt, hmeas_ge, ← localMaxwellian_integral_eq_gaussianReal_prod U hT hg_meas hg_bdd]

end PICMomentsAndDSMC

/-! ### 2. Characteristic curves and semi-implicit Filbet–Jin transport -/

section FilbetTransport

/-- Continuous-time Lorentz characteristic trajectory `(x(t), v(t))`:
`dx/dt = v(t)` and `dv/dt = E(t, x(t)) + v(t) × (0, 0, B(t, x(t)))`. -/
def IsLorentzCharacteristic (E : ℝ → Ed2 → Ed2) (B : ℝ → Ed2 → ℝ) (x v : ℝ → Ed2) (t : ℝ) : Prop :=
  HasDerivAt x (v t) t ∧ HasDerivAt v (lorentzForce E B t (x t) (v t)) t

lemma isLorentzCharacteristic_def (E : ℝ → Ed2 → Ed2) (B : ℝ → Ed2 → ℝ)
    (x v : ℝ → Ed2) (t : ℝ) :
    IsLorentzCharacteristic E B x v t =
      (HasDerivAt x (v t) t ∧ HasDerivAt v (lorentzForce E B t (x t) (v t)) t) := by rfl

/-- **Kinetic-energy power identity along Lorentz characteristics**: along any characteristic
`(x, v)`, `(d/dt)((1 / 2) * ‖v(t)‖^2) = ⟪v(t), E(t, x(t))⟫`, independent of the magnetic field
`B(t, x(t))` (hence `0` whenever `E = 0`). -/
theorem hasDerivAt_kineticEnergy_of_isLorentzCharacteristic
    {E : ℝ → Ed2 → Ed2} {B : ℝ → Ed2 → ℝ} {x v : ℝ → Ed2} {t : ℝ}
    (hc : IsLorentzCharacteristic E B x v t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖v s‖ ^ 2) (inner ℝ (v t) (E t (x t))) t := by
  have hinn : HasDerivAt (fun s ↦ inner ℝ (v s) (v s))
      (inner ℝ (v t) (lorentzForce E B t (x t) (v t)) +
        inner ℝ (lorentzForce E B t (x t) (v t)) (v t)) t :=
    hc.2.inner ℝ hc.2
  have hfun : (fun s ↦ (1 / 2 : ℝ) * ‖v s‖ ^ 2) = fun s ↦ (1 / 2 : ℝ) * inner ℝ (v s) (v s) := by
    funext s
    rw [real_inner_self_eq_norm_sq]
  rw [hfun]
  convert hinn.const_mul (1 / 2 : ℝ) using 1
  have hcomm : inner ℝ (lorentzForce E B t (x t) (v t)) (v t) =
      inner ℝ (v t) (lorentzForce E B t (x t) (v t)) := real_inner_comm _ _
  rw [hcomm, lorentzForce_apply, inner_add_right, orthogonalCrossB_inner_self, add_zero]
  ring

/-- Semi-implicit Filbet–Jin transport step:
`vNew = vStar + h • (vNew × B + E)` and `xNew = xOld + h • vNew`. -/
def IsFilbetStep (h B : ℝ) (E vStar xOld xNew vNew : Ed2) : Prop :=
  vNew = vStar + h • (orthogonalCrossB vNew B + E) ∧ xNew = xOld + h • vNew

lemma isFilbetStep_def (h B : ℝ) (E vStar xOld xNew vNew : Ed2) :
    IsFilbetStep h B E vStar xOld xNew vNew =
      (vNew = vStar + h • (orthogonalCrossB vNew B + E) ∧ xNew = xOld + h • vNew) := by rfl

/-- Closed-form inverse of the semi-implicit Filbet velocity equation with determinant
`1 + h^2 B^2 ≥ 1`. -/
noncomputable def filbetVel (h B : ℝ) (E vStar : Ed2) : Ed2 :=
  let a := vStar + h • E
  let denom := 1 + h ^ 2 * B ^ 2
  WithLp.toLp 2 ![(a 0 + h * B * a 1) / denom, (a 1 - h * B * a 0) / denom]

lemma filbetVel_def (h B : ℝ) (E vStar : Ed2) :
    filbetVel h B E vStar =
      let a := vStar + h • E
      let denom := 1 + h ^ 2 * B ^ 2
      WithLp.toLp 2 ![(a 0 + h * B * a 1) / denom, (a 1 - h * B * a 0) / denom] := by rfl

/-- Updated particle position from the semi-implicit Filbet step. -/
noncomputable def filbetPos (h B : ℝ) (E vStar xOld : Ed2) : Ed2 :=
  xOld + h • filbetVel h B E vStar

lemma filbetPos_def (h B : ℝ) (E vStar xOld : Ed2) :
    filbetPos h B E vStar xOld = xOld + h • filbetVel h B E vStar := by rfl

@[simp, grind =]
lemma filbetVel_zero_comp (h B : ℝ) (E vStar : Ed2) :
    filbetVel h B E vStar 0 =
      ((vStar 0 + h * E 0) + h * B * (vStar 1 + h * E 1)) / (1 + h ^ 2 * B ^ 2) := by
  simp [filbetVel_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

@[simp, grind =]
lemma filbetVel_one_comp (h B : ℝ) (E vStar : Ed2) :
    filbetVel h B E vStar 1 =
      ((vStar 1 + h * E 1) - h * B * (vStar 0 + h * E 0)) / (1 + h ^ 2 * B ^ 2) := by
  simp [filbetVel_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- Existence and uniqueness of the semi-implicit Filbet update: for any `h, B : ℝ`,
`IsFilbetStep h B E vStar xOld xNew vNew` holds iff
`vNew = filbetVel h B E vStar ∧ xNew = filbetPos h B E vStar xOld`. -/
theorem isFilbetStep_iff (h B : ℝ) (E vStar xOld xNew vNew : Ed2) :
    IsFilbetStep h B E vStar xOld xNew vNew ↔
      vNew = filbetVel h B E vStar ∧ xNew = filbetPos h B E vStar xOld := by
  have hden : 1 + h ^ 2 * B ^ 2 ≠ 0 := by positivity
  constructor
  · rintro ⟨hv, hx⟩
    have hv0 : vNew 0 = vStar 0 + h * (B * vNew 1 + E 0) := by
      have h0 := congrArg (fun u : Ed2 ↦ u 0) hv
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, orthogonalCrossB_zero_comp] at h0
      linarith
    have hv1 : vNew 1 = vStar 1 + h * (-B * vNew 0 + E 1) := by
      have h1 := congrArg (fun u : Ed2 ↦ u 1) hv
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, orthogonalCrossB_one_comp] at h1
      linarith
    have hv_eq : vNew = filbetVel h B E vStar := by
      ext i
      fin_cases i
      · change vNew 0 = filbetVel h B E vStar 0
        rw [filbetVel_zero_comp, eq_div_iff hden]
        linear_combination (1 : ℝ) * hv0 + (h * B) * hv1
      · change vNew 1 = filbetVel h B E vStar 1
        rw [filbetVel_one_comp, eq_div_iff hden]
        linear_combination (1 : ℝ) * hv1 - (h * B) * hv0
    exact ⟨hv_eq, by rw [hx, hv_eq, filbetPos_def]⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, filbetPos_def h B E vStar xOld⟩
    ext i
    fin_cases i
    · change filbetVel h B E vStar 0 =
        (vStar + h • (orthogonalCrossB (filbetVel h B E vStar) B + E)) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, orthogonalCrossB_zero_comp,
        filbetVel_zero_comp, filbetVel_one_comp]
      field_simp [hden]; ring
    · change filbetVel h B E vStar 1 =
        (vStar + h • (orthogonalCrossB (filbetVel h B E vStar) B + E)) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, orthogonalCrossB_one_comp,
        filbetVel_zero_comp, filbetVel_one_comp]
      field_simp [hden]; ring

/-- Discrete kinetic-energy identity for the semi-implicit Filbet velocity update using zero
magnetic work (`orthogonalCrossB_inner_self`):
`‖vNew‖^2 + ‖vNew - (vStar + h • E)‖^2 = ‖vStar + h • E‖^2`. -/
theorem filbetVel_norm_sq_add_diff (h B : ℝ) (E vStar : Ed2) :
    ‖filbetVel h B E vStar‖ ^ 2 + ‖filbetVel h B E vStar - (vStar + h • E)‖ ^ 2 =
      ‖vStar + h • E‖ ^ 2 := by
  set vNew := filbetVel h B E vStar
  have hv : vNew = vStar + h • (orthogonalCrossB vNew B + E) :=
    ((isFilbetStep_iff h B E vStar 0 (filbetPos h B E vStar 0) vNew).mpr ⟨rfl, rfl⟩).1
  have hdiff : vNew - (vStar + h • E) = h • orthogonalCrossB vNew B := by
    calc vNew - (vStar + h • E)
        = (vStar + h • (orthogonalCrossB vNew B + E)) - (vStar + h • E) := by nth_rw 1 [hv]
      _ = h • orthogonalCrossB vNew B := by rw [smul_add]; abel
  have horth : inner ℝ vNew (vNew - (vStar + h • E)) = 0 := by
    rw [hdiff, real_inner_smul_right, orthogonalCrossB_inner_self, mul_zero]
  have hid : ‖vStar + h • E‖ ^ 2 =
      ‖vNew‖ ^ 2 - 2 * inner ℝ vNew (vNew - (vStar + h • E)) +
        ‖vNew - (vStar + h • E)‖ ^ 2 := by
    have heq : vStar + h • E = vNew - (vNew - (vStar + h • E)) := by abel
    nth_rw 1 [heq]
    exact norm_sub_sq_real vNew (vNew - (vStar + h • E))
  linarith

/-- Unconditional kinetic-energy non-increase when `E = 0`: `‖filbetVel h B 0 vStar‖ ≤ ‖vStar‖`.
-/
theorem filbetVel_norm_le_of_zero_field (h B : ℝ) (vStar : Ed2) :
    ‖filbetVel h B 0 vStar‖ ≤ ‖vStar‖ := by
  have hid := filbetVel_norm_sq_add_diff h B 0 vStar
  simp only [smul_zero, add_zero] at hid
  have hsq : ‖filbetVel h B 0 vStar‖ ^ 2 ≤ ‖vStar‖ ^ 2 := by
    linarith [sq_nonneg ‖filbetVel h B 0 vStar - vStar‖]
  nlinarith [norm_nonneg (filbetVel h B 0 vStar), norm_nonneg vStar]

/-- Order-`O(h^2)` discrepancy between the semi-implicit Filbet velocity and the modified
explicit velocity `vStar + h • (vStar × B + E)`. -/
theorem filbetVel_sub_explicit_norm_le (h B : ℝ) (E vStar : Ed2) :
    ‖filbetVel h B E vStar - (vStar + h • (orthogonalCrossB vStar B + E))‖ ≤
      h ^ 2 * |B| * ‖orthogonalCrossB vStar B + E‖ := by
  let vExpl : Ed2 := vStar + h • (orthogonalCrossB vStar B + E)
  have hden : 1 + h ^ 2 * B ^ 2 ≠ 0 := by positivity
  have hden_ge : 1 ≤ 1 + h ^ 2 * B ^ 2 := by nlinarith [sq_nonneg (h * B)]
  have h0_eq : (filbetVel h B E vStar - vExpl) 0 =
      h ^ 2 * B * (-(B * vStar 0) + E 1 - h * B * (B * vStar 1 + E 0)) /
        (1 + h ^ 2 * B ^ 2) := by
    simp only [vExpl, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      filbetVel_zero_comp, orthogonalCrossB_zero_comp]
    field_simp [hden]; ring
  have h1_eq : (filbetVel h B E vStar - vExpl) 1 =
      -(h ^ 2 * B * ((B * vStar 1 + E 0) + h * B * (-(B * vStar 0) + E 1))) /
        (1 + h ^ 2 * B ^ 2) := by
    simp only [vExpl, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      filbetVel_one_comp, orthogonalCrossB_one_comp]
    field_simp [hden]; ring
  set F₀ : ℝ := (orthogonalCrossB vStar B + E) 0
  set F₁ : ℝ := (orthogonalCrossB vStar B + E) 1
  have hF₀ : F₀ = B * vStar 1 + E 0 := by simp [F₀]
  have hF₁ : F₁ = -(B * vStar 0) + E 1 := by simp [F₁]
  have hnorm_sq : ‖filbetVel h B E vStar - vExpl‖ ^ 2 =
      (h ^ 2 * |B|) ^ 2 * (F₀ ^ 2 + F₁ ^ 2) / (1 + h ^ 2 * B ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, h0_eq, h1_eq, ← hF₀, ← hF₁]
    have hden_sq : (1 + h ^ 2 * B ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hden
    field_simp [hden, hden_sq]
    rw [sq_abs]
    ring
  have hF_sq : F₀ ^ 2 + F₁ ^ 2 = ‖orthogonalCrossB vStar B + E‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs, F₀, F₁]
  have hle_sq : ‖filbetVel h B E vStar - vExpl‖ ^ 2 ≤
      (h ^ 2 * |B| * ‖orthogonalCrossB vStar B + E‖) ^ 2 := by
    rw [hnorm_sq, hF_sq]
    have hnum_nonneg : 0 ≤ (h ^ 2 * |B|) ^ 2 * ‖orthogonalCrossB vStar B + E‖ ^ 2 := by positivity
    calc (h ^ 2 * |B|) ^ 2 * ‖orthogonalCrossB vStar B + E‖ ^ 2 / (1 + h ^ 2 * B ^ 2)
        ≤ (h ^ 2 * |B|) ^ 2 * ‖orthogonalCrossB vStar B + E‖ ^ 2 / 1 :=
          div_le_div_of_nonneg_left hnum_nonneg zero_lt_one hden_ge
      _ = (h ^ 2 * |B| * ‖orthogonalCrossB vStar B + E‖) ^ 2 := by rw [div_one]; ring
  have hrhs_nonneg : 0 ≤ h ^ 2 * |B| * ‖orthogonalCrossB vStar B + E‖ := by positivity
  nlinarith [norm_nonneg (filbetVel h B E vStar - vExpl)]

end FilbetTransport

end Papers.arxiv_2505_19992
