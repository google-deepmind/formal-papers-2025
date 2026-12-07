module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Yserentant, "The regularity of
   electronic wave functions in Barron spaces", arXiv:2502.17950,
   https://arxiv.org/abs/2502.17950, DOI: https://doi.org/10.1051/m2an/2026015. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17950.BarronSpace

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Weighted Sobolev Spaces $\widehat{H}^s$ and Intersection Spaces $X_s$

This module formalizes the Fourier-side weighted $L^2$ Sobolev spaces $\widehat{H}^s(E)$
(eq. `(4.1)`) and the intersection Banach spaces $X_s(E) = \widehat{H}^1(E) \cap B_s(E)$
(eq. `(4.7)`), including completeness and density of Schwartz functions
(`paper.tex:829–885`), from Harry Yserentant, *The regularity of electronic wave functions in
Barron spaces* (`arXiv:2502.17950`, ESAIM: M2AN 60, 2026, 689–699).

## Main declarations

* `Papers.arxiv_2502_17950.WeightedL2`: the weighted $L^2$ Sobolev space $\widehat{H}^s(E)$
  (eq. `(4.1)`) with isometric identification `weightedL2EquivL2` and dense Schwartz embedding
  `schwartzToWeightedL2`.
* `Papers.arxiv_2502_17950.InterSpace`: the intersection Banach space
  $X_s(E) = \widehat{H}^1(E) \cap B_s(E)$ (eq. `(4.7)`) with norm
  $\|u\|_{2,1} + \|u\|_{1,s}$, completeness (`CompleteSpace`), and density of Schwartz functions
  (`denseRange_schwartzToInterSpace`).

## Source correspondence

* `paper.tex` (Section 4):
  * Eq. `(4.1)`: `WeightedL2`, `weightedL2_norm_sq_eq_integral`,
    `denseRange_schwartzToWeightedL2`.
  * Eq. `(4.7)` and Lemma 4.3 (`paper.tex:829–885`): `InterSpace`,
    `InterSpace.norm_def`, `instCompleteSpaceInterSpace`, `schwartzToInterSpace`,
    `denseRange_schwartzToInterSpace`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17950

open Filter MeasureTheory Module Real Set Topology
open scoped Convolution ENNReal FourierTransform InnerProductSpace Pointwise
  RealInnerProductSpace SchwartzMap

/-! ### Weighted $L^2$ Space $\widehat{H}^s(E)$ (Eq. `(4.1)`) -/

/-- The weighted $L^2$ space $\widehat{H}^s(E)$ of complex-valued measurable functions on `E`
with finite norm $(\int_E (1 + \|\omega\|^2)^s |u(\omega)|^2\,d\omega)^{1/2}$. -/
abbrev WeightedL2 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (s : ℝ) : Type _ :=
  Lp ℂ 2 (sobolevMeasure E s)

section WeightedL2API

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Membership in `L²(sobolevMeasure E s)` is equivalent to `volume`-a.e. strong measurability
together with `volume`-integrability of `ω ↦ sobolevWeight s ω * ‖f ω‖ ^ 2`. -/
theorem memLp_two_sobolevMeasure_iff {f : E → ℂ} {s : ℝ} :
    MemLp f 2 (sobolevMeasure E s) ↔
      AEStronglyMeasurable f volume ∧
        Integrable (fun ω ↦ sobolevWeight s ω * ‖f ω‖ ^ 2) volume := by
  constructor
  · intro hf
    have hm := aestronglyMeasurable_sobolevMeasure_iff.mp hf.aestronglyMeasurable
    have hsq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
    rw [sobolevMeasure_def, integrable_withDensity_iff
      (measurable_sobolevWeight s).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hsq
    refine ⟨hm, hsq.congr (Eventually.of_forall fun ω ↦ ?_)⟩
    dsimp only; rw [ENNReal.toReal_ofReal (sobolevWeight_nonneg s ω), mul_comm]
  · rintro ⟨hm, hint⟩
    rw [memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_sobolevMeasure_iff.mpr hm),
      sobolevMeasure_def, integrable_withDensity_iff
        (measurable_sobolevWeight s).ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hint.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (sobolevWeight_nonneg s ω), mul_comm]

private theorem lintegral_enorm_sq_sobolevMeasure {s : ℝ} {f : E → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    ∫⁻ ω : E, ‖f ω‖ₑ ^ (2 : ℝ) ∂sobolevMeasure E s =
      ∫⁻ ω : E, ENNReal.ofReal (sobolevWeight s ω * ‖f ω‖ ^ 2) ∂volume := by
  rw [sobolevMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
    (measurable_sobolevWeight s).ennreal_ofReal.aemeasurable (hf.eNorm.pow_const _)]
  refine lintegral_congr fun ω ↦ ?_
  dsimp only [Pi.mul_apply]
  rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_mul (sobolevWeight_nonneg s ω)]

/-- The squared norm on `WeightedL2 E s` equals `∫ ω, (1 + ‖ω‖^2)^s * ‖u ω‖^2`. -/
theorem weightedL2_norm_sq_eq_integral {s : ℝ} (u : WeightedL2 E s) :
    ‖u‖ ^ 2 = ∫ ω : E, (1 + ‖ω‖ ^ 2) ^ s * ‖(u : E → ℂ) ω‖ ^ 2 := by
  have hu : MemLp (u : E → ℂ) 2 (sobolevMeasure E s) := Lp.memLp u
  obtain ⟨hm, hint⟩ := memLp_two_sobolevMeasure_iff.mp hu
  rw [Lp.norm_def, eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hu.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofNat, lintegral_enorm_sq_sobolevMeasure hm,
    ← ENNReal.toReal_rpow, ← rpow_natCast _ 2, ← rpow_mul ENNReal.toReal_nonneg]
  have hexp : (1 / (2 : ℝ)) * (2 : ℕ) = 1 := by push_cast; ring
  rw [hexp, rpow_one, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun ω ↦ mul_nonneg (by positivity) (sq_nonneg _))
    (by simpa only [sobolevWeight_def] using hint.aestronglyMeasurable)]
  congr 1; refine lintegral_congr fun ω ↦ ?_; rw [sobolevWeight_def]

private theorem memLp_two_mul_barronWeight {s : ℝ} (u : WeightedL2 E s) :
    MemLp (fun ω : E ↦ (barronWeight s ω : ℂ) * (u : E → ℂ) ω) 2 volume := by
  obtain ⟨hm, hint⟩ := memLp_two_sobolevMeasure_iff.mp (Lp.memLp u)
  have hsm : AEStronglyMeasurable (fun ω : E ↦ (barronWeight s ω : ℂ) * (u : E → ℂ) ω) volume :=
    (Complex.continuous_ofReal.comp (continuous_barronWeight s)).aestronglyMeasurable.mul hm
  rw [memLp_two_iff_integrable_sq_norm hsm]
  refine hint.congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (barronWeight_nonneg s ω), mul_pow,
    barronWeight_sq]

private theorem memLp_two_mul_barronWeight_neg {s : ℝ} (v : Lp ℂ 2 (volume : Measure E)) :
    MemLp (fun ω : E ↦ (barronWeight (-s) ω : ℂ) * (v : E → ℂ) ω) 2 (sobolevMeasure E s) := by
  rw [memLp_two_sobolevMeasure_iff]
  refine ⟨(Complex.continuous_ofReal.comp
    (continuous_barronWeight (-s))).aestronglyMeasurable.mul (Lp.memLp v).aestronglyMeasurable, ?_⟩
  refine ((memLp_two_iff_integrable_sq_norm (Lp.memLp v).aestronglyMeasurable).mp
    (Lp.memLp v)).congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (barronWeight_nonneg (-s) ω), mul_pow,
    ← mul_assoc, ← barronWeight_sq, ← mul_pow, ← barronWeight_add, add_neg_cancel,
    barronWeight_zero, one_pow, one_mul]

end WeightedL2API

private theorem hasTemperateGrowth_barronWeight_complex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : ℝ) :
    Function.HasTemperateGrowth (fun ω : E ↦ (barronWeight s ω : ℂ)) := by
  have hr : Function.HasTemperateGrowth (barronWeight s : E → ℝ) := by
    rw [show (barronWeight s : E → ℝ) = fun ω ↦ (1 + ‖ω‖ ^ 2) ^ (s / 2) from
      funext (barronWeight_def s)]
    exact Function.hasTemperateGrowth_one_add_norm_sq_rpow E (s / 2)
  exact Complex.ofRealCLM.hasTemperateGrowth.comp hr

/-- Linear isometry equivalence `WeightedL2 E s ≃ₗᵢ[ℂ] Lp ℂ 2 volume` given by multiplication by
`barronWeight s`. -/
def weightedL2EquivL2 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (s : ℝ) :
    WeightedL2 E s ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E) where
  toFun u := (memLp_two_mul_barronWeight u).toLp _
  invFun v := (memLp_two_mul_barronWeight_neg (s := s) v).toLp _
  map_add' u₁ u₂ := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [(memLp_two_mul_barronWeight (u₁ + u₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_two_mul_barronWeight u₁).toLp _)
        ((memLp_two_mul_barronWeight u₂).toLp _),
      (memLp_two_mul_barronWeight u₁).coeFn_toLp,
      (memLp_two_mul_barronWeight u₂).coeFn_toLp,
      ae_sobolevMeasure_iff.mp (Lp.coeFn_add u₁ u₂)] with ω h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
  map_smul' c u := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [(memLp_two_mul_barronWeight (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_two_mul_barronWeight u).toLp _),
      (memLp_two_mul_barronWeight u).coeFn_toLp,
      ae_sobolevMeasure_iff.mp (Lp.coeFn_smul c u)] with ω h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  left_inv u := by
    refine Lp.ext_iff.mpr (ae_sobolevMeasure_iff.mpr ?_)
    filter_upwards [ae_sobolevMeasure_iff.mp
        (memLp_two_mul_barronWeight_neg (s := s)
          ((memLp_two_mul_barronWeight u).toLp _)).coeFn_toLp,
      (memLp_two_mul_barronWeight u).coeFn_toLp] with ω h1 h2
    rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul, ← barronWeight_add, neg_add_cancel,
      barronWeight_zero, Complex.ofReal_one, one_mul]
  right_inv v := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [(memLp_two_mul_barronWeight
        ((memLp_two_mul_barronWeight_neg (s := s) v).toLp _)).coeFn_toLp,
      ae_sobolevMeasure_iff.mp (memLp_two_mul_barronWeight_neg (s := s) v).coeFn_toLp] with ω h1 h2
    rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul, ← barronWeight_add, add_neg_cancel,
      barronWeight_zero, Complex.ofReal_one, one_mul]
  norm_map' u := by
    change ‖(memLp_two_mul_barronWeight u).toLp _‖ = ‖u‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), weightedL2_norm_sq_eq_integral]
    have hmem := memLp_two_mul_barronWeight u
    rw [Lp.norm_toLp, hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat, ← rpow_natCast _ 2,
      ← rpow_mul (integral_nonneg fun _ ↦ by positivity)]
    have hexp : (2 : ℝ)⁻¹ * (2 : ℕ) = 1 := by push_cast; ring
    rw [hexp, rpow_one]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [rpow_two, norm_mul, Complex.norm_real, Real.norm_of_nonneg (barronWeight_nonneg s ω),
      mul_pow, barronWeight_sq, sobolevWeight_def]

/-- Canonical linear isometry equivalence `WeightedL2 E 0 ≃ₗᵢ[ℂ] Lp ℂ 2 volume`. -/
def weightedL2ZeroEquiv (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    WeightedL2 E 0 ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E) :=
  weightedL2EquivL2 E 0

/-- Continuous linear embedding of Schwartz space `𝓢(E, ℂ)` into `WeightedL2 E s`. -/
def schwartzToWeightedL2 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (s : ℝ) :
    𝓢(E, ℂ) →L[ℂ] WeightedL2 E s :=
  (weightedL2EquivL2 E s).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((SchwartzMap.toLpCLM ℂ (E := E) ℂ 2 (volume : Measure E)).comp
      (SchwartzMap.smulLeftCLM ℂ (fun ω : E ↦ (barronWeight s ω : ℂ))))

section WeightedL2API

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Pointwise a.e. characterization of `weightedL2EquivL2 E s u`. -/
theorem weightedL2EquivL2_coeFn_ae {s : ℝ} (u : WeightedL2 E s) :
    (weightedL2EquivL2 E s u : E → ℂ) =ᵐ[volume]
      fun ω ↦ (barronWeight s ω : ℂ) * (u : E → ℂ) ω :=
  (memLp_two_mul_barronWeight u).coeFn_toLp

/-- Pointwise a.e. characterization of `(weightedL2EquivL2 E s).symm v`. -/
theorem weightedL2EquivL2_symm_coeFn_ae {s : ℝ} (v : Lp ℂ 2 (volume : Measure E)) :
    ((weightedL2EquivL2 E s).symm v : E → ℂ) =ᵐ[volume]
      fun ω ↦ (barronWeight (-s) ω : ℂ) * (v : E → ℂ) ω :=
  ae_sobolevMeasure_iff.mp (memLp_two_mul_barronWeight_neg (s := s) v).coeFn_toLp

/-- Pointwise a.e. equality `(weightedL2ZeroEquiv E u : E → ℂ) =ᵐ[volume] u`. -/
theorem weightedL2ZeroEquiv_coeFn_ae (u : WeightedL2 E 0) :
    (weightedL2ZeroEquiv E u : E → ℂ) =ᵐ[volume] (u : E → ℂ) := by
  rw [weightedL2ZeroEquiv]
  filter_upwards [weightedL2EquivL2_coeFn_ae u] with ω hω
  simpa using hω

/-- Pointwise a.e. equality `((weightedL2ZeroEquiv E).symm v : E → ℂ) =ᵐ[volume] v`. -/
theorem weightedL2ZeroEquiv_symm_coeFn_ae (v : Lp ℂ 2 (volume : Measure E)) :
    ((weightedL2ZeroEquiv E).symm v : E → ℂ) =ᵐ[volume] (v : E → ℂ) := by
  rw [weightedL2ZeroEquiv]
  filter_upwards [weightedL2EquivL2_symm_coeFn_ae (s := 0) v] with ω hω
  simpa using hω

private theorem sobolevMeasure_mono {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    sobolevMeasure E s₁ ≤ sobolevMeasure E s₂ := by
  rw [sobolevMeasure_def, sobolevMeasure_def]
  exact withDensity_mono (Eventually.of_forall fun ω ↦
    ENNReal.ofReal_le_ofReal (sobolevWeight_le_sobolevWeight h ω))

/-- Continuous contractive inclusion `WeightedL2 E s₂ →L[ℂ] WeightedL2 E s₁` for `s₁ ≤ s₂`. -/
def weightedL2Mono {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    WeightedL2 E s₂ →L[ℂ] WeightedL2 E s₁ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ((Lp.memLp u).mono_measure (sobolevMeasure_mono h)).toLp (u : E → ℂ)
      map_add' := fun u₁ u₂ ↦ by
        refine Lp.ext_iff.mpr (ae_sobolevMeasure_iff.mpr ?_)
        filter_upwards
          [ae_sobolevMeasure_iff.mp
              ((Lp.memLp (u₁ + u₂)).mono_measure (sobolevMeasure_mono h)).coeFn_toLp,
           ae_sobolevMeasure_iff.mp (Lp.coeFn_add
             (((Lp.memLp u₁).mono_measure (sobolevMeasure_mono h)).toLp (u₁ : E → ℂ))
             (((Lp.memLp u₂).mono_measure (sobolevMeasure_mono h)).toLp (u₂ : E → ℂ))),
           ae_sobolevMeasure_iff.mp ((Lp.memLp u₁).mono_measure (sobolevMeasure_mono h)).coeFn_toLp,
           ae_sobolevMeasure_iff.mp ((Lp.memLp u₂).mono_measure (sobolevMeasure_mono h)).coeFn_toLp,
           ae_sobolevMeasure_iff.mp (Lp.coeFn_add u₁ u₂)] with ω h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun c u ↦ by
        refine Lp.ext_iff.mpr (ae_sobolevMeasure_iff.mpr ?_)
        filter_upwards
          [ae_sobolevMeasure_iff.mp
              ((Lp.memLp (c • u)).mono_measure (sobolevMeasure_mono h)).coeFn_toLp,
           ae_sobolevMeasure_iff.mp (Lp.coeFn_smul c
             (((Lp.memLp u).mono_measure (sobolevMeasure_mono h)).toLp (u : E → ℂ))),
           ae_sobolevMeasure_iff.mp ((Lp.memLp u).mono_measure (sobolevMeasure_mono h)).coeFn_toLp,
           ae_sobolevMeasure_iff.mp (Lp.coeFn_smul c u)] with ω h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
    1 (fun u ↦ by
      change ‖((Lp.memLp u).mono_measure (sobolevMeasure_mono h)).toLp (u : E → ℂ)‖ ≤ 1 * ‖u‖
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.memLp u).eLpNorm_lt_top.ne
        (eLpNorm_mono_measure _ (sobolevMeasure_mono h)))

/-- `weightedL2Mono` acts as the identity almost everywhere. -/
theorem weightedL2Mono_coeFn_ae {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : WeightedL2 E s₂) :
    (weightedL2Mono h u : E → ℂ) =ᵐ[volume] (u : E → ℂ) :=
  ae_sobolevMeasure_iff.mp ((Lp.memLp u).mono_measure (sobolevMeasure_mono h)).coeFn_toLp

/-- `weightedL2Mono` is contractive: `‖weightedL2Mono h u‖ ≤ ‖u‖`. -/
theorem norm_weightedL2Mono_apply_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : WeightedL2 E s₂) :
    ‖weightedL2Mono h u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), weightedL2_norm_sq_eq_integral,
    weightedL2_norm_sq_eq_integral]
  have hrew : ∫ ω : E, (1 + ‖ω‖ ^ 2) ^ s₁ * ‖(weightedL2Mono h u : E → ℂ) ω‖ ^ 2 =
      ∫ ω : E, (1 + ‖ω‖ ^ 2) ^ s₁ * ‖(u : E → ℂ) ω‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [weightedL2Mono_coeFn_ae h u] with ω hω
    rw [hω]
  rw [hrew]
  refine integral_mono
    ((memLp_two_sobolevMeasure_iff.mp (Lp.memLp (weightedL2Mono h u))).2.congr
      ((weightedL2Mono_coeFn_ae h u).mono fun ω hω ↦ by
        dsimp only; rw [sobolevWeight_def, hω]))
    ((memLp_two_sobolevMeasure_iff.mp (Lp.memLp u)).2.congr
      (Eventually.of_forall fun ω ↦ by dsimp only; rw [sobolevWeight_def]))
    fun ω ↦ mul_le_mul_of_nonneg_right
      (by simpa only [sobolevWeight_def] using sobolevWeight_le_sobolevWeight h ω) (sq_nonneg _)

/-- Continuous contractive embedding `WeightedL2 E s →L[ℂ] Lp ℂ 2 volume` for `0 ≤ s`. -/
def weightedL2ToL2 {s : ℝ} (hs : 0 ≤ s) :
    WeightedL2 E s →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (weightedL2ZeroEquiv E).toContinuousLinearEquiv.toContinuousLinearMap.comp (weightedL2Mono hs)

/-- `weightedL2ToL2` is contractive: `‖weightedL2ToL2 hs u‖ ≤ ‖u‖`. -/
theorem norm_weightedL2ToL2_apply_le {s : ℝ} (hs : 0 ≤ s) (u : WeightedL2 E s) :
    ‖weightedL2ToL2 hs u‖ ≤ ‖u‖ := by
  change ‖weightedL2ZeroEquiv E (weightedL2Mono hs u)‖ ≤ ‖u‖
  rw [LinearIsometryEquiv.norm_map]
  exact norm_weightedL2Mono_apply_le hs u

/-- `weightedL2ToL2` acts as the identity almost everywhere. -/
theorem weightedL2ToL2_coeFn_ae {s : ℝ} (hs : 0 ≤ s) (u : WeightedL2 E s) :
    (weightedL2ToL2 hs u : E → ℂ) =ᵐ[volume] (u : E → ℂ) :=
  (weightedL2ZeroEquiv_coeFn_ae (weightedL2Mono hs u)).trans (weightedL2Mono_coeFn_ae hs u)

/-- Pointwise a.e. equality `(schwartzToWeightedL2 E s f : E → ℂ) =ᵐ[volume] f`. -/
theorem schwartzToWeightedL2_coeFn_ae {s : ℝ} (f : 𝓢(E, ℂ)) :
    (schwartzToWeightedL2 E s f : E → ℂ) =ᵐ[volume] f := by
  let g : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun ω : E ↦ (barronWeight s ω : ℂ)) f
  have hg : ∀ ω : E, g ω = (barronWeight s ω : ℂ) * f ω := fun ω ↦ by
    simpa [g, smul_eq_mul] using
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_barronWeight_complex (E := E) s) f ω
  filter_upwards [weightedL2EquivL2_symm_coeFn_ae (s := s) (g.toLp 2 volume),
    g.coeFn_toLp 2 volume] with ω h1 h2
  change ((weightedL2EquivL2 E s).symm (g.toLp 2 volume) : E → ℂ) ω = f ω
  rw [h1, h2, hg, ← mul_assoc, ← Complex.ofReal_mul, ← barronWeight_add, neg_add_cancel,
    barronWeight_zero, Complex.ofReal_one, one_mul]

/-- The squared `WeightedL2 E s` norm of a Schwartz function `f` equals
`∫ ω, (1 + ‖ω‖^2)^s * ‖f ω‖^2`. -/
theorem norm_schwartzToWeightedL2_sq {s : ℝ} (f : 𝓢(E, ℂ)) :
    ‖schwartzToWeightedL2 E s f‖ ^ 2 = ∫ ω : E, (1 + ‖ω‖ ^ 2) ^ s * ‖f ω‖ ^ 2 := by
  rw [weightedL2_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [schwartzToWeightedL2_coeFn_ae f] with ω hω
  rw [hω]

/-- Schwartz functions are dense in `WeightedL2 E s` for every `s : ℝ`. -/
theorem denseRange_schwartzToWeightedL2 (s : ℝ) :
    DenseRange (schwartzToWeightedL2 E s) := by
  let e : 𝓢(E, ℂ) → 𝓢(E, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun ω : E ↦ (barronWeight (-s) ω : ℂ))
  have hcomp : (schwartzToWeightedL2 E s) ∘ e =
      (weightedL2EquivL2 E s).symm ∘
        (SchwartzMap.toLpCLM ℂ (E := E) ℂ 2 (volume : Measure E)) := by
    funext f
    refine Lp.ext_iff.mpr (ae_sobolevMeasure_iff.mpr ?_)
    filter_upwards [schwartzToWeightedL2_coeFn_ae (E := E) (e f),
      weightedL2EquivL2_symm_coeFn_ae (E := E) (s := s) (f.toLp 2 volume),
      f.coeFn_toLp 2 volume] with ω h1 h2 h3
    dsimp only [Function.comp_apply, SchwartzMap.toLpCLM_apply] at h1 ⊢
    rw [h1, h2, h3]
    simpa [e, smul_eq_mul] using
      SchwartzMap.smulLeftCLM_apply_apply
        (hasTemperateGrowth_barronWeight_complex (E := E) (-s)) f ω
  have hd1 : DenseRange (SchwartzMap.toLpCLM ℂ (E := E) ℂ (2 : ℝ≥0∞) (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
  have hd2 : DenseRange ((weightedL2EquivL2 E s).symm ∘
      (SchwartzMap.toLpCLM ℂ (E := E) ℂ 2 (volume : Measure E))) :=
    (weightedL2EquivL2 E s).symm.surjective.denseRange.comp hd1
      (weightedL2EquivL2 E s).symm.continuous
  rw [← hcomp] at hd2
  exact hd2.mono (range_comp_subset_range e (schwartzToWeightedL2 E s))

end WeightedL2API

/-! ### Intersection Banach Space $X_s(E) = \widehat{H}^1(E) \cap B_s(E)$ (Eq. `(4.7)`) -/

/-- The intersection Banach space $X_s(E) = \widehat{H}^1(E) \cap B_s(E)$ equipped with the
sum norm `‖u‖ = ‖u.toH1‖ + ‖u.toBs‖`. -/
structure InterSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (s : ℝ) where
  /-- Component in $\widehat{H}^1(E) = \mathrm{WeightedL2}\,E\,1$. -/
  toH1 : WeightedL2 E 1
  /-- Component in $B_s(E) = \mathrm{WeightedL1}\,E\,s$. -/
  toBs : WeightedL1 E s
  /-- Compatibility: the two $L^p$ classes share the same underlying function a.e. -/
  ae_eq : (toH1 : E → ℂ) =ᵐ[volume] (toBs : E → ℂ)

section InterSpaceAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Extensionality for `InterSpace E s` via equality of `toH1`. -/
@[ext]
theorem InterSpace.ext {s : ℝ} {u v : InterSpace E s} (h : u.toH1 = v.toH1) : u = v := by
  cases u with | mk h1 b1 e1 =>
  cases v with | mk h2 b2 e2 =>
  dsimp only at h; subst h
  have hb : b1 = b2 := Lp.ext_iff.mpr (ae_barronMeasure_iff.mpr (e1.symm.trans e2))
  subst hb; rfl

/-- Equality in `InterSpace E s` is determined by equality of the `toH1` component. -/
theorem InterSpace.ext_toH1 {s : ℝ} {u v : InterSpace E s} (h : u.toH1 = v.toH1) : u = v :=
  InterSpace.ext h

/-- Extensionality for `InterSpace E s` via equality of `toBs`. -/
theorem InterSpace.ext_toBs {s : ℝ} {u v : InterSpace E s} (h : u.toBs = v.toBs) : u = v := by
  refine InterSpace.ext (Lp.ext_iff.mpr (ae_sobolevMeasure_iff.mpr ?_))
  exact u.ae_eq.trans ((congrArg (fun b : WeightedL1 E s ↦ (b : E → ℂ)) h) ▸ v.ae_eq.symm)

/-- Additive commutative group structure on `InterSpace E s`. -/
instance instAddCommGroupInterSpace {s : ℝ} : AddCommGroup (InterSpace E s) where
  zero := ⟨0, 0, by
    filter_upwards [ae_sobolevMeasure_iff.mp (Lp.coeFn_zero ℂ 2 (sobolevMeasure E 1)),
      ae_barronMeasure_iff.mp (Lp.coeFn_zero ℂ 1 (barronMeasure E s))] with ω h1 h2
    exact h1.trans h2.symm⟩
  add u v := ⟨u.toH1 + v.toH1, u.toBs + v.toBs, by
    filter_upwards [ae_sobolevMeasure_iff.mp (Lp.coeFn_add u.toH1 v.toH1),
      ae_barronMeasure_iff.mp (Lp.coeFn_add u.toBs v.toBs), u.ae_eq, v.ae_eq] with ω h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]⟩
  neg u := ⟨-u.toH1, -u.toBs, by
    filter_upwards [ae_sobolevMeasure_iff.mp (Lp.coeFn_neg u.toH1),
      ae_barronMeasure_iff.mp (Lp.coeFn_neg u.toBs), u.ae_eq] with ω h1 h2 h3
    rw [h1, h2, Pi.neg_apply, Pi.neg_apply, h3]⟩
  sub u v := ⟨u.toH1 - v.toH1, u.toBs - v.toBs, by
    filter_upwards [ae_sobolevMeasure_iff.mp (Lp.coeFn_sub u.toH1 v.toH1),
      ae_barronMeasure_iff.mp (Lp.coeFn_sub u.toBs v.toBs), u.ae_eq, v.ae_eq] with ω h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4]⟩
  nsmul n u := ⟨n • u.toH1, n • u.toBs, by
    rw [← Nat.cast_smul_eq_nsmul ℂ n u.toH1, ← Nat.cast_smul_eq_nsmul ℂ n u.toBs]
    filter_upwards [ae_sobolevMeasure_iff.mp (Lp.coeFn_smul (n : ℂ) u.toH1),
      ae_barronMeasure_iff.mp (Lp.coeFn_smul (n : ℂ) u.toBs), u.ae_eq] with ω h1 h2 h3
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3]⟩
  zsmul n u := ⟨n • u.toH1, n • u.toBs, by
    rw [← Int.cast_smul_eq_zsmul ℂ n u.toH1, ← Int.cast_smul_eq_zsmul ℂ n u.toBs]
    filter_upwards [ae_sobolevMeasure_iff.mp (Lp.coeFn_smul (n : ℂ) u.toH1),
      ae_barronMeasure_iff.mp (Lp.coeFn_smul (n : ℂ) u.toBs), u.ae_eq] with ω h1 h2 h3
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3]⟩
  nsmul_zero u := InterSpace.ext (zero_nsmul u.toH1)
  nsmul_succ n u := InterSpace.ext (succ_nsmul u.toH1 n)
  zsmul_zero' u := InterSpace.ext (zero_zsmul u.toH1)
  zsmul_succ' n u := InterSpace.ext (by
    change ((n.succ : ℤ) • u.toH1 : WeightedL2 E 1) = (n : ℤ) • u.toH1 + u.toH1
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n u := InterSpace.ext (by
    change (Int.negSucc n • u.toH1 : WeightedL2 E 1) = -(((n.succ : ℤ) • u.toH1 : WeightedL2 E 1))
    rw [negSucc_zsmul, Nat.cast_succ, ← natCast_zsmul, Nat.cast_succ])
  add_assoc u v w := InterSpace.ext (add_assoc u.toH1 v.toH1 w.toH1)
  zero_add u := InterSpace.ext (zero_add u.toH1)
  add_zero u := InterSpace.ext (add_zero u.toH1)
  add_comm u v := InterSpace.ext (add_comm u.toH1 v.toH1)
  neg_add_cancel u := InterSpace.ext (neg_add_cancel u.toH1)
  sub_eq_add_neg u v := InterSpace.ext (sub_eq_add_neg u.toH1 v.toH1)

/-- `toH1` of `0` in `InterSpace E s`. -/
@[simp]
theorem InterSpace.toH1_zero {s : ℝ} : (0 : InterSpace E s).toH1 = 0 := rfl

/-- `toBs` of `0` in `InterSpace E s`. -/
@[simp]
theorem InterSpace.toBs_zero {s : ℝ} : (0 : InterSpace E s).toBs = 0 := rfl

/-- `toH1` of `u + v` in `InterSpace E s`. -/
@[simp]
theorem InterSpace.toH1_add {s : ℝ} (u v : InterSpace E s) :
    (u + v).toH1 = u.toH1 + v.toH1 := rfl

/-- `toBs` of `u + v` in `InterSpace E s`. -/
@[simp]
theorem InterSpace.toBs_add {s : ℝ} (u v : InterSpace E s) :
    (u + v).toBs = u.toBs + v.toBs := rfl

/-- `toH1` of `-u` in `InterSpace E s`. -/
@[simp]
theorem InterSpace.toH1_neg {s : ℝ} (u : InterSpace E s) :
    (-u).toH1 = -u.toH1 := rfl

/-- `toBs` of `-u` in `InterSpace E s`. -/
@[simp]
theorem InterSpace.toBs_neg {s : ℝ} (u : InterSpace E s) :
    (-u).toBs = -u.toBs := rfl

/-- `toH1` of `u - v` in `InterSpace E s`. -/
@[simp]
theorem InterSpace.toH1_sub {s : ℝ} (u v : InterSpace E s) :
    (u - v).toH1 = u.toH1 - v.toH1 := rfl

/-- `toBs` of `u - v` in `InterSpace E s`. -/
@[simp]
theorem InterSpace.toBs_sub {s : ℝ} (u v : InterSpace E s) :
    (u - v).toBs = u.toBs - v.toBs := rfl

/-- Complex vector space structure on `InterSpace E s`. -/
instance instModuleInterSpace {s : ℝ} : Module ℂ (InterSpace E s) where
  smul c u := ⟨c • u.toH1, c • u.toBs, by
    filter_upwards [ae_sobolevMeasure_iff.mp (Lp.coeFn_smul c u.toH1),
      ae_barronMeasure_iff.mp (Lp.coeFn_smul c u.toBs), u.ae_eq] with ω h1 h2 h3
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3]⟩
  one_smul u := InterSpace.ext (one_smul ℂ u.toH1)
  mul_smul c₁ c₂ u := InterSpace.ext (mul_smul c₁ c₂ u.toH1)
  smul_zero c := InterSpace.ext (smul_zero c)
  smul_add c u v := InterSpace.ext (smul_add c u.toH1 v.toH1)
  add_smul c₁ c₂ u := InterSpace.ext (add_smul c₁ c₂ u.toH1)
  zero_smul u := InterSpace.ext (zero_smul ℂ u.toH1)

/-- `toH1` of `c • u` in `InterSpace E s`. -/
@[simp]
theorem InterSpace.toH1_smul {s : ℝ} (c : ℂ) (u : InterSpace E s) :
    (c • u).toH1 = c • u.toH1 := rfl

/-- `toBs` of `c • u` in `InterSpace E s`. -/
@[simp]
theorem InterSpace.toBs_smul {s : ℝ} (c : ℂ) (u : InterSpace E s) :
    (c • u).toBs = c • u.toBs := rfl

/-- Norm instance on `InterSpace E s` given by `‖u‖ = ‖u.toH1‖ + ‖u.toBs‖`. -/
instance instNormInterSpace {s : ℝ} : Norm (InterSpace E s) where
  norm u := ‖u.toH1‖ + ‖u.toBs‖

/-- Normed additive group structure on `InterSpace E s`. -/
instance instNormedAddCommGroupInterSpace {s : ℝ} :
    NormedAddCommGroup (InterSpace E s) :=
  NormedAddCommGroup.ofCore (𝕜 := ℂ)
    { norm_eq_zero_iff := fun u ↦ by
        change ‖u.toH1‖ + ‖u.toBs‖ = 0 ↔ u = 0
        constructor
        · intro h
          have h1 : ‖u.toH1‖ = 0 := by linarith [norm_nonneg u.toH1, norm_nonneg u.toBs]
          exact InterSpace.ext ((norm_eq_zero.mp h1).trans InterSpace.toH1_zero.symm)
        · rintro rfl
          rw [InterSpace.toH1_zero, InterSpace.toBs_zero, norm_zero, norm_zero, add_zero]
      norm_smul := fun c u ↦ by
        change ‖(c • u).toH1‖ + ‖(c • u).toBs‖ = ‖c‖ * (‖u.toH1‖ + ‖u.toBs‖)
        rw [InterSpace.toH1_smul, InterSpace.toBs_smul, norm_smul, norm_smul, mul_add]
      norm_triangle := fun u v ↦ by
        change ‖(u + v).toH1‖ + ‖(u + v).toBs‖ ≤ (‖u.toH1‖ + ‖u.toBs‖) + (‖v.toH1‖ + ‖v.toBs‖)
        rw [InterSpace.toH1_add, InterSpace.toBs_add]
        linarith [norm_add_le u.toH1 v.toH1, norm_add_le u.toBs v.toBs]
      norm_nonneg := fun u ↦ by
        change 0 ≤ ‖u.toH1‖ + ‖u.toBs‖
        exact add_nonneg (norm_nonneg _) (norm_nonneg _) }

/-- Complex normed vector space structure on `InterSpace E s`. -/
instance instNormedSpaceInterSpace {s : ℝ} : NormedSpace ℂ (InterSpace E s) where
  norm_smul_le c u := by
    change ‖(c • u).toH1‖ + ‖(c • u).toBs‖ ≤ ‖c‖ * (‖u.toH1‖ + ‖u.toBs‖)
    rw [InterSpace.toH1_smul, InterSpace.toBs_smul, norm_smul, norm_smul, mul_add]

/-- The norm on `InterSpace E s` equals `‖u.toH1‖ + ‖u.toBs‖`. -/
theorem InterSpace.norm_def {s : ℝ} (u : InterSpace E s) :
    ‖u‖ = ‖u.toH1‖ + ‖u.toBs‖ := by
  change ‖u.toH1‖ + ‖u.toBs‖ = ‖u.toH1‖ + ‖u.toBs‖; rfl

/-- The `WeightedL2 E 1` norm of `u.toH1` is bounded by the `InterSpace E s` norm of `u`. -/
theorem InterSpace.norm_toH1_le {s : ℝ} (u : InterSpace E s) : ‖u.toH1‖ ≤ ‖u‖ := by
  rw [InterSpace.norm_def]; linarith [norm_nonneg u.toBs]

/-- The `WeightedL1 E s` norm of `u.toBs` is bounded by the `InterSpace E s` norm of `u`. -/
theorem InterSpace.norm_toBs_le {s : ℝ} (u : InterSpace E s) : ‖u.toBs‖ ≤ ‖u‖ := by
  rw [InterSpace.norm_def]; linarith [norm_nonneg u.toH1]

/-- Continuous linear projection `InterSpace E s →L[ℂ] WeightedL2 E 1`. -/
def InterSpace.toH1CLM {s : ℝ} : InterSpace E s →L[ℂ] WeightedL2 E 1 :=
  LinearMap.mkContinuous
    { toFun := InterSpace.toH1
      map_add' := InterSpace.toH1_add
      map_smul' := InterSpace.toH1_smul }
    1 (fun u ↦ by
      change ‖u.toH1‖ ≤ 1 * ‖u‖
      rw [one_mul]; exact u.norm_toH1_le)

/-- Continuous linear projection `InterSpace E s →L[ℂ] WeightedL1 E s`. -/
def InterSpace.toBsCLM {s : ℝ} : InterSpace E s →L[ℂ] WeightedL1 E s :=
  LinearMap.mkContinuous
    { toFun := InterSpace.toBs
      map_add' := InterSpace.toBs_add
      map_smul' := InterSpace.toBs_smul }
    1 (fun u ↦ by
      change ‖u.toBs‖ ≤ 1 * ‖u‖
      rw [one_mul]; exact u.norm_toBs_le)

/-- Pointwise evaluation of `InterSpace.toH1CLM`. -/
@[simp]
theorem InterSpace.toH1CLM_apply {s : ℝ} (u : InterSpace E s) :
    InterSpace.toH1CLM u = u.toH1 := by
  rw [InterSpace.toH1CLM]; rfl

/-- Pointwise evaluation of `InterSpace.toBsCLM`. -/
@[simp]
theorem InterSpace.toBsCLM_apply {s : ℝ} (u : InterSpace E s) :
    InterSpace.toBsCLM u = u.toBs := by
  rw [InterSpace.toBsCLM]; rfl

/-- Operator norm bound `‖InterSpace.toH1CLM‖ ≤ 1`. -/
theorem InterSpace.opNorm_toH1CLM_le {s : ℝ} :
    ‖(InterSpace.toH1CLM : InterSpace E s →L[ℂ] WeightedL2 E 1)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Operator norm bound `‖InterSpace.toBsCLM‖ ≤ 1`. -/
theorem InterSpace.opNorm_toBsCLM_le {s : ℝ} :
    ‖(InterSpace.toBsCLM : InterSpace E s →L[ℂ] WeightedL1 E s)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `InterSpace E s` is a complete normed space (Banach space). -/
instance instCompleteSpaceInterSpace {s : ℝ} : CompleteSpace (InterSpace E s) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu1 : CauchySeq (fun n ↦ (u n).toH1) :=
    InterSpace.toH1CLM.uniformContinuous.comp_cauchySeq hu
  have hu2 : CauchySeq (fun n ↦ (u n).toBs) :=
    InterSpace.toBsCLM.uniformContinuous.comp_cauchySeq hu
  obtain ⟨h, hh⟩ := cauchySeq_tendsto_of_complete hu1
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hu2
  have hh_e : Tendsto (fun n ↦ eLpNorm (((u n).toH1 : E → ℂ) - (h : E → ℂ)) 2
      (sobolevMeasure E 1)) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n ↦ (u n).toH1) h).mp hh
  have hb_e : Tendsto (fun n ↦ eLpNorm (((u n).toBs : E → ℂ) - (b : E → ℂ)) 1
      (barronMeasure E s)) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n ↦ (u n).toBs) b).mp hb
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hh_e).exists_seq_tendsto_ae
  obtain ⟨ms, hms_mono, hms_ae⟩ :=
    ((tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hb_e).comp
      hns_mono.tendsto_atTop).exists_seq_tendsto_ae
  have hab : (h : E → ℂ) =ᵐ[volume] (b : E → ℂ) := by
    have hcompat : ∀ᵐ ω ∂volume, ∀ k : ℕ, ((u (ns (ms k))).toH1 : E → ℂ) ω =
        ((u (ns (ms k))).toBs : E → ℂ) ω :=
      ae_all_iff.mpr fun k ↦ (u (ns (ms k))).ae_eq
    filter_upwards [ae_sobolevMeasure_iff.mp hns_ae, ae_barronMeasure_iff.mp hms_ae,
      hcompat] with ω hω1 hω2 hωc
    have hω2' : Tendsto (fun k ↦ ((u (ns (ms k))).toH1 : E → ℂ) ω) atTop (𝓝 ((b : E → ℂ) ω)) :=
      hω2.congr fun k ↦ (hωc k).symm
    exact tendsto_nhds_unique (hω1.comp hms_mono.tendsto_atTop) hω2'
  refine ⟨⟨h, b, hab⟩, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hh
  have h2 := tendsto_iff_norm_sub_tendsto_zero.mp hb
  simpa only [InterSpace.norm_def, InterSpace.toH1_sub, InterSpace.toBs_sub, add_zero] using
    h1.add h2

end InterSpaceAPI

/-- Continuous linear embedding of Schwartz space `𝓢(E, ℂ)` into `InterSpace E s`. -/
def schwartzToInterSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (s : ℝ) :
    𝓢(E, ℂ) →L[ℂ] InterSpace E s :=
  { toFun := fun f ↦
      ⟨schwartzToWeightedL2 E 1 f, schwartzToWeightedL1 E s f,
        (schwartzToWeightedL2_coeFn_ae f).trans (schwartzToWeightedL1_coeFn_ae f).symm⟩
    map_add' := fun f g ↦ InterSpace.ext (map_add (schwartzToWeightedL2 E 1) f g)
    map_smul' := fun c f ↦ InterSpace.ext (map_smul (schwartzToWeightedL2 E 1) c f)
    cont := by
      refine continuous_iff_continuousAt.mpr fun f ↦ Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
      have h1 : ∀ᶠ g in 𝓝 f,
          dist (schwartzToWeightedL2 E 1 g) (schwartzToWeightedL2 E 1 f) < ε / 2 :=
        (Metric.continuousAt_iff'.mp (schwartzToWeightedL2 E 1).continuous.continuousAt)
          (ε / 2) (half_pos hε)
      have h2 : ∀ᶠ g in 𝓝 f,
          dist (schwartzToWeightedL1 E s g) (schwartzToWeightedL1 E s f) < ε / 2 :=
        (Metric.continuousAt_iff'.mp (schwartzToWeightedL1 E s).continuous.continuousAt)
          (ε / 2) (half_pos hε)
      filter_upwards [h1, h2] with g hg1 hg2
      rw [dist_eq_norm, InterSpace.norm_def, InterSpace.toH1_sub, InterSpace.toBs_sub]
      rw [dist_eq_norm] at hg1 hg2
      linarith }

section InterSpaceAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Component `toH1` of `schwartzToInterSpace E s f`. -/
@[simp]
theorem schwartzToInterSpace_toH1 {s : ℝ} (f : 𝓢(E, ℂ)) :
    (schwartzToInterSpace E s f).toH1 = schwartzToWeightedL2 E 1 f := by
  rw [schwartzToInterSpace]; rfl

/-- Component `toBs` of `schwartzToInterSpace E s f`. -/
@[simp]
theorem schwartzToInterSpace_toBs {s : ℝ} (f : 𝓢(E, ℂ)) :
    (schwartzToInterSpace E s f).toBs = schwartzToWeightedL1 E s f := by
  rw [schwartzToInterSpace]; rfl

private theorem toLp_ae_eq_toLp {s : ℝ} {v : E → ℂ}
    (hv1 : MemLp v 2 (sobolevMeasure E 1)) (hvs : MemLp v 1 (barronMeasure E s)) :
    (hv1.toLp v : E → ℂ) =ᵐ[volume] (hvs.toLp v : E → ℂ) := by
  filter_upwards [ae_sobolevMeasure_iff.mp hv1.coeFn_toLp,
    ae_barronMeasure_iff.mp hvs.coeFn_toLp] with ω h1 h2
  exact h1.trans h2.symm

private theorem exists_truncation_close {s : ℝ} (u : InterSpace E s) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ,
      let v : E → ℂ := (Metric.ball (0 : E) R).indicator (u.toH1 : E → ℂ)
      ∃ (hv1 : MemLp v 2 (sobolevMeasure E 1)) (hvs : MemLp v 1 (barronMeasure E s)),
        ‖u - ⟨hv1.toLp v, hvs.toLp v, toLp_ae_eq_toLp hv1 hvs⟩‖ < ε := by
  obtain ⟨hm1, hint1⟩ := memLp_two_sobolevMeasure_iff.mp (Lp.memLp u.toH1)
  obtain ⟨hms, hints⟩ := memLp_one_barronMeasure_iff.mp (Lp.memLp u.toBs)
  have h1_tend : Tendsto (fun n : ℕ ↦ ∫ ω : E,
      (1 + ‖ω‖ ^ 2) ^ (1 : ℝ) * ‖(u.toH1 : E → ℂ) ω -
        (Metric.ball (0 : E) (n + 1 : ℝ)).indicator (u.toH1 : E → ℂ) ω‖ ^ 2) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : E, (0 : ℝ) := (integral_zero E ℝ).symm
    rw [h0]
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ sobolevWeight 1 ω * ‖(u.toH1 : E → ℂ) ω‖ ^ 2) ?_ hint1 ?_ ?_
    · intro n
      have hsub : AEStronglyMeasurable (fun ω : E ↦
          (u.toH1 : E → ℂ) ω - (Metric.ball (0 : E) (n + 1 : ℝ)).indicator (u.toH1 : E → ℂ) ω)
          volume :=
        hm1.sub (hm1.indicator Metric.isOpen_ball.measurableSet)
      exact ((continuous_sobolevWeight 1).aestronglyMeasurable.congr
        (Eventually.of_forall fun ω ↦ sobolevWeight_def 1 ω)).mul (hsub.norm.pow 2)
    · intro n
      refine Eventually.of_forall fun ω ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _)), sobolevWeight_def]
      by_cases hω : ω ∈ Metric.ball (0 : E) (n + 1 : ℝ)
      · rw [indicator_of_mem hω, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
        exact mul_nonneg (by positivity) (sq_nonneg _)
      · rw [indicator_of_notMem hω, sub_zero]
    · refine Eventually.of_forall fun ω ↦ ?_
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.floor ‖ω‖ + 1) fun n hn ↦ ?_
      have hlt : ‖ω‖ < (n + 1 : ℝ) := by
        have h1 : ‖ω‖ < (Nat.floor ‖ω‖ : ℝ) + 1 := Nat.lt_floor_add_one ‖ω‖
        have h2 : (Nat.floor ‖ω‖ + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      rw [indicator_of_mem (by simpa [Metric.mem_ball, dist_zero_right] using hlt), sub_self,
        norm_zero, zero_pow two_ne_zero, mul_zero]
  have hs_tend : Tendsto (fun n : ℕ ↦ ∫ ω : E,
      barronWeight s ω * ‖(u.toBs : E → ℂ) ω -
        (Metric.ball (0 : E) (n + 1 : ℝ)).indicator (u.toH1 : E → ℂ) ω‖) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : E, (0 : ℝ) := (integral_zero E ℝ).symm
    rw [h0]
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ barronWeight s ω * ‖(u.toBs : E → ℂ) ω‖) ?_ hints ?_ ?_
    · intro n
      exact (continuous_barronWeight s).aestronglyMeasurable.mul
        (hms.sub (hm1.indicator Metric.isOpen_ball.measurableSet)).norm
    · intro n
      filter_upwards [u.ae_eq] with ω hω
      rw [Real.norm_of_nonneg (mul_nonneg (barronWeight_nonneg s ω) (norm_nonneg _))]
      by_cases hmem : ω ∈ Metric.ball (0 : E) (n + 1 : ℝ)
      · rw [indicator_of_mem hmem, hω, sub_self, norm_zero, mul_zero]
        exact mul_nonneg (barronWeight_nonneg s ω) (norm_nonneg _)
      · rw [indicator_of_notMem hmem, sub_zero]
    · filter_upwards [u.ae_eq] with ω hω
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.floor ‖ω‖ + 1) fun n hn ↦ ?_
      have hlt : ‖ω‖ < (n + 1 : ℝ) := by
        have h1 : ‖ω‖ < (Nat.floor ‖ω‖ : ℝ) + 1 := Nat.lt_floor_add_one ‖ω‖
        have h2 : (Nat.floor ‖ω‖ + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      rw [indicator_of_mem (by simpa [Metric.mem_ball, dist_zero_right] using hlt), hω, sub_self,
        norm_zero, mul_zero]
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp h1_tend ((ε / 2) ^ 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hs_tend (ε / 2) (half_pos hε)
  let N := max N₁ N₂
  let R : ℝ := (N + 1 : ℝ)
  let v : E → ℂ := (Metric.ball (0 : E) R).indicator (u.toH1 : E → ℂ)
  have hv1 : MemLp v 2 (sobolevMeasure E 1) :=
    (Lp.memLp u.toH1).indicator Metric.isOpen_ball.measurableSet.nullMeasurableSet
  have hvs : MemLp v 1 (barronMeasure E s) := by
    have hvb : MemLp ((Metric.ball (0 : E) R).indicator (u.toBs : E → ℂ)) 1 (barronMeasure E s) :=
      (Lp.memLp u.toBs).indicator Metric.isOpen_ball.measurableSet.nullMeasurableSet
    refine hvb.ae_eq (ae_barronMeasure_iff.mpr ?_)
    filter_upwards [u.ae_eq] with ω hω
    dsimp only [v]
    by_cases hmem : ω ∈ Metric.ball (0 : E) R
    · rw [indicator_of_mem hmem, indicator_of_mem hmem, hω]
    · rw [indicator_of_notMem hmem, indicator_of_notMem hmem]
  refine ⟨R, hv1, hvs, ?_⟩
  rw [InterSpace.norm_def, InterSpace.toH1_sub, InterSpace.toBs_sub]
  dsimp only
  have hd1 : ‖u.toH1 - hv1.toLp v‖ < ε / 2 := by
    have hsq : ‖u.toH1 - hv1.toLp v‖ ^ 2 < (ε / 2) ^ 2 := by
      rw [weightedL2_norm_sq_eq_integral]
      have hcongr : ∫ ω : E, (1 + ‖ω‖ ^ 2) ^ (1 : ℝ) *
            ‖((u.toH1 - hv1.toLp v : WeightedL2 E 1) : E → ℂ) ω‖ ^ 2 =
          ∫ ω : E, (1 + ‖ω‖ ^ 2) ^ (1 : ℝ) * ‖(u.toH1 : E → ℂ) ω - v ω‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [ae_sobolevMeasure_iff.mp (Lp.coeFn_sub u.toH1 (hv1.toLp v)),
          ae_sobolevMeasure_iff.mp hv1.coeFn_toLp] with ω h1 h2
        rw [h1, Pi.sub_apply, h2]
      rw [hcongr]
      have hlt := hN₁ N (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)] at hlt
      exact hlt
    nlinarith [norm_nonneg (u.toH1 - hv1.toLp v)]
  have hds : ‖u.toBs - hvs.toLp v‖ < ε / 2 := by
    rw [weightedL1_norm_eq_integral]
    have hcongr : ∫ ω : E, barronWeight s ω *
          ‖((u.toBs - hvs.toLp v : WeightedL1 E s) : E → ℂ) ω‖ =
        ∫ ω : E, barronWeight s ω * ‖(u.toBs : E → ℂ) ω - v ω‖ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_barronMeasure_iff.mp (Lp.coeFn_sub u.toBs (hvs.toLp v)),
        ae_barronMeasure_iff.mp hvs.coeFn_toLp] with ω h1 h2
      rw [h1, Pi.sub_apply, h2]
    rw [hcongr]
    have hlt := hN₂ N (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (integral_nonneg fun ω ↦ mul_nonneg (barronWeight_nonneg s ω) (norm_nonneg _))] at hlt
    exact hlt
  linarith

private theorem exists_schwartz_close_compact {s : ℝ} {R : ℝ} {v : E → ℂ}
    (hv_supp : ∀ ω, ω ∉ Metric.ball (0 : E) R → v ω = 0)
    (hv1 : MemLp v 2 (sobolevMeasure E 1)) (hvs : MemLp v 1 (barronMeasure E s))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : 𝓢(E, ℂ),
      ‖(⟨hv1.toLp v, hvs.toLp v, toLp_ae_eq_toLp hv1 hvs⟩ : InterSpace E s) -
        schwartzToInterSpace E s ψ‖ < ε := by
  have hv_l2 : MemLp v 2 (volume : Measure E) := by
    have hle : (volume : Measure E) ≤ sobolevMeasure E 1 := by
      simpa only [sobolevMeasure_zero] using sobolevMeasure_mono (E := E) zero_le_one
    exact hv1.mono_measure hle
  have hv_loc : LocallyIntegrable v volume := hv_l2.locallyIntegrable (by norm_num)
  have hv_cs : HasCompactSupport v :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R) fun ω hω ↦
      Metric.ball_subset_closedBall (by_contra fun hnot ↦ hω (hv_supp ω hnot))
  let φ : ℕ → ContDiffBump (0 : E) := fun k ↦
    ⟨1 / (2 * (k + 1 : ℝ)), 1 / (k + 1 : ℝ), by positivity, by
      have hk : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      exact one_div_lt_one_div_of_lt hk (by linarith)⟩
  have hφ_tend : Tendsto (fun k : ℕ ↦ (φ k).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let g : ℕ → E → ℂ := fun k ↦ (φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v
  have hg_cd : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k) := fun k ↦
    ((φ k).hasCompactSupport_normed).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((φ k).contDiff_normed (n := ⊤)) hv_loc
  have hg_cs : ∀ k, HasCompactSupport (g k) := fun k ↦
    ((φ k).hasCompactSupport_normed).convolution (ContinuousLinearMap.lsmul ℝ ℝ) hv_cs
  have hg_supp : ∀ k ω, ω ∉ Metric.closedBall (0 : E) (R + 1) → g k ω = 0 := by
    intro k ω hω
    by_contra hne
    have hmem : ω ∈ Function.support ((φ k).normed volume) + Function.support v :=
      support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hne
    rcases Set.mem_add.mp hmem with ⟨x, hx, y, hy, rfl⟩
    rw [ContDiffBump.support_normed_eq] at hx
    have hx_norm : ‖x‖ < 1 := by
      have hx' : ‖x‖ < 1 / (k + 1 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right, φ] using hx
      have hle : (1 : ℝ) / (k + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    have hy_norm : ‖y‖ < R := by
      have hy' : y ∈ Metric.ball (0 : E) R := by_contra fun hnot ↦ hy (hv_supp y hnot)
      simpa [Metric.mem_ball, dist_zero_right] using hy'
    apply hω
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [norm_add_le x y]
  have hconv_l2 : Tendsto (fun k ↦ eLpNorm (g k - v) 2 (volume : Measure E)) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.ofNat_ne_top hφ_tend hv_l2
  have hconv_real : Tendsto (fun k ↦ (eLpNorm (g k - v) 2 (volume : Measure E)).toReal)
      atTop (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hconv_l2
    rw [ENNReal.toReal_zero] at h
    exact h
  let K : Set E := Metric.closedBall (0 : E) (R + 1)
  have hK_meas : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hK_fin : volume K ≠ ⊤ := (measure_closedBall_lt_top (x := (0 : E)) (r := R + 1)).ne
  let M₂ : ℝ := 1 + (R + 1) ^ 2
  let M₁ : ℝ := barronWeight (max s 0) (0 : E) * (1 + (R + 1) ^ 2) ^ (max s 0 / 2)
  have hM₂_pos : 0 < M₂ := by positivity
  have hM₁_pos : 0 < M₁ := by
    have : 0 < barronWeight (max s 0) (0 : E) := barronWeight_pos _ _
    positivity
  have hbw_K : ∀ ω ∈ K, barronWeight s ω ≤ M₁ := by
    intro ω hω
    have hnorm : ‖ω‖ ≤ R + 1 := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hω
    have hsq : 1 + ‖ω‖ ^ 2 ≤ 1 + (R + 1) ^ 2 := by nlinarith [norm_nonneg ω]
    have h1 : barronWeight s ω ≤ barronWeight (max s 0) ω :=
      barronWeight_le_barronWeight (le_max_left s 0) ω
    have h2 : barronWeight (max s 0) ω ≤ (1 + (R + 1) ^ 2) ^ (max s 0 / 2) := by
      rw [barronWeight_def]
      exact rpow_le_rpow (by positivity) hsq (by positivity)
    have h3 : 1 ≤ barronWeight (max s 0) (0 : E) :=
      one_le_barronWeight_of_nonneg (le_max_right s 0) (0 : E)
    nlinarith [rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + (R + 1) ^ 2) (max s 0 / 2)]
  have hsw_K : ∀ ω ∈ K, (1 + ‖ω‖ ^ 2) ^ (1 : ℝ) ≤ M₂ := by
    intro ω hω
    have hnorm : ‖ω‖ ≤ R + 1 := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hω
    rw [rpow_one]
    nlinarith [norm_nonneg ω]
  let C : ℝ := Real.sqrt M₂ + M₁ * (volume K).toReal ^ (1 / (2 : ℝ))
  have hC_pos : 0 < C := by
    have hsq : 0 < Real.sqrt M₂ := Real.sqrt_pos.mpr hM₂_pos
    have hvol : 0 ≤ (volume K).toReal ^ (1 / (2 : ℝ)) := rpow_nonneg ENNReal.toReal_nonneg _
    linarith [mul_nonneg hM₁_pos.le hvol]
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hconv_real (ε / C) (div_pos hε hC_pos))
  specialize hk k le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hk
  let ψ : 𝓢(E, ℂ) := (hg_cs k).toSchwartzMap (hg_cd k)
  refine ⟨ψ, ?_⟩
  rw [InterSpace.norm_def, InterSpace.toH1_sub, InterSpace.toBs_sub, schwartzToInterSpace_toH1,
    schwartzToInterSpace_toBs]
  dsimp only
  have hdiff_l2 : MemLp (g k - v) 2 (volume : Measure E) :=
    (ψ.memLp 2 volume).sub hv_l2
  have hdiff_ae : ∀ ω ∉ K, (g k - v) ω = 0 := fun ω hω ↦ by
    rw [Pi.sub_apply, hg_supp k ω hω,
      hv_supp ω (fun hmem ↦ hω (Metric.closedBall_subset_closedBall (le_of_lt (lt_add_one R))
        (Metric.ball_subset_closedBall hmem))),
      sub_self]
  have hnorm_l2_sq : ∫ ω : E, ‖(g k - v) ω‖ ^ 2 =
      (eLpNorm (g k - v) 2 (volume : Measure E)).toReal ^ 2 := by
    rw [hdiff_l2.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat, ← rpow_natCast _ 2,
      ← rpow_mul (integral_nonneg fun _ ↦ by positivity)]
    have hexp : (2 : ℝ)⁻¹ * (2 : ℕ) = 1 := by push_cast; ring
    rw [hexp, rpow_one]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ (rpow_two _).symm)
  have hH1 : ‖hv1.toLp v - schwartzToWeightedL2 E 1 ψ‖ ≤
      Real.sqrt M₂ * (eLpNorm (g k - v) 2 (volume : Measure E)).toReal := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg),
      mul_pow, Real.sq_sqrt hM₂_pos.le, weightedL2_norm_sq_eq_integral, ← hnorm_l2_sq,
      ← integral_const_mul]
    have hcongr : ∫ ω : E, (1 + ‖ω‖ ^ 2) ^ (1 : ℝ) *
          ‖((hv1.toLp v - schwartzToWeightedL2 E 1 ψ : WeightedL2 E 1) : E → ℂ) ω‖ ^ 2 =
        ∫ ω : E, (1 + ‖ω‖ ^ 2) ^ (1 : ℝ) * ‖(g k - v) ω‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [ae_sobolevMeasure_iff.mp
          (Lp.coeFn_sub (hv1.toLp v) (schwartzToWeightedL2 E 1 ψ)),
        ae_sobolevMeasure_iff.mp hv1.coeFn_toLp, schwartzToWeightedL2_coeFn_ae ψ] with ω h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply]
      change (1 + ‖ω‖ ^ 2) ^ (1 : ℝ) * ‖v ω - g k ω‖ ^ 2 =
        (1 + ‖ω‖ ^ 2) ^ (1 : ℝ) * ‖g k ω - v ω‖ ^ 2
      rw [norm_sub_rev]
    rw [hcongr]
    have hint_lhs : Integrable (fun ω : E ↦
        (1 + ‖ω‖ ^ 2) ^ (1 : ℝ) * ‖(g k - v) ω‖ ^ 2) volume := by
      refine ((memLp_two_sobolevMeasure_iff.mp
        (Lp.memLp (hv1.toLp v - schwartzToWeightedL2 E 1 ψ))).2).congr ?_
      filter_upwards [ae_sobolevMeasure_iff.mp
          (Lp.coeFn_sub (hv1.toLp v) (schwartzToWeightedL2 E 1 ψ)),
        ae_sobolevMeasure_iff.mp hv1.coeFn_toLp, schwartzToWeightedL2_coeFn_ae ψ] with ω h1 h2 h3
      rw [sobolevWeight_def, h1, Pi.sub_apply, h2, h3, Pi.sub_apply]
      change (1 + ‖ω‖ ^ 2) ^ (1 : ℝ) * ‖v ω - g k ω‖ ^ 2 =
        (1 + ‖ω‖ ^ 2) ^ (1 : ℝ) * ‖g k ω - v ω‖ ^ 2
      rw [norm_sub_rev]
    have hint_rhs : Integrable (fun ω : E ↦ M₂ * ‖(g k - v) ω‖ ^ 2) volume :=
      ((memLp_two_iff_integrable_sq_norm hdiff_l2.aestronglyMeasurable).mp hdiff_l2).const_mul M₂
    refine integral_mono hint_lhs hint_rhs fun ω ↦ ?_
    by_cases hω : ω ∈ K
    · exact mul_le_mul_of_nonneg_right (hsw_K ω hω) (sq_nonneg _)
    · rw [hdiff_ae ω hω, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
  have hBs : ‖hvs.toLp v - schwartzToWeightedL1 E s ψ‖ ≤
      M₁ * (volume K).toReal ^ (1 / (2 : ℝ)) *
        (eLpNorm (g k - v) 2 (volume : Measure E)).toReal := by
    rw [weightedL1_norm_eq_integral]
    have hcongr : ∫ ω : E, barronWeight s ω *
          ‖((hvs.toLp v - schwartzToWeightedL1 E s ψ : WeightedL1 E s) : E → ℂ) ω‖ =
        ∫ ω : E, barronWeight s ω * ‖(g k - v) ω‖ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_barronMeasure_iff.mp
          (Lp.coeFn_sub (hvs.toLp v) (schwartzToWeightedL1 E s ψ)),
        ae_barronMeasure_iff.mp hvs.coeFn_toLp, schwartzToWeightedL1_coeFn_ae ψ] with ω h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply]
      change barronWeight s ω * ‖v ω - g k ω‖ = barronWeight s ω * ‖g k ω - v ω‖
      rw [norm_sub_rev]
    rw [hcongr]
    have hint_lhs : Integrable (fun ω : E ↦ barronWeight s ω * ‖(g k - v) ω‖) volume := by
      refine ((memLp_one_barronMeasure_iff.mp
        (Lp.memLp (hvs.toLp v - schwartzToWeightedL1 E s ψ))).2).congr ?_
      filter_upwards [ae_barronMeasure_iff.mp
          (Lp.coeFn_sub (hvs.toLp v) (schwartzToWeightedL1 E s ψ)),
        ae_barronMeasure_iff.mp hvs.coeFn_toLp, schwartzToWeightedL1_coeFn_ae ψ] with ω h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply]
      change barronWeight s ω * ‖v ω - g k ω‖ = barronWeight s ω * ‖g k ω - v ω‖
      rw [norm_sub_rev]
    have hv_ind : K.indicator v = v := by
      funext ω
      by_cases hω : ω ∈ K
      · exact indicator_of_mem hω v
      · rw [indicator_of_notMem hω]
        refine (hv_supp ω fun hm ↦ hω ?_).symm
        exact Metric.closedBall_subset_closedBall (le_of_lt (lt_add_one R))
          (Metric.ball_subset_closedBall hm)
    have hint_ind : Integrable (fun ω : E ↦ M₁ * ‖(g k - v) ω‖) volume := by
      have hfinK : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK_fin.lt_top]⟩
      have hv_int : Integrable v volume := by
        rw [← hv_ind, integrable_indicator_iff hK_meas]
        exact (hv_l2.restrict K).integrable one_le_two
      exact ((ψ.integrable (μ := volume)).sub hv_int).norm.const_mul M₁
    have hstep1 : ∫ ω : E, barronWeight s ω * ‖(g k - v) ω‖ ≤
        M₁ * ∫ ω : E, ‖(g k - v) ω‖ := by
      rw [← integral_const_mul]
      refine integral_mono hint_lhs hint_ind fun ω ↦ ?_
      by_cases hω : ω ∈ K
      · exact mul_le_mul_of_nonneg_right (hbw_K ω hω) (norm_nonneg _)
      · rw [hdiff_ae ω hω, norm_zero, mul_zero, mul_zero]
    have hstep2 : ∫ ω : E, ‖(g k - v) ω‖ ≤
        (volume K).toReal ^ (1 / (2 : ℝ)) * (eLpNorm (g k - v) 2 (volume : Measure E)).toReal := by
      have hset : ∫ ω : E, ‖(g k - v) ω‖ = ∫ ω in K, ‖(g k - v) ω‖ :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun ω hω ↦ by
          rw [hdiff_ae ω hω, norm_zero]).symm
      rw [hset]
      have hcs := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K)
        (f := g k - v) (p := 1) (q := 2) one_le_two hdiff_l2.aestronglyMeasurable.restrict
      rw [eLpNorm_one_eq_lintegral_eNorm hdiff_l2.aestronglyMeasurable.restrict,
        Measure.restrict_apply_univ] at hcs
      have hcs' : (∫⁻ ω in K, ‖(g k - v) ω‖ₑ ∂volume).toReal ≤
          (eLpNorm (g k - v) 2 (volume : Measure E)).toReal *
            (volume K).toReal ^ (1 / (2 : ℝ)) := by
        have hle1 : eLpNorm (g k - v) 2 (volume.restrict K) * volume K ^ (1 / (1 : ℝ≥0∞).toReal -
            1 / (2 : ℝ≥0∞).toReal) ≤
            eLpNorm (g k - v) 2 (volume : Measure E) * volume K ^ (1 / (2 : ℝ)) := by
          have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = 1 / (2 : ℝ) := by norm_num
          rw [hexp]
          gcongr
          exact Measure.restrict_le_self
        have hne_rhs :
            eLpNorm (g k - v) 2 (volume : Measure E) * volume K ^ (1 / (2 : ℝ)) ≠ ⊤ :=
          ENNReal.mul_ne_top hdiff_l2.eLpNorm_lt_top.ne
            (ENNReal.rpow_ne_top_of_nonneg (by positivity) hK_fin)
        have hto := ENNReal.toReal_mono hne_rhs (le_trans hcs hle1)
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hto
        exact hto
      have hint_K : IntegrableOn (fun ω ↦ ‖(g k - v) ω‖) K volume := by
        have hfinK : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK_fin.lt_top]⟩
        exact (hdiff_l2.restrict K).integrable one_le_two |>.norm
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
        hint_K.aestronglyMeasurable]
      have heq_l : ∫⁻ ω in K, ENNReal.ofReal ‖(g k - v) ω‖ ∂volume =
          ∫⁻ ω in K, ‖(g k - v) ω‖ₑ ∂volume := by
        refine lintegral_congr fun ω ↦ ofReal_norm ((g k - v) ω)
      rw [heq_l]
      linarith
    calc ∫ ω : E, barronWeight s ω * ‖(g k - v) ω‖
        ≤ M₁ * ∫ ω : E, ‖(g k - v) ω‖ := hstep1
      _ ≤ M₁ * ((volume K).toReal ^ (1 / (2 : ℝ)) *
            (eLpNorm (g k - v) 2 (volume : Measure E)).toReal) :=
          mul_le_mul_of_nonneg_left hstep2 hM₁_pos.le
      _ = M₁ * (volume K).toReal ^ (1 / (2 : ℝ)) *
            (eLpNorm (g k - v) 2 (volume : Measure E)).toReal := by ring
  have hsum : ‖hv1.toLp v - schwartzToWeightedL2 E 1 ψ‖ +
      ‖hvs.toLp v - schwartzToWeightedL1 E s ψ‖ ≤
      C * (eLpNorm (g k - v) 2 (volume : Measure E)).toReal := by
    dsimp only [C]; linarith
  have hlt : C * (eLpNorm (g k - v) 2 (volume : Measure E)).toReal < ε := by
    calc C * (eLpNorm (g k - v) 2 (volume : Measure E)).toReal
        < C * (ε / C) := mul_lt_mul_of_pos_left hk hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  linarith

/-- Schwartz functions are dense in `InterSpace E s` for every `s : ℝ`. -/
theorem denseRange_schwartzToInterSpace (s : ℝ) :
    DenseRange (schwartzToInterSpace E s) := by
  intro u
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  obtain ⟨R, hv1, hvs, htrunc⟩ := exists_truncation_close u (half_pos hε)
  let v : E → ℂ := (Metric.ball (0 : E) R).indicator (u.toH1 : E → ℂ)
  let vX : InterSpace E s := ⟨hv1.toLp v, hvs.toLp v, toLp_ae_eq_toLp hv1 hvs⟩
  obtain ⟨ψ, hψ⟩ := exists_schwartz_close_compact (s := s) (R := R)
    (fun ω hω ↦ indicator_of_notMem hω _) hv1 hvs (half_pos hε)
  refine ⟨ψ, ?_⟩
  rw [dist_eq_norm]
  calc ‖u - schwartzToInterSpace E s ψ‖
      = ‖(u - vX) + (vX - schwartzToInterSpace E s ψ)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖u - vX‖ + ‖vX - schwartzToInterSpace E s ψ‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add htrunc hψ
    _ = ε := add_halves ε

end InterSpaceAPI

end Papers.arxiv_2502_17950
