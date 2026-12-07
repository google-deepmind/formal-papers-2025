module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Preeti Kumari, P. Muthukumar, Jaydeb
   Sarkar, "New norm estimate for composition operators", arXiv:2509.14655 (v2),
   https://arxiv.org/abs/2509.14655. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.InnerFunction.Radial
public import Papers.arxiv_2509_14655.Defs

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2509_14655.RKHSComposition
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Exact Composition-Operator Norms for Remark 5.6

Formalizes the two cited exact operator-norm identities in Remark 5.6
(`bddCO.tex:847-863`) of `arXiv:2509.14655v2`:
- **Nordgren's Theorem (`bddCO.tex:847-850`)**: for every inner function `φ` on $\mathbb{D}$,
  $$\|C_\varphi\| = \sqrt{\frac{1 + |\varphi(0)|}{1 - |\varphi(0)|}}.$$
- **Cowen–MacCluer Theorem 9.4 (`bddCO.tex:859-862`)**: for Deddens's affine symbol
  $\varphi(z) = \frac{1 + z}{3}$ (`deddensThirdMap`),
  $$\|C_\varphi\| = \sqrt{\frac{6}{3 + \sqrt{5}}},$$
  proved via unitary conjugation by self-adjoint involutive Möbius weighted composition operators
  on $H^2(\mathbb{D})$.

## Source correspondence

- `bddCO.tex:847-850`: `norm_discCompositionOp_eq_classicalNormEstimate_of_isInnerFunction`.
- `bddCO.tex:859-862`: `norm_discCompositionOp_deddensThirdMap`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2509_14655

/-! ### Part 1: Nordgren's Inner-Function Norm Attainment (Remark 5.6) -/

/-- **Nordgren's Theorem (`bddCO.tex:847-850`, Remark 5.6)**: for every inner function `φ` on
$\mathbb{D}$, the composition operator $C_\varphi$ on $H^2(\mathbb{D})$ attains the classical
Littlewood upper bound:
$$\|C_\varphi\| = \sqrt{\frac{1 + |\varphi(0)|}{1 - |\varphi(0)|}}.$$ -/
theorem norm_discCompositionOp_eq_classicalNormEstimate_of_isInnerFunction
    {φ : ℂ → ℂ} (hφ : Complex.IsInnerFunction φ) :
    ‖discCompositionOp φ (isDiscSelfMap_iff.mpr ⟨hφ.differentiableOn, hφ.mapsTo⟩)‖ =
      classicalNormEstimate φ := by
  let hself : IsDiscSelfMap φ := isDiscSelfMap_iff.mpr ⟨hφ.differentiableOn, hφ.mapsTo⟩
  have hupper : ‖discCompositionOp φ hself‖ ≤ classicalNormEstimate φ :=
    (norm_discCompositionOp_le_newNormEstimate hself).trans
      hself.newNormEstimate_le_classicalNormEstimate
  by_cases h0 : φ 0 = 0
  · have h1 : (1 : ℝ) ≤ ‖discCompositionOp φ hself‖ := by
      have hk := adjoint_discCompositionOp_reproducingKernel hself ⟨0, mem_ball_self zero_lt_one⟩
      have hle := ContinuousLinearMap.le_opNorm (discCompositionOp φ hself).adjoint
        (TauCeti.HardySpace.reproducingKernel ⟨0, mem_ball_self zero_lt_one⟩)
      rw [hk, TauCeti.HardySpace.norm_reproducingKernel,
        TauCeti.HardySpace.norm_reproducingKernel, ContinuousLinearMap.adjoint.norm_map] at hle
      simpa [h0] using hle
    exact le_antisymm (by simpa [classicalNormEstimate_def, h0] using hupper)
      (by simpa [classicalNormEstimate_def, h0] using h1)
  let a : ℂ := φ 0
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr h0
  have ha_lt : ‖a‖ < 1 := hφ.norm_lt_one (mem_ball_self zero_lt_one)
  let u : ℂ := a / (‖a‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha_pos.le, div_self ha_pos.ne']
  have hu_sph : u ∈ sphere (0 : ℂ) 1 := by simpa [mem_sphere, dist_zero_right] using hu_norm
  have hlower_sq : (classicalNormEstimate φ) ^ 2 ≤ ‖discCompositionOp φ hself‖ ^ 2 := by
    have hpoi_cont : ContinuousOn (poissonKernel 0 a) (sphere (0 : ℂ) |(1 : ℝ)|) :=
      TauCeti.continuousOn_poissonKernel (c := 0) (w := a) fun hmem ↦ by
        rw [mem_sphere, dist_zero_right, abs_one] at hmem
        exact ha_lt.ne hmem
    have hpoi_lim := TauCeti.tendsto_planarPoissonIntegral hpoi_cont (by simpa using hu_sph)
    have hpath : Tendsto (fun r : ℝ ↦ (r : ℂ) * u) (𝓝[<] (1 : ℝ))
        (nhdsWithin u (ball (0 : ℂ) 1)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous fun r : ℝ ↦ (r : ℂ) * u := by fun_prop
        exact (hc.tendsto' 1 u (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
          hu_norm, mul_one]
        exact hr.2
    have hlim_poisson : Tendsto
        (fun r : ℝ ↦ TauCeti.planarPoissonIntegral (poissonKernel 0 a) 0 1 ((r : ℂ) * u))
        (𝓝[<] (1 : ℝ)) (𝓝 (poissonKernel 0 a u)) :=
      hpoi_lim.comp (by simpa using hpath)
    have hval_u : poissonKernel 0 a u = (classicalNormEstimate φ) ^ 2 := by
      rw [poissonKernel_def, classicalNormEstimate_def]
      have hdist_u : ‖u - a‖ = 1 - ‖a‖ := by
        have heq : u - a = ((1 - ‖a‖ : ℝ) : ℂ) * u := by
          dsimp [u]
          push_cast
          field_simp [Complex.ofReal_ne_zero.mpr ha_pos.ne']
        rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr ha_lt).le,
          hu_norm, mul_one]
      have hc0 : (1 + ‖a‖) / (1 - ‖a‖) ≥ 0 := div_nonneg (by positivity) (sub_pos.mpr ha_lt).le
      rw [Real.sq_sqrt hc0, sub_zero, sub_zero, hu_norm, one_pow, hdist_u]
      have h1a : 1 - ‖a‖ ≠ 0 := (sub_pos.mpr ha_lt).ne'
      have heq1 : (1 - ‖a‖ ^ 2) / (1 - ‖a‖) ^ 2 = (1 + ‖a‖) / (1 - ‖a‖) := by
        field_simp [h1a]
        ring
      simpa [a] using heq1
    rw [hval_u] at hlim_poisson
    refine le_of_tendsto hlim_poisson ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    let w : ℂ := (r : ℂ) * u
    have hw_norm : ‖w‖ = r := by
      dsimp [w]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, hu_norm, mul_one]
    have hw_ball : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hw_norm.symm ▸ hr.2)
    let f : TauCeti.HardySpace :=
      NormedSpace.normalize (TauCeti.HardySpace.reproducingKernel ⟨w, hw_ball⟩)
    have hf_norm : ‖f‖ = 1 := TauCeti.HardySpace.norm_normalize_reproducingKernel ⟨w, hw_ball⟩
    have hCf_le : ‖discCompositionOp φ hself f‖ ^ 2 ≤ ‖discCompositionOp φ hself‖ ^ 2 := by
      have h1 := ContinuousLinearMap.le_opNorm (discCompositionOp φ hself) f
      rw [hf_norm, mul_one] at h1
      exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr h1
    let Fw : ℂ → ℂ := fun z ↦ (√(1 - r ^ 2) : ℂ) * (1 - starRingEnd ℂ w * z)⁻¹
    have hFw_eq : ∀ z ∈ ball (0 : ℂ) 1, f.diskFunction z = Fw z := fun z hz ↦ by
      rw [TauCeti.HardySpace.diskFunction_normalize_reproducingKernel ⟨w, hw_ball⟩
        (mem_ball_zero_iff.mp hz)]
      simp [Fw, hw_norm]
    have hFw_bd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖Fw z‖ ^ 2 ≤ (√(1 - r ^ 2) / (1 - r)) ^ 2 := by
      intro z hz
      have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
      have hden : 1 - r ≤ ‖1 - starRingEnd ℂ w * z‖ := by
        have htri := norm_sub_norm_le 1 (starRingEnd ℂ w * z)
        rw [norm_one, norm_mul, Complex.norm_conj, hw_norm] at htri
        nlinarith [hr.1]
      have hden_pos : 0 < 1 - r := sub_pos.mpr hr.2
      have hFw_le : ‖Fw z‖ ≤ √(1 - r ^ 2) / (1 - r) := by
        dsimp [Fw]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_inv,
          div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hden_pos hden) (Real.sqrt_nonneg _)
      exact sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr hFw_le
    have hFw_cont : ContinuousOn (fun z : ℂ ↦ ‖Fw z‖ ^ 2) (closedBall (0 : ℂ) 1) := by
      refine ContinuousOn.pow ?_ 2
      refine ContinuousOn.norm ?_
      refine continuousOn_const.mul (ContinuousOn.inv₀ ?_ fun z hz h0 ↦ ?_)
      · exact continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
      · have heq : starRingEnd ℂ w * z = 1 := (sub_eq_zero.mp h0).symm
        have hnorm := congrArg norm heq
        rw [norm_mul, Complex.norm_conj, hw_norm, norm_one] at hnorm
        have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
        nlinarith [hr.1, hr.2]
    let seq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have hseq_lim : Tendsto seq atTop (𝓝[<] (1 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [seq] using tendsto_const_nhds.sub h0
      · exact Eventually.of_forall fun n ↦ by
          dsimp [seq]
          exact sub_lt_self 1 (by positivity)
    have havg_lim :=
      (discCompositionOp φ hself f).tendsto_circleAverage_norm_sq_diskFunction.comp hseq_lim
    have havg_eq : ∀ n : ℕ,
        Real.circleAverage (fun z ↦ ‖(discCompositionOp φ hself f).diskFunction z‖ ^ 2)
          0 (seq n) = ∫ ζ, ‖Fw (φ ((seq n : ℂ) * ζ))‖ ^ 2 ∂Complex.unitCircleMeasure := fun n ↦ by
      rw [Real.circleAverage_eq_circleAverage_zero_one,
        ← Complex.integral_unitCircleMeasure_eq_circleAverage]
      refine integral_congr_ae (Complex.ae_mem_unitCircleSet.mono fun ζ hζ ↦ ?_)
      have hseq_pos : 0 < seq n := by
        dsimp [seq]
        have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
      have hball : (seq n : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hseq_pos.le,
          Complex.mem_unitCircleSet_iff.mp hζ, mul_one]
        dsimp [seq]
        exact sub_lt_self 1 (by positivity)
      dsimp only
      rw [add_zero, diskFunction_discCompositionOp hself f hball, hFw_eq _ (hself.mapsTo hball)]
    have hmeas : ∀ n : ℕ, AEStronglyMeasurable
        (fun ζ : ℂ ↦ ‖Fw (φ ((seq n : ℂ) * ζ))‖ ^ 2) Complex.unitCircleMeasure := fun n ↦ by
      have hseq_pos : 0 < seq n := by
        dsimp [seq]
        have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
      have hseq_lt : seq n < 1 := sub_lt_self 1 (by positivity)
      have hcont : ContinuousOn (fun ζ : ℂ ↦ ‖Fw (φ ((seq n : ℂ) * ζ))‖ ^ 2)
          Complex.unitCircleSet := by
        refine hFw_cont.comp ?_ fun ζ hζ ↦ ball_subset_closedBall (hφ.mapsTo ?_)
        · refine hφ.differentiableOn.continuousOn.comp (continuousOn_const.mul continuousOn_id)
            fun ζ hζ ↦ ?_
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hseq_pos.le,
            Complex.mem_unitCircleSet_iff.mp hζ, mul_one]
          exact hseq_lt
        · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hseq_pos.le,
            Complex.mem_unitCircleSet_iff.mp hζ, mul_one]
          exact hseq_lt
      exact (hcont.aestronglyMeasurable
        Complex.isCompact_unitCircleSet.isClosed.measurableSet).mono_measure
        (by rw [Measure.restrict_eq_self_of_ae_mem Complex.ae_mem_unitCircleSet])
    have hbd_ae : ∀ n : ℕ, ∀ᵐ ζ ∂Complex.unitCircleMeasure,
        ‖‖Fw (φ ((seq n : ℂ) * ζ))‖ ^ 2‖ ≤ (√(1 - r ^ 2) / (1 - r)) ^ 2 := fun n ↦ by
      refine Complex.ae_mem_unitCircleSet.mono fun ζ hζ ↦ ?_
      have hseq_pos : 0 < seq n := by
        dsimp [seq]
        have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
      have hball : (seq n : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hseq_pos.le,
          Complex.mem_unitCircleSet_iff.mp hζ, mul_one]
        exact sub_lt_self 1 (by positivity)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hFw_bd _ (ball_subset_closedBall (hφ.mapsTo hball))
    have hlim_ae : ∀ᵐ ζ ∂Complex.unitCircleMeasure, Tendsto
        (fun n : ℕ ↦ ‖Fw (φ ((seq n : ℂ) * ζ))‖ ^ 2) atTop
        (𝓝 (‖Fw (Complex.innerRadialMap φ ζ)‖ ^ 2)) := by
      filter_upwards [hφ.ae_tendsto_innerRadialMap, hφ.ae_mem_unitCircleSet_innerRadialMap,
        Complex.ae_mem_unitCircleSet] with ζ hlim hmem hζ
      have hcontAt : ContinuousWithinAt (fun z : ℂ ↦ ‖Fw z‖ ^ 2) (closedBall (0 : ℂ) 1)
          (Complex.innerRadialMap φ ζ) :=
        hFw_cont _ (sphere_subset_closedBall hmem)
      have hrad : Tendsto (fun r : ℝ ↦ ‖Fw (φ ((r : ℂ) * ζ))‖ ^ 2) (𝓝[<] (1 : ℝ))
          (𝓝 (‖Fw (Complex.innerRadialMap φ ζ)‖ ^ 2)) := by
        refine hcontAt.tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim ?_)
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with ρ hρ
        have hρ_ball : (ρ : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le,
            Complex.mem_unitCircleSet_iff.mp hζ, mul_one]
          exact hρ.2
        exact ball_subset_closedBall (hφ.mapsTo hρ_ball)
      exact hrad.comp hseq_lim
    have : IsProbabilityMeasure Complex.unitCircleMeasure :=
      Complex.isProbabilityMeasure_unitCircleMeasure
    have hlim_int : Tendsto
        (fun n : ℕ ↦ ∫ ζ, ‖Fw (φ ((seq n : ℂ) * ζ))‖ ^ 2 ∂Complex.unitCircleMeasure) atTop
        (𝓝 (∫ ζ, ‖Fw (Complex.innerRadialMap φ ζ)‖ ^ 2 ∂Complex.unitCircleMeasure)) :=
      MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun _ ↦ (√(1 - r ^ 2) / (1 - r)) ^ 2) hmeas
        (integrable_const _) hbd_ae hlim_ae
    have hnorm_sq_eq : ‖discCompositionOp φ hself f‖ ^ 2 =
        ∫ ζ, ‖Fw (Complex.innerRadialMap φ ζ)‖ ^ 2 ∂Complex.unitCircleMeasure :=
      tendsto_nhds_unique (havg_lim.congr havg_eq) hlim_int
    have hFw_meas : Measurable (fun z : ℂ ↦ ‖Fw z‖ ^ 2) := by
      dsimp [Fw]
      fun_prop
    have hmap_eq : ∫ ζ, ‖Fw (Complex.innerRadialMap φ ζ)‖ ^ 2 ∂Complex.unitCircleMeasure =
        ∫ η, poissonKernel 0 a η * ‖Fw η‖ ^ 2 ∂Complex.unitCircleMeasure := by
      rw [← MeasureTheory.integral_map hφ.measurable_innerRadialMap.aemeasurable
        hFw_meas.aestronglyMeasurable, hφ.map_innerRadialMap_unitCircleMeasure,
        Complex.integral_diskHarmonicMeasure_eq (mem_ball_zero_iff.mpr ha_lt)]
      simp only [smul_eq_mul]
    have hpoi_eq : ∀ η ∈ Complex.unitCircleSet,
        poissonKernel 0 a η * ‖Fw η‖ ^ 2 = poissonKernel 0 w η * poissonKernel 0 a η := by
      intro η hη
      have hη1 : ‖η‖ = 1 := Complex.mem_unitCircleSet_iff.mp hη
      have hconj_mul : starRingEnd ℂ η * η = 1 := by
        rw [Complex.conj_mul', hη1]
        norm_num
      have hden_eq : ‖1 - starRingEnd ℂ w * η‖ = ‖η - w‖ := by
        calc ‖1 - starRingEnd ℂ w * η‖
            = ‖starRingEnd ℂ (1 - starRingEnd ℂ w * η)‖ := (Complex.norm_conj _).symm
          _ = ‖1 - starRingEnd ℂ η * w‖ := by simp [mul_comm]
          _ = ‖starRingEnd ℂ η * (η - w)‖ := by rw [mul_sub, hconj_mul]
          _ = ‖starRingEnd ℂ η‖ * ‖η - w‖ := norm_mul _ _
          _ = ‖η - w‖ := by rw [Complex.norm_conj, hη1, one_mul]
      have hFw_sq : ‖Fw η‖ ^ 2 = poissonKernel 0 w η := by
        dsimp [Fw]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_inv,
          mul_pow, Real.sq_sqrt (by nlinarith [hr.1, hr.2]), inv_pow, hden_eq,
          poissonKernel_def, sub_zero, sub_zero, hη1, hw_norm, one_pow, div_eq_mul_inv]
      rw [hFw_sq, mul_comm]
    have hpoisson_eq : ∫ ζ, ‖Fw (Complex.innerRadialMap φ ζ)‖ ^ 2 ∂Complex.unitCircleMeasure =
        TauCeti.planarPoissonIntegral (poissonKernel 0 a) 0 1 w := by
      rw [hmap_eq, TauCeti.planarPoissonIntegral_def,
        ← Complex.integral_unitCircleMeasure_eq_circleAverage]
      exact integral_congr_ae (Complex.ae_mem_unitCircleSet.mono hpoi_eq)
    rw [← hpoisson_eq, ← hnorm_sq_eq]
    exact hCf_le
  have hlower : classicalNormEstimate φ ≤ ‖discCompositionOp φ hself‖ := by
    have h1 := Real.sqrt_le_sqrt hlower_sq
    have hc_nn : 0 ≤ classicalNormEstimate φ := by
      rw [classicalNormEstimate_def]
      exact Real.sqrt_nonneg _
    rwa [Real.sqrt_sq hc_nn, Real.sqrt_sq (norm_nonneg _)] at h1
  exact le_antisymm hupper hlower

/-! ### Part 2: Cowen–MacCluer Theorem 9.4 for `deddensThirdMap` (Remark 5.6) -/

private noncomputable def mobiusSymbol (w : ℝ) (z : ℂ) : ℂ :=
  ((w : ℂ) - z) / (1 - (w : ℂ) * z)

private noncomputable def mobiusWeight (w : ℝ) (z : ℂ) : ℂ :=
  (Real.sqrt (1 - w ^ 2) : ℂ) / (1 - (w : ℂ) * z)

private lemma one_sub_ofReal_mul_ne_zero {w : ℝ} (hw : |w| < 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - (w : ℂ) * z ≠ 0 := by
  intro h0
  have heq : (w : ℂ) * z = 1 := (sub_eq_zero.mp h0).symm
  have hnorm := congrArg norm heq
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_one] at hnorm
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  nlinarith [abs_nonneg w, norm_nonneg z]

private lemma isDiscSelfMap_mobiusSymbol {w : ℝ} (hw : |w| < 1) :
    IsDiscSelfMap (mobiusSymbol w) := by
  refine isDiscSelfMap_iff.mpr ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · exact (((differentiableAt_const (w : ℂ)).sub differentiableAt_id).div
      ((differentiableAt_const (1 : ℂ)).sub
        ((differentiableAt_const (w : ℂ)).mul differentiableAt_id))
      (one_sub_ofReal_mul_ne_zero hw hz)).differentiableWithinAt
  · rw [mem_ball_zero_iff]
    dsimp [mobiusSymbol]
    rw [norm_div]
    have hden_ne : 1 - (w : ℂ) * z ≠ 0 := one_sub_ofReal_mul_ne_zero hw hz
    have hden_pos : 0 < ‖1 - (w : ℂ) * z‖ := norm_pos_iff.mpr hden_ne
    rw [div_lt_one hden_pos]
    have hw_sq : w ^ 2 < 1 := by nlinarith [abs_lt.mp hw]
    have hz_sq : ‖z‖ ^ 2 < 1 := by
      have := mem_ball_zero_iff.mp hz
      nlinarith [norm_nonneg z]
    have hdiff_sq : ‖1 - (w : ℂ) * z‖ ^ 2 - ‖(w : ℂ) - z‖ ^ 2 =
        (1 - w ^ 2) * (1 - ‖z‖ ^ 2) := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
        Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
        add_zero]
      ring
    have hpos : 0 < (1 - w ^ 2) * (1 - ‖z‖ ^ 2) := mul_pos (sub_pos.mpr hw_sq) (sub_pos.mpr hz_sq)
    have hlt_sq : ‖(w : ℂ) - z‖ ^ 2 < ‖1 - (w : ℂ) * z‖ ^ 2 := by linarith
    nlinarith [norm_nonneg ((w : ℂ) - z), norm_nonneg (1 - (w : ℂ) * z)]

private lemma isBoundedHolomorphicOn_mobiusWeight {w : ℝ} (hw : |w| < 1) :
    Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (mobiusWeight w) := by
  refine ⟨fun z hz ↦ ?_, Real.sqrt (1 - w ^ 2) / (1 - |w|), by
      have : 0 < 1 - |w| := sub_pos.mpr hw
      exact div_nonneg (Real.sqrt_nonneg _) this.le, fun z hz ↦ ?_⟩
  · exact ((differentiableAt_const _).div
      ((differentiableAt_const (1 : ℂ)).sub
        ((differentiableAt_const (w : ℂ)).mul differentiableAt_id))
      (one_sub_ofReal_mul_ne_zero hw hz)).differentiableWithinAt
  · dsimp [mobiusWeight]
    have hden_lb : 1 - |w| ≤ ‖1 - (w : ℂ) * z‖ := by
      have htri := norm_sub_norm_le 1 ((w : ℂ) * z)
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs] at htri
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      nlinarith [abs_nonneg w]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (sub_pos.mpr hw) hden_lb

private noncomputable def mobiusUnitary (w : ℝ) (hw : |w| < 1) :
    TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  PaperLib.HardySpace.weightedCompositionOp
    (mobiusWeight w) (isBoundedHolomorphicOn_mobiusWeight hw)
    (mobiusSymbol w) (isDiscSelfMap_mobiusSymbol hw).differentiableOn
    (isDiscSelfMap_mobiusSymbol hw).mapsTo

private lemma mobiusUnitary_comp_self {w : ℝ} (hw : |w| < 1) :
    (mobiusUnitary w hw).comp (mobiusUnitary w hw) =
      ContinuousLinearMap.id ℂ TauCeti.HardySpace := by
  ext x : 1
  rw [← sub_eq_zero, ← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsub : ((mobiusUnitary w hw).comp (mobiusUnitary w hw) x - x).diskFunction z =
      ((mobiusUnitary w hw).comp (mobiusUnitary w hw) x).diskFunction z - x.diskFunction z := by
    rw [sub_eq_add_neg, TauCeti.HardySpace.diskFunction_add _ _ hz1, ← neg_one_smul ℂ x,
      TauCeti.HardySpace.diskFunction_smul, neg_one_mul, ← sub_eq_add_neg]
  rw [ContinuousLinearMap.id_apply, Pi.zero_apply, hsub, ContinuousLinearMap.comp_apply,
    mobiusUnitary, PaperLib.HardySpace.diskFunction_weightedCompositionOp _ _ _ _ hz,
    PaperLib.HardySpace.diskFunction_weightedCompositionOp _ _ _ _
      ((isDiscSelfMap_mobiusSymbol hw).mapsTo hz)]
  have hw_sq : (1 : ℝ) - w ^ 2 ≠ 0 := by nlinarith [abs_lt.mp hw]
  have hc : ((1 - w ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hw_sq
  have h1 : 1 - (w : ℂ) * z ≠ 0 := one_sub_ofReal_mul_ne_zero hw hz
  have h2 : 1 - (w : ℂ) * mobiusSymbol w z ≠ 0 :=
    one_sub_ofReal_mul_ne_zero hw ((isDiscSelfMap_mobiusSymbol hw).mapsTo hz)
  have hden_eq_sq : 1 - (w : ℂ) * z - (w : ℂ) * ((w : ℂ) - z) = ((1 - w ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hsym : mobiusSymbol w (mobiusSymbol w z) = z := by
    dsimp [mobiusSymbol] at h2 ⊢
    field_simp [h1]
    rw [hden_eq_sq, div_eq_iff hc]
    push_cast
    ring
  have hwt : mobiusWeight w z * mobiusWeight w (mobiusSymbol w z) = 1 := by
    dsimp [mobiusWeight, mobiusSymbol] at h2 ⊢
    have hsq_pow : ((Real.sqrt (1 - w ^ 2) : ℂ) ^ 2) = ((1 - w ^ 2 : ℝ) : ℂ) := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by nlinarith [abs_lt.mp hw])]
    field_simp [h1]
    rw [hden_eq_sq, hsq_pow, div_self hc]
  rw [hsym, ← mul_assoc, hwt, one_mul, sub_self]

private lemma adjoint_mobiusUnitary_reproducingKernel {w : ℝ} (hw : |w| < 1)
    (α : ball (0 : ℂ) 1) :
    (mobiusUnitary w hw).adjoint (TauCeti.HardySpace.reproducingKernel α) =
      mobiusUnitary w hw (TauCeti.HardySpace.reproducingKernel α) := by
  rw [← sub_eq_zero, ← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsub : ((mobiusUnitary w hw).adjoint (TauCeti.HardySpace.reproducingKernel α) -
      mobiusUnitary w hw (TauCeti.HardySpace.reproducingKernel α)).diskFunction z =
      ((mobiusUnitary w hw).adjoint (TauCeti.HardySpace.reproducingKernel α)).diskFunction z -
        (mobiusUnitary w hw (TauCeti.HardySpace.reproducingKernel α)).diskFunction z := by
    rw [sub_eq_add_neg, TauCeti.HardySpace.diskFunction_add _ _ hz1, ← neg_one_smul ℂ _,
      TauCeti.HardySpace.diskFunction_smul, neg_one_mul, ← sub_eq_add_neg]
  rw [Pi.zero_apply, hsub, mobiusUnitary,
    PaperLib.HardySpace.adjoint_weightedCompositionOp_reproducingKernel,
    TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_reproducingKernel _ hz1,
    PaperLib.HardySpace.diskFunction_weightedCompositionOp _ _ _ _ hz,
    TauCeti.HardySpace.diskFunction_reproducingKernel _
      (mem_ball_zero_iff.mp ((isDiscSelfMap_mobiusSymbol hw).mapsTo hz))]
  have h1 : 1 - (w : ℂ) * z ≠ 0 := one_sub_ofReal_mul_ne_zero hw hz
  have h2 : 1 - (w : ℂ) * (α : ℂ) ≠ 0 := one_sub_ofReal_mul_ne_zero hw α.2
  have h2' : 1 - (w : ℂ) * starRingEnd ℂ (α : ℂ) ≠ 0 := by
    have : starRingEnd ℂ (1 - (w : ℂ) * (α : ℂ)) = 1 - (w : ℂ) * starRingEnd ℂ (α : ℂ) := by
      simp
    rw [← this]
    exact (map_ne_zero (starRingEnd ℂ)).mpr h2
  have hdenL : 1 - starRingEnd ℂ (mobiusSymbol w (α : ℂ)) * z ≠ 0 := by
    intro h0
    have hnorm := congrArg norm (sub_eq_zero.mp h0).symm
    rw [norm_mul, Complex.norm_conj, norm_one] at hnorm
    have hm := mem_ball_zero_iff.mp ((isDiscSelfMap_mobiusSymbol hw).mapsTo α.2)
    nlinarith [norm_nonneg (mobiusSymbol w (α : ℂ)), norm_nonneg z]
  have hdenR : 1 - starRingEnd ℂ (α : ℂ) * mobiusSymbol w z ≠ 0 := by
    intro h0
    have hnorm := congrArg norm (sub_eq_zero.mp h0).symm
    rw [norm_mul, Complex.norm_conj, norm_one] at hnorm
    have hα := mem_ball_zero_iff.mp α.2
    have hm := mem_ball_zero_iff.mp ((isDiscSelfMap_mobiusSymbol hw).mapsTo hz)
    nlinarith [norm_nonneg (α : ℂ), norm_nonneg (mobiusSymbol w z)]
  have hconj_wt : starRingEnd ℂ (mobiusWeight w (α : ℂ)) =
      (Real.sqrt (1 - w ^ 2) : ℂ) / (1 - (w : ℂ) * starRingEnd ℂ (α : ℂ)) := by
    dsimp [mobiusWeight]
    simp
  have hconj_sym : starRingEnd ℂ (mobiusSymbol w (α : ℂ)) =
      ((w : ℂ) - starRingEnd ℂ (α : ℂ)) / (1 - (w : ℂ) * starRingEnd ℂ (α : ℂ)) := by
    dsimp [mobiusSymbol]
    simp
  rw [hconj_wt, hconj_sym]
  dsimp [mobiusWeight, mobiusSymbol] at hdenR ⊢
  rw [sub_eq_zero]
  field_simp [h2', h1]
  ring

private lemma adjoint_mobiusUnitary {w : ℝ} (hw : |w| < 1) :
    (mobiusUnitary w hw).adjoint = mobiusUnitary w hw := by
  ext x : 1
  rw [← sub_eq_zero, ← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
  intro α hα
  have hα1 : ‖α‖ < 1 := mem_ball_zero_iff.mp hα
  have hsub : ((mobiusUnitary w hw).adjoint x - mobiusUnitary w hw x).diskFunction α =
      ((mobiusUnitary w hw).adjoint x).diskFunction α - (mobiusUnitary w hw x).diskFunction α := by
    rw [sub_eq_add_neg, TauCeti.HardySpace.diskFunction_add _ _ hα1, ← neg_one_smul ℂ _,
      TauCeti.HardySpace.diskFunction_smul, neg_one_mul, ← sub_eq_add_neg]
  rw [Pi.zero_apply, hsub, ← TauCeti.HardySpace.inner_reproducingKernel ⟨α, hα⟩,
    ← TauCeti.HardySpace.inner_reproducingKernel ⟨α, hα⟩,
    ContinuousLinearMap.adjoint_inner_right,
    ← adjoint_mobiusUnitary_reproducingKernel hw ⟨α, hα⟩,
    ContinuousLinearMap.adjoint_inner_left, sub_self]

private lemma norm_mobiusUnitary {w : ℝ} (hw : |w| < 1) (x : TauCeti.HardySpace) :
    ‖mobiusUnitary w hw x‖ = ‖x‖ := by
  have hsq : ‖mobiusUnitary w hw x‖ ^ 2 = ‖x‖ ^ 2 := by
    calc ‖mobiusUnitary w hw x‖ ^ 2
        = (⟪mobiusUnitary w hw x, mobiusUnitary w hw x⟫_ℂ).re := by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
      _ = (⟪x, (mobiusUnitary w hw).adjoint (mobiusUnitary w hw x)⟫_ℂ).re := by
          rw [ContinuousLinearMap.adjoint_inner_right]
      _ = (⟪x, (mobiusUnitary w hw).comp (mobiusUnitary w hw) x⟫_ℂ).re := by
          rw [adjoint_mobiusUnitary, ContinuousLinearMap.comp_apply]
      _ = (⟪x, x⟫_ℂ).re := by rw [mobiusUnitary_comp_self, ContinuousLinearMap.id_apply]
      _ = ‖x‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

private lemma norm_comp_mobiusUnitary (T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)
    {w₁ w₂ : ℝ} (h₁ : |w₁| < 1) (h₂ : |w₂| < 1) :
    ‖((mobiusUnitary w₁ h₁).comp T).comp (mobiusUnitary w₂ h₂)‖ = ‖T‖ := by
  let V₁ := mobiusUnitary w₁ h₁
  let V₂ := mobiusUnitary w₂ h₂
  have hle : ‖(V₁.comp T).comp V₂‖ ≤ ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, norm_mobiusUnitary]
    calc ‖T (V₂ x)‖ ≤ ‖T‖ * ‖V₂ x‖ := T.le_opNorm (V₂ x)
      _ = ‖T‖ * ‖x‖ := by rw [norm_mobiusUnitary]
  have hge : ‖T‖ ≤ ‖(V₁.comp T).comp V₂‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hV2 : V₂ (V₂ x) = x := by
      rw [← ContinuousLinearMap.comp_apply, mobiusUnitary_comp_self, ContinuousLinearMap.id_apply]
    have hnorm : ‖T x‖ = ‖((V₁.comp T).comp V₂) (V₂ x)‖ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hV2, norm_mobiusUnitary]
    rw [hnorm]
    calc ‖((V₁.comp T).comp V₂) (V₂ x)‖ ≤ ‖(V₁.comp T).comp V₂‖ * ‖V₂ x‖ :=
          ((V₁.comp T).comp V₂).le_opNorm (V₂ x)
      _ = ‖(V₁.comp T).comp V₂‖ * ‖x‖ := by rw [norm_mobiusUnitary]
  exact le_antisymm hle hge

/-- `deddensThirdMap` is an analytic self-map of $\mathbb{D}$ (`bddCO.tex:777`). -/
theorem isDiscSelfMap_deddensThirdMap : IsDiscSelfMap deddensThirdMap := by
  refine isDiscSelfMap_iff.mpr ⟨fun z _ ↦ ?_, fun z hz ↦ ?_⟩
  · rw [show deddensThirdMap = fun z : ℂ ↦ (1 / 3 : ℂ) * (1 + z) by
      ext w; exact deddensThirdMap_apply w]
    exact ((differentiableAt_const _).mul
      ((differentiableAt_const _).add differentiableAt_id)).differentiableWithinAt
  · rw [mem_ball_zero_iff, deddensThirdMap_apply, norm_mul,
      show ‖(1 / 3 : ℂ)‖ = 1 / 3 by norm_num]
    have hnorm : ‖1 + z‖ ≤ 1 + ‖z‖ := by simpa [norm_one] using norm_add_le (1 : ℂ) z
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    linarith

/-- **Cowen–MacCluer Theorem 9.4 (`bddCO.tex:859-862`, Remark 5.6)**: the exact operator norm
of the composition operator on $H^2(\mathbb{D})$ induced by Deddens's affine symbol
`deddensThirdMap z = (1 + z) / 3` is
$$\|C_\varphi\| = \sqrt{\frac{6}{3 + \sqrt{5}}}.$$ -/
theorem norm_discCompositionOp_deddensThirdMap :
    ‖discCompositionOp deddensThirdMap isDiscSelfMap_deddensThirdMap‖ =
      Real.sqrt (6 / (3 + Real.sqrt 5)) := by
  let w₂ : ℝ := (3 - Real.sqrt 5) / 2
  let w₁ : ℝ := w₂ ^ 2
  have h5_gt : (2 : ℝ) < Real.sqrt 5 := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [h4]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h5_lt : Real.sqrt 5 < 3 := by
    have h9 : (3 : ℝ) = Real.sqrt 9 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    rw [h9]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hw₂_pos : 0 < w₂ := by dsimp [w₂]; linarith
  have hw₂_lt : w₂ < 1 / 2 := by dsimp [w₂]; linarith
  have hw₂_abs : |w₂| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hw₁_pos : 0 < w₁ := sq_pos_of_pos hw₂_pos
  have hw₁_lt : w₁ < 1 := by dsimp [w₁]; nlinarith
  have hw₁_abs : |w₁| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hw_quad : w₁ = 3 * w₂ - 1 := by
    dsimp [w₁, w₂]
    nlinarith [h5_sq]
  have hw_sum : 1 + w₁ = 3 * w₂ := by linarith
  have hval_eq : 3 * w₂ = 6 / (3 + Real.sqrt 5) := by
    dsimp [w₂]
    have hden : 3 + Real.sqrt 5 ≠ 0 := by linarith
    field_simp [hden]
    nlinarith [h5_sq]
  have hratio_eq : (1 - w₁ ^ 2) / (1 - w₂ ^ 2) = 6 / (3 + Real.sqrt 5) := by
    have hw2_ne : 1 - w₂ ^ 2 ≠ 0 := by nlinarith
    rw [← hval_eq, ← hw_sum]
    change (1 - (w₂ ^ 2) ^ 2) / (1 - w₂ ^ 2) = 1 + w₂ ^ 2
    field_simp [hw2_ne]
    ring
  let ψ : ℂ → ℂ := fun z ↦ (w₂ : ℂ) * z
  have hψ_self : IsDiscSelfMap ψ := by
    refine isDiscSelfMap_iff.mpr ⟨by fun_prop, fun z hz ↦ ?_⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw₂_pos.le]
    nlinarith [mem_ball_zero_iff.mp hz]
  let c : ℝ := Real.sqrt (6 / (3 + Real.sqrt 5))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hop_eq :
      ((mobiusUnitary w₁ hw₁_abs).comp
          (discCompositionOp deddensThirdMap isDiscSelfMap_deddensThirdMap)).comp
        (mobiusUnitary w₂ hw₂_abs) = (c : ℂ) • discCompositionOp ψ hψ_self := by
    ext x : 1
    rw [← sub_eq_zero, ← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hsub : (((mobiusUnitary w₁ hw₁_abs).comp
          (discCompositionOp deddensThirdMap isDiscSelfMap_deddensThirdMap)).comp
        (mobiusUnitary w₂ hw₂_abs) x - ((c : ℂ) • discCompositionOp ψ hψ_self) x).diskFunction z =
        (((mobiusUnitary w₁ hw₁_abs).comp
          (discCompositionOp deddensThirdMap isDiscSelfMap_deddensThirdMap)).comp
        (mobiusUnitary w₂ hw₂_abs) x).diskFunction z -
          ((c : ℂ) • (discCompositionOp ψ hψ_self x)).diskFunction z := by
      rw [smul_apply, sub_eq_add_neg,
        TauCeti.HardySpace.diskFunction_add _ _ hz1, ← neg_one_smul ℂ _,
        TauCeti.HardySpace.diskFunction_smul, neg_one_mul, ← sub_eq_add_neg]
    rw [Pi.zero_apply, hsub, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      mobiusUnitary, PaperLib.HardySpace.diskFunction_weightedCompositionOp _ _ _ _ hz,
      diskFunction_discCompositionOp _ _ ((isDiscSelfMap_mobiusSymbol hw₁_abs).mapsTo hz),
      mobiusUnitary, PaperLib.HardySpace.diskFunction_weightedCompositionOp _ _ _ _
        (isDiscSelfMap_deddensThirdMap.mapsTo ((isDiscSelfMap_mobiusSymbol hw₁_abs).mapsTo hz)),
      TauCeti.HardySpace.diskFunction_smul, diskFunction_discCompositionOp hψ_self x hz]
    have hden1 : 1 - (w₁ : ℂ) * z ≠ 0 := one_sub_ofReal_mul_ne_zero hw₁_abs hz
    have hden2 : 1 - (w₂ : ℂ) * deddensThirdMap (mobiusSymbol w₁ z) ≠ 0 :=
      one_sub_ofReal_mul_ne_zero hw₂_abs
        (isDiscSelfMap_deddensThirdMap.mapsTo ((isDiscSelfMap_mobiusSymbol hw₁_abs).mapsTo hz))
    have hw1_c : (w₁ : ℂ) = (w₂ : ℂ) ^ 2 := by dsimp [w₁]; push_cast; ring
    have hw2_sq : (w₂ : ℂ) ^ 2 = 3 * (w₂ : ℂ) - 1 := by
      exact_mod_cast (by linarith [hw_quad, show w₁ = w₂ ^ 2 from rfl] : w₂ ^ 2 = 3 * w₂ - 1)
    have hden_wt : (1 - (w₁ : ℂ) * z) *
        (1 - (w₂ : ℂ) * deddensThirdMap (mobiusSymbol w₁ z)) = 1 - (w₂ : ℂ) ^ 2 := by
      rw [deddensThirdMap_apply]
      dsimp [mobiusSymbol]
      field_simp [hden1]
      rw [hw1_c, hw2_sq]
      ring_nf
      rw [hw2_sq]
      ring
    have h1w2_ne : (1 - (w₂ : ℂ) ^ 2) ≠ 0 := by
      have : 1 - w₂ ^ 2 ≠ 0 := by nlinarith
      exact_mod_cast this
    have harg_eq : mobiusSymbol w₂ (deddensThirdMap (mobiusSymbol w₁ z)) = ψ z := by
      have hden_eq : 1 - (w₂ : ℂ) * deddensThirdMap (mobiusSymbol w₁ z) =
          (1 - (w₂ : ℂ) ^ 2) / (1 - (w₁ : ℂ) * z) :=
        eq_div_of_mul_eq hden1 (by rw [mul_comm]; exact hden_wt)
      dsimp [mobiusSymbol, ψ] at hden_eq ⊢
      rw [hden_eq, deddensThirdMap_apply]
      field_simp [hden1, h1w2_ne]
      rw [hw1_c, hw2_sq]
      ring
    have hwt_eq : mobiusWeight w₁ z * mobiusWeight w₂ (deddensThirdMap (mobiusSymbol w₁ z)) =
        (c : ℂ) := by
      have hc_eq : c = Real.sqrt (1 - w₁ ^ 2) * Real.sqrt (1 - w₂ ^ 2) / (1 - w₂ ^ 2) := by
        dsimp [c]
        rw [← hratio_eq, Real.sqrt_div (by nlinarith)]
        have hpos2 : 0 < 1 - w₂ ^ 2 := by nlinarith
        have hsq_rt : Real.sqrt (1 - w₂ ^ 2) * Real.sqrt (1 - w₂ ^ 2) = 1 - w₂ ^ 2 :=
          Real.mul_self_sqrt hpos2.le
        rw [div_eq_div_iff (Real.sqrt_ne_zero'.mpr hpos2) hpos2.ne']
        calc Real.sqrt (1 - w₁ ^ 2) * (1 - w₂ ^ 2)
            = Real.sqrt (1 - w₁ ^ 2) * (Real.sqrt (1 - w₂ ^ 2) * Real.sqrt (1 - w₂ ^ 2)) := by
              rw [hsq_rt]
          _ = Real.sqrt (1 - w₁ ^ 2) * Real.sqrt (1 - w₂ ^ 2) * Real.sqrt (1 - w₂ ^ 2) := by
              ring
      dsimp [mobiusWeight]
      rw [div_mul_div_comm, hden_wt, hc_eq]
      push_cast
      ring
    rw [harg_eq, ← mul_assoc, hwt_eq, sub_self]
  have hψ_norm : ‖discCompositionOp ψ hψ_self‖ = 1 := by
    have hup : ‖discCompositionOp ψ hψ_self‖ ≤ 1 := by
      have h := TauCeti.HardySpace.norm_compositionOp_le hψ_self.differentiableOn hψ_self.mapsTo
      simpa [ψ, discCompositionOp_def] using h
    have hlo : 1 ≤ ‖discCompositionOp ψ hψ_self‖ := by
      have he0 : discCompositionOp ψ hψ_self (TauCeti.hardyBasis 0) =
          TauCeti.hardyBasis 0 := by
        rw [← sub_eq_zero, ← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
        intro z hz
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        rw [Pi.zero_apply, sub_eq_add_neg, TauCeti.HardySpace.diskFunction_add _ _ hz1,
          ← neg_one_smul ℂ _, TauCeti.HardySpace.diskFunction_smul, neg_one_mul,
          diskFunction_discCompositionOp hψ_self _ hz]
        simp only [TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero, add_neg_cancel]
      have hle := (discCompositionOp ψ hψ_self).le_opNorm (TauCeti.hardyBasis 0)
      rw [he0, TauCeti.norm_hardyBasis, mul_one] at hle
      exact hle
    exact le_antisymm hup hlo
  rw [← norm_comp_mobiusUnitary (discCompositionOp deddensThirdMap isDiscSelfMap_deddensThirdMap)
      hw₁_abs hw₂_abs,
    hop_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, hψ_norm, mul_one]

end Papers.arxiv_2509_14655
