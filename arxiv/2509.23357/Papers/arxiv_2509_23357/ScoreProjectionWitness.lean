module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kharitenko, Zebang Shen, Riccardo de
   Santi, Niao He, Florian Doerfler, "Landing with the Score: Riemannian Optimization through
   Denoising", arXiv:2509.23357 (v2), https://arxiv.org/abs/2509.23357. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23357.ScoreProjection

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AreaFormula.Integral

/-!
# Unit-Circle Non-Vacuity Witness and Vanishing-Density Erratum

Formalizes the unit-circle uniform-measure non-vacuity witness for Section 3 Theorem 1 and
Corollary 2, together with the $\mathbb{S}^1$ vanishing-density counterexample refuting Theorem 1
and Corollary 2 without strict positivity $\rho > 0$ on $\mathcal{M}$
(`iclr2026_conference_camera.tex:497,2028`), inside `namespace Papers.«arxiv-2509.23357»` under
standard
Lean axioms.

## Main declarations

- `manifoldVolume_unitCircle_univ`, `unitCircleUniformMeasure`,
  `isProbabilityMeasure_unitCircleUniformMeasure`, `hasSmoothManifoldDensity_unitCircle_uniform`,
  `unitCircle_uniformScoreProjection_witness`: unit-circle uniform measure and joint witness.
- `unitCircleVanishingDensity`, `unitCircleVanishingMeasure`,
  `erratum_uniformScoreProjection_vanishingDensity`: counterexample on $\mathbb{S}^1$ with
  $\rho_0(y) = (2\pi)^{-1}(1 - y_0)$ and $\mathrm{supp}\,\mu_0 = \mathbb{S}^1$ where
  $\rho_0(1, 0) = 0$ and $\langle e_2, P_\sigma(e_1) e_2\rangle \ge 2 \neq 1$, refuting Theorem 1
  and Corollary 2 without $\forall p \in \mathcal{M},\ 0 < \rho(p)$
  (`iclr2026_conference_camera.tex:497,2028`).
-/

public section

namespace Papers.arxiv_2509_23357

open Asymptotics Filter Function Manifold MeasureTheory Metric ProbabilityTheory Real Set
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace Topology

noncomputable section

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 1. Asymptotic Tail Helpers and Unit-Circle Uniform Witness -/

private lemma tendsto_mul_abs_log_cube_zero :
    Tendsto (fun σ : ℝ ↦ σ * |Real.log σ| ^ 3) (𝓝[>] 0) (𝓝 0) := by
  have h64 : Tendsto (fun σ : ℝ ↦ 64 * σ ^ ((1 : ℝ) / 4)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : ContinuousAt (fun σ : ℝ ↦ 64 * σ ^ ((1 : ℝ) / 4)) 0 := continuousAt_const.mul
      (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inr (by norm_num)))
    simpa [Real.zero_rpow (by norm_num : (1 : ℝ) / 4 ≠ 0)] using
      h0.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h64
    (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun σ hσ ↦
      mul_nonneg hσ.1.le (pow_nonneg (abs_nonneg _) 3))
    (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun σ hσ ↦
      mul_abs_log_cube_le_rpow_quarter hσ.1 hσ.2)

private lemma inv_pow_mul_exp_neg_div_isBigO (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (fun σ : ℝ ↦ (σ ^ m)⁻¹ * Real.exp (-δ / (2 * σ ^ 2))) =O[𝓝[>] (0 : ℝ)]
      (fun σ : ℝ ↦ σ * |Real.log σ| ^ 3) := by
  let N : ℕ := m + 1; let B : ℝ := (Nat.factorial N : ℝ) * (2 / δ) ^ N
  refine IsBigO.of_bound B ?_
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with σ hσ
  have hσ_pos := hσ.1; have hσ_lt1 := hσ.2.trans (Real.exp_lt_one_iff.mpr (by norm_num))
  set u : ℝ := δ / (2 * σ ^ 2); have hu_pos : 0 < u := div_pos hδ (by positivity)
  have hfac : (0 : ℝ) < (Nat.factorial N : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hexp_neg : Real.exp (-u) ≤ B * (σ ^ 2) ^ N := by
    rw [Real.exp_neg]; refine (inv_anti₀ (div_pos (pow_pos hu_pos N) hfac)
      (Real.pow_div_factorial_le_exp u hu_pos.le N)).trans_eq ?_
    dsimp [u, B]
    rw [inv_div, div_pow, div_pow, mul_pow]; field_simp [hδ.ne', hσ_pos.ne', hfac.ne']
  have hpow : (σ ^ m)⁻¹ * (σ ^ 2) ^ N = σ ^ (m + 2) := by
    rw [← pow_mul, show 2 * N = m + (m + 2) by dsimp [N]; omega, pow_add]; field_simp [hσ_pos.ne']
  have hlog_ge : 1 ≤ |Real.log σ| ^ 3 := one_le_pow₀ (by
    linarith [neg_le_abs (Real.log σ),
      (show Real.log σ < -1 by simpa [Real.log_exp] using Real.log_lt_log hσ_pos hσ.2)])
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (σ ^ m)⁻¹ * Real.exp (-δ / (2 * σ ^ 2))
      = (σ ^ m)⁻¹ * Real.exp (-u) := by dsimp [u]; rw [← neg_div]
    _ ≤ (σ ^ m)⁻¹ * (B * (σ ^ 2) ^ N) := mul_le_mul_of_nonneg_left hexp_neg (by positivity)
    _ = B * σ ^ (m + 2) := by rw [← mul_assoc, mul_comm (σ ^ m)⁻¹ B, mul_assoc, hpow]
    _ ≤ B * (σ * |Real.log σ| ^ 3) := mul_le_mul_of_nonneg_left
        (((pow_le_pow_of_le_one hσ_pos.le hσ_lt1.le (by omega)).trans_eq (pow_one σ)).trans
          (le_mul_of_one_le_right hσ_pos.le hlog_ge)) (by positivity)

private def unitCircleParam (θ : ℝ) : E 2 :=
  Real.cos θ • EuclideanSpace.single 0 (1 : ℝ) + Real.sin θ • EuclideanSpace.single 1 (1 : ℝ)

private lemma unitCircleParam_apply0 (θ : ℝ) : unitCircleParam θ 0 = Real.cos θ := by
  simp [unitCircleParam, EuclideanSpace.single]

private lemma unitCircleParam_apply1 (θ : ℝ) : unitCircleParam θ 1 = Real.sin θ := by
  simp [unitCircleParam, EuclideanSpace.single]

private lemma unitCircleParam_mem (θ : ℝ) : unitCircleParam θ ∈ unitCircle := by
  rw [unitCircle_def, Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [unitCircleParam_apply0, unitCircleParam_apply1, Real.cos_sq_add_sin_sq]

private lemma hasDerivAt_unitCircleParam (θ : ℝ) :
    HasDerivAt unitCircleParam
      ((-Real.sin θ) • EuclideanSpace.single 0 (1 : ℝ) +
        Real.cos θ • EuclideanSpace.single 1 (1 : ℝ)) θ :=
  ((Real.hasDerivAt_cos θ).smul_const _).add ((Real.hasDerivAt_sin θ).smul_const _)

private lemma normDet_and_inj_fderiv_unitCircleParam (θ : ℝ) :
    (fderiv ℝ unitCircleParam θ).normDet = 1 ∧ Injective (fderiv ℝ unitCircleParam θ) := by
  set L : ℝ →L[ℝ] E 2 := fderiv ℝ unitCircleParam θ
  set v : E 2 := (-Real.sin θ) • EuclideanSpace.single 0 (1 : ℝ) +
    Real.cos θ • EuclideanSpace.single 1 (1 : ℝ)
  have hL_apply : ∀ t : ℝ, L t = t • v := fun t ↦ by
    rw [show L = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v from
      (hasDerivAt_unitCircleParam θ).hasFDerivAt.fderiv]; simp
  have hv_norm : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [v, EuclideanSpace.single, Real.sin_sq_add_cos_sq]
  have hgram : L.adjoint.comp L = ContinuousLinearMap.id ℝ ℝ := by
    refine ContinuousLinearMap.ext fun t ↦ ext_inner_left ℝ fun s ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.id_apply, hL_apply s, hL_apply t, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hv_norm]
    simp [RCLike.inner_apply, mul_comm]
  have hsq : L.normDet ^ 2 = 1 := by simpa [hgram] using ContinuousLinearMap.normDet_sq L
  refine ⟨by nlinarith [LinearMap.normDet_nonneg L.toLinearMap], fun s t hst ↦ ?_⟩
  have h0 : ‖(s - t) • v‖ = 0 := by
    rw [sub_smul, ← hL_apply s, ← hL_apply t, hst, sub_self, norm_zero]
  rw [norm_smul, hv_norm, mul_one, norm_eq_zero] at h0; exact sub_eq_zero.mp h0

private lemma unitCircleParam_image_Ioo :
    unitCircleParam '' Ioo (-Real.pi) Real.pi = unitCircle \ {!₂[(-1 : ℝ), 0]} := by
  ext y; constructor
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨unitCircleParam_mem θ, fun heq ↦ ?_⟩
    have hcos : Real.cos θ = -1 := by
      have h0 := congrFun (congrArg WithLp.ofLp heq) 0; simpa [unitCircleParam_apply0] using h0
    have hsin : Real.sin θ = 0 := by
      have h1 := congrFun (congrArg WithLp.ofLp heq) 1; simpa [unitCircleParam_apply1] using h1
    have harg := Complex.arg_cos_add_sin_mul_I ⟨hθ.1, hθ.2.le⟩
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin] at harg
    simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero,
      Complex.arg_neg_one] at harg
    linarith [hθ.2]
  · rintro ⟨hyM, hyne⟩
    have hyn : ‖y‖ = 1 := by simpa [unitCircle_def, Metric.mem_sphere, dist_zero_right] using hyM
    let z : ℂ := ⟨y 0, y 1⟩
    have hzn : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have h := EuclideanSpace.real_norm_sq_eq y; rw [hyn, one_pow, Fin.sum_univ_two] at h
      rw [show y 0 * y 0 + y 1 * y 1 = 1 by nlinarith, Real.sqrt_one]
    have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hzn; norm_num at hzn
    set θ : ℝ := z.arg
    have hθ_ne_pi : θ ≠ Real.pi := by
      intro hpi; obtain ⟨hy0_lt, hy1⟩ := Complex.arg_eq_pi_iff.mp hpi
      change y 0 < 0 at hy0_lt; change y 1 = 0 at hy1
      have h := EuclideanSpace.real_norm_sq_eq y; rw [hyn, one_pow, Fin.sum_univ_two, hy1] at h
      have hy0 : y 0 = -1 := by nlinarith
      apply hyne; ext i; fin_cases i <;> simp [hy0, hy1]
    refine ⟨θ, ⟨Complex.neg_pi_lt_arg z, lt_of_le_of_ne (Complex.arg_le_pi z) hθ_ne_pi⟩, ?_⟩
    ext i; fin_cases i
    · change unitCircleParam θ 0 = y 0; rw [unitCircleParam_apply0]
      simpa [θ, z, hzn] using Complex.cos_arg hz0
    · change unitCircleParam θ 1 = y 1; rw [unitCircleParam_apply1]
      simpa [θ, z, hzn] using Complex.sin_arg z

private lemma unitCircleParam_injOn : InjOn unitCircleParam (Ioo (-Real.pi) Real.pi) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  have hcos : Real.cos θ₁ = Real.cos θ₂ := by
    have h0 := congrFun (congrArg WithLp.ofLp heq) 0; simpa [unitCircleParam_apply0] using h0
  have hsin : Real.sin θ₁ = Real.sin θ₂ := by
    have h1 := congrFun (congrArg WithLp.ofLp heq) 1; simpa [unitCircleParam_apply1] using h1
  have h1 := Complex.arg_cos_add_sin_mul_I ⟨hθ₁.1, hθ₁.2.le⟩
  have h2 := Complex.arg_cos_add_sin_mul_I ⟨hθ₂.1, hθ₂.2.le⟩
  rw [← h1, ← h2, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin,
    Complex.ofReal_cos, Complex.ofReal_sin]

private lemma restrict_unitCircle_eq_diff :
    (μHE[1] : Measure (E 2)).restrict unitCircle =
      (μHE[1] : Measure (E 2)).restrict (unitCircle \ {!₂[(-1 : ℝ), 0]}) := by
  have h0 : (μHE[0] : Measure (E 2)) {!₂[(-1 : ℝ), 0]} = 1 := by
    rw [Measure.euclideanHausdorffMeasure_zero]; simp
  have hq_null : (μHE[1] : Measure (E 2)) {!₂[(-1 : ℝ), 0]} = 0 :=
    (Measure.euclideanHausdorffMeasure_zero_or_top (by decide : 0 < 1) _).resolve_right
      (by rw [h0]; exact ENNReal.one_ne_top)
  exact (Measure.restrict_congr_set (ae_eq_set.mpr ⟨by simp, measure_mono_null (fun x hx ↦ by
    simp only [Set.mem_sdiff, not_and, not_not] at hx; exact hx.2 hx.1) hq_null⟩)).symm

private lemma lintegral_manifoldVolume_unitCircle (f : E 2 → ℝ≥0∞) :
    ∫⁻ y, f y ∂(manifoldVolume 1 unitCircle) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, f (unitCircleParam θ) ∂volume := by
  rw [manifoldVolume_def, restrict_unitCircle_eq_diff, ← unitCircleParam_image_Ioo]
  have h1 := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul measurableSet_Ioo
    (fun θ _ ↦ (hasDerivAt_unitCircleParam θ).differentiableAt)
    (fun θ _ ↦ (normDet_and_inj_fderiv_unitCircleParam θ).2) unitCircleParam_injOn f
  rw [Module.finrank_self ℝ] at h1; rw [h1]
  exact setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by
    rw [(normDet_and_inj_fderiv_unitCircleParam θ).1, ENNReal.ofReal_one, one_mul]

private lemma integral_manifoldVolume_unitCircle {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : E 2 → F) :
    ∫ y, g y ∂(manifoldVolume 1 unitCircle) =
      ∫ θ in (-Real.pi)..Real.pi, g (unitCircleParam θ) := by
  rw [manifoldVolume_def, restrict_unitCircle_eq_diff, ← unitCircleParam_image_Ioo]
  have h1 := TauCeti.integral_image_eq_integral_normDet_fderiv_smul measurableSet_Ioo
    (fun θ _ ↦ (hasDerivAt_unitCircleParam θ).differentiableAt)
    (fun θ _ ↦ (normDet_and_inj_fderiv_unitCircleParam θ).2) unitCircleParam_injOn g
  rw [Module.finrank_self ℝ] at h1; rw [h1]
  rw [setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by
      rw [(normDet_and_inj_fderiv_unitCircleParam θ).1, one_smul],
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- The $1$-dimensional Hausdorff volume of the unit circle $\mathbb{S}^1 \subseteq \mathbb{R}^2$
equals $2\pi$. -/
theorem manifoldVolume_unitCircle_univ :
    manifoldVolume 1 unitCircle Set.univ = ENNReal.ofReal (2 * Real.pi) := by
  have h := lintegral_manifoldVolume_unitCircle (fun _ ↦ 1)
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul, Real.volume_Ioo] at h
  rw [h]; congr 1; ring

/-- Uniform probability measure $\mathrm{Unif}(\mathbb{S}^1)$ with constant density $(2\pi)^{-1}$
with respect to $\mathrm{Vol}_{\mathbb{S}^1}$. -/
def unitCircleUniformMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (manifoldVolume 1 unitCircle).withDensity (fun _ ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹))

/-- Definitional unfolding of `unitCircleUniformMeasure`. -/
theorem unitCircleUniformMeasure_def :
    unitCircleUniformMeasure =
      (manifoldVolume 1 unitCircle).withDensity (fun _ ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹)) := by
  rfl

/-- `unitCircleUniformMeasure` is a Borel probability measure on $\mathbb{R}^2$. -/
theorem isProbabilityMeasure_unitCircleUniformMeasure :
    IsProbabilityMeasure unitCircleUniformMeasure :=
  ⟨by rw [unitCircleUniformMeasure_def, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ, lintegral_const, manifoldVolume_unitCircle_univ,
        ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]⟩

/-- `unitCircleUniformMeasure` has smooth ($C^3$) strictly positive density $(2\pi)^{-1}$ on
$\mathbb{S}^1$. -/
theorem hasSmoothManifoldDensity_unitCircle_uniform :
    HasSmoothManifoldDensity 1 3 unitCircle unitCircleUniformMeasure
      (fun _ ↦ (2 * Real.pi)⁻¹) ∧
    ∀ p ∈ unitCircle, (0 : ℝ) < (2 * Real.pi)⁻¹ :=
  ⟨⟨rfl, fun _ _ ↦ by positivity, fun p _ ↦
    ⟨Set.univ, isOpen_univ, mem_univ p, fun _ ↦ (2 * Real.pi)⁻¹, contDiffOn_const,
      fun _ _ ↦ rfl⟩⟩, fun _ _ ↦ by positivity⟩

/-- Integration against `unitCircleUniformMeasure` reduces to the interval integral over
$(-\pi, \pi)$. -/
theorem integral_unitCircleUniformMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : EuclideanSpace ℝ (Fin 2) → F) :
    ∫ y, g y ∂unitCircleUniformMeasure =
      ∫ θ in (-Real.pi)..Real.pi,
        (2 * Real.pi)⁻¹ • g (Real.cos θ • EuclideanSpace.single 0 (1 : ℝ) +
          Real.sin θ • EuclideanSpace.single 1 (1 : ℝ)) := by
  rw [unitCircleUniformMeasure_def, integral_withDensity_eq_integral_toReal_smul
    measurable_const (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_manifoldVolume_unitCircle]
  exact intervalIntegral.integral_congr fun θ _ ↦ by
    rw [ENNReal.toReal_ofReal (by positivity)]; rfl

/-- Joint non-vacuity witness instantiating Theorem 1 (`uniformScoreProjectionJacobian`,
`uniformScoreProjectionJacobian_tweedie`) and Corollary 2 (`tendsto_scoreProjector_tangentProj`)
on the curved compact manifold $(\mathbb{S}^1, \mathrm{Unif}(\mathbb{S}^1))$ with radius
$\tau = 1/2 \in (0, 1)$. -/
theorem unitCircle_uniformScoreProjection_witness :
    (∃ K > 0, ∃ σBar > 0, ∀ σ ∈ Set.Ioo 0 σBar,
      ProjUniformApprox unitCircle (1 / 2) (K * (σ * |Real.log σ| ^ 3))
        (tweedieScore unitCircleUniformMeasure σ)) ∧
    Filter.Tendsto (fun σ ↦ scoreProjector unitCircleUniformMeasure σ unitCircleBase)
      (𝓝[>] 0) (𝓝 (tangentProj unitCircle unitCircleBase)) := by
  have : IsProbabilityMeasure unitCircleUniformMeasure :=
    isProbabilityMeasure_unitCircleUniformMeasure
  obtain ⟨hμ, hρ⟩ := hasSmoothManifoldDensity_unitCircle_uniform
  exact ⟨uniformScoreProjectionJacobian_tweedie unitCircle_nonempty isCompact_unitCircle
      (isEmbeddedSubmanifold_unitCircle 3) hμ hρ (by norm_num) (by
        rw [federerReachEdist_unitCircle]; exact ENNReal.ofReal_lt_one.mpr (by norm_num)),
    tendsto_scoreProjector_tangentProj unitCircle_nonempty isCompact_unitCircle
      (isEmbeddedSubmanifold_unitCircle 3) hμ hρ unitCircleBase_mem_unitCircle⟩

/-! ### 2. Vanishing-Density Erratum Counterexample on $\mathbb{S}^1$ -/

/-- Smooth nonnegative density $\rho_0(y) = (2\pi)^{-1}(1 - y_0)$ on $\mathbb{S}^1$, strictly
positive on $\mathbb{S}^1 \setminus \{(1, 0)\}$ and vanishing at $e_1 = (1, 0)$. -/
def unitCircleVanishingDensity (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * Real.pi)⁻¹ * (1 - y 0)

/-- Definitional unfolding of `unitCircleVanishingDensity`. -/
theorem unitCircleVanishingDensity_def (y : EuclideanSpace ℝ (Fin 2)) :
    unitCircleVanishingDensity y = (2 * Real.pi)⁻¹ * (1 - y 0) := by rfl

/-- Probability measure $\mu_0 = \rho_0\,\mathrm{d}\mathrm{Vol}_{\mathbb{S}^1}$ on $\mathbb{S}^1$
with full topological support $\mathrm{supp}\,\mu_0 = \mathbb{S}^1$ and density vanishing at
$e_1 = (1, 0)$. -/
def unitCircleVanishingMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (manifoldVolume 1 unitCircle).withDensity
    (fun y ↦ ENNReal.ofReal (unitCircleVanishingDensity y))

/-- Definitional unfolding of `unitCircleVanishingMeasure`. -/
theorem unitCircleVanishingMeasure_def :
    unitCircleVanishingMeasure =
      (manifoldVolume 1 unitCircle).withDensity
        (fun y ↦ ENNReal.ofReal (unitCircleVanishingDensity y)) := by rfl

private lemma unitCircleVanishing_integral_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E 2 → F) :
    ∫ y, g y ∂unitCircleVanishingMeasure =
      ∫ θ in (-Real.pi)..Real.pi,
        ((2 * Real.pi)⁻¹ * (1 - Real.cos θ)) • g (unitCircleParam θ) := by
  have hρ_cont : Continuous (fun y : E 2 ↦ ENNReal.ofReal (unitCircleVanishingDensity y)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul
      (continuous_const.sub (EuclideanSpace.proj 0).continuous))
  rw [unitCircleVanishingMeasure_def, integral_withDensity_eq_integral_toReal_smul
    hρ_cont.measurable (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_manifoldVolume_unitCircle]
  exact intervalIntegral.integral_congr fun θ _ ↦ by
    rw [unitCircleVanishingDensity_def, unitCircleParam_apply0,
      ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one θ)))]

private lemma unitCircleVanishing_ftc_identity {σ : ℝ} (hσ : 0 < σ) :
    ∫ θ in (-Real.pi)..Real.pi,
        Real.sin θ ^ 2 * ((1 - Real.cos θ) * Real.exp (-(1 - Real.cos θ) / σ ^ 2)) =
      σ ^ 2 * ∫ θ in (-Real.pi)..Real.pi,
        (1 + 2 * Real.cos θ) * ((1 - Real.cos θ) * Real.exp (-(1 - Real.cos θ) / σ ^ 2)) := by
  let Φ : ℝ → ℝ := fun θ ↦
    -(σ ^ 2) * Real.sin θ * (1 - Real.cos θ) * Real.exp (-(1 - Real.cos θ) / σ ^ 2)
  let Φ' : ℝ → ℝ := fun θ ↦
    Real.sin θ ^ 2 * ((1 - Real.cos θ) * Real.exp (-(1 - Real.cos θ) / σ ^ 2)) -
      σ ^ 2 * ((1 + 2 * Real.cos θ) * ((1 - Real.cos θ) * Real.exp (-(1 - Real.cos θ) / σ ^ 2)))
  have hderiv : ∀ θ : ℝ, HasDerivAt Φ (Φ' θ) θ := fun θ ↦ by
    have h1 := (Real.hasDerivAt_sin θ).const_mul (-(σ ^ 2))
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t) (Real.sin θ) θ :=
      ((hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ ↦ -(1 - Real.cos t) / σ ^ 2) (-Real.sin θ / σ ^ 2) θ :=
      (h2.neg.div_const (σ ^ 2)).congr_deriv (by ring)
    refine ((h1.mul h2).mul h3.exp).congr_deriv ?_
    dsimp only [Φ']; simp only [Pi.mul_apply]; field_simp [hσ.ne']; nlinarith [Real.sin_sq θ]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ)
    ((by fun_prop : Continuous Φ').intervalIntegrable (-Real.pi) Real.pi)
  rw [show Φ Real.pi = 0 by simp [Φ], show Φ (-Real.pi) = 0 by simp [Φ], sub_self,
    intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hftc
  linarith

private lemma one_sub_cos_bounds {θ : ℝ} (hθ : |θ| ≤ 1) :
    θ ^ 2 / 4 ≤ 1 - Real.cos θ ∧ 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  refine ⟨?_, by linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]⟩
  have hid : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hid]; set u := |θ| / 2; have hu_le : u ≤ 1 / 2 := by dsimp only [u]; linarith
  have hsin_ge : (3 / 4 : ℝ) * u ≤ |Real.sin (θ / 2)| := by
    by_cases hθ0 : θ = 0; · subst hθ0; simp [u]
    have hu_pos : 0 < u := div_pos (abs_pos.mpr hθ0) two_pos
    have hgt := Real.sin_gt_sub_cube hu_pos
    have h0le : 0 ≤ Real.sin u :=
      Real.sin_nonneg_of_nonneg_of_le_pi hu_pos.le (by linarith [Real.pi_gt_three])
    have hsin_u : |Real.sin (θ / 2)| = Real.sin u := by
      rcases le_total 0 θ with h0 | h0
      · rw [show θ / 2 = u by simp [u, abs_of_nonneg h0], abs_of_nonneg h0le]
      · rw [← abs_neg, ← Real.sin_neg, show -(θ / 2) = u by simp [u, abs_of_nonpos h0]; ring,
          abs_of_nonneg h0le]
    rw [hsin_u]; nlinarith [sq_nonneg u]
  have hsq : ((3 / 4 : ℝ) * u) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2))]; exact pow_le_pow_left₀ (by positivity) hsin_ge 2
  have hu_sq : u ^ 2 = θ ^ 2 / 4 := by dsimp only [u]; rw [div_pow, sq_abs]; norm_num
  nlinarith

private lemma unitCircleVanishing_support {U : Set (E 2)} (hU : IsOpen U)
    (hU_ne : (U ∩ unitCircle).Nonempty) : 0 < unitCircleVanishingMeasure U := by
  let ρ₀ := unitCircleVanishingDensity
  have hρ₀_cont : Continuous ρ₀ := continuous_const.mul
    (continuous_const.sub (EuclideanSpace.proj 0).continuous)
  have hcont : Continuous unitCircleParam :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  obtain ⟨q, hqU, hqM⟩ := hU_ne
  obtain ⟨θ₀, hθ₀_eq⟩ : ∃ θ₀ : ℝ, unitCircleParam θ₀ = q := by
    by_cases hq_neg : q = !₂[(-1 : ℝ), 0]
    · exact ⟨Real.pi, by rw [hq_neg]; ext i; fin_cases i <;>
        simp [unitCircleParam_apply0, unitCircleParam_apply1]⟩
    · have hmem : q ∈ unitCircle \ {!₂[(-1 : ℝ), 0]} := ⟨hqM, hq_neg⟩
      rw [← unitCircleParam_image_Ioo] at hmem; obtain ⟨θ, -, hθ⟩ := hmem; exact ⟨θ, hθ⟩
  have hpre_open : IsOpen (unitCircleParam ⁻¹' U) := hU.preimage hcont
  obtain ⟨ε, hε, hball_U⟩ := Metric.isOpen_iff.mp hpre_open θ₀ (by simpa [hθ₀_eq] using hqU)
  obtain ⟨t, ht_ball, hcos_ne1, hcos_ne_neg1⟩ :
      ∃ t ∈ Metric.ball θ₀ ε, Real.cos t ≠ 1 ∧ Real.cos t ≠ -1 := by
    by_cases h0 : Real.cos θ₀ ≠ 1 ∧ Real.cos θ₀ ≠ -1
    · exact ⟨θ₀, Metric.mem_ball_self hε, h0.1, h0.2⟩
    · set s := min (ε / 2) (1 / 2); have hs_pos : 0 < s := lt_min (half_pos hε) (by norm_num)
      have hs_le1 : s ≤ 1 := (min_le_right _ _).trans (by norm_num)
      have ht_b : θ₀ + s ∈ Metric.ball θ₀ ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Real.norm_of_nonneg hs_pos.le]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
      have hsc : Real.cos θ₀ = 1 ∨ Real.cos θ₀ = -1 := by
        push Not at h0; by_cases h1 : Real.cos θ₀ = 1; exacts [Or.inl h1, Or.inr (h0 h1)]
      have hsin0 : Real.sin θ₀ = 0 := by
        rcases hsc with h1 | h1 <;> nlinarith [Real.sin_sq_add_cos_sq θ₀]
      obtain ⟨hlo, hhi⟩ := one_sub_cos_bounds (by rwa [abs_of_pos hs_pos])
      refine ⟨θ₀ + s, ht_b, ?_, ?_⟩ <;>
        · rw [Real.cos_add, hsin0, zero_mul, sub_zero]
          rcases hsc with h1 | h1 <;> rw [h1] <;> nlinarith [sq_pos_of_pos hs_pos]
  have hmem_t : unitCircleParam t ∈ unitCircle \ {!₂[(-1 : ℝ), 0]} :=
    ⟨unitCircleParam_mem t, fun h ↦ hcos_ne_neg1
      (by simpa [unitCircleParam_apply0] using congrFun (congrArg WithLp.ofLp h) 0)⟩
  rw [← unitCircleParam_image_Ioo] at hmem_t; obtain ⟨θ₁, hθ₁_Ioo, hθ₁_eq⟩ := hmem_t
  have hρ_pos1 : 0 < ρ₀ (unitCircleParam θ₁) := by
    have hcos_θ₁ : Real.cos θ₁ = Real.cos t := by
      simpa [unitCircleParam_apply0] using congrFun (congrArg WithLp.ofLp hθ₁_eq) 0
    dsimp only [ρ₀]; rw [unitCircleVanishingDensity_def, unitCircleParam_apply0, hcos_θ₁]
    exact mul_pos (by positivity) (sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one t) hcos_ne1))
  have hW_open : IsOpen (Ioo (-Real.pi) Real.pi ∩ (unitCircleParam ⁻¹' U) ∩
      {θ | ρ₀ (unitCircleParam θ₁) / 2 < ρ₀ (unitCircleParam θ)}) :=
    (isOpen_Ioo.inter hpre_open).inter (isOpen_lt continuous_const (hρ₀_cont.comp hcont))
  obtain ⟨δw, hδw_pos, hδw_sub⟩ := Metric.isOpen_iff.mp hW_open θ₁
    ⟨⟨hθ₁_Ioo, show unitCircleParam θ₁ ∈ U by rw [hθ₁_eq]; exact hball_U ht_ball⟩,
      half_lt_self hρ_pos1⟩
  rw [unitCircleVanishingMeasure_def, withDensity_apply _ hU.measurableSet,
    ← lintegral_indicator hU.measurableSet, lintegral_manifoldVolume_unitCircle]
  have hpos_lhs : (0 : ℝ≥0∞) <
      ENNReal.ofReal (ρ₀ (unitCircleParam θ₁) / 2) * volume (Metric.ball θ₁ δw) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hρ_pos1)).ne'
      (by rw [Real.volume_ball]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  refine lt_of_lt_of_le hpos_lhs ?_
  calc ENNReal.ofReal (ρ₀ (unitCircleParam θ₁) / 2) * volume (Metric.ball θ₁ δw)
      = ∫⁻ _θ in Metric.ball θ₁ δw, ENNReal.ofReal (ρ₀ (unitCircleParam θ₁) / 2) ∂volume := by simp
    _ ≤ ∫⁻ θ in Metric.ball θ₁ δw, U.indicator (fun y ↦ ENNReal.ofReal (ρ₀ y))
          (unitCircleParam θ) ∂volume :=
        setLIntegral_mono' measurableSet_ball fun θ hθ ↦ by
          rw [indicator_of_mem (show unitCircleParam θ ∈ U from (hδw_sub hθ).1.2)]
          exact ENNReal.ofReal_le_ofReal (hδw_sub hθ).2.le
    _ ≤ ∫⁻ θ in Ioo (-Real.pi) Real.pi, U.indicator (fun y ↦ ENNReal.ofReal (ρ₀ y))
          (unitCircleParam θ) ∂volume :=
        lintegral_mono_set fun θ hθ ↦ (hδw_sub hθ).1.1

/-- Vanishing-density erratum counterexample on $\mathbb{S}^1$
(`iclr2026_conference_camera.tex:497,2028`):
the smooth probability measure $\mu_0 = (2\pi)^{-1}(1 - y_0)\,\mathrm{d}\mathrm{Vol}_{\mathbb{S}^1}$
satisfies $\mathrm{supp}\,\mu_0 = \mathbb{S}^1$ and $\rho_0 \in C^3(\mathbb{S}^1)$ with
$\rho_0(1, 0) = 0$, yet $\langle e_2, P_\sigma(e_1) e_2\rangle \ge 2$ for all sufficiently small
$\sigma > 0$ (whereas $\langle e_2, \mathrm{P}_{\mathrm{T}_{e_1}\mathbb{S}^1} e_2\rangle = 1$),
refuting both Corollary 2 and Theorem 1 without strict positivity $\rho > 0$ on $\mathcal{M}$. -/
theorem erratum_uniformScoreProjection_vanishingDensity :
    let μ₀ := unitCircleVanishingMeasure
    let ρ₀ := unitCircleVanishingDensity
    let e₂ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
    IsProbabilityMeasure μ₀ ∧
    HasSmoothManifoldDensity 1 3 unitCircle μ₀ ρ₀ ∧
    μ₀ unitCircleᶜ = 0 ∧
    (∀ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U → (U ∩ unitCircle).Nonempty → 0 < μ₀ U) ∧
    ρ₀ unitCircleBase = 0 ∧
    ⟪e₂, tangentProj unitCircle unitCircleBase e₂⟫ = 1 ∧
    (∃ σ₀ > 0, ∀ σ ∈ Set.Ioo 0 σ₀, (2 : ℝ) ≤ ⟪e₂, scoreProjector μ₀ σ unitCircleBase e₂⟫) ∧
    ¬ Filter.Tendsto (fun σ ↦ scoreProjector μ₀ σ unitCircleBase)
        (𝓝[>] 0) (𝓝 (tangentProj unitCircle unitCircleBase)) ∧
    ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      ¬ ∃ K > 0, ∃ σBar > 0, ∀ σ ∈ Set.Ioo 0 σBar, ∀ x ∈ tubularNhbd unitCircle τ,
        ‖posteriorMean μ₀ σ x - Metric.nearestPointProj unitCircle x‖ ≤
            K * (σ * |Real.log σ| ^ 3) ∧
        ‖(1 / σ ^ 2) • posteriorCov μ₀ σ x - projJacobian unitCircle x‖ ≤
            K * (σ * |Real.log σ| ^ 3) := by
  intro μ₀ ρ₀ e₂
  have hρ₀_nn : ∀ y ∈ unitCircle, 0 ≤ ρ₀ y := fun y hy ↦ by
    have hyn : ‖y‖ = 1 := by simpa [unitCircle_def, Metric.mem_sphere, dist_zero_right] using hy
    have hy0_abs : |y 0| ≤ 1 := by
      have h := PiLp.norm_apply_le y 0; rw [Real.norm_eq_abs, hyn] at h; exact h
    dsimp only [ρ₀]; rw [unitCircleVanishingDensity_def]
    exact mul_nonneg (by positivity) (by linarith [(abs_le.mp hy0_abs).2])
  have hρ₀_cd : ContDiff ℝ 3 ρ₀ :=
    contDiff_const.mul (contDiff_const.sub (EuclideanSpace.proj (0 : Fin 2) : E 2 →L[ℝ] ℝ).contDiff)
  have hprob : IsProbabilityMeasure μ₀ := ⟨by
    dsimp only [μ₀]; rw [unitCircleVanishingMeasure_def, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, lintegral_manifoldVolume_unitCircle]
    have hint_eq : ∫ θ in Ioo (-Real.pi) Real.pi, (2 * Real.pi)⁻¹ * (1 - Real.cos θ) = 1 := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub intervalIntegrable_const
          (Real.continuous_cos.intervalIntegrable _ _),
        intervalIntegral.integral_const, _root_.integral_cos]
      simp only [smul_eq_mul, Real.sin_pi, Real.sin_neg, sub_zero, neg_zero]
      field_simp [Real.pi_ne_zero]; ring
    have hint_Ioo : IntegrableOn (fun θ : ℝ ↦ (2 * Real.pi)⁻¹ * (1 - Real.cos θ))
        (Ioo (-Real.pi) Real.pi) volume :=
      (by fun_prop : Continuous fun θ : ℝ ↦
        (2 * Real.pi)⁻¹ * (1 - Real.cos θ)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hlint := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_Ioo
      (ae_of_all _ fun θ ↦ mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one θ)))
    have hcongr : ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (ρ₀ (unitCircleParam θ)) ∂volume =
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal ((2 * Real.pi)⁻¹ * (1 - Real.cos θ)) ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by
        dsimp only [ρ₀]; rw [unitCircleVanishingDensity_def, unitCircleParam_apply0]
    rw [hcongr, ← hlint, hint_eq, ENNReal.ofReal_one]⟩
  have : IsProbabilityMeasure μ₀ := hprob
  have hsmooth : HasSmoothManifoldDensity 1 3 unitCircle μ₀ ρ₀ :=
    ⟨rfl, hρ₀_nn, fun p _ ↦ ⟨Set.univ, isOpen_univ, mem_univ p, ρ₀, hρ₀_cd.contDiffOn,
      fun _ _ ↦ rfl⟩⟩
  have hcompl : μ₀ unitCircleᶜ = 0 := by
    have hMc := isClosed_unitCircle.measurableSet.compl
    rw [hsmooth.1, withDensity_apply _ hMc, manifoldVolume_def, Measure.restrict_restrict hMc,
      compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  have hρ_zero : ρ₀ unitCircleBase = 0 := by
    dsimp only [ρ₀]; rw [unitCircleVanishingDensity_def, unitCircleBase_def]; simp
  have htan_e2 : ⟪e₂, tangentProj unitCircle unitCircleBase e₂⟫ = 1 := by
    have he2_mem : e₂ ∈ tangentSubspace unitCircle unitCircleBase := by
      rw [mem_tangentSubspace_unitCircle_iff unitCircleBase_mem_unitCircle, PiLp.inner_apply,
        Fin.sum_univ_two]; simp [unitCircleBase_def, e₂]
    rw [tangentProj_def, Submodule.starProjection_eq_self_iff.mpr he2_mem,
      real_inner_self_eq_norm_sq, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₂]
  have hge2 : ∃ σ₀ > 0, ∀ σ ∈ Set.Ioo 0 σ₀,
      (2 : ℝ) ≤ ⟪e₂, scoreProjector μ₀ σ unitCircleBase e₂⟫ := by
    obtain ⟨σ₁, hσ₁, hσ₁_le⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      ((((inv_pow_mul_exp_neg_div_isBigO 3 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_left
        (32 * Real.pi * Real.exp 2)).trans_tendsto tendsto_mul_abs_log_cube_zero).eventually
        (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
    refine ⟨min σ₁ (1 / 2), lt_min hσ₁ (by norm_num), fun σ hσ ↦ ?_⟩
    have hσ_pos := hσ.1; have hσ_half : σ < 1 / 2 := lt_of_lt_of_le hσ.2 (min_le_right _ _)
    have hσ_tail : (32 * Real.pi * Real.exp 2) *
        ((σ ^ 3)⁻¹ * Real.exp (-(1 / 2 : ℝ) / (2 * σ ^ 2))) ≤ 1 / 4 :=
      hσ₁_le ⟨hσ.1, lt_of_lt_of_le hσ.2 (min_le_left _ _)⟩
    let w : ℝ → ℝ := fun θ ↦ (1 - Real.cos θ) * Real.exp (-(1 - Real.cos θ) / σ ^ 2)
    have hw_nn : ∀ θ, 0 ≤ w θ := fun θ ↦
      mul_nonneg (sub_nonneg.mpr (Real.cos_le_one θ)) (Real.exp_pos _).le
    have hw_cont : Continuous w := by fun_prop
    have hkern_eq : ∀ θ : ℝ, gaussianKernel 2 σ (unitCircleBase - unitCircleParam θ) =
        (gaussianNormConst 2 σ)⁻¹ * Real.exp (-(1 - Real.cos θ) / σ ^ 2) := fun θ ↦ by
      rw [gaussianKernel_def, show ‖unitCircleBase - unitCircleParam θ‖ ^ 2 =
        2 * (1 - Real.cos θ) by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp only [PiLp.sub_apply, unitCircleParam_apply0, unitCircleParam_apply1,
            unitCircleBase_def]; norm_num; nlinarith [Real.sin_sq_add_cos_sq θ]]
      congr 2; ring
    have hblur : blurredDensity μ₀ σ unitCircleBase =
        (gaussianNormConst 2 σ)⁻¹ * (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, w θ := by
      rw [blurredDensity_def, unitCircleVanishing_integral_eq]; simp_rw [smul_eq_mul, hkern_eq]
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp only [w]; ring
    have hI_pos : 0 < ∫ θ in (-Real.pi)..Real.pi, w θ := by
      have hp_pos := blurredDensity_pos (μ := μ₀) hσ_pos unitCircleBase; rw [hblur] at hp_pos
      exact pos_of_mul_pos_right hp_pos
        (mul_pos (inv_pos.mpr (gaussianNormConst_pos 2 hσ_pos.ne')) (by positivity)).le
    have : IsProbabilityMeasure (posteriorMeasure μ₀ σ unitCircleBase) :=
      posteriorMeasure_isProbabilityMeasure (μ := μ₀) (σ := σ) unitCircleBase
    have hsupp_p : posteriorMeasure μ₀ σ unitCircleBase unitCircleᶜ = 0 := by
      rw [posteriorMeasure_def]; exact MeasureTheory.tilted_absolutelyContinuous _ _ hcompl
    have hid_int : Integrable (fun y : E 2 ↦ y) (posteriorMeasure μ₀ σ unitCircleBase) :=
      Integrable.of_bound continuous_id.aestronglyMeasurable 1
        ((ae_iff.mpr hsupp_p).mono fun y hy ↦ by
          have hyn : ‖y‖ = 1 := by
            simpa [unitCircle_def, Metric.mem_sphere, dist_zero_right] using hy
          exact hyn.le)
    have hin_sin : ∀ θ : ℝ, ⟪e₂, unitCircleParam θ⟫ = Real.sin θ := fun θ ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [e₂, unitCircleParam_apply0, unitCircleParam_apply1]
    have hmean_e2 : ⟪e₂, posteriorMean μ₀ σ unitCircleBase⟫ = 0 := by
      change (innerSL ℝ e₂) (posteriorMean μ₀ σ unitCircleBase) = 0
      rw [posteriorMean_def, ← (innerSL ℝ e₂).integral_comp_comm hid_int]
      change ∫ y, ⟪e₂, y⟫ ∂(posteriorMeasure μ₀ σ unitCircleBase) = 0
      rw [integral_posteriorMeasure_eq hσ_pos unitCircleBase (fun y ↦ ⟪e₂, y⟫),
        unitCircleVanishing_integral_eq]
      have h0 : ∫ θ in (-Real.pi)..Real.pi, Real.sin θ * w θ = 0 := by
        have hneg := intervalIntegral.integral_comp_neg (f := fun θ ↦ Real.sin θ * w θ)
          (a := -Real.pi) (b := Real.pi)
        simp only [neg_neg, Real.sin_neg, show ∀ θ, w (-θ) = w θ from fun θ ↦ by simp [w],
          neg_mul, intervalIntegral.integral_neg] at hneg; linarith
      have hodd : ∫ θ in (-Real.pi)..Real.pi, ((2 * Real.pi)⁻¹ * (1 - Real.cos θ)) *
            (gaussianKernel 2 σ (unitCircleBase - unitCircleParam θ) * ⟪e₂, unitCircleParam θ⟫) =
          0 := by
        rw [intervalIntegral.integral_congr fun θ _ ↦ show ((2 * Real.pi)⁻¹ * (1 - Real.cos θ)) *
              (gaussianKernel 2 σ (unitCircleBase - unitCircleParam θ) * ⟪e₂, unitCircleParam θ⟫) =
            ((gaussianNormConst 2 σ)⁻¹ * (2 * Real.pi)⁻¹) * (Real.sin θ * w θ) by
            rw [hkern_eq θ, hin_sin θ]; dsimp only [w]; ring,
          intervalIntegral.integral_const_mul, h0, mul_zero]
      simp only [smul_eq_mul, hodd, mul_zero]
    have hcov_eq : ⟪e₂, scoreProjector μ₀ σ unitCircleBase e₂⟫ =
        (∫ θ in (-Real.pi)..Real.pi, (1 + 2 * Real.cos θ) * w θ) /
          ∫ θ in (-Real.pi)..Real.pi, w θ := by
      rw [scoreProjector_eq_inv_sq_posteriorCov hσ_pos unitCircleBase, smul_apply,
        inner_smul_right, posteriorCov_def]
      set m := posteriorMean μ₀ σ unitCircleBase
      have houter_int : Integrable (fun y : E 2 ↦ (innerSL ℝ (y - m)).smulRight (y - m))
          (posteriorMeasure μ₀ σ unitCircleBase) := by
        have hsub_int : Integrable (fun y : E 2 ↦ ‖y - m‖ ^ 2)
            (posteriorMeasure μ₀ σ unitCircleBase) :=
          Integrable.of_bound (by fun_prop) ((1 + ‖m‖) ^ 2)
            ((ae_iff.mpr hsupp_p).mono fun y hy ↦ by
              have hyn : ‖y‖ = 1 := by
                simpa [unitCircle_def, Metric.mem_sphere, dist_zero_right] using hy
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le y m).trans (by linarith)) 2)
        have hcont_out : Continuous (fun y : E 2 ↦ (innerSL ℝ (y - m)).smulRight (y - m)) := by
          rw [show (fun y : E 2 ↦ (innerSL ℝ (y - m)).smulRight (y - m)) =
              fun y ↦ ContinuousLinearMap.smulRightL ℝ (E 2) (E 2) (innerSL ℝ (y - m)) (y - m)
            by funext y; ext v; simp [sub_mul]]
          exact ((ContinuousLinearMap.smulRightL ℝ (E 2) (E 2)).continuous.comp
            ((innerSL ℝ).continuous.comp (continuous_id.sub continuous_const))).clm_apply
            (continuous_id.sub continuous_const)
        exact hsub_int.mono' hcont_out.aestronglyMeasurable (Eventually.of_forall fun y ↦ by
          rw [ContinuousLinearMap.norm_smulRight_apply]
          have h := (InnerProductSpace.toDual ℝ (E 2)).norm_map (y - m)
          rw [show (InnerProductSpace.toDual ℝ (E 2) (y - m) : E 2 →L[ℝ] ℝ) = innerSL ℝ (y - m)
            from ContinuousLinearMap.ext fun _ ↦ rfl] at h; rw [h, sq])
      let ev : (E 2 →L[ℝ] E 2) →L[ℝ] ℝ :=
        (innerSL ℝ e₂).comp (ContinuousLinearMap.apply ℝ (E 2) e₂)
      change (1 / σ ^ 2) * ev (∫ y, _ ∂(posteriorMeasure μ₀ σ unitCircleBase)) = _
      have hm_e2 : ⟪m, e₂⟫ = 0 := by rw [real_inner_comm]; exact hmean_e2
      have hev_y : ∀ y : E 2, ev ((innerSL ℝ (y - m)).smulRight (y - m)) = ⟪e₂, y⟫ ^ 2 := by
        intro y
        have h1 : ⟪y - m, e₂⟫ = ⟪y, e₂⟫ := by
          rw [inner_sub_left (𝕜 := ℝ), hm_e2, sub_zero]
        have h2 : ⟪e₂, y - m⟫ = ⟪e₂, y⟫ := by
          rw [inner_sub_right (𝕜 := ℝ), hmean_e2, sub_zero]
        simp only [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
          ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_right, h1, h2]
        rw [real_inner_comm y e₂, sq]
      rw [← ev.integral_comp_comm houter_int, funext hev_y,
        integral_posteriorMeasure_eq hσ_pos unitCircleBase (fun y ↦ ⟪e₂, y⟫ ^ 2),
        unitCircleVanishing_integral_eq, smul_eq_mul]
      have hnum_eq : ∫ θ in (-Real.pi)..Real.pi, ((2 * Real.pi)⁻¹ * (1 - Real.cos θ)) *
            (gaussianKernel 2 σ (unitCircleBase - unitCircleParam θ) *
              ⟪e₂, unitCircleParam θ⟫ ^ 2) =
          (gaussianNormConst 2 σ)⁻¹ * (2 * Real.pi)⁻¹ *
            ∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ 2 * w θ := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun θ _ ↦ by
          rw [hkern_eq θ, hin_sin θ]; dsimp only [w]; ring
      have hftc := unitCircleVanishing_ftc_identity hσ_pos
      change ∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ 2 * w θ =
        σ ^ 2 * ∫ θ in (-Real.pi)..Real.pi, (1 + 2 * Real.cos θ) * w θ at hftc
      simp only [smul_eq_mul]; rw [hnum_eq, hblur, hftc]
      have hZ_ne := (gaussianNormConst_pos 2 hσ_pos.ne').ne'
      field_simp [hσ_pos.ne', hZ_ne, Real.pi_ne_zero, hI_pos.ne']
    rw [hcov_eq]
    have hsplit : ∫ θ in (-Real.pi)..Real.pi, (1 + 2 * Real.cos θ) * w θ =
        3 * (∫ θ in (-Real.pi)..Real.pi, w θ) -
          2 * (∫ θ in (-Real.pi)..Real.pi, (1 - Real.cos θ) * w θ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub ((hw_cont.intervalIntegrable _ _).const_mul 3)
          (((by fun_prop : Continuous _).intervalIntegrable _ _).const_mul 2)]
      exact intervalIntegral.integral_congr fun θ _ ↦ by ring
    have hI_low : Real.exp (-2) / 4 * σ ^ 3 ≤ ∫ θ in (-Real.pi)..Real.pi, w θ := by
      have h1 : ∫ θ in σ..(2 * σ), w θ ≤ ∫ θ in (-Real.pi)..Real.pi, w θ := by
        rw [intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        exact setIntegral_mono_set hw_cont.integrableOn_Ioc (Eventually.of_forall hw_nn)
          (Eventually.of_forall fun θ hθ ↦
            ⟨by linarith [Real.pi_gt_three, hθ.1], by linarith [Real.pi_gt_three, hθ.2]⟩)
      have h2 : Real.exp (-2) / 4 * σ ^ 3 ≤ ∫ θ in σ..(2 * σ), w θ := by
        rw [show Real.exp (-2) / 4 * σ ^ 3 = ∫ _θ in σ..(2 * σ), (σ ^ 2 / 4 * Real.exp (-2)) by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
        refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hw_cont.intervalIntegrable _ _) fun θ hθ ↦ ?_
        obtain ⟨hlo, hhi⟩ := one_sub_cos_bounds (θ := θ)
          (by rw [abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.2])
        exact mul_le_mul (by nlinarith [hθ.1])
          (Real.exp_le_exp.mpr
            ((le_div_iff₀ (sq_pos_of_pos hσ_pos)).mpr (by nlinarith [hθ.1, hθ.2, hσ_pos])))
          (Real.exp_pos _).le (sub_nonneg.mpr (Real.cos_le_one θ))
      exact h2.trans h1
    have hnum_up : ∫ θ in (-Real.pi)..Real.pi, (1 - Real.cos θ) * w θ ≤
        (1 / 4 : ℝ) * (∫ θ in (-Real.pi)..Real.pi, w θ) +
          8 * Real.pi * Real.exp (-(1 / 2 : ℝ) / (2 * σ ^ 2)) := by
      have h1 := intervalIntegral.integral_mono_on (a := -Real.pi) (b := Real.pi)
        (by linarith [Real.pi_pos])
        ((by fun_prop : Continuous fun θ ↦ (1 - Real.cos θ) * w θ).intervalIntegrable _ _)
        (((hw_cont.intervalIntegrable (-Real.pi) Real.pi).const_mul (1 / 4)).add
          (intervalIntegrable_const (μ := volume)))
        fun θ _ ↦ (by
          by_cases hle : 1 - Real.cos θ ≤ 1 / 4
          · linarith [mul_le_mul_of_nonneg_right hle (hw_nn θ),
              Real.exp_pos (-(1 / 2 : ℝ) / (2 * σ ^ 2))]
          · push Not at hle
            have hsq : (1 - Real.cos θ) ^ 2 ≤ 4 := by nlinarith [Real.neg_one_le_cos θ]
            have hexp : Real.exp (-(1 - Real.cos θ) / σ ^ 2) ≤
                Real.exp (-(1 / 2 : ℝ) / (2 * σ ^ 2)) :=
              Real.exp_le_exp.mpr ((div_le_div_iff₀ (sq_pos_of_pos hσ_pos) (by positivity)).mpr
                (by nlinarith))
            rw [show (1 - Real.cos θ) * w θ =
              (1 - Real.cos θ) ^ 2 * Real.exp (-(1 - Real.cos θ) / σ ^ 2) by dsimp only [w]; ring]
            linarith [mul_le_mul hsq hexp (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 4),
              hw_nn θ] :
          (1 - Real.cos θ) * w θ ≤ (1 / 4 : ℝ) * w θ + 4 * Real.exp (-(1 / 2 : ℝ) / (2 * σ ^ 2)))
      rw [intervalIntegral.integral_add ((hw_cont.intervalIntegrable _ _).const_mul (1 / 4))
        intervalIntegrable_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul] at h1; linarith
    have hratio : (∫ θ in (-Real.pi)..Real.pi, (1 - Real.cos θ) * w θ) /
        (∫ θ in (-Real.pi)..Real.pi, w θ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hI_pos]
      have hmul := mul_le_mul_of_nonneg_right hσ_tail
        (show (0 : ℝ) ≤ (Real.exp 2)⁻¹ * σ ^ 3 by positivity)
      have hlhs : (32 * Real.pi * Real.exp 2) *
          ((σ ^ 3)⁻¹ * Real.exp (-(1 / 2 : ℝ) / (2 * σ ^ 2))) * ((Real.exp 2)⁻¹ * σ ^ 3) =
          32 * Real.pi * Real.exp (-(1 / 2 : ℝ) / (2 * σ ^ 2)) := by
        field_simp [hσ_pos.ne', (Real.exp_pos 2).ne']
      rw [Real.exp_neg 2] at hI_low; linarith
    rw [hsplit, sub_div, mul_div_assoc, div_self hI_pos.ne', mul_one, mul_div_assoc]; linarith
  have hnot_tendsto : ¬ Filter.Tendsto (fun σ ↦ scoreProjector μ₀ σ unitCircleBase)
      (𝓝[>] 0) (𝓝 (tangentProj unitCircle unitCircleBase)) := by
    intro htend
    let ev : (E 2 →L[ℝ] E 2) →L[ℝ] ℝ :=
      (innerSL ℝ e₂).comp (ContinuousLinearMap.apply ℝ (E 2) e₂)
    have hlim : Filter.Tendsto (fun σ ↦ ⟪e₂, scoreProjector μ₀ σ unitCircleBase e₂⟫)
        (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
      simpa [ev, comp_def, htan_e2] using (ev.continuous.tendsto _).comp htend
    obtain ⟨σ₀, hσ₀, hge⟩ := hge2
    obtain ⟨σ₁, hσ₁, hlt⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (hlim.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2)))
    set σ := min σ₀ σ₁ / 2; have hσ_pos : 0 < σ := half_pos (lt_min hσ₀ hσ₁)
    have h1 := hge σ ⟨hσ_pos, lt_of_lt_of_le (half_lt_self (lt_min hσ₀ hσ₁)) (min_le_left _ _)⟩
    have h2 : ⟪e₂, scoreProjector μ₀ σ unitCircleBase e₂⟫ < 3 / 2 :=
      hlt ⟨hσ_pos, lt_of_lt_of_le (half_lt_self (lt_min hσ₀ hσ₁)) (min_le_right _ _)⟩
    linarith
  have hnot_thm1 : ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      ¬ ∃ K > 0, ∃ σBar > 0, ∀ σ ∈ Set.Ioo 0 σBar, ∀ x ∈ tubularNhbd unitCircle τ,
        ‖posteriorMean μ₀ σ x - Metric.nearestPointProj unitCircle x‖ ≤
            K * (σ * |Real.log σ| ^ 3) ∧
        ‖(1 / σ ^ 2) • posteriorCov μ₀ σ x - projJacobian unitCircle x‖ ≤
            K * (σ * |Real.log σ| ^ 3) := by
    rintro τ hτ ⟨K, -, σBar, hσBar, hbound⟩
    apply hnot_tendsto
    obtain ⟨M_bound, -, hM⟩ := exists_inManifoldClass_unitCircle 3 (by decide) hτ.1.le hτ.2
    have hP0 := projJacobian_of_mem hM (by decide) unitCircleBase_mem_unitCircle
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [mul_zero] using tendsto_mul_abs_log_cube_zero.const_mul K)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Ioo_mem_nhdsGT hσBar] with σ hσ
    rw [scoreProjector_eq_inv_sq_posteriorCov hσ.1 unitCircleBase, ← hP0]
    exact (hbound σ hσ unitCircleBase
      (self_subset_tubularNhbd unitCircle hτ.1 unitCircleBase_mem_unitCircle)).2
  exact ⟨hprob, hsmooth, hcompl, fun _ hU hne ↦ unitCircleVanishing_support hU hne, hρ_zero,
    htan_e2, hge2, hnot_tendsto, hnot_thm1⟩

end

end Papers.arxiv_2509_23357
