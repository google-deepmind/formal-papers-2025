module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter D. Grünwald, Wouter M. Koolen,
   "Supermartingales for One-Sided Tests: Sufficient Monotone Likelihood Ratios are Sufficient",
   arXiv:2502.04208, https://arxiv.org/abs/2502.04208. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2502_04208.LinearRegressionGeometry
public import Papers.arxiv_2502_04208.NoncentralTRadial
public import TauCeti.Analysis.Normed.Module.Normalize
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Probability.Distributions.NoncentralT.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Normed.Module.Normalize.Measurable
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Spherical Polar Density Factorization and One-Dimensional Regime for Linear Regression

This module formalizes the Bhowmik–King spherical polar density factorization on `S^{k_n - 1}`
and the one-dimensional residual regime (`k_n = 1`) for Appendix B.2 ("Linear Regression", lines
535–557 of `arxivsubmission.tex`, `arXiv:2502.04208v2`) under
standard Lean axioms:

1. **Spherical polar density factorization on `S^{k_n - 1}` (`\label{eq:linreg}`)**:
   `linRegSpherePDFReal`, `linRegSpherePDFReal_div_eq`,
   `map_sphereDirection_multivariateGaussian_eq_withDensity`,
   `map_sphereDirection_linRegObsProcess_eq_withDensity`, and
   `map_linRegObsProcess_eq_withDensity_of_two_le`, proving via
   `TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi` and
   `bhowmikKingPrefactor_mul_noncentralTPDFReal` that for `2 ≤ k_n` and `b_n ≠ 0`, the compressed
   unit residual `U_n` has density `q_n(u_n) * f_{StudT(k_n - 1, δ ‖b_n‖)}(t_n(u_n))` with respect
   to `(volume : Measure (EuclideanSpace ℝ (Fin k_n))).toSphere`, so the `δ`-independent prefactor
   `q_n(u_n)` cancels in the likelihood ratio (`\label{eq:linreg}`).
2. **One-dimensional residual regime (`k_n = 1`, `b_n ≠ 0`)**:
   `stdNormalPosProb` and `map_linRegObsProcess_eq_of_finrank_one`, proving that when `k_n = 1` and
   `b_n ≠ 0`, `U_n` is supported on `{± b_n / ‖b_n‖}` with upper-tail probability
   `Φ(δ ‖b_n‖) = stdNormalPosProb (δ * ‖b_n‖)`.

## Main declarations

- `Papers.arxiv_2502_04208.linRegSpherePDFReal`,
  `Papers.arxiv_2502_04208.linRegSpherePDFReal_div_eq`,
  `Papers.arxiv_2502_04208.map_sphereDirection_multivariateGaussian_eq_withDensity`,
  `Papers.arxiv_2502_04208.map_sphereDirection_linRegObsProcess_eq_withDensity`,
  `Papers.arxiv_2502_04208.map_linRegObsProcess_eq_withDensity_of_two_le`.
- `Papers.arxiv_2502_04208.stdNormalPosProb`,
  `Papers.arxiv_2502_04208.stdNormalPosProb_pos`,
  `Papers.arxiv_2502_04208.stdNormalPosProb_add_neg`,
  `Papers.arxiv_2502_04208.monotone_stdNormalPosProb`,
  `Papers.arxiv_2502_04208.map_linRegObsProcess_eq_of_finrank_one`.

## Source correspondence

From `arxivsubmission.tex` (`arXiv:2502.04208v2`, Appendix B.2):

- Lines 535–547 (Bhowmik–King spherical factorization
  `f^{U_n}_δ(u_n) = q_n(u_n) f_{StudT(ν, λ)}(t_n(u_n))`):
  `linRegSpherePDFReal`, `map_sphereDirection_multivariateGaussian_eq_withDensity`,
  `map_sphereDirection_linRegObsProcess_eq_withDensity`.
- Eq. (12) (`\label{eq:linreg}`, lines 548–558, cancellation of `q_n(u_n)` and Radon–Nikodym ratio):
  `linRegSpherePDFReal_div_eq`, `map_linRegObsProcess_eq_withDensity_of_two_le`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2502_04208

/-! ### Section 1: Spherical Polar Density Factorization on `S^{k - 1}` (`\label{eq:linreg}`) -/

section SphericalDensity

/-- Bhowmik–King spherical density
`f^{U_n}_δ(u) = q_n(u) * noncentralTPDFReal (k - 1) (δ * ‖b‖) (linRegTStat b u)`
with respect to `(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere`. -/
def linRegSpherePDFReal {k : ℕ} (b : EuclideanSpace ℝ (Fin k)) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin k)) : ℝ :=
  bhowmikKingPrefactor ((k : ℝ) - 1) (linRegTStat b u) *
    noncentralTPDFReal ((k : ℝ) - 1) (δ * ‖b‖) (linRegTStat b u)

lemma linRegSpherePDFReal_def {k : ℕ} (b : EuclideanSpace ℝ (Fin k)) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin k)) :
    linRegSpherePDFReal b δ u =
      bhowmikKingPrefactor ((k : ℝ) - 1) (linRegTStat b u) *
        noncentralTPDFReal ((k : ℝ) - 1) (δ * ‖b‖) (linRegTStat b u) := by
  rw [linRegSpherePDFReal]

@[simp]
lemma linRegSpherePDFReal_apply {k : ℕ} (b : EuclideanSpace ℝ (Fin k)) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin k)) :
    linRegSpherePDFReal b δ u =
      bhowmikKingPrefactor ((k : ℝ) - 1) (linRegTStat b u) *
        noncentralTPDFReal ((k : ℝ) - 1) (δ * ‖b‖) (linRegTStat b u) := by
  rw [linRegSpherePDFReal]

lemma linRegSpherePDFReal_pos {k : ℕ} (hk : 2 ≤ k) (b : EuclideanSpace ℝ (Fin k)) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin k)) :
    0 < linRegSpherePDFReal b δ u := by
  have hν : 0 < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [linRegSpherePDFReal_apply]
  exact mul_pos (bhowmikKingPrefactor_pos hν _) (noncentralTPDFReal_pos hν _ _)

lemma linRegSpherePDFReal_nonneg {k : ℕ} (hk : 2 ≤ k) (b : EuclideanSpace ℝ (Fin k)) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin k)) :
    0 ≤ linRegSpherePDFReal b δ u :=
  (linRegSpherePDFReal_pos hk b δ u).le

@[fun_prop]
lemma measurable_linRegSpherePDFReal {k : ℕ} (b : EuclideanSpace ℝ (Fin k)) (δ : ℝ) :
    Measurable (linRegSpherePDFReal b δ) := by
  have heq : linRegSpherePDFReal b δ = fun u ↦
      bhowmikKingPrefactor ((k : ℝ) - 1) (linRegTStat b u) *
        noncentralTPDFReal ((k : ℝ) - 1) (δ * ‖b‖) (linRegTStat b u) :=
    funext (linRegSpherePDFReal_apply b δ)
  rw [heq]
  exact ((measurable_bhowmikKingPrefactor _).comp (measurable_linRegTStat b)).mul
    ((measurable_noncentralTPDFReal _ _).comp (measurable_linRegTStat b))

/-- Exact cancellation of `q_n(u)` in the spherical likelihood ratio (`\label{eq:linreg}`). -/
theorem linRegSpherePDFReal_div_eq {k : ℕ} (hk : 2 ≤ k)
    (b u : EuclideanSpace ℝ (Fin k)) (δ₀ δPlus : ℝ) :
    linRegSpherePDFReal b δPlus u / linRegSpherePDFReal b δ₀ u =
      noncentralTPDFReal ((k : ℝ) - 1) (δPlus * ‖b‖) (linRegTStat b u) /
        noncentralTPDFReal ((k : ℝ) - 1) (δ₀ * ‖b‖) (linRegTStat b u) := by
  have hν : 0 < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hq : bhowmikKingPrefactor ((k : ℝ) - 1) (linRegTStat b u) ≠ 0 :=
    (bhowmikKingPrefactor_pos hν _).ne'
  rw [linRegSpherePDFReal_apply, linRegSpherePDFReal_apply, mul_div_mul_left _ _ hq]

private lemma toSphere_orthProjCompl_eq_zero_eq_zero {k : ℕ} (hk : 2 ≤ k)
    (b : EuclideanSpace ℝ (Fin k)) :
    ((volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere)
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 |
        orthProjCompl b (u : EuclideanSpace ℝ (Fin k)) = 0} = 0 := by
  let E := EuclideanSpace ℝ (Fin k)
  let K : Submodule ℝ E := Submodule.span ℝ {b}
  let S : Set (Metric.sphere (0 : E) 1) := {u | orthProjCompl b (u : E) = 0}
  have hS_sub : (↑) '' S ⊆ (K : Set E) := by
    rintro _ ⟨u, hu, rfl⟩
    change orthProjCompl b (u : E) = 0 at hu
    rw [orthProjCompl_apply, sub_eq_zero] at hu
    rw [hu]
    exact K.smul_mem _ (Submodule.subset_span (Set.mem_singleton b))
  have hcone_sub : Ioo (0 : ℝ) 1 • ((↑) '' S) ⊆ (K : Set E) := by
    rintro _ ⟨r, _, x, hx, rfl⟩
    exact K.smul_mem r (hS_sub hx)
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank ℝ K = Module.finrank ℝ (⊤ : Submodule ℝ E) :=
      congrArg (fun M : Submodule ℝ E ↦ Module.finrank ℝ M) htop
    have hle : Module.finrank ℝ K ≤ 1 := by
      have hc := finrank_span_le_card (R := ℝ) ({b} : Set E)
      simpa [K] using hc
    rw [finrank_top, finrank_euclideanSpace_fin] at h1
    omega
  have hvolK : (volume : Measure E) (K : Set E) = 0 :=
    Measure.addHaar_submodule volume K hK_ne_top
  have hS_meas : MeasurableSet S :=
    isClosed_eq ((orthProjCompl b).continuous.comp continuous_subtype_val) continuous_const
      |>.measurableSet
  rw [Measure.toSphere_apply' (volume : Measure E) hS_meas]
  have hvol_cone : (volume : Measure E) (Ioo (0 : ℝ) 1 • ((↑) '' S)) = 0 :=
    measure_mono_null hcone_sub hvolK
  simp [hvol_cone]

private lemma multivariateGaussian_one_eq_volume_withDensity {k : ℕ}
    (m : EuclideanSpace ℝ (Fin k)) :
    multivariateGaussian m 1 =
      (volume : Measure (EuclideanSpace ℝ (Fin k))).withDensity
        fun x ↦ ENNReal.ofReal
          ((2 * Real.pi) ^ (-(k : ℝ) / 2) * Real.exp (-‖x - m‖ ^ 2 / 2)) := by
  let E := EuclideanSpace ℝ (Fin k)
  have hmg : multivariateGaussian m 1 = (stdGaussian E).map (fun z : E ↦ m + z) := by
    have hfn : (fun z : E ↦ m + z) = fun z ↦ m + (1 : ℝ) • z := funext fun z ↦ by simp
    have h0 : multivariateGaussian (0 : E) 1 =
        (Measure.pi fun _ : Fin k ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
      rw [multivariateGaussian_one_eq_map_pi]
      congr 1
    rw [hfn, ← map_pi_eq_stdGaussian, ← h0,
      map_add_smul_multivariateGaussian _ Matrix.PosSemidef.one]
    simp
  ext A hA
  rw [hmg, Measure.map_apply (by fun_prop) hA, stdGaussian_eq_withDensity,
    withDensity_apply _ ((by fun_prop : Continuous fun z : E ↦ m + z).measurable hA),
    withDensity_apply _ hA]
  simp only [Fintype.card_fin]
  let g : E → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((2 * Real.pi) ^ (-(k : ℝ) / 2) * Real.exp (-‖x - m‖ ^ 2 / 2))
  have hleft :
      ∫⁻ z in (fun z : E ↦ m + z) ⁻¹' A,
        ENNReal.ofReal ((2 * Real.pi) ^ (-(k : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)) =
      ∫⁻ z, (((fun z : E ↦ m + z) ⁻¹' A).indicator
        fun z ↦ g (m + z)) z := by
    rw [← lintegral_indicator ((by fun_prop : Continuous fun z : E ↦ m + z).measurable hA)]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ (fun z : E ↦ m + z) ⁻¹' A
    · simp [hz, g]
    · simp [hz]
  rw [hleft, ← lintegral_indicator hA g]
  have hind : ∀ z : E,
      (((fun z : E ↦ m + z) ⁻¹' A).indicator fun z ↦ g (m + z)) z =
        (A.indicator g) (m + z) := fun z ↦ by
    by_cases hz : m + z ∈ A <;> simp [hz]
  simp_rw [hind]
  exact lintegral_add_left_eq_self (A.indicator g) m

/-- **Bhowmik–King spherical density theorem (`\label{eq:linreg}`, lines 536–546)**:
For `2 ≤ k`, `b ≠ 0`, and `W ~ N(δ b, I_k)`, the directional projection `sphereDirection e W` on
`S^{k - 1}` has density `linRegSpherePDFReal b δ` with respect to
`(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere`. -/
theorem map_sphereDirection_multivariateGaussian_eq_withDensity {k : ℕ} (hk : 2 ≤ k)
    {b : EuclideanSpace ℝ (Fin k)} (hb : b ≠ 0) (δ : ℝ)
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    (multivariateGaussian (δ • b) 1).map (TauCeti.sphereDirection e) =
      ((volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere).withDensity
        fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
          ENNReal.ofReal (linRegSpherePDFReal b δ (u : EuclideanSpace ℝ (Fin k))) := by
  let E := EuclideanSpace ℝ (Fin k)
  have : NeZero k := ⟨by omega⟩
  let ν : ℝ := (k : ℝ) - 1
  have hν : 0 < ν := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp [ν]
    linarith
  have hdimE : Module.finrank ℝ E - 1 = k - 1 := by
    rw [finrank_euclideanSpace_fin]
  have hk_cast : ((k - 1 : ℕ) : ℝ) = ν := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  let g : E → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((2 * Real.pi) ^ (-(k : ℝ) / 2) * Real.exp (-‖x - δ • b‖ ^ 2 / 2))
  have hg_meas : Measurable g := by fun_prop
  ext S hS
  rw [Measure.map_apply (TauCeti.measurable_sphereDirection e) hS,
    multivariateGaussian_one_eq_volume_withDensity (δ • b),
    withDensity_apply _ ((TauCeti.measurable_sphereDirection e) hS),
    withDensity_apply _ hS,
    ← lintegral_indicator ((TauCeti.measurable_sphereDirection e) hS) g,
    ← lintegral_indicator hS fun u : Metric.sphere (0 : E) 1 ↦
      ENNReal.ofReal (linRegSpherePDFReal b δ (u : E)),
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
      (hg_meas.indicator ((TauCeti.measurable_sphereDirection e) hS))]
  refine lintegral_congr_ae ?_
  have hae_orth : ∀ᵐ u : Metric.sphere (0 : E) 1 ∂(volume : Measure E).toSphere,
      orthProjCompl b (u : E) ≠ 0 := by
    rw [ae_iff]
    simpa [Set.compl_def] using toSphere_orthProjCompl_eq_zero_eq_zero hk b
  filter_upwards [hae_orth] with u hu_orth
  by_cases huS : u ∈ S
  · rw [indicator_of_mem huS]
    have hinner_eq :
        ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
            (((TauCeti.sphereDirection e) ⁻¹' S).indicator g) (r • (u : E)) =
        ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal ((2 * Real.pi) ^ (-(k : ℝ) / 2) * Real.exp (-(δ * ‖b‖) ^ 2 / 2) *
            (r ^ ν * Real.exp (-r ^ 2 / 2 + (δ * ‖b‖ * ⟪‖b‖⁻¹ • b, (u : E)⟫) * r))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      rw [mem_Ioi] at hr
      have hdir : TauCeti.sphereDirection e (r • (u : E)) = u :=
        TauCeti.sphereDirection_smul_of_pos e hr u
      have hmem : r • (u : E) ∈ (TauCeti.sphereDirection e) ⁻¹' S := by
        simp [hdir, huS]
      rw [indicator_of_mem hmem]
      dsimp only [g]
      have hr_pow : r ^ (Module.finrank ℝ E - 1) = r ^ ν := by
        rw [hdimE, ← Real.rpow_natCast, hk_cast]
      have hu_norm : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
      have hbn : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 hb
      have hnorm_sq :
          ‖r • (u : E) - δ • b‖ ^ 2 =
            r ^ 2 - 2 * (δ * ‖b‖ * ⟪‖b‖⁻¹ • b, (u : E)⟫) * r + (δ * ‖b‖) ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hr.le, hu_norm, mul_one,
          norm_smul, Real.norm_eq_abs, mul_pow, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_left, real_inner_comm (u : E) b]
        rw [sq_abs]
        field_simp [hbn]
      have hexp :
          Real.exp (-‖r • (u : E) - δ • b‖ ^ 2 / 2) =
            Real.exp (-(δ * ‖b‖) ^ 2 / 2) *
              Real.exp (-r ^ 2 / 2 + (δ * ‖b‖ * ⟪‖b‖⁻¹ • b, (u : E)⟫) * r) := by
        rw [← Real.exp_add]
        congr 1
        rw [hnorm_sq]
        ring
      rw [hr_pow, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le ν)]
      congr 1
      rw [hexp]
      ring
    rw [hinner_eq]
    let c₀ : ℝ := (2 * Real.pi) ^ (-(k : ℝ) / 2) * Real.exp (-(δ * ‖b‖) ^ 2 / 2)
    have hc₀ : 0 ≤ c₀ := by dsimp [c₀]; positivity
    have hint_r :
        IntegrableOn (fun r : ℝ ↦
          c₀ * (r ^ ν * Real.exp (-r ^ 2 / 2 + (δ * ‖b‖ * ⟪‖b‖⁻¹ • b, (u : E)⟫) * r)))
          (Ioi (0 : ℝ)) :=
      (integrableOn_noncentralTRadialMoment_integrand (by linarith) _).const_mul c₀
    have hnn_r :
        0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun r : ℝ ↦
          c₀ * (r ^ ν * Real.exp (-r ^ 2 / 2 + (δ * ‖b‖ * ⟪‖b‖⁻¹ • b, (u : E)⟫) * r)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [mem_Ioi] at hr
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint_r hnn_r, integral_const_mul,
      ← noncentralTRadialMoment_def,
      ← noncentralTPsi_linRegTStat hk hb (mem_sphere_zero_iff_norm.1 u.2) hu_orth]
    dsimp only [c₀]
    congr 1
    have hpow_eq : (2 * Real.pi) ^ (-(k : ℝ) / 2) = (2 * Real.pi) ^ (-(ν + 1) / 2) := by
      congr 1
      dsimp [ν]
      ring
    rw [hpow_eq]
    dsimp only [ν]
    rw [← bhowmikKingPrefactor_mul_noncentralTPDFReal hν (δ * ‖b‖) (linRegTStat b (u : E)),
      linRegSpherePDFReal_apply]
  · rw [indicator_of_notMem huS]
    refine setLIntegral_eq_zero measurableSet_Ioi fun r hr ↦ ?_
    rw [mem_Ioi] at hr
    have hdir : TauCeti.sphereDirection e (r • (u : E)) = u :=
      TauCeti.sphereDirection_smul_of_pos e hr u
    have hnmem : r • (u : E) ∉ (TauCeti.sphereDirection e) ⁻¹' S := by
      simp [hdir, huS]
    simp [hnmem]

private lemma coe_sphereDirection_linRegObs_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X : ℕ → ℝ} {Z : ℕ → Fin d → ℝ} {δ σ : ℝ} {β : Fin d → ℝ} {Y : ℕ → Ω → ℝ}
    (hσ : 0 < σ) (hind : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i)
      (gaussianReal (δ * σ * X i + ∑ j : Fin d, β j * Z i j) ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {n : ℕ} (hk : 1 ≤ residDim Z n)
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin (residDim Z n))) 1) :
    (fun ω ↦ ((TauCeti.sphereDirection e (linRegObsProcess Z Y n ω) :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (residDim Z n))) 1) :
        EuclideanSpace ℝ (Fin (residDim Z n)))) =ᵐ[P]
      linRegObsProcess Z Y n := by
  filter_upwards [ae_compressionMat_prefixVec_ne_zero hσ hind hY hk] with ω hne
  have hnorm1 : ‖linRegObsProcess Z Y n ω‖ = 1 := by
    rw [linRegObsProcess_apply]
    exact norm_linRegObs_eq_one Z _ n hne
  have hneU : linRegObsProcess Z Y n ω ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm1
    norm_num at hnorm1
  rw [TauCeti.coe_sphereDirection_of_ne_zero e hneU,
    NormedSpace.normalize_eq_self_of_norm_eq_one hnorm1]

/-- Directional spherical law of `linRegObsProcess Z Y n` when `2 ≤ residDim Z n` and
`linRegBVec Z X n ≠ 0`. -/
theorem map_sphereDirection_linRegObsProcess_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {X : ℕ → ℝ} {Z : ℕ → Fin d → ℝ} {δ σ : ℝ} {β : Fin d → ℝ}
    {Y : ℕ → Ω → ℝ} (hσ : 0 < σ) (hind : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i)
      (gaussianReal (δ * σ * X i + ∑ j : Fin d, β j * Z i j) ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {n : ℕ} (hk : 2 ≤ residDim Z n) (hb : linRegBVec Z X n ≠ 0)
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin (residDim Z n))) 1) :
    P.map (fun ω ↦ TauCeti.sphereDirection e (linRegObsProcess Z Y n ω)) =
      ((volume : Measure (EuclideanSpace ℝ (Fin (residDim Z n)))).toSphere).withDensity
        fun u ↦ ENNReal.ofReal (linRegSpherePDFReal (linRegBVec Z X n) δ (u : _)) := by
  let E := EuclideanSpace ℝ (Fin (residDim Z n))
  let W : Ω → E := fun ω ↦
    σ⁻¹ • (compressionMat Z n).toEuclideanLin (prefixVec (fun k ↦ Y k ω) n)
  obtain ⟨hE_law, hW_eq⟩ := hasLaw_linRegNormalizedRes hσ hind hY n
  have hW_law : HasLaw W (multivariateGaussian (δ • linRegBVec Z X n) 1) P := by
    have hmap : (stdGaussian E).map (fun z ↦ δ • linRegBVec Z X n + z) =
        multivariateGaussian (δ • linRegBVec Z X n) 1 := by
      have hfn : (fun z : E ↦ δ • linRegBVec Z X n + z) =
          fun z ↦ δ • linRegBVec Z X n + (1 : ℝ) • z := funext fun z ↦ by simp
      have h0 : multivariateGaussian (0 : E) 1 =
          (Measure.pi fun _ : Fin (residDim Z n) ↦ gaussianReal 0 1).map (WithLp.toLp 2) := by
        rw [multivariateGaussian_one_eq_map_pi]
        congr 1
      rw [hfn, ← map_pi_eq_stdGaussian, ← h0,
        map_add_smul_multivariateGaussian _ Matrix.PosSemidef.one]
      simp
    refine ((HasLaw.mk (by fun_prop) hmap).fun_comp hE_law).congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only [Function.comp_apply, W]
    exact hW_eq ω
  have hae_dir :
      (fun ω ↦ TauCeti.sphereDirection e (linRegObsProcess Z Y n ω)) =ᵐ[P]
        fun ω ↦ TauCeti.sphereDirection e (W ω) := by
    have hk1 : 1 ≤ residDim Z n := by omega
    filter_upwards [ae_compressionMat_prefixVec_ne_zero hσ hind hY hk1] with ω hne
    have hW_ne : W ω ≠ 0 := by
      intro h0
      have h1 := congrArg (fun v : E ↦ σ • v) h0
      dsimp only [W] at h1
      rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul, smul_zero] at h1
      exact hne h1
    have hU_eq : linRegObsProcess Z Y n ω =
        ‖(compressionMat Z n).toEuclideanLin (prefixVec (fun k ↦ Y k ω) n)‖⁻¹ •
          (compressionMat Z n).toEuclideanLin (prefixVec (fun k ↦ Y k ω) n) := by
      rw [linRegObsProcess_apply, linRegObs_def]
      have h1 := NormedSpace.norm_smul_normalize
        ((compressionMat Z n).toEuclideanLin (prefixVec (fun k ↦ Y k ω) n))
      have h2 := congrArg (fun v : E ↦
        ‖(compressionMat Z n).toEuclideanLin (prefixVec (fun k ↦ Y k ω) n)‖⁻¹ • v) h1
      rw [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne), one_smul] at h2
      exact h2.symm
    have hU_smul : linRegObsProcess Z Y n ω =
        (‖(compressionMat Z n).toEuclideanLin (prefixVec (fun k ↦ Y k ω) n)‖⁻¹ * σ) • W ω := by
      rw [hU_eq]
      simp only [W, smul_smul]
      congr 1
      field_simp [hσ.ne']
    have hc_pos : 0 < ‖(compressionMat Z n).toEuclideanLin (prefixVec (fun k ↦ Y k ω) n)‖⁻¹ * σ :=
      mul_pos (inv_pos.2 (norm_pos_iff.2 hne)) hσ
    let uW : Metric.sphere (0 : E) 1 := TauCeti.sphereDirection e (W ω)
    have hW_polar : ‖W ω‖ • (uW : E) = W ω := TauCeti.norm_smul_sphereDirection e (W ω)
    have hU_polar : linRegObsProcess Z Y n ω =
        ((‖(compressionMat Z n).toEuclideanLin (prefixVec (fun k ↦ Y k ω) n)‖⁻¹ * σ) * ‖W ω‖) •
          (uW : E) := by
      calc
        linRegObsProcess Z Y n ω =
            (‖(compressionMat Z n).toEuclideanLin (prefixVec (fun k ↦ Y k ω) n)‖⁻¹ * σ) • W ω :=
          hU_smul
        _ = (‖(compressionMat Z n).toEuclideanLin (prefixVec (fun k ↦ Y k ω) n)‖⁻¹ * σ) •
              (‖W ω‖ • (uW : E)) :=
          congrArg (fun v : E ↦
            (‖(compressionMat Z n).toEuclideanLin (prefixVec (fun k ↦ Y k ω) n)‖⁻¹ * σ) • v)
            hW_polar.symm
        _ = ((‖(compressionMat Z n).toEuclideanLin (prefixVec (fun k ↦ Y k ω) n)‖⁻¹ * σ) * ‖W ω‖) •
              (uW : E) := smul_smul _ _ _
    rw [hU_polar,
      TauCeti.sphereDirection_smul_of_pos e (mul_pos hc_pos (norm_pos_iff.2 hW_ne)) uW]
  have hlaw_U : HasLaw (fun ω ↦ TauCeti.sphereDirection e (linRegObsProcess Z Y n ω))
      ((multivariateGaussian (δ • linRegBVec Z X n) 1).map (TauCeti.sphereDirection e)) P :=
    ((HasLaw.mk (TauCeti.measurable_sphereDirection e).aemeasurable rfl).fun_comp hW_law).congr
      hae_dir
  rw [hlaw_U.map_eq, map_sphereDirection_multivariateGaussian_eq_withDensity hk hb δ e]

private lemma lintegral_sphere_density_ratio_aux {k : ℕ}
    (b : EuclideanSpace ℝ (Fin k)) (δ₀ δ₁ : ℝ)
    (r : EuclideanSpace ℝ (Fin k) → ℝ) (hr : Measurable r) (hr_nn : ∀ u, 0 ≤ r u)
    (hdiv : ∀ u, linRegSpherePDFReal b δ₁ u = r u * linRegSpherePDFReal b δ₀ u)
    {B : Set (EuclideanSpace ℝ (Fin k))} (hB : MeasurableSet B) :
    ∫⁻ u in Subtype.val ⁻¹' B, ENNReal.ofReal (linRegSpherePDFReal b δ₁ (u : _))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere =
    ∫⁻ u in Subtype.val ⁻¹' B, ENNReal.ofReal (r (u : _))
      ∂((volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere).withDensity
        fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
          ENNReal.ofReal (linRegSpherePDFReal b δ₀ (u : _)) := by
  let E := EuclideanSpace ℝ (Fin k)
  have hB' : MeasurableSet (Subtype.val ⁻¹' B : Set (Metric.sphere (0 : E) 1)) :=
    continuous_subtype_val.measurable hB
  have hr_sph : Measurable fun u : Metric.sphere (0 : E) 1 ↦ ENNReal.ofReal (r (u : E)) :=
    (hr.comp continuous_subtype_val.measurable).ennreal_ofReal
  have hf₀_sph : Measurable fun u : Metric.sphere (0 : E) 1 ↦
      ENNReal.ofReal (linRegSpherePDFReal b δ₀ (u : E)) :=
    ((measurable_linRegSpherePDFReal b δ₀).comp continuous_subtype_val.measurable).ennreal_ofReal
  have h1 :
      ∫⁻ u in Subtype.val ⁻¹' B, ENNReal.ofReal (linRegSpherePDFReal b δ₁ (u : E))
        ∂(volume : Measure E).toSphere =
      ∫⁻ u in Subtype.val ⁻¹' B,
        ((fun v : Metric.sphere (0 : E) 1 ↦ ENNReal.ofReal (linRegSpherePDFReal b δ₀ (v : E))) *
          fun v : Metric.sphere (0 : E) 1 ↦ ENNReal.ofReal (r (v : E))) u
          ∂(volume : Measure E).toSphere := by
    refine setLIntegral_congr_fun hB' fun u _ ↦ ?_
    simp only [Pi.mul_apply]
    rw [hdiv (u : E), ENNReal.ofReal_mul (hr_nn _), mul_comm]
  rw [h1, ← setLIntegral_withDensity_eq_setLIntegral_mul ((volume : Measure E).toSphere)
    hf₀_sph hr_sph hB']

private lemma lintegral_sphere_density_ratio {k : ℕ} (hk : 2 ≤ k)
    (b : EuclideanSpace ℝ (Fin k)) (δ₀ δ₁ : ℝ)
    {B : Set (EuclideanSpace ℝ (Fin k))} (hB : MeasurableSet B) :
    ∫⁻ u in Subtype.val ⁻¹' B, ENNReal.ofReal (linRegSpherePDFReal b δ₁ (u : _))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere =
    ∫⁻ u in Subtype.val ⁻¹' B,
      ENNReal.ofReal
        (noncentralTPDFReal ((k : ℝ) - 1) (δ₁ * ‖b‖) (linRegTStat b (u : _)) /
          noncentralTPDFReal ((k : ℝ) - 1) (δ₀ * ‖b‖) (linRegTStat b (u : _)))
      ∂((volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere).withDensity
        fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
          ENNReal.ofReal (linRegSpherePDFReal b δ₀ (u : _)) :=
  lintegral_sphere_density_ratio_aux b δ₀ δ₁
    (fun u ↦ noncentralTPDFReal ((k : ℝ) - 1) (δ₁ * ‖b‖) (linRegTStat b u) /
      noncentralTPDFReal ((k : ℝ) - 1) (δ₀ * ‖b‖) (linRegTStat b u))
    (((measurable_noncentralTPDFReal _ _).comp (measurable_linRegTStat b)).div
      ((measurable_noncentralTPDFReal _ _).comp (measurable_linRegTStat b)))
    (fun u ↦ div_nonneg (noncentralTPDFReal_nonneg _ _ _) (noncentralTPDFReal_nonneg _ _ _))
    (fun u ↦ by
      rw [← linRegSpherePDFReal_div_eq hk b u δ₀ δ₁,
        div_mul_cancel₀ _ (linRegSpherePDFReal_pos hk b δ₀ u).ne'])
    hB

private lemma map_apply_eq_map_sphere_of_ae {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {U : Ω → E} (hU : Measurable U)
    {dir : Ω → Metric.sphere (0 : E) 1} (hdir : Measurable dir)
    (hae : (fun ω ↦ (dir ω : E)) =ᵐ[P] U) {B : Set E} (hB : MeasurableSet B) :
    (P.map U) B = (P.map dir) (Subtype.val ⁻¹' B) := by
  have hB' : MeasurableSet (Subtype.val ⁻¹' B : Set (Metric.sphere (0 : E) 1)) :=
    continuous_subtype_val.measurable hB
  rw [Measure.map_apply hU hB, Measure.map_apply hdir hB']
  refine measure_congr (hae.symm.mono fun ω hω ↦ ?_)
  simp only [mem_preimage, hω]

private lemma withDensity_apply_eq_lintegral_sphere_of_ae {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {U : Ω → E} (hU : Measurable U)
    {dir : Ω → Metric.sphere (0 : E) 1} (hdir : Measurable dir)
    (hae : (fun ω ↦ (dir ω : E)) =ᵐ[P] U) (r : E → ℝ) (hr : Measurable r)
    {B : Set E} (hB : MeasurableSet B) :
    ((P.map U).withDensity fun u ↦ ENNReal.ofReal (r u)) B =
      ∫⁻ u in Subtype.val ⁻¹' B, ENNReal.ofReal (r (u : E)) ∂(P.map dir) := by
  have hB' : MeasurableSet (Subtype.val ⁻¹' B : Set (Metric.sphere (0 : E) 1)) :=
    continuous_subtype_val.measurable hB
  have hr_sph : Measurable fun u : Metric.sphere (0 : E) 1 ↦ ENNReal.ofReal (r (u : E)) :=
    (hr.comp continuous_subtype_val.measurable).ennreal_ofReal
  rw [withDensity_apply _ hB, ← lintegral_indicator hB fun u ↦ ENNReal.ofReal (r u),
    lintegral_map (hr.ennreal_ofReal.indicator hB) hU,
    ← lintegral_indicator hB' fun u : Metric.sphere (0 : E) 1 ↦ ENNReal.ofReal (r (u : E)),
    lintegral_map (hr_sph.indicator hB') hdir]
  refine lintegral_congr_ae (hae.mono fun ω hω ↦ ?_)
  by_cases hmem : (dir ω : E) ∈ B
  · have hmem' : U ω ∈ B := hω ▸ hmem
    simp [hmem', hω]
  · have hmem' : U ω ∉ B := hω ▸ hmem
    simp [hmem, hmem']

private def unitDirOfNonzero {k : ℕ} {b : EuclideanSpace ℝ (Fin k)} (hb : b ≠ 0) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 :=
  ⟨‖b‖⁻¹ • b, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hb)⟩

/-- Pushforward Radon–Nikodym likelihood-ratio identity (`\label{eq:linreg}`) for `2 ≤ k_n` and
`b_n ≠ 0` across arbitrary nuisance parameters `β₀, β₁ : Fin d → ℝ`. -/
theorem map_linRegObsProcess_eq_withDensity_of_two_le {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} {d : ℕ} {X : ℕ → ℝ} {Z : ℕ → Fin d → ℝ} {δ₀ δ₁ σ : ℝ}
    {β₀ β₁ : Fin d → ℝ} {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i))
    (hσ : 0 < σ) (hind₀ : iIndepFun Y P₀)
    (hY₀ : ∀ i, HasLaw (Y i)
      (gaussianReal (δ₀ * σ * X i + ∑ j : Fin d, β₀ j * Z i j) ⟨σ ^ 2, sq_nonneg σ⟩) P₀)
    (hind₁ : iIndepFun Y P₁)
    (hY₁ : ∀ i, HasLaw (Y i)
      (gaussianReal (δ₁ * σ * X i + ∑ j : Fin d, β₁ j * Z i j) ⟨σ ^ 2, sq_nonneg σ⟩) P₁)
    {n : ℕ} (hk : 2 ≤ residDim Z n) (hb : linRegBVec Z X n ≠ 0) :
    P₁.map (linRegObsProcess Z Y n) =
      (P₀.map (linRegObsProcess Z Y n)).withDensity fun u ↦
        ENNReal.ofReal
          (noncentralTPDFReal ((residDim Z n : ℝ) - 1) (δ₁ * ‖linRegBVec Z X n‖)
              (linRegTStat (linRegBVec Z X n) u) /
            noncentralTPDFReal ((residDim Z n : ℝ) - 1) (δ₀ * ‖linRegBVec Z X n‖)
              (linRegTStat (linRegBVec Z X n) u)) := by
  let e := unitDirOfNonzero hb
  have hU_meas : Measurable (linRegObsProcess Z Y n) := measurable_linRegObsProcess Z hY n
  have hdir_meas : Measurable (fun ω ↦ TauCeti.sphereDirection e (linRegObsProcess Z Y n ω)) :=
    (TauCeti.measurable_sphereDirection e).comp hU_meas
  have hr_meas : Measurable (fun u : EuclideanSpace ℝ (Fin (residDim Z n)) ↦
      noncentralTPDFReal ((residDim Z n : ℝ) - 1) (δ₁ * ‖linRegBVec Z X n‖)
          (linRegTStat (linRegBVec Z X n) u) /
        noncentralTPDFReal ((residDim Z n : ℝ) - 1) (δ₀ * ‖linRegBVec Z X n‖)
          (linRegTStat (linRegBVec Z X n) u)) :=
    ((measurable_noncentralTPDFReal _ _).comp (measurable_linRegTStat _)).div
      ((measurable_noncentralTPDFReal _ _).comp (measurable_linRegTStat _))
  have hk1 : 1 ≤ residDim Z n := by omega
  have hae₀ := coe_sphereDirection_linRegObs_ae hσ hind₀ hY₀ hk1 e
  have hae₁ := coe_sphereDirection_linRegObs_ae hσ hind₁ hY₁ hk1 e
  have hmap₁ := map_sphereDirection_linRegObsProcess_eq_withDensity hσ hind₁ hY₁ hk hb e
  have hmap₀ := map_sphereDirection_linRegObsProcess_eq_withDensity hσ hind₀ hY₀ hk hb e
  ext B hB
  have hB' : MeasurableSet (Subtype.val ⁻¹' B :
      Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (residDim Z n))) 1)) :=
    continuous_subtype_val.measurable hB
  calc
    (P₁.map (linRegObsProcess Z Y n)) B =
        (P₁.map fun ω ↦ TauCeti.sphereDirection e (linRegObsProcess Z Y n ω))
          (Subtype.val ⁻¹' B) :=
      map_apply_eq_map_sphere_of_ae hU_meas hdir_meas hae₁ hB
    _ = ∫⁻ u in Subtype.val ⁻¹' B,
          ENNReal.ofReal (linRegSpherePDFReal (linRegBVec Z X n) δ₁ (u : _))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (residDim Z n)))).toSphere := by
      rw [hmap₁, withDensity_apply _ hB']
    _ = ∫⁻ u in Subtype.val ⁻¹' B,
          ENNReal.ofReal
            (noncentralTPDFReal ((residDim Z n : ℝ) - 1) (δ₁ * ‖linRegBVec Z X n‖)
                (linRegTStat (linRegBVec Z X n) (u : _)) /
              noncentralTPDFReal ((residDim Z n : ℝ) - 1) (δ₀ * ‖linRegBVec Z X n‖)
                (linRegTStat (linRegBVec Z X n) (u : _)))
          ∂((volume : Measure (EuclideanSpace ℝ (Fin (residDim Z n)))).toSphere).withDensity
            fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (residDim Z n))) 1 ↦
              ENNReal.ofReal (linRegSpherePDFReal (linRegBVec Z X n) δ₀ (u : _)) :=
      lintegral_sphere_density_ratio hk (linRegBVec Z X n) δ₀ δ₁ hB
    _ = ∫⁻ u in Subtype.val ⁻¹' B,
          ENNReal.ofReal
            (noncentralTPDFReal ((residDim Z n : ℝ) - 1) (δ₁ * ‖linRegBVec Z X n‖)
                (linRegTStat (linRegBVec Z X n) (u : _)) /
              noncentralTPDFReal ((residDim Z n : ℝ) - 1) (δ₀ * ‖linRegBVec Z X n‖)
                (linRegTStat (linRegBVec Z X n) (u : _)))
          ∂(P₀.map fun ω ↦ TauCeti.sphereDirection e (linRegObsProcess Z Y n ω)) := by
      rw [hmap₀]
    _ = ((P₀.map (linRegObsProcess Z Y n)).withDensity fun u ↦
          ENNReal.ofReal
            (noncentralTPDFReal ((residDim Z n : ℝ) - 1) (δ₁ * ‖linRegBVec Z X n‖)
                (linRegTStat (linRegBVec Z X n) u) /
              noncentralTPDFReal ((residDim Z n : ℝ) - 1) (δ₀ * ‖linRegBVec Z X n‖)
                (linRegTStat (linRegBVec Z X n) u))) B :=
      (withDensity_apply_eq_lintegral_sphere_of_ae hU_meas hdir_meas hae₀ _ hr_meas hB).symm

end SphericalDensity

/-! ### Section 2: One-Dimensional Residual Case (`k_n = 1`, `b_n ≠ 0`) -/

section OneDimResidual

/-- Upper-tail probability `Φ(a) = (gaussianReal a 1).real (Ioi 0)` of `N(a, 1)`. -/
def stdNormalPosProb (a : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), gaussianPDFReal a 1 x

lemma stdNormalPosProb_def (a : ℝ) :
    stdNormalPosProb a = ∫ x in Ioi (0 : ℝ), gaussianPDFReal a 1 x := by
  rw [stdNormalPosProb]

lemma stdNormalPosProb_eq_measureReal (a : ℝ) :
    stdNormalPosProb a = (gaussianReal a 1).real (Ioi 0) := by
  rw [stdNormalPosProb_def, measureReal_def, gaussianReal_apply_eq_integral a one_ne_zero (Ioi 0),
    ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Ioi fun x _ ↦ gaussianPDFReal_nonneg _ _ _)]

lemma stdNormalPosProb_pos (a : ℝ) : 0 < stdNormalPosProb a := by
  rw [stdNormalPosProb_def, setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp : Function.support (gaussianPDFReal a 1) ∩ Ioi 0 = Ioi 0 := by
      ext x
      simp only [mem_inter_iff, Function.mem_support, mem_Ioi, and_iff_right_iff_imp]
      intro _
      exact (gaussianPDFReal_pos a 1 x one_ne_zero).ne'
    rw [hsupp, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    exact gaussianPDFReal_nonneg a 1 x
  · exact (integrable_gaussianPDFReal a 1).integrableOn

lemma stdNormalPosProb_nonneg (a : ℝ) : 0 ≤ stdNormalPosProb a :=
  (stdNormalPosProb_pos a).le

lemma stdNormalPosProb_neg_eq_measureReal_Iic (a : ℝ) :
    stdNormalPosProb (-a) = (gaussianReal a 1).real (Iic 0) := by
  rw [stdNormalPosProb_eq_measureReal, measureReal_def, measureReal_def]
  congr 1
  have hneg : gaussianReal (-a) 1 = (gaussianReal a 1).map (fun x ↦ -x) :=
    gaussianReal_map_neg.symm
  rw [hneg, Measure.map_apply measurable_neg measurableSet_Ioi]
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ioi 0 = Iio 0 := by
    ext x
    simp
  rw [hpre]
  have hzero : (gaussianReal a 1) {0} = 0 := by
    rw [gaussianReal_apply_eq_integral a one_ne_zero {0}, integral_singleton]
    simp
  have hdisj : Disjoint (Iio (0 : ℝ)) {0} :=
    Set.disjoint_singleton_right.2 (lt_irrefl 0)
  rw [← Iio_union_right, measure_union hdisj (MeasurableSet.singleton 0), hzero, add_zero]

lemma stdNormalPosProb_add_neg (a : ℝ) :
    stdNormalPosProb a + stdNormalPosProb (-a) = 1 := by
  let _ : IsProbabilityMeasure (gaussianReal a 1) := instIsProbabilityMeasureGaussianReal a 1
  rw [stdNormalPosProb_eq_measureReal, stdNormalPosProb_neg_eq_measureReal_Iic,
    ← compl_Ioi, measureReal_add_measureReal_compl measurableSet_Ioi, probReal_univ]

lemma monotone_stdNormalPosProb : Monotone stdNormalPosProb := by
  intro a₀ a₁ hle
  let _ : IsProbabilityMeasure (gaussianReal a₀ 1) := instIsProbabilityMeasureGaussianReal a₀ 1
  let _ : IsProbabilityMeasure (gaussianReal a₁ 1) := instIsProbabilityMeasureGaussianReal a₁ 1
  rw [stdNormalPosProb_eq_measureReal, stdNormalPosProb_eq_measureReal,
    measureReal_def, measureReal_def]
  have hmap : gaussianReal a₁ 1 = (gaussianReal a₀ 1).map (fun x ↦ (a₁ - a₀) + x) := by
    rw [gaussianReal_map_const_add]
    congr 1
    ring
  rw [hmap, Measure.map_apply (measurable_const_add _) measurableSet_Ioi,
    ← measureReal_def, ← measureReal_def]
  refine measureReal_mono fun x hx ↦ ?_
  rw [mem_Ioi] at hx
  rw [mem_preimage, mem_Ioi]
  linarith

private lemma eq_inner_smul_of_finrank_eq_one {k : ℕ} (hk : k = 1)
    {b : EuclideanSpace ℝ (Fin k)} (hb : b ≠ 0) (x : EuclideanSpace ℝ (Fin k)) :
    x = ⟪‖b‖⁻¹ • b, x⟫ • (‖b‖⁻¹ • b) := by
  let E := EuclideanSpace ℝ (Fin k)
  let K : Submodule ℝ E := Submodule.span ℝ {b}
  have hdimK : Module.finrank ℝ K = 1 := finrank_span_singleton hb
  have hdimE : Module.finrank ℝ E = 1 :=
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k)).trans hk
  have hdimOrth : Module.finrank ℝ Kᗮ = 0 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal K
    rw [hdimK, hdimE] at hsum
    omega
  have horth_bot : Kᗮ = ⊥ := Submodule.finrank_eq_zero.1 hdimOrth
  have hP0 : orthProjCompl b x = 0 := by
    rw [orthProjCompl_def]
    have h0 : ∀ v ∈ Kᗮ, v = 0 := by
      rw [horth_bot]
      intro v hv
      exact hv
    exact h0 _ (Submodule.starProjection_apply_mem _ _)
  rw [orthProjCompl_apply, sub_eq_zero] at hP0
  have hbn : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 hb
  calc
    x = (⟪b, x⟫ / ‖b‖ ^ 2) • b := hP0
    _ = ⟪‖b‖⁻¹ • b, x⟫ • (‖b‖⁻¹ • b) := by
      rw [real_inner_smul_left, smul_smul]
      congr 1
      field_simp [hbn]

/-- Law of `linRegObsProcess Z Y n` in the 1-dimensional residual regime (`residDim Z n = 1`,
`linRegBVec Z X n ≠ 0`): supported on `{e, -e}` with probabilities `Φ(δ ‖b‖)` and `Φ(-δ ‖b‖)`. -/
theorem map_linRegObsProcess_eq_of_finrank_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {X : ℕ → ℝ} {Z : ℕ → Fin d → ℝ} {δ σ : ℝ} {β : Fin d → ℝ}
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, Measurable (Y i))
    (hσ : 0 < σ) (hind : iIndepFun Y P)
    (hY_law : ∀ i, HasLaw (Y i)
      (gaussianReal (δ * σ * X i + ∑ j : Fin d, β j * Z i j) ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {n : ℕ} (hk : residDim Z n = 1) (hb : linRegBVec Z X n ≠ 0) :
    let e : EuclideanSpace ℝ (Fin (residDim Z n)) :=
      ‖linRegBVec Z X n‖⁻¹ • linRegBVec Z X n
    P.map (linRegObsProcess Z Y n) =
      ENNReal.ofReal (stdNormalPosProb (δ * ‖linRegBVec Z X n‖)) • Measure.dirac e +
        ENNReal.ofReal (stdNormalPosProb (-(δ * ‖linRegBVec Z X n‖))) • Measure.dirac (-e) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin (residDim Z n))
  let b := linRegBVec Z X n
  let e : E := ‖b‖⁻¹ • b
  have he_norm : ‖e‖ = 1 := norm_smul_inv_norm hb
  let W : Ω → E := fun ω ↦
    σ⁻¹ • (compressionMat Z n).toEuclideanLin (prefixVec (fun k ↦ Y k ω) n)
  have hk1 : 1 ≤ residDim Z n := by omega
  obtain ⟨h1_law, _, _⟩ := hasLaw_linRegInner_and_orthProjCompl hσ hind hY_law n hk1 hb
  have hae_W : ∀ᵐ ω ∂P, W ω ≠ 0 := by
    filter_upwards [ae_compressionMat_prefixVec_ne_zero hσ hind hY_law hk1] with ω hne
    intro h0
    have h1 := congrArg (fun v : E ↦ σ • v) h0
    dsimp only [W] at h1
    rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul, smul_zero] at h1
    exact hne h1
  have hae_case : ∀ᵐ ω ∂P,
      (0 < ⟪e, W ω⟫ ∧ linRegObsProcess Z Y n ω = e) ∨
        (⟪e, W ω⟫ < 0 ∧ linRegObsProcess Z Y n ω = -e) := by
    filter_upwards [hae_W] with ω hW_ne
    have hW_eq : W ω = ⟪e, W ω⟫ • e := eq_inner_smul_of_finrank_eq_one hk hb (W ω)
    have hinner_ne : ⟪e, W ω⟫ ≠ 0 := by
      intro h0
      apply hW_ne
      calc
        W ω = ⟪e, W ω⟫ • e := hW_eq
        _ = (0 : ℝ) • e := by rw [h0]
        _ = 0 := zero_smul _ _
    have hU_W : linRegObsProcess Z Y n ω = NormedSpace.normalize (W ω) := by
      rw [linRegObsProcess_apply, linRegObs_def]
      have hAY : (compressionMat Z n).toEuclideanLin (prefixVec (fun k ↦ Y k ω) n) =
          σ • W ω := by
        simp [W, smul_smul, mul_inv_cancel₀ hσ.ne']
      rw [hAY, NormedSpace.normalize_smul_of_pos hσ]
    rcases lt_or_gt_of_ne hinner_ne with hneg | hpos
    · right
      refine ⟨hneg, ?_⟩
      have hpos' : 0 < -⟪e, W ω⟫ := neg_pos.2 hneg
      have hW_neg : W ω = (-⟪e, W ω⟫) • (-e) := by
        calc
          W ω = ⟪e, W ω⟫ • e := hW_eq
          _ = (-⟪e, W ω⟫) • (-e) := by rw [neg_smul, smul_neg, neg_neg]
      rw [hU_W, hW_neg, NormedSpace.normalize_smul_of_pos hpos',
        NormedSpace.normalize_eq_self_of_norm_eq_one (by simp [he_norm])]
    · left
      refine ⟨hpos, ?_⟩
      rw [hU_W, hW_eq, NormedSpace.normalize_smul_of_pos hpos,
        NormedSpace.normalize_eq_self_of_norm_eq_one he_norm]
  have he_ne : e ≠ (-e : E) := by
    intro h
    have h2 : (2 : ℝ) • e = 0 := by
      have := congrArg (fun v : E ↦ e + v) h
      simpa [two_smul] using this
    have he0 : e = 0 := (smul_eq_zero.1 h2).resolve_left (by norm_num)
    rw [he0, norm_zero] at he_norm
    norm_num at he_norm
  have hP_pos : P {ω | linRegObsProcess Z Y n ω = e} =
      ENNReal.ofReal (stdNormalPosProb (δ * ‖b‖)) := by
    have hset : {ω | linRegObsProcess Z Y n ω = e} =ᵐ[P] {ω | 0 < ⟪e, W ω⟫} := by
      refine hae_case.mono fun ω hω ↦ ?_
      rcases hω with ⟨hpos, hUe⟩ | ⟨hneg, hUne⟩
      · exact iff_of_true hUe hpos
      · refine iff_of_false ?_ (not_lt_of_gt hneg)
        intro h
        change linRegObsProcess Z Y n ω = e at h
        rw [hUne] at h
        exact he_ne.symm h
    rw [measure_congr hset]
    change P ((fun ω ↦ ⟪e, W ω⟫) ⁻¹' Ioi 0) = _
    rw [← Measure.map_apply (by fun_prop) measurableSet_Ioi, h1_law.map_eq,
      gaussianReal_apply_eq_integral _ one_ne_zero (Ioi 0), stdNormalPosProb_def]
  have hP_neg : P {ω | linRegObsProcess Z Y n ω = -e} =
      ENNReal.ofReal (stdNormalPosProb (-(δ * ‖b‖))) := by
    have hset : {ω | linRegObsProcess Z Y n ω = -e} =ᵐ[P] {ω | ⟪e, W ω⟫ ≤ 0} := by
      refine hae_case.mono fun ω hω ↦ ?_
      rcases hω with ⟨hpos, hUe⟩ | ⟨hneg, hUne⟩
      · refine iff_of_false ?_ (not_le_of_gt hpos)
        intro h
        change linRegObsProcess Z Y n ω = -e at h
        rw [hUe] at h
        exact he_ne h
      · exact iff_of_true hUne hneg.le
    rw [measure_congr hset]
    change P ((fun ω ↦ ⟪e, W ω⟫) ⁻¹' Iic 0) = _
    rw [← Measure.map_apply (by fun_prop) measurableSet_Iic, h1_law.map_eq,
      stdNormalPosProb_neg_eq_measureReal_Iic, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  ext B hB
  rw [Measure.map_apply (measurable_linRegObsProcess Z hY n) hB, add_apply,
    smul_apply, smul_apply, Measure.dirac_apply' _ hB, Measure.dirac_apply' _ hB,
    smul_eq_mul, smul_eq_mul]
  have hae_mem : ∀ᵐ ω ∂P, linRegObsProcess Z Y n ω ∈ ({e, -e} : Set E) := by
    refine hae_case.mono fun ω hω ↦ ?_
    rcases hω with ⟨_, hUe⟩ | ⟨_, hUne⟩
    · rw [hUe]
      exact mem_insert e {-e}
    · rw [hUne]
      exact mem_insert_of_mem e (mem_singleton (-e))
  have hpart :
      P (linRegObsProcess Z Y n ⁻¹' B) =
        P (linRegObsProcess Z Y n ⁻¹' (B ∩ {e})) +
          P (linRegObsProcess Z Y n ⁻¹' (B ∩ {-e})) := by
    have h1 : P (linRegObsProcess Z Y n ⁻¹' B) =
        P (linRegObsProcess Z Y n ⁻¹' (B ∩ {e, -e})) := by
      refine measure_congr ?_
      filter_upwards [hae_mem] with ω hω
      exact ⟨fun hBω ↦ ⟨hBω, hω⟩, fun h ↦ h.1⟩
    have hunion : B ∩ {e, -e} = (B ∩ {e}) ∪ (B ∩ {-e}) := by
      ext u
      simp [and_or_left]
    have hdisj : Disjoint (linRegObsProcess Z Y n ⁻¹' (B ∩ {e}))
        (linRegObsProcess Z Y n ⁻¹' (B ∩ {-e})) := by
      refine Disjoint.preimage _ (Disjoint.mono inter_subset_right inter_subset_right ?_)
      rw [Set.disjoint_singleton]
      exact he_ne
    rw [h1, hunion, preimage_union,
      measure_union hdisj
        ((measurable_linRegObsProcess Z hY n) (hB.inter (MeasurableSet.singleton _)))]
  rw [hpart]
  have hterm1 : P (linRegObsProcess Z Y n ⁻¹' (B ∩ {e})) =
      ENNReal.ofReal (stdNormalPosProb (δ * ‖b‖)) * B.indicator 1 e := by
    by_cases heB : e ∈ B
    · have hinter : B ∩ {e} = {e} := inter_eq_right.2 (singleton_subset_iff.2 heB)
      rw [hinter, indicator_of_mem heB, Pi.one_apply, mul_one]
      exact hP_pos
    · have hinter : B ∩ {e} = ∅ := inter_singleton_eq_empty.2 heB
      rw [hinter, indicator_of_notMem heB, mul_zero, preimage_empty, measure_empty]
  have hterm2 : P (linRegObsProcess Z Y n ⁻¹' (B ∩ {-e})) =
      ENNReal.ofReal (stdNormalPosProb (-(δ * ‖b‖))) * B.indicator 1 (-e) := by
    by_cases hneB : (-e : E) ∈ B
    · have hinter : B ∩ {-e} = {-e} := inter_eq_right.2 (singleton_subset_iff.2 hneB)
      rw [hinter, indicator_of_mem hneB, Pi.one_apply, mul_one]
      exact hP_neg
    · have hinter : B ∩ {-e} = ∅ := inter_singleton_eq_empty.2 hneB
      rw [hinter, indicator_of_notMem hneB, mul_zero, preimage_empty, measure_empty]
  rw [hterm1, hterm2]

end OneDimResidual

end Papers.arxiv_2502_04208

end
