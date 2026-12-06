module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyou Wang, "A remark on isolated
   removable singularity of harmonic maps in dimension two", arXiv:2503.12804,
   https://arxiv.org/abs/2503.12804. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2503_12804.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Annular Energy Estimates, Finite Dirichlet Energy, and Subcritical Decay

Establishes under standard Lean axioms the Sacks–Uhlenbeck radial-harmonic comparison, finite
Dirichlet energy, radial energy differential inequality, initial power-law energy decay, and
boosted subcritical power-law energy decay for Changyou Wang, *"A remark on isolated removable
singularity of harmonic maps in dimension two"* (`arXiv:2503.12804`).

## Main declarations

* `intervalIntegral_norm_sub_average_sq_le_deriv`,
  `abs_setIntegral_sphere_inner_radialDeriv_sub_circleAverage_le`: sharp periodic Wirtinger
  inequality on `[-π, π]` and circle boundary pairing bound.
* `radialHarmonicInterp`, `norm_sub_radialHarmonicInterp_le`,
  `setIntegral_annulus_gradSq_add_inner_vecLaplacian`, `setIntegral_annulus_gradSq_le`:
  radial-harmonic interpolant, dyadic oscillation bound, annular Green's identity, and dyadic
  annular Dirichlet energy estimate across arbitrary radii `0 < ρ < r < R`.
* `integrableOn_gradSq_of_small_selfSimilar`, `setIntegral_ball_gradSq_le_two_mul_radius_sphere`,
  `setIntegral_ball_gradSq_le_rpow_half`, `dirichletEnergy_bound_and_initial_decay`.
* `exists_subcritical_energy_decay_of_tendsto_zero`,
  `exists_subcritical_energy_decay_of_continuous_extension`.

## Source correspondence

* `main.tex`, Section 2, Proof of Theorem 1.2 (`\ref{removability}`,
  lines 326–466): `\eqref{energy1}`–`\eqref{energy9}` and subcritical Morrey decay (lines 457–465).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2503_12804

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Real Topology

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Target" => EuclideanSpace ℝ

/-! ### 1. Sharp Periodic Wirtinger Inequality and Circle Boundary Estimate -/

private lemma memLp_two_restrict_Ioc_of_continuous {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {f : ℝ → E} (hf : Continuous f) : MemLp f 2 (volume.restrict (Set.Ioc a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound
    ((hf.continuousOn.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hC x (Ioc_subset_Icc_self hx))

private lemma scalar_wirtinger_periodic {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hper : f (-π) = f π) :
    ∫ θ in -π..π, (f θ - ⨍ t in -π..π, f t) ^ 2 ≤ ∫ θ in -π..π, (deriv f θ) ^ 2 := by
  have hab : -π < π := (by linarith [Real.pi_pos]); have hlen : π - -π = 2 * π := by ring
  set avg : ℝ := ⨍ t in -π..π, f t; let f₀ : ℝ → ℂ := fun θ ↦ ((f θ - avg : ℝ) : ℂ)
  let f' : ℝ → ℂ := fun θ ↦ ((deriv f θ : ℝ) : ℂ); have hf₀_cont : Continuous f₀ :=
    Complex.continuous_ofReal.comp (hf.continuous.sub continuous_const)
  have hf'_cont : Continuous f' := Complex.continuous_ofReal.comp (hf.continuous_deriv le_rfl)
  have hc0 : fourierCoeffOn hab f₀ 0 = 0 := by
    rw [fourierCoeffOn_eq_integral]
    simp_rw [show ∀ x : ℝ, fourier (-0 : ℤ) (x : AddCircle (π - -π)) • f₀ x = f₀ x from
      fun _ ↦ by simp]
    have hint_f : IntervalIntegrable f volume (-π) π := hf.continuous.intervalIntegrable _ _
    have hint_real : ∫ θ in -π..π, (f θ - avg) = 0 := by
      rw [intervalIntegral.integral_sub hint_f intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      simp only [avg, interval_average_eq, hlen, smul_eq_mul]; field_simp [Real.pi_pos.ne']; ring
    have hofReal : (∫ θ in -π..π, f₀ θ) = ((∫ θ in -π..π, (f θ - avg) : ℝ) : ℂ) := by
      simpa [f₀] using
        Complex.ofRealCLM.intervalIntegral_comp_comm (hint_f.sub intervalIntegrable_const)
    rw [hofReal, hint_real, Complex.ofReal_zero, smul_zero]
  have hcoeff_le (n : ℤ) : ‖fourierCoeffOn hab f₀ n‖ ^ 2 ≤ ‖fourierCoeffOn hab f' n‖ ^ 2 := by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [hc0, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
    · have hderiv : ∀ x ∈ Set.uIcc (-π) π, HasDerivAt f₀ (f' x) x := fun x _ ↦
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
          (((hf.differentiable one_ne_zero x).hasDerivAt).sub_const avg)
      have hfc := fourierCoeffOn_of_hasDerivAt hab hn hderiv (hf'_cont.intervalIntegrable _ _)
      rw [show f₀ π - f₀ (-π) = 0 by simp [f₀, hper], mul_zero, zero_sub,
        show (π : ℂ) - ↑(-π) = 2 * ↑π by push_cast; ring] at hfc
      have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have hsimp : fourierCoeffOn hab f₀ n = (I * (n : ℂ))⁻¹ * fourierCoeffOn hab f' n := by
        rw [hfc]; field_simp [hpi_ne, Int.cast_ne_zero.mpr hn, Complex.I_ne_zero]
      have hn_ge : (1 : ℝ) ≤ ‖(n : ℂ)‖ := by
        rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hn
      have hnorm_le : ‖fourierCoeffOn hab f₀ n‖ ≤ ‖fourierCoeffOn hab f' n‖ := by
        rw [hsimp, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul]
        exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hn_ge)
          (norm_nonneg _)).trans_eq (one_mul _)
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hle_sum := hasSum_le hcoeff_le
    (hasSum_sq_fourierCoeffOn hab (memLp_two_restrict_Ioc_of_continuous hf₀_cont))
    (hasSum_sq_fourierCoeffOn hab (memLp_two_restrict_Ioc_of_continuous hf'_cont))
  rw [hlen, smul_eq_mul, smul_eq_mul] at hle_sum
  have hint_le := le_of_mul_le_mul_left hle_sum (by positivity : 0 < (2 * π)⁻¹)
  have heq₀ : (fun θ : ℝ ↦ ‖f₀ θ‖ ^ 2) = fun θ : ℝ ↦ (f θ - avg) ^ 2 := by
    ext θ; dsimp only [f₀]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have heq' : (fun θ : ℝ ↦ ‖f' θ‖ ^ 2) = fun θ : ℝ ↦ (deriv f θ) ^ 2 := by
    ext θ; dsimp only [f']; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rwa [heq₀, heq'] at hint_le

/-- **Sharp periodic Wirtinger inequality on `[-π, π]`**: for a `C¹` map
`g : ℝ → EuclideanSpace ℝ (Fin L)` with `g (-π) = g π`, the `L²` squared deviation of `g` from its
interval average on `[-π, π]` is at most `∫_{-π}^π ‖deriv g θ‖² dθ` (with sharp constant `1`). -/
theorem intervalIntegral_norm_sub_average_sq_le_deriv {L : ℕ}
    {g : ℝ → EuclideanSpace ℝ (Fin L)} (hg : ContDiff ℝ 1 g) (hper : g (-Real.pi) = g Real.pi) :
    ∫ θ in -Real.pi..Real.pi, ‖g θ - ⨍ t in -Real.pi..Real.pi, g t‖ ^ 2 ≤
      ∫ θ in -Real.pi..Real.pi, ‖deriv g θ‖ ^ 2 := by
  let proj (ℓ : Fin L) : Target (Fin L) →L[ℝ] ℝ := EuclideanSpace.proj ℓ
  have hproj_avg (ℓ : Fin L) : (⨍ t in -π..π, g t) ℓ = ⨍ t in -π..π, g t ℓ := by
    simp only [interval_average_eq, PiLp.smul_apply]; congr 1
    exact ((proj ℓ).intervalIntegral_comp_comm (μ := volume)
      (hg.continuous.intervalIntegrable _ _)).symm
  have hproj_deriv (ℓ : Fin L) (θ : ℝ) : (deriv g θ) ℓ = deriv (fun t ↦ g t ℓ) θ :=
    ((proj ℓ).hasFDerivAt.comp_hasDerivAt θ
      ((hg.differentiable one_ne_zero θ).hasDerivAt)).deriv.symm
  have hlhs : (∫ θ in -π..π, ‖g θ - ⨍ t in -π..π, g t‖ ^ 2) =
      ∑ ℓ : Fin L, ∫ θ in -π..π, (g θ ℓ - ⨍ t in -π..π, g t ℓ) ^ 2 := by
    simp_rw [show ∀ θ : ℝ, ‖g θ - ⨍ t in -π..π, g t‖ ^ 2 =
        ∑ ℓ : Fin L, (g θ ℓ - ⨍ t in -π..π, g t ℓ) ^ 2 from fun θ ↦ by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by
        rw [PiLp.sub_apply, hproj_avg ℓ, Real.norm_eq_abs, sq_abs]]
    exact intervalIntegral.integral_finsetSum fun ℓ _ ↦
      ((((proj ℓ).continuous.comp hg.continuous).sub continuous_const).pow 2).intervalIntegrable _ _
  have hrhs : (∫ θ in -π..π, ‖deriv g θ‖ ^ 2) =
      ∑ ℓ : Fin L, ∫ θ in -π..π, (deriv (fun t ↦ g t ℓ) θ) ^ 2 := by
    simp_rw [show ∀ θ : ℝ, ‖deriv g θ‖ ^ 2 = ∑ ℓ : Fin L, (deriv (fun t ↦ g t ℓ) θ) ^ 2 from
      fun θ ↦ by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [hproj_deriv ℓ θ, Real.norm_eq_abs, sq_abs]]
    exact intervalIntegral.integral_finsetSum fun ℓ _ ↦
      ((((proj ℓ).contDiff.comp hg).continuous_deriv le_rfl).pow 2).intervalIntegrable _ _
  rw [hlhs, hrhs]; exact Finset.sum_le_sum fun ℓ _ ↦
    scalar_wirtinger_periodic ((proj ℓ).contDiff.comp hg) (congrArg (fun v ↦ v ℓ) hper)

private lemma polarPoint_eq_smul_unit (r θ : ℝ) : polarPoint r θ = r • polarPoint 1 θ := by
  rw [polarPoint_def, polarPoint_def]; ext i; fin_cases i <;> simp

private lemma contDiff_polarPoint (r : ℝ) : ContDiff ℝ ∞ (polarPoint r) := by
  rw [show polarPoint r = fun θ ↦ (r * Real.cos θ) • EuclideanSpace.single 0 1 +
      (r * Real.sin θ) • EuclideanSpace.single 1 1 by
    ext θ i; rw [polarPoint_def]; fin_cases i <;> simp]
  exact ((contDiff_const.mul Real.contDiff_cos).smul contDiff_const).add
    ((contDiff_const.mul Real.contDiff_sin).smul contDiff_const)

private lemma polarPoint_neg_pi_eq_pi (r : ℝ) : polarPoint r (-π) = polarPoint r π := by
  rw [polarPoint_def, polarPoint_def]; ext i; fin_cases i <;> simp

private lemma polarPoint_add_two_pi (r θ : ℝ) : polarPoint r (θ + 2 * π) = polarPoint r θ := by
  rw [polarPoint_def, polarPoint_def]
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma polarPoint_mem_puncturedBall {r R : ℝ} (hr : r ∈ Set.Ioo 0 R) (θ : ℝ) :
    polarPoint r θ ∈ Metric.ball (0 : Plane) R \ {0} :=
  ⟨by rw [mem_ball_zero_iff, norm_polarPoint hr.1.le]; exact hr.2,
    norm_ne_zero_iff.mp (by rw [norm_polarPoint hr.1.le]; exact hr.1.ne')⟩

private lemma continuous_radialDeriv_polarPoint {L : ℕ} {R r : ℝ} (hr : r ∈ Set.Ioo 0 R)
    {U : Plane → Target (Fin L)} (hU : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0})) :
    Continuous (fun θ : ℝ ↦ radialDeriv U (polarPoint r θ)) := by
  have hfd : Continuous (fun θ : ℝ ↦ fderiv ℝ U (polarPoint r θ)) :=
    (hU.continuousOn_fderiv_of_isOpen (isOpen_ball.sdiff isClosed_singleton)
      le_rfl).comp_continuous (continuous_polarPoint r) (polarPoint_mem_puncturedBall hr)
  rw [show (fun θ : ℝ ↦ radialDeriv U (polarPoint r θ)) =
      fun θ : ℝ ↦ fderiv ℝ U (polarPoint r θ) (polarPoint 1 θ) from
    funext fun θ ↦ by rw [radialDeriv_def, unitRadial_polarPoint hr.1 θ]]
  exact hfd.clm_apply (continuous_polarPoint 1)

private lemma continuous_angularDeriv_polarPoint {L : ℕ} {R r : ℝ} (hr : r ∈ Set.Ioo 0 R)
    {U : Plane → Target (Fin L)} (hU : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0})) :
    Continuous (fun θ : ℝ ↦ angularDeriv U (polarPoint r θ)) :=
  ((hU.continuousOn_fderiv_of_isOpen (isOpen_ball.sdiff isClosed_singleton)
    le_rfl).comp_continuous (continuous_polarPoint r)
    (polarPoint_mem_puncturedBall hr)).clm_apply (rot90.continuous.comp (continuous_polarPoint r))

private lemma abs_setIntegral_sphere_le_polarPoint {r : ℝ} (hr : 0 < r) (f : Plane → ℝ) :
    |∫ x in Metric.sphere (0 : Plane) r, f x ∂μHE[1]| ≤ r * ∫ θ in -π..π, |f (polarPoint r θ)| := by
  rw [setIntegral_sphere_eq_intervalIntegral_polarPoint hr, smul_eq_mul, abs_mul, abs_of_pos hr]
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
    (f := fun θ ↦ f (polarPoint r θ)) (μ := volume) (by linarith [Real.pi_pos])

/-- **Sharp circle boundary pairing estimate**: for `0 < r < R` and `U` of class `C¹` on
`B_R(0) \ {0}`, `|∫_{∂B_r(0)} ⟪radialDeriv U x, U x - circleAverage U r⟫ dμHE[1]| ≤
(r / 2) ∫_{∂B_r(0)} gradSq U x dμHE[1]`. -/
theorem abs_setIntegral_sphere_inner_radialDeriv_sub_circleAverage_le {L : ℕ} {R r : ℝ}
    (hr : r ∈ Set.Ioo 0 R) {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)}
    (hU : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0})) :
    |∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r,
        ⟪radialDeriv U x, U x - circleAverage U r⟫_ℝ ∂μHE[1]| ≤
      (r / 2) * ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r, gradSq U x ∂μHE[1] := by
  have hOpen : IsOpen (Metric.ball (0 : Plane) R \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hr0 : 0 < r := hr.1; have hab : -π ≤ π := by linarith [Real.pi_pos]
  let g : ℝ → Target (Fin L) := fun θ ↦ U (polarPoint r θ)
  have hg_cd : ContDiff ℝ 1 g :=
    hU.comp_contDiff ((contDiff_polarPoint r).of_le (by simp)) (polarPoint_mem_puncturedBall hr)
  have hg_deriv (θ : ℝ) : deriv g θ = angularDeriv U (polarPoint r θ) :=
    deriv_polarPoint_eq_angularDeriv r θ
      ((hU.contDiffAt (hOpen.mem_nhds (polarPoint_mem_puncturedBall hr θ))).differentiableAt
        one_ne_zero)
  have hrad_c := continuous_radialDeriv_polarPoint hr hU
  have hang_c := continuous_angularDeriv_polarPoint hr hU
  have hint_abs : IntervalIntegrable
      (fun θ ↦ 2 * r * |⟪radialDeriv U (polarPoint r θ), g θ - circleAverage U r⟫_ℝ|)
      volume (-π) π :=
    (continuous_const.mul
      ((hrad_c.inner (hg_cd.continuous.sub continuous_const)).abs)).intervalIntegrable _ _
  have hint_rad : IntervalIntegrable (fun θ ↦ r ^ 2 * ‖radialDeriv U (polarPoint r θ)‖ ^ 2)
      volume (-π) π := (continuous_const.mul (hrad_c.norm.pow 2)).intervalIntegrable _ _
  have hint_dev : IntervalIntegrable (fun θ ↦ ‖g θ - circleAverage U r‖ ^ 2) volume (-π) π :=
    ((hg_cd.continuous.sub continuous_const).norm.pow 2).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hab hint_abs (hint_rad.add hint_dev) fun θ _ ↦ by
    nlinarith [abs_real_inner_le_norm (radialDeriv U (polarPoint r θ)) (g θ - circleAverage U r),
      sq_nonneg (r * ‖radialDeriv U (polarPoint r θ)‖ - ‖g θ - circleAverage U r‖)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_rad hint_dev,
    intervalIntegral.integral_const_mul] at hmono
  have hwirt : (∫ θ in -π..π, ‖g θ - circleAverage U r‖ ^ 2) ≤
      ∫ θ in -π..π, ‖angularDeriv U (polarPoint r θ)‖ ^ 2 := by
    rw [circleAverage_eq_intervalAverage U hr0]
    simpa only [hg_deriv] using
      intervalIntegral_norm_sub_average_sq_le_deriv hg_cd (by simp [g, polarPoint_neg_pi_eq_pi])
  have hlhs_eq := mul_le_mul_of_nonneg_left (abs_setIntegral_sphere_le_polarPoint hr0
    fun x ↦ ⟪radialDeriv U x, U x - circleAverage U r⟫_ℝ) zero_le_two
  rw [← mul_assoc] at hlhs_eq
  have hrhs_eq : r * (∫ x in Metric.sphere (0 : Plane) r, gradSq U x ∂μHE[1]) =
      r ^ 2 * (∫ θ in -π..π, ‖radialDeriv U (polarPoint r θ)‖ ^ 2) +
        ∫ θ in -π..π, ‖angularDeriv U (polarPoint r θ)‖ ^ 2 := by
    rw [setIntegral_sphere_eq_intervalIntegral_polarPoint hr0, smul_eq_mul, ← mul_assoc, ← sq]
    simp_rw [show ∀ θ : ℝ, gradSq U (polarPoint r θ) =
        ‖radialDeriv U (polarPoint r θ)‖ ^ 2 + ‖angularDeriv U (polarPoint r θ)‖ ^ 2 / r ^ 2 from
      fun θ ↦ by
        rw [gradSq_eq_radialDeriv_sq_add_angularDeriv_sq U
          (polarPoint_mem_puncturedBall hr θ).2, norm_polarPoint hr0.le]]
    have hi1 : IntervalIntegrable (fun θ ↦ ‖radialDeriv U (polarPoint r θ)‖ ^ 2) volume (-π) π :=
      (hrad_c.norm.pow 2).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ ↦ ‖angularDeriv U (polarPoint r θ)‖ ^ 2 / r ^ 2)
        volume (-π) π := ((hang_c.norm.pow 2).div_const (r ^ 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2,
      mul_add, intervalIntegral.integral_div, mul_div_cancel₀ _ (pow_ne_zero 2 hr0.ne')]
  linarith

/-! ### 2. Annular Radial-Harmonic Interpolant, Oscillation Bound, and Green's Identity -/

/-- Radial-harmonic interpolant `a + (log ‖x‖) • b` on `ℝ²` matching `circleAverage U r₁` on
`Metric.sphere 0 r₁` and `circleAverage U r₂` on `Metric.sphere 0 r₂`. -/
def radialHarmonicInterp {L : ℕ} (U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L))
    (r₁ r₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin L) :=
  let b := (Real.log (r₂ / r₁))⁻¹ • (circleAverage U r₂ - circleAverage U r₁)
  (circleAverage U r₁ - Real.log r₁ • b) + Real.log ‖x‖ • b

/-- Unfolded formula for `radialHarmonicInterp`. -/
theorem radialHarmonicInterp_def {L : ℕ} (U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L))
    (r₁ r₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    radialHarmonicInterp U r₁ r₂ x =
      (circleAverage U r₁ -
        Real.log r₁ • ((Real.log (r₂ / r₁))⁻¹ • (circleAverage U r₂ - circleAverage U r₁))) +
      Real.log ‖x‖ • ((Real.log (r₂ / r₁))⁻¹ • (circleAverage U r₂ - circleAverage U r₁)) := rfl

private lemma radialHarmonicInterp_eq_add_sub_log {L : ℕ} (U : Plane → Target (Fin L))
    (r₁ r₂ : ℝ) (x : Plane) :
    radialHarmonicInterp U r₁ r₂ x = circleAverage U r₁ +
      ((Real.log ‖x‖ - Real.log r₁) / Real.log (r₂ / r₁)) •
        (circleAverage U r₂ - circleAverage U r₁) := by
  rw [radialHarmonicInterp_def, sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul, smul_smul]
  congr 2; ring

/-- On `Metric.sphere 0 r₁`, `radialHarmonicInterp U r₁ r₂` equals `circleAverage U r₁`. -/
theorem radialHarmonicInterp_eq_circleAverage_left {L : ℕ}
    (U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)) (r₁ r₂ : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.sphere 0 r₁) :
    radialHarmonicInterp U r₁ r₂ x = circleAverage U r₁ := by
  rw [mem_sphere_zero_iff_norm] at hx
  rw [radialHarmonicInterp_eq_add_sub_log, hx, sub_self, zero_div, zero_smul, add_zero]

/-- On `Metric.sphere 0 r₂` (`0 < r₁ < r₂`), `radialHarmonicInterp U r₁ r₂` equals
`circleAverage U r₂`. -/
theorem radialHarmonicInterp_eq_circleAverage_right {L : ℕ}
    (U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.sphere 0 r₂) :
    radialHarmonicInterp U r₁ r₂ x = circleAverage U r₂ := by
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  have hlog_pos : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr hr₁₂)
  rw [mem_sphere_zero_iff_norm] at hx
  rw [radialHarmonicInterp_eq_add_sub_log, hx, ← Real.log_div hr₂.ne' hr₁.ne',
    div_self hlog_pos.ne', one_smul, add_sub_cancel]

private lemma log_norm_eq_half_log_norm_sq (x : Plane) :
    Real.log ‖x‖ = (1 / 2 : ℝ) * Real.log (‖x‖ ^ 2) := by rw [Real.log_pow]; ring

private lemma contDiffAt_log_norm {n : WithTop ℕ∞} {x : Plane} (hx : x ≠ 0) :
    ContDiffAt ℝ n (fun y : Plane ↦ Real.log ‖y‖) x := by
  rw [funext log_norm_eq_half_log_norm_sq]
  exact contDiffAt_const.mul ((Real.contDiffAt_log.mpr
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).comp x (contDiff_norm_sq ℝ).contDiffAt)

private lemma hasFDerivAt_log_norm {x : Plane} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Plane ↦ Real.log ‖y‖) ((‖x‖ ^ 2)⁻¹ • innerSL ℝ x) x := by
  rw [funext log_norm_eq_half_log_norm_sq]
  refine (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.log
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private lemma laplacian_log_norm_eq_zero {x : Plane} (hx : x ≠ 0) :
    Δ (fun y : Plane ↦ Real.log ‖y‖) x = 0 := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ fun y : Plane ↦ Real.log ‖y‖) x :=
    ((contDiffAt_log_norm hx (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hdf]
  have hterm (i : Fin 2) :
      fderiv ℝ (fun y : Plane ↦
          fderiv ℝ (fun z ↦ Real.log ‖z‖) y (EuclideanSpace.basisFun (Fin 2) ℝ i)) x
        (EuclideanSpace.basisFun (Fin 2) ℝ i) = (‖x‖ ^ 2 - 2 * (x i) ^ 2) / ‖x‖ ^ 4 := by
    set e := EuclideanSpace.basisFun (Fin 2) ℝ i
    let proj_i : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
    have he_apply (y : Plane) : ⟪y, e⟫_ℝ = y i := by
      rw [real_inner_comm]
      simpa [e, EuclideanSpace.basisFun_repr] using
        ((EuclideanSpace.basisFun (Fin 2) ℝ).repr_apply_apply y i).symm
    have hev : (fun y : Plane ↦ fderiv ℝ (fun z ↦ Real.log ‖z‖) y e) =ᶠ[𝓝 x]
        fun y ↦ (‖y‖ ^ 2)⁻¹ * y i := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      rw [(hasFDerivAt_log_norm hy).fderiv]; simp [he_apply y]
    have hx2_ne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    have hinv : HasFDerivAt (fun y : Plane ↦ (‖y‖ ^ 2)⁻¹)
        ((-((‖x‖ ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ x)) x :=
      (hasDerivAt_inv hx2_ne).comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have hprod_aux : HasFDerivAt (fun y : Plane ↦ (‖y‖ ^ 2)⁻¹ * y i)
        ((‖x‖ ^ 2)⁻¹ • proj_i + x i • ((-((‖x‖ ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ x))) x :=
      hinv.mul proj_i.hasFDerivAt
    rw [DFunLike.congr_fun (hprod_aux.congr_of_eventuallyEq hev).fderiv e]
    have he_i : proj_i e = 1 := by simp [proj_i, e, EuclideanSpace.basisFun_apply]
    simp only [add_apply, smul_apply, innerSL_apply_apply, he_apply x, he_i,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; field_simp [hx2_ne]; ring
  rw [Fin.sum_univ_two, hterm 0, hterm 1]
  have hx_sq : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
  field_simp [pow_ne_zero 4 (norm_ne_zero_iff.mpr hx)]; linarith

/-- Away from the origin, `radialHarmonicInterp U r₁ r₂` is `C^n` for every `n : WithTop ℕ∞`. -/
theorem contDiffAt_radialHarmonicInterp {L : ℕ}
    (U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)) (r₁ r₂ : ℝ)
    {n : WithTop ℕ∞} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ContDiffAt ℝ n (radialHarmonicInterp U r₁ r₂) x :=
  contDiffAt_const.add ((contDiffAt_log_norm hx).smul contDiffAt_const)

private lemma hasFDerivAt_radialHarmonicInterp {L : ℕ} (U : Plane → Target (Fin L)) (r₁ r₂ : ℝ)
    {x : Plane} (hx : x ≠ 0) :
    HasFDerivAt (radialHarmonicInterp U r₁ r₂)
      (((‖x‖ ^ 2)⁻¹ • innerSL ℝ x).smulRight
        ((Real.log (r₂ / r₁))⁻¹ • (circleAverage U r₂ - circleAverage U r₁))) x :=
  ((hasFDerivAt_log_norm hx).smul_const
    ((Real.log (r₂ / r₁))⁻¹ • (circleAverage U r₂ - circleAverage U r₁))).const_add
    (circleAverage U r₁ -
      Real.log r₁ • ((Real.log (r₂ / r₁))⁻¹ • (circleAverage U r₂ - circleAverage U r₁)))

/-- Away from the origin, `radialHarmonicInterp U r₁ r₂` has zero angular derivative. -/
theorem angularDeriv_radialHarmonicInterp {L : ℕ}
    (U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)) (r₁ r₂ : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    angularDeriv (radialHarmonicInterp U r₁ r₂) x = 0 := by
  rw [angularDeriv_def, (hasFDerivAt_radialHarmonicInterp U r₁ r₂ hx).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
    inner_self_rot90, smul_eq_mul, mul_zero, zero_smul]

/-- Away from the origin, `radialDeriv (radialHarmonicInterp U r₁ r₂) x = ‖x‖⁻¹ • b`. -/
theorem radialDeriv_radialHarmonicInterp {L : ℕ}
    (U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)) (r₁ r₂ : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    radialDeriv (radialHarmonicInterp U r₁ r₂) x =
      ‖x‖⁻¹ • ((Real.log (r₂ / r₁))⁻¹ • (circleAverage U r₂ - circleAverage U r₁)) := by
  rw [radialDeriv_def, (hasFDerivAt_radialHarmonicInterp U r₁ r₂ hx).fderiv, unitRadial_def]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
    real_inner_smul_right, real_inner_self_eq_norm_sq, smul_eq_mul]
  congr 1; field_simp [norm_ne_zero_iff.mpr hx]

/-- Away from the origin, `radialHarmonicInterp U r₁ r₂` is componentwise harmonic. -/
theorem vecLaplacian_radialHarmonicInterp {L : ℕ}
    (U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)) (r₁ r₂ : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    vecLaplacian (radialHarmonicInterp U r₁ r₂) x = 0 := by
  ext ℓ; rw [vecLaplacian_apply, PiLp.zero_apply]
  set b := (Real.log (r₂ / r₁))⁻¹ • (circleAverage U r₂ - circleAverage U r₁)
  set a := circleAverage U r₁ - Real.log r₁ • b; let flog : Plane → ℝ := fun y ↦ Real.log ‖y‖
  have hcoord : (fun y : Plane ↦ radialHarmonicInterp U r₁ r₂ y ℓ) =
      (fun _ ↦ a ℓ) + fun y ↦ b ℓ • flog y := by
    ext y; simp [radialHarmonicInterp_def, a, b, flog, mul_comm]
  rw [hcoord, contDiffAt_const.laplacian_add ((contDiffAt_log_norm hx).const_smul (b ℓ)),
    laplacian_const, Pi.zero_apply, zero_add]
  change Δ (b ℓ • flog) x = 0
  rw [laplacian_smul (b ℓ) (contDiffAt_log_norm hx), laplacian_log_norm_eq_zero hx, smul_zero]

private lemma norm_circleAverage_sub_const_le {L : ℕ} {R s M : ℝ} (hs : s ∈ Set.Ioo 0 R)
    {U : Plane → Target (Fin L)} (hU : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0}))
    (v : Target (Fin L)) (hbd : ∀ θ ∈ Set.Icc (-π) π, ‖U (polarPoint s θ) - v‖ ≤ M) :
    ‖circleAverage U s - v‖ ≤ M := by
  have hab : -π ≤ π := by linarith [Real.pi_pos]
  have hc : Continuous (fun θ ↦ U (polarPoint s θ)) :=
    hU.continuousOn.comp_continuous (continuous_polarPoint s) (polarPoint_mem_puncturedBall hs)
  have hrep : circleAverage U s - v = (2 * π)⁻¹ • ∫ θ in -π..π, (U (polarPoint s θ) - v) := by
    rw [circleAverage_eq_intervalAverage U hs.1, interval_average_eq, show π - -π = 2 * π by ring,
      intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, show π - -π = 2 * π by ring,
      smul_sub, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  rw [hrep, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hint : ‖∫ θ in -π..π, (U (polarPoint s θ) - v)‖ ≤ M * |π - -π| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦
      hbd θ (Ioc_subset_Icc_self (Set.uIoc_of_le hab ▸ hθ))
  rw [show π - -π = 2 * π by ring, abs_of_pos (by positivity)] at hint
  exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq (by field_simp [Real.pi_pos.ne'])

private lemma norm_sub_circleAverage_le_pi_mul {L : ℕ} {R ε₀ : ℝ} {U : Plane → Target (Fin L)}
    (hU : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0}))
    (hU_grad : ∀ y ∈ Metric.ball 0 R \ {0}, gradNorm U y ≤ ε₀ / ‖y‖)
    {x : Plane} (hx : x ∈ Metric.ball 0 R \ {0}) : ‖U x - circleAverage U ‖x‖‖ ≤ π * ε₀ := by
  have hOpen : IsOpen (Metric.ball (0 : Plane) R \ {0}) := isOpen_ball.sdiff isClosed_singleton
  set ρ := ‖x‖; have hρ0 : 0 < ρ := norm_pos_iff.mpr hx.2
  have hρ : ρ ∈ Set.Ioo 0 R := ⟨hρ0, mem_ball_zero_iff.mp hx.1⟩
  have hε₀ : 0 ≤ ε₀ := by
    have h1 := mul_nonneg ((gradNorm_nonneg U x).trans (hU_grad x hx)) hρ0.le
    rwa [div_mul_cancel₀ _ hρ0.ne'] at h1
  set θ₀ := (planeToComplex x).arg
  have hθ₀_mem : θ₀ ∈ Set.Icc (-π) π := ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  have hx_polar : polarPoint ρ θ₀ = x := by
    apply planeToComplex.injective; rw [planeToComplex_polarPoint]
    have hcexp := Complex.norm_mul_exp_arg_mul_I (planeToComplex x)
    rw [planeToComplex.norm_map] at hcexp; simpa only [circleMap, zero_add, mul_comm I] using hcexp
  let g : ℝ → Target (Fin L) := fun θ ↦ U (polarPoint ρ θ)
  have hbound (t : ℝ) : ‖angularDeriv U (polarPoint ρ t)‖ ≤ ε₀ := by
    have hm := polarPoint_mem_puncturedBall hρ t
    calc ‖angularDeriv U (polarPoint ρ t)‖
        ≤ ‖fderiv ℝ U (polarPoint ρ t)‖ * ‖rot90 (polarPoint ρ t)‖ :=
          (fderiv ℝ U (polarPoint ρ t)).le_opNorm _
      _ ≤ gradNorm U (polarPoint ρ t) * ρ := by
          rw [norm_rot90, norm_polarPoint hρ0.le]; gcongr; exact norm_fderiv_le_gradNorm U _
      _ ≤ (ε₀ / ρ) * ρ := by
          gcongr; simpa only [norm_polarPoint hρ0.le] using hU_grad (polarPoint ρ t) hm
      _ = ε₀ := div_mul_cancel₀ ε₀ hρ0.ne'
  have hhd (t : ℝ) : HasDerivAt g (angularDeriv U (polarPoint ρ t)) t :=
    hasDerivAt_angular_polarPoint ρ t
      ((hU.contDiffAt (hOpen.mem_nhds (polarPoint_mem_puncturedBall hρ t))).differentiableAt
        one_ne_zero)
  have hg_lip (t₁ t₂ : ℝ) : ‖g t₁ - g t₂‖ ≤ ε₀ * |t₁ - t₂| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hhd t).hasDerivWithinAt) (fun t _ ↦ hbound t) convex_univ trivial trivial
  rw [norm_sub_rev]; refine norm_circleAverage_sub_const_le hρ hU (U x) fun φ hφ ↦ ?_
  rw [← hx_polar, norm_sub_rev]
  by_cases h1 : |θ₀ - φ| ≤ π
  · exact (hg_lip θ₀ φ).trans (by nlinarith)
  · push Not at h1
    rcases lt_or_gt_of_ne (a := θ₀ - φ) (b := 0)
        (fun heq ↦ by rw [heq, abs_zero] at h1; linarith [Real.pi_pos]) with hneg | hpos
    · have hlt : θ₀ - φ < -π := by rw [abs_of_neg hneg] at h1; linarith
      have hper : g (θ₀ + 2 * π) = g θ₀ := by simp [g, polarPoint_add_two_pi]
      have habs : |θ₀ + 2 * π - φ| ≤ π := abs_le.mpr ⟨by linarith [hθ₀_mem.1, hφ.2], by linarith⟩
      change ‖g θ₀ - g φ‖ ≤ _; rw [← hper]; exact (hg_lip (θ₀ + 2 * π) φ).trans (by nlinarith)
    · have hgt : π < θ₀ - φ := by rwa [abs_of_pos hpos] at h1
      have hper : g (φ + 2 * π) = g φ := by simp [g, polarPoint_add_two_pi]
      have habs : |θ₀ - (φ + 2 * π)| ≤ π :=
        abs_le.mpr ⟨by linarith [hθ₀_mem.1, hφ.2], by linarith [hθ₀_mem.2, hφ.1]⟩
      change ‖g θ₀ - g φ‖ ≤ _; rw [← hper]; exact (hg_lip θ₀ (φ + 2 * π)).trans (by nlinarith)

private lemma norm_circleAverage_sub_le_of_le_two_mul {L : ℕ} {R ε₀ s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ < R) (hratio : s₂ ≤ 2 * s₁) (hε₀ : 0 ≤ ε₀)
    {U : Plane → Target (Fin L)} (hU : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0}))
    (hU_grad : ∀ y ∈ Metric.ball 0 R \ {0}, gradNorm U y ≤ ε₀ / ‖y‖) :
    ‖circleAverage U s₂ - circleAverage U s₁‖ ≤ ε₀ := by
  have hOpen : IsOpen (Metric.ball (0 : Plane) R \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hs₂0 : 0 < s₂ := hs₁.trans_le hs₁₂
  have hray (θ : ℝ) : ‖U (polarPoint s₂ θ) - U (polarPoint s₁ θ)‖ ≤ ε₀ := by
    have hhd : ∀ s ∈ Set.Icc s₁ s₂, HasDerivWithinAt (fun ρ ↦ U (polarPoint ρ θ))
        (radialDeriv U (polarPoint s θ)) (Set.Icc s₁ s₂) s := fun s hs ↦
      (hasDerivAt_radial_polarPoint (hs₁.trans_le hs.1) θ ((hU.contDiffAt (hOpen.mem_nhds
        (polarPoint_mem_puncturedBall ⟨hs₁.trans_le hs.1, hs.2.trans_lt hs₂⟩ θ))).differentiableAt
        one_ne_zero)).hasDerivWithinAt
    have hbd : ∀ s ∈ Set.Icc s₁ s₂, ‖radialDeriv U (polarPoint s θ)‖ ≤ ε₀ / s₁ := fun s hs ↦ by
      have hs_pos : 0 < s := hs₁.trans_le hs.1
      have hs_mem := polarPoint_mem_puncturedBall ⟨hs_pos, hs.2.trans_lt hs₂⟩ θ
      calc ‖radialDeriv U (polarPoint s θ)‖
          ≤ ‖fderiv ℝ U (polarPoint s θ)‖ * ‖unitRadial (polarPoint s θ)‖ :=
            (fderiv ℝ U (polarPoint s θ)).le_opNorm _
        _ ≤ gradNorm U (polarPoint s θ) := by
            rw [norm_unitRadial hs_mem.2, mul_one]; exact norm_fderiv_le_gradNorm U _
        _ ≤ ε₀ / s := by simpa only [norm_polarPoint hs_pos.le] using hU_grad _ hs_mem
        _ ≤ ε₀ / s₁ := div_le_div_of_nonneg_left hε₀ hs₁ hs.1
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hhd hbd (convex_Icc s₁ s₂)
      (left_mem_Icc.mpr hs₁₂) (right_mem_Icc.mpr hs₁₂)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs₁₂)] at hmvt
    exact hmvt.trans ((mul_le_mul_of_nonneg_left (by linarith)
      (div_nonneg hε₀ hs₁.le)).trans_eq (div_mul_cancel₀ ε₀ hs₁.ne'))
  have hc₁ : Continuous (fun θ ↦ U (polarPoint s₁ θ)) :=
    hU.continuousOn.comp_continuous (continuous_polarPoint s₁)
      (polarPoint_mem_puncturedBall ⟨hs₁, hs₁₂.trans_lt hs₂⟩)
  have hc₂ : Continuous (fun θ ↦ U (polarPoint s₂ θ)) :=
    hU.continuousOn.comp_continuous (continuous_polarPoint s₂)
      (polarPoint_mem_puncturedBall ⟨hs₂0, hs₂⟩)
  rw [circleAverage_eq_intervalAverage U hs₂0, circleAverage_eq_intervalAverage U hs₁,
    interval_average_eq, interval_average_eq, show π - -π = 2 * π by ring, ← smul_sub,
    ← intervalIntegral.integral_sub (hc₂.intervalIntegrable _ _) (hc₁.intervalIntegrable _ _),
    norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hint_bd : ‖∫ θ in -π..π, (U (polarPoint s₂ θ) - U (polarPoint s₁ θ))‖ ≤ ε₀ * |π - -π| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ hray θ
  rw [show π - -π = 2 * π by ring, abs_of_pos (by positivity)] at hint_bd
  exact (mul_le_mul_of_nonneg_left hint_bd (by positivity)).trans_eq
    (by field_simp [Real.pi_pos.ne'])

/-- **Oscillation bound against `radialHarmonicInterp` on a dyadic annulus**: if `U` is `C¹` on
`B_R(0) \ {0}` with `gradNorm U x ≤ ε₀ / ‖x‖` (`0 ≤ ε₀`) and `0 < r₁ < r₂ < R` with `r₂ ≤ 2 r₁`,
then `‖U x - radialHarmonicInterp U r₁ r₂ x‖ ≤ (π + 1) ε₀` for every `x` with `r₁ ≤ ‖x‖ ≤ r₂`. -/
theorem norm_sub_radialHarmonicInterp_le {L : ℕ} {R ε₀ r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < R) (hratio : r₂ ≤ 2 * r₁) (hε₀ : 0 ≤ ε₀)
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)}
    (hU : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0}))
    (hU_grad : ∀ y ∈ Metric.ball 0 R \ {0}, gradNorm U y ≤ ε₀ / ‖y‖)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂) :
    ‖U x - radialHarmonicInterp U r₁ r₂ x‖ ≤ (Real.pi + 1) * ε₀ := by
  set ρ := ‖x‖; have hρ_pos : 0 < ρ := hr₁.trans_le hx.1
  have hang := norm_sub_circleAverage_le_pi_mul hU hU_grad
    ⟨mem_ball_zero_iff.mpr (hx.2.trans_lt hr₂), norm_ne_zero_iff.mp hρ_pos.ne'⟩
  have hlog_pos : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr hr₁₂)
  set t := (Real.log ρ - Real.log r₁) / Real.log (r₂ / r₁)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (Real.log_le_log hr₁ hx.1)) hlog_pos.le
  have ht1 : t ≤ 1 := by
    rw [div_le_one hlog_pos, Real.log_div (hr₁.trans hr₁₂).ne' hr₁.ne']
    exact sub_le_sub_right (Real.log_le_log hρ_pos hx.2) _
  have hconv : circleAverage U ρ - radialHarmonicInterp U r₁ r₂ x =
      (1 - t) • (circleAverage U ρ - circleAverage U r₁) +
        t • (circleAverage U ρ - circleAverage U r₂) := by
    ext ℓ; simp [radialHarmonicInterp_eq_add_sub_log, t]; ring
  have hrad₁ := norm_circleAverage_sub_le_of_le_two_mul hr₁ hx.1 (hx.2.trans_lt hr₂)
    (hx.2.trans hratio) hε₀ hU hU_grad
  have hrad₂ : ‖circleAverage U ρ - circleAverage U r₂‖ ≤ ε₀ := by
    rw [norm_sub_rev]; exact norm_circleAverage_sub_le_of_le_two_mul hρ_pos hx.2 hr₂
      (hratio.trans (by linarith [hx.1])) hε₀ hU hU_grad
  have hrad : ‖circleAverage U ρ - radialHarmonicInterp U r₁ r₂ x‖ ≤ ε₀ := by
    rw [hconv]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith), abs_of_nonneg ht0]; nlinarith
  calc ‖U x - radialHarmonicInterp U r₁ r₂ x‖
      = ‖(U x - circleAverage U ρ) + (circleAverage U ρ - radialHarmonicInterp U r₁ r₂ x)‖ := by
        congr 1; abel
    _ ≤ ‖U x - circleAverage U ρ‖ + ‖circleAverage U ρ - radialHarmonicInterp U r₁ r₂ x‖ :=
        norm_add_le _ _
    _ ≤ (Real.pi + 1) * ε₀ := by linarith

private noncomputable def greenScalarOneForm (P Q : ℂ → ℝ) : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ := fun z ↦
  P z • ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) Complex.imCLM -
    Q z • ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) Complex.reCLM

private lemma greenScalarOneForm_apply (P Q : ℂ → ℝ) (z w : ℂ) :
    greenScalarOneForm P Q z (fun _ ↦ w) = P z * w.im - Q z * w.re := by simp [greenScalarOneForm]

private lemma extDeriv_greenScalarOneForm_apply {P Q : ℂ → ℝ} {z : ℂ}
    (hP : DifferentiableAt ℝ P z) (hQ : DifferentiableAt ℝ Q z) :
    extDeriv (greenScalarOneForm P Q) z ![1, I] = fderiv ℝ P z 1 + fderiv ℝ Q z I := by
  rw [TauCeti.extDeriv_apply_pair_of_differentiableAt ((hP.smul_const _).sub (hQ.smul_const _)) 1 I,
    show (fun y ↦ greenScalarOneForm P Q y (fun _ ↦ I)) = P by
      ext y; simp [greenScalarOneForm_apply],
    show (fun y ↦ greenScalarOneForm P Q y (fun _ ↦ (1 : ℂ))) = -Q by
      ext y; simp [greenScalarOneForm_apply],
    fderiv_neg, neg_apply, sub_neg_eq_add]

private lemma measurableSet_annulus_plane (r₁ r₂ : ℝ) :
    MeasurableSet {x : Plane | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} :=
  ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)).measurableSet

private lemma isCompact_annulus_plane (r₁ r₂ : ℝ) : IsCompact {x : Plane | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} :=
  (isCompact_closedBall (0 : Plane) r₂).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun _ hx ↦ mem_closedBall_zero_iff.mpr hx.2

private lemma continuousOn_gradSq_of_contDiffAt {L : ℕ} {W : Plane → Target (Fin L)}
    {s : Set Plane} (hW : ∀ x ∈ s, ContDiffAt ℝ 1 W x) : ContinuousOn (gradSq W) s := by
  have hdf : ContinuousOn (fderiv ℝ W) s := fun x hx ↦
    ((hW x hx).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  rw [funext (gradSq_eq_add W)]
  exact (((hdf.clm_apply continuousOn_const).norm).pow 2).add
    (((hdf.clm_apply continuousOn_const).norm).pow 2)

private lemma continuousOn_vecLaplacian_of_contDiffAt {L : ℕ} {W : Plane → Target (Fin L)}
    {s : Set Plane} (hW : ∀ x ∈ s, ContDiffAt ℝ 2 W x) : ContinuousOn (vecLaplacian W) s :=
  fun x hx ↦ by
    have h1 : ContinuousAt (fun y ↦ TauCeti.traceL (fderiv ℝ (fderiv ℝ W) y)) x :=
      TauCeti.traceL.continuous.continuousAt.comp (((hW x hx).fderiv_right (m := 1)
        (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
    have heq : ∀ᶠ y in 𝓝 x, vecLaplacian W y = TauCeti.traceL (fderiv ℝ (fderiv ℝ W) y) := by
      filter_upwards [(hW x hx).eventually (by simp)] with y hy
      rw [vecLaplacian_eq_laplacian hy, TauCeti.laplacian_eq_traceL]
    exact (h1.congr_of_eventuallyEq heq).continuousWithinAt

/-- **Green's identity on a closed planar annulus**: for `0 < r₁ ≤ r₂` and `W : ℝ² → ℝ^L` that is
`C²` at every point of `{x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}`,
`∫_{{r₁ ≤ ‖x‖ ≤ r₂}} (gradSq W x + ⟪W x, vecLaplacian W x⟫) =
  ∫_{∂B_{r₂}} ⟪radialDeriv W x, W x⟫ dμHE[1] - ∫_{∂B_{r₁}} ⟪radialDeriv W x, W x⟫ dμHE[1]`. -/
theorem setIntegral_annulus_gradSq_add_inner_vecLaplacian {L : ℕ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) {W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)}
    (hW : ∀ x ∈ {x : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}, ContDiffAt ℝ 2 W x) :
    ∫ x in {x : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂},
        (gradSq W x + ⟪W x, vecLaplacian W x⟫_ℝ) =
      (∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r₂, ⟪radialDeriv W x, W x⟫_ℝ ∂μHE[1]) -
      (∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r₁,
        ⟪radialDeriv W x, W x⟫_ℝ ∂μHE[1]) := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁₂
  set A_E := {x : Plane | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}; set A_C := {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂}
  have hann_eq : {z : ℂ | r₁ ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ r₂} = A_C := by simp only [sub_zero, A_C]
  have hpre : planeToComplex ⁻¹' A_C = A_E := by
    ext x; simp only [Set.mem_preimage, A_C, A_E, Set.mem_ofPred_eq, LinearIsometryEquiv.norm_map]
  let V : ℂ → Target (Fin L) := fun z ↦ W (planeToComplex.symm z)
  have hV_cd : ∀ z ∈ A_C, ContDiffAt ℝ 2 V z := fun z hz ↦
    (hW _ (by simpa only [A_E, A_C, Set.mem_ofPred_eq, LinearIsometryEquiv.norm_map]
      using hz)).comp z planeToComplex.symm.contDiff.contDiffAt
  let P : ℂ → ℝ := fun z ↦ ⟪V z, fderiv ℝ V z 1⟫_ℝ; let Q : ℂ → ℝ := fun z ↦ ⟪V z, fderiv ℝ V z I⟫_ℝ
  have hω_cd : ∀ z ∈ {z : ℂ | r₁ ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ r₂},
      ContDiffAt ℝ 1 (greenScalarOneForm P Q) z := fun z hz ↦ by
    rw [hann_eq] at hz; have hvz := hV_cd z hz; have hv1 : ContDiffAt ℝ 1 V z := hvz.of_le (by simp)
    have hd (u : ℂ) : ContDiffAt ℝ 1 (fun ζ ↦ fderiv ℝ V ζ u) z :=
      (ContinuousLinearMap.apply ℝ (Target (Fin L)) u).contDiff.contDiffAt.comp z
        (hvz.fderiv_right (m := 1) (by norm_num))
    exact ((hv1.inner ℝ (hd 1)).smul contDiffAt_const).sub
      ((hv1.inner ℝ (hd I)).smul contDiffAt_const)
  have hstokes := TauCeti.integral_extDeriv_annulus (0 : ℂ) hr₁.le hr₁₂ hω_cd
  rw [hann_eq] at hstokes; change (∫ z in A_C, extDeriv (greenScalarOneForm P Q) z ![1, I]) = _
    at hstokes
  rw [← measurePreserving_planeToComplex.setIntegral_preimage_emb
    planeToComplex.toHomeomorph.measurableEmbedding, hpre] at hstokes
  have hfderiv_V {x : Plane} (hx : x ∈ A_E) (u : ℂ) :
      fderiv ℝ V (planeToComplex x) u = fderiv ℝ W x (planeToComplex.symm u) := by
    have hW_at : HasFDerivAt W (fderiv ℝ W x) (planeToComplex.symm (planeToComplex x)) := by
      rw [planeToComplex.symm_apply_apply]; exact ((hW x hx).differentiableAt (by simp)).hasFDerivAt
    exact (DFunLike.congr_fun (hW_at.comp (planeToComplex x)
      planeToComplex.symm.toContinuousLinearMap.hasFDerivAt).fderiv u).trans (by simp)
  have he0 : planeToComplex.symm 1 = EuclideanSpace.single 0 1 := by ext i; fin_cases i <;> simp
  have he1 : planeToComplex.symm I = EuclideanSpace.single 1 1 := by ext i; fin_cases i <;> simp
  have hbulk : EqOn (fun x ↦ extDeriv (greenScalarOneForm P Q) (planeToComplex x) ![1, I])
      (fun x ↦ gradSq W x + ⟪W x, vecLaplacian W x⟫_ℝ) A_E := fun x hx ↦ by
    set z := planeToComplex x; have hz : z ∈ A_C := by
      simpa only [z, A_C, A_E, Set.mem_ofPred_eq, LinearIsometryEquiv.norm_map] using hx
    have hvz := hV_cd z hz; have hv_da := hvz.differentiableAt (by norm_num)
    have hdf_da := (hvz.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hd (u : ℂ) : DifferentiableAt ℝ (fun ζ ↦ fderiv ℝ V ζ u) z :=
      hdf_da.clm_apply (differentiableAt_const u)
    dsimp only; rw [extDeriv_greenScalarOneForm_apply (hv_da.inner ℝ (hd 1)) (hv_da.inner ℝ (hd I))]
    have hdP : fderiv ℝ P z 1 =
        ⟪V z, fderiv ℝ (fun ζ ↦ fderiv ℝ V ζ 1) z 1⟫_ℝ + ‖fderiv ℝ V z 1‖ ^ 2 := by
      simpa only [P, real_inner_self_eq_norm_sq] using fderiv_inner_apply ℝ hv_da (hd 1) 1
    have hdQ : fderiv ℝ Q z I =
        ⟪V z, fderiv ℝ (fun ζ ↦ fderiv ℝ V ζ I) z I⟫_ℝ + ‖fderiv ℝ V z I‖ ^ 2 := by
      simpa only [Q, real_inner_self_eq_norm_sq] using fderiv_inner_apply ℝ hv_da (hd I) I
    have hlapV : Δ V z = vecLaplacian W x := by
      have hcomp : V = W ∘ planeToComplex.symm := rfl
      rw [hcomp, TauCeti.laplacian_comp_linearIsometryEquiv_right, Function.comp_apply,
        planeToComplex.symm_apply_apply, vecLaplacian_eq_laplacian (hW x hx)]
    have hVz : V z = W x := by dsimp only [V, z]; rw [planeToComplex.symm_apply_apply]
    rw [hdP, hdQ, show ⟪V z, fderiv ℝ (fun ζ ↦ fderiv ℝ V ζ 1) z 1⟫_ℝ + ‖fderiv ℝ V z 1‖ ^ 2 +
          (⟪V z, fderiv ℝ (fun ζ ↦ fderiv ℝ V ζ I) z I⟫_ℝ + ‖fderiv ℝ V z I‖ ^ 2) =
        ‖fderiv ℝ V z 1‖ ^ 2 + ‖fderiv ℝ V z I‖ ^ 2 + ⟪V z, fderiv ℝ (fun ζ ↦ fderiv ℝ V ζ 1) z 1 +
          fderiv ℝ (fun ζ ↦ fderiv ℝ V ζ I) z I⟫_ℝ by rw [inner_add_right]; ring,
      ← TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdf_da,
      hlapV, hVz, hfderiv_V hx 1, hfderiv_V hx I, he0, he1, ← gradSq_eq_add]
  rw [setIntegral_congr_fun (measurableSet_annulus_plane r₁ r₂) hbulk] at hstokes
  have hbdry {r : ℝ} (hr_pos : 0 < r) (hr_mem : ∀ θ, polarPoint r θ ∈ A_E) :
      (∫ θ in -π..π, greenScalarOneForm P Q (circleMap 0 r θ) (fun _ ↦ circleMap 0 r θ * I)) =
        ∫ x in Metric.sphere (0 : Plane) r, ⟪radialDeriv W x, W x⟫_ℝ ∂μHE[1] := by
    rw [setIntegral_sphere_eq_intervalIntegral_polarPoint hr_pos, smul_eq_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_; let ζ := circleMap 0 r θ
    have hdf : fderiv ℝ V ζ ζ = ζ.re • fderiv ℝ V ζ 1 + ζ.im • fderiv ℝ V ζ I := by
      conv_lhs => arg 2; rw [show ζ = ζ.re • (1 : ℂ) + ζ.im • I by apply Complex.ext <;> simp]
      rw [map_add, map_smul, map_smul]
    have h1 : greenScalarOneForm P Q ζ (fun _ ↦ ζ * I) = ⟪V ζ, fderiv ℝ V ζ ζ⟫_ℝ := by
      rw [greenScalarOneForm_apply, hdf, inner_add_right, real_inner_smul_right,
        real_inner_smul_right]
      simp only [P, Q, mul_im, I_re, mul_zero, I_im, mul_one, mul_re]; ring
    rw [h1]; dsimp only [ζ]; rw [← planeToComplex_polarPoint r θ, hfderiv_V (hr_mem θ)]
    dsimp only [V]; rw [planeToComplex.symm_apply_apply, ← norm_smul_radialDeriv_all,
      norm_polarPoint hr_pos.le, real_inner_smul_right, real_inner_comm]
  rwa [hbdry hr₂ (fun θ ↦ by simp [A_E, norm_polarPoint hr₂.le, hr₁₂]),
    hbdry hr₁ (fun θ ↦ by simp [A_E, norm_polarPoint hr₁.le, hr₁₂])] at hstokes

private lemma setIntegral_annulus_eq_intervalIntegral_sphere {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) {f : Plane → ℝ}
    (hf : ContinuousOn f {x : Plane | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}) :
    ∫ x in {x : Plane | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}, f x =
      ∫ s in r₁..r₂, ∫ y in Metric.sphere (0 : Plane) s, f y ∂μHE[1] := by
  set A_E := {x : Plane | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}; set A_C := {z : ℂ | r₁ ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ r₂}
  have hpre : planeToComplex ⁻¹' A_C = A_E := by
    ext x; simp only [Set.mem_preimage, A_C, A_E, Set.mem_ofPred_eq, sub_zero,
      LinearIsometryEquiv.norm_map]
  have hf_C : ContinuousOn (f ∘ planeToComplex.symm) A_C :=
    hf.comp planeToComplex.symm.continuous.continuousOn fun z hz ↦ by
      simpa only [A_E, A_C, Set.mem_ofPred_eq, sub_zero, LinearIsometryEquiv.norm_map] using hz
  have h1 := TauCeti.integral_annulus_eq_integral_circleMap (f := f ∘ planeToComplex.symm)
    (z₀ := 0) hr₁.le hr₁₂ hf_C
  rw [← measurePreserving_planeToComplex.setIntegral_preimage_emb
    planeToComplex.toHomeomorph.measurableEmbedding, hpre] at h1
  simp only [Function.comp_apply, planeToComplex.symm_apply_apply] at h1
  rw [h1]; refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [Set.uIcc_of_le hr₁₂] at hs
  rw [setIntegral_sphere_eq_intervalIntegral_polarPoint (hr₁.trans_le hs.1),
    smul_eq_mul, smul_eq_mul]; congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦ by
    simp only [← planeToComplex_polarPoint, LinearIsometryEquiv.symm_apply_apply]

private lemma continuousOn_gradSq_puncturedBall {L : ℕ} {R : ℝ} {U : Plane → Target (Fin L)}
    (hU : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0})) :
    ContinuousOn (gradSq U) (Metric.ball 0 R \ {0}) :=
  continuousOn_gradSq_of_contDiffAt fun _ hx ↦
    hU.contDiffAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hx)

private lemma continuousOn_sphere_gradSq {L : ℕ} {R : ℝ} {U : Plane → Target (Fin L)}
    (hU : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0})) :
    ContinuousOn (fun s : ℝ ↦ ∫ y in Metric.sphere (0 : Plane) s, gradSq U y ∂μHE[1])
      (Set.Ioo 0 R) := by
  let X := Set.Ioo (0 : ℝ) R
  have hcont_polar : Continuous (fun p : X × ℝ ↦ polarPoint (p.1 : ℝ) p.2) := by
    rw [show (fun p : X × ℝ ↦ polarPoint (p.1 : ℝ) p.2) =
        fun p ↦ (p.1 : ℝ) • polarPoint 1 p.2 from funext fun p ↦ polarPoint_eq_smul_unit _ _]
    exact (continuous_subtype_val.comp continuous_fst).smul
      ((continuous_polarPoint 1).comp continuous_snd)
  have hF : Continuous (fun p : X × ℝ ↦ gradSq U (polarPoint (p.1 : ℝ) p.2)) :=
    (continuousOn_gradSq_puncturedBall hU).comp_continuous hcont_polar
      fun p ↦ polarPoint_mem_puncturedBall p.1.2 p.2
  rw [continuousOn_iff_continuous_domRestrict]; exact (continuous_subtype_val.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (s : X) (θ : ℝ) ↦ gradSq U (polarPoint (s : ℝ) θ)) hF (-π) π)).congr
    fun s ↦ (setIntegral_sphere_eq_intervalIntegral_polarPoint s.2.1 (gradSq U)).symm

private lemma setIntegral_sphere_sub_circleAverage_eq_zero {L : ℕ} {R r : ℝ}
    (hr : r ∈ Set.Ioo 0 R) {U : Plane → Target (Fin L)}
    (hU : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0})) :
    ∫ x in Metric.sphere (0 : Plane) r, (U x - circleAverage U r) ∂μHE[1] = 0 := by
  have hc : Continuous (fun θ ↦ U (polarPoint r θ)) :=
    hU.continuousOn.comp_continuous (continuous_polarPoint r) (polarPoint_mem_puncturedBall hr)
  rw [setIntegral_sphere_eq_intervalIntegral_polarPoint hr.1,
    intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, circleAverage_eq_intervalAverage U hr.1,
    interval_average_eq, show π - -π = 2 * π by ring, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul, sub_self, smul_zero]

private lemma annulus_gradSq_sub_harmonic_le_bdry {L : ℕ} {R C_A M c r₁ r₂ : ℝ}
    (hM : 0 ≤ M) (hc : C_A * M ≤ c) (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < R)
    {U h : Plane → Target (Fin L)} (hU_smooth : ContDiffOn ℝ 2 U (Metric.ball 0 R \ {0}))
    (hU_lap : ∀ x ∈ Metric.ball 0 R \ {0}, ‖vecLaplacian U x‖ ≤ C_A * gradSq U x)
    (hh_cd : ∀ x ∈ {x : Plane | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}, ContDiffAt ℝ 2 h x)
    (hh_harm : ∀ x ∈ {x : Plane | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}, vecLaplacian h x = 0)
    (hosc : ∀ x ∈ {x : Plane | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}, ‖U x - h x‖ ≤ M) :
    (∫ x in {x : Plane | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}, gradSq (fun y ↦ U y - h y) x) -
        c * (∫ x in {x : Plane | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}, gradSq U x) ≤
      (∫ x in Metric.sphere (0 : Plane) r₂,
        ⟪radialDeriv (fun y ↦ U y - h y) x, U x - h x⟫_ℝ ∂μHE[1]) -
      (∫ x in Metric.sphere (0 : Plane) r₁,
        ⟪radialDeriv (fun y ↦ U y - h y) x, U x - h x⟫_ℝ ∂μHE[1]) := by
  have hOpen : IsOpen (Metric.ball (0 : Plane) R \ {0}) := isOpen_ball.sdiff isClosed_singleton
  set A_E := {x : Plane | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}
  have hA_sub : A_E ⊆ Metric.ball 0 R \ {0} := fun _ hx ↦
    ⟨mem_ball_zero_iff.mpr (hx.2.trans_lt hr₂), norm_ne_zero_iff.mp (hr₁.trans_le hx.1).ne'⟩
  let W : Plane → Target (Fin L) := fun y ↦ U y - h y
  have hU_cd : ∀ x ∈ A_E, ContDiffAt ℝ 2 U x := fun _ hx ↦
    hU_smooth.contDiffAt (hOpen.mem_nhds (hA_sub hx))
  have hW_cd : ∀ x ∈ A_E, ContDiffAt ℝ 2 W x := fun x hx ↦ (hU_cd x hx).sub (hh_cd x hx)
  have hgreen := setIntegral_annulus_gradSq_add_inner_vecLaplacian hr₁ hr₁₂ hW_cd
  have hlapW : ∀ x ∈ A_E, vecLaplacian W x = vecLaplacian U x := fun x hx ↦ by
    rw [vecLaplacian_eq_laplacian (hW_cd x hx)]; change Δ (U - h) x = _
    rw [(hU_cd x hx).laplacian_sub (hh_cd x hx), ← vecLaplacian_eq_laplacian (hU_cd x hx),
      ← vecLaplacian_eq_laplacian (hh_cd x hx), hh_harm x hx, sub_zero]
  have hK := isCompact_annulus_plane r₁ r₂; have hgradU_int : IntegrableOn (gradSq U) A_E :=
    ((continuousOn_gradSq_puncturedBall (hU_smooth.of_le (by norm_num))).mono
      hA_sub).integrableOn_compact hK
  have hgradW_int : IntegrableOn (gradSq W) A_E :=
    (continuousOn_gradSq_of_contDiffAt fun x hx ↦ (hW_cd x hx).of_le
      (by norm_num)).integrableOn_compact hK
  have hW_cont : ContinuousOn W A_E := fun x hx ↦ (hW_cd x hx).continuousAt.continuousWithinAt
  have hinner_int : IntegrableOn (fun x ↦ ⟪W x, vecLaplacian W x⟫_ℝ) A_E :=
    (hW_cont.inner (continuousOn_vecLaplacian_of_contDiffAt hW_cd)).integrableOn_compact hK
  have hinner_lb : -c * ∫ x in A_E, gradSq U x ≤ ∫ x in A_E, ⟪W x, vecLaplacian W x⟫_ℝ := by
    rw [← integral_const_mul]; refine setIntegral_mono_on (hgradU_int.const_mul _) hinner_int
      (measurableSet_annulus_plane r₁ r₂) fun x hx ↦ ?_
    rw [hlapW x hx]; have habs : |⟪W x, vecLaplacian U x⟫_ℝ| ≤ c * gradSq U x :=
      (abs_real_inner_le_norm _ _).trans <|
        (mul_le_mul (hosc x hx) (hU_lap x (hA_sub hx)) (norm_nonneg _) hM).trans
          (by linarith [mul_le_mul_of_nonneg_right hc (gradSq_nonneg U x)])
    linarith [neg_le_of_abs_le habs]
  rw [← hgreen, integral_add hgradW_int hinner_int]; linarith

private lemma quarter_setIntegral_annulus_gradSq_le_of_le_two_mul {L : ℕ} {R C_A ε₀ r₁ r₂ : ℝ}
    (hε₀ : 0 ≤ ε₀) (hsmall : C_A * (π + 1) * ε₀ ≤ 1 / 4)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < R) (hratio : r₂ ≤ 2 * r₁)
    {U : Plane → Target (Fin L)} (hU_smooth : ContDiffOn ℝ 2 U (Metric.ball 0 R \ {0}))
    (hU_lap : ∀ x ∈ Metric.ball 0 R \ {0}, ‖vecLaplacian U x‖ ≤ C_A * gradSq U x)
    (hU_grad : ∀ x ∈ Metric.ball 0 R \ {0}, gradNorm U x ≤ ε₀ / ‖x‖)
    (hU_flux : ∀ r ∈ Set.Ioo 0 R, pohozaevFlux U r = 0) :
    (1 / 4 : ℝ) * ∫ x in {x : Plane | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}, gradSq U x ≤
      (∫ x in Metric.sphere (0 : Plane) r₂, ⟪radialDeriv U x, U x - circleAverage U r₂⟫_ℝ ∂μHE[1]) -
      (∫ x in Metric.sphere (0 : Plane) r₁,
        ⟪radialDeriv U x, U x - circleAverage U r₁⟫_ℝ ∂μHE[1]) := by
  have hOpen : IsOpen (Metric.ball (0 : Plane) R \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hU1 : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0}) := hU_smooth.of_le (by norm_num)
  set A_E := {x : Plane | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}
  have hA_sub : A_E ⊆ Metric.ball 0 R \ {0} := fun _ hx ↦
    ⟨mem_ball_zero_iff.mpr (hx.2.trans_lt hr₂), norm_ne_zero_iff.mp (hr₁.trans_le hx.1).ne'⟩
  let h := radialHarmonicInterp U r₁ r₂; let W : Plane → Target (Fin L) := fun x ↦ U x - h x
  have hsub := annulus_gradSq_sub_harmonic_le_bdry (M := (π + 1) * ε₀) (c := 1 / 4)
    (by positivity) (by linarith) hr₁ hr₁₂.le hr₂ hU_smooth hU_lap
    (fun _ hx ↦ contDiffAt_radialHarmonicInterp U r₁ r₂ (hA_sub hx).2)
    (fun _ hx ↦ vecLaplacian_radialHarmonicInterp U r₁ r₂ (hA_sub hx).2)
    (fun _ hx ↦ norm_sub_radialHarmonicInterp_le hr₁ hr₁₂ hr₂ hratio hε₀ hU1 hU_grad hx)
  set b := (Real.log (r₂ / r₁))⁻¹ • (circleAverage U r₂ - circleAverage U r₁)
  have hbdry_eq {r : ℝ} (hr_mem : r ∈ Set.Ioo 0 R)
      (hh_sph : ∀ x ∈ Metric.sphere (0 : Plane) r, h x = circleAverage U r) :
      ∫ x in Metric.sphere (0 : Plane) r, ⟪radialDeriv W x, W x⟫_ℝ ∂μHE[1] =
        ∫ x in Metric.sphere (0 : Plane) r,
          ⟪radialDeriv U x, U x - circleAverage U r⟫_ℝ ∂μHE[1] := by
    have hcongr : EqOn (fun x ↦ ⟪radialDeriv W x, W x⟫_ℝ)
        (fun x ↦ ⟪radialDeriv U x, U x - circleAverage U r⟫_ℝ -
          ⟪r⁻¹ • b, U x - circleAverage U r⟫_ℝ) (Metric.sphere 0 r) := fun x hx ↦ by
      have hx_norm : ‖x‖ = r := mem_sphere_zero_iff_norm.mp hx
      have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (hx_norm.symm ▸ hr_mem.1.ne')
      have hdU := (hU1.contDiffAt (hOpen.mem_nhds
        ⟨mem_ball_zero_iff.mpr (hx_norm.symm ▸ hr_mem.2), hx_ne⟩)).differentiableAt one_ne_zero
      have hdh := (contDiffAt_radialHarmonicInterp U r₁ r₂ hx_ne (n := 1)).differentiableAt
        one_ne_zero
      have hradW : radialDeriv W x = radialDeriv U x - r⁻¹ • b := by
        change fderiv ℝ (U - h) x (unitRadial x) = _
        rw [fderiv_sub hdU hdh, sub_apply, ← radialDeriv_def, ← radialDeriv_def,
          radialDeriv_radialHarmonicInterp U r₁ r₂ hx_ne, hx_norm]
      change ⟪radialDeriv W x, U x - h x⟫_ℝ = _; rw [hh_sph x hx, hradW, inner_sub_left]
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet hcongr]
    have hc_U : Continuous (fun θ ↦ U (polarPoint r θ)) :=
      hU1.continuousOn.comp_continuous (continuous_polarPoint r)
        (polarPoint_mem_puncturedBall hr_mem)
    have hint1 : IntegrableOn (fun x ↦ ⟪radialDeriv U x, U x - circleAverage U r⟫_ℝ)
        (Metric.sphere 0 r) μHE[1] := by
      rw [integrableOn_sphere_iff_intervalIntegrable_polarPoint hr_mem.1]
      exact ((continuous_radialDeriv_polarPoint hr_mem hU1).inner
        (hc_U.sub continuous_const)).intervalIntegrable _ _
    have hint_dev : IntegrableOn (fun x ↦ U x - circleAverage U r) (Metric.sphere 0 r) μHE[1] := by
      rw [integrableOn_sphere_iff_intervalIntegrable_polarPoint hr_mem.1]
      exact (hc_U.sub continuous_const).intervalIntegrable _ _
    have hint2 : IntegrableOn (fun x ↦ ⟪r⁻¹ • b, U x - circleAverage U r⟫_ℝ)
        (Metric.sphere 0 r) μHE[1] := (innerSL ℝ (r⁻¹ • b)).integrable_comp hint_dev
    rw [integral_sub hint1 hint2]
    have hzero : ∫ x in Metric.sphere 0 r, ⟪r⁻¹ • b, U x - circleAverage U r⟫_ℝ ∂μHE[1] = 0 := by
      change (∫ x in Metric.sphere 0 r, (innerSL ℝ (r⁻¹ • b)) (U x - circleAverage U r) ∂μHE[1]) = 0
      rw [(innerSL ℝ (r⁻¹ • b)).integral_comp_comm hint_dev,
        setIntegral_sphere_sub_circleAverage_eq_zero hr_mem hU1, map_zero]
    rw [hzero, sub_zero]
  rw [hbdry_eq ⟨hr₁.trans hr₁₂, hr₂⟩
      (fun _ hx ↦ radialHarmonicInterp_eq_circleAverage_right U hr₁ hr₁₂ hx),
    hbdry_eq ⟨hr₁, hr₁₂.trans hr₂⟩
      (fun _ hx ↦ radialHarmonicInterp_eq_circleAverage_left U r₁ r₂ hx)] at hsub
  have hW1_cd : ∀ x ∈ A_E, ContDiffAt ℝ 1 W x := fun x hx ↦
    (hU1.contDiffAt (hOpen.mem_nhds (hA_sub hx))).sub
      (contDiffAt_radialHarmonicInterp U r₁ r₂ (hA_sub hx).2)
  have hK := isCompact_annulus_plane r₁ r₂
  have hang_eq_half : (1 / 2 : ℝ) * ∫ x in A_E, gradSq U x ≤ ∫ x in A_E, gradSq W x := by
    let angTerm : Plane → ℝ := fun x ↦ ‖angularDeriv U x‖ ^ 2 / ‖x‖ ^ 2
    have hang_cont : ContinuousOn angTerm A_E :=
      ((((hU1.continuousOn_fderiv_of_isOpen hOpen le_rfl).mono hA_sub).clm_apply
        rot90.continuous.continuousOn).norm.pow 2).div (continuousOn_id.norm.pow 2)
        fun _ hx ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hA_sub hx).2)
    have hgradU_cont := (continuousOn_gradSq_puncturedBall hU1).mono hA_sub
    have hann_ang : (1 / 2 : ℝ) * ∫ x in A_E, gradSq U x = ∫ x in A_E, angTerm x := by
      rw [setIntegral_annulus_eq_intervalIntegral_sphere hr₁ hr₁₂.le hgradU_cont,
        setIntegral_annulus_eq_intervalIntegral_sphere hr₁ hr₁₂.le hang_cont,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [Set.uIcc_of_le hr₁₂.le] at hs
      have hs_mem : s ∈ Set.Ioo 0 R := ⟨hr₁.trans_le hs.1, hs.2.trans_lt hr₂⟩
      have hflux := hU_flux s hs_mem; rw [pohozaevFlux_eq_intervalIntegral U hs_mem.1] at hflux
      have hrad_i : IntervalIntegrable (fun θ ↦ ‖radialDeriv U (polarPoint s θ)‖ ^ 2)
          volume (-π) π := ((continuous_radialDeriv_polarPoint hs_mem hU1).norm.pow 2
        ).intervalIntegrable _ _
      have hang_i : IntervalIntegrable (fun θ ↦ ‖angularDeriv U (polarPoint s θ)‖ ^ 2 / s ^ 2)
          volume (-π) π := (((continuous_angularDeriv_polarPoint hs_mem hU1).norm.pow 2).div_const
        (s ^ 2)).intervalIntegrable _ _
      have hint_flux := (mul_eq_zero.mp hflux).resolve_left (pow_ne_zero 2 hs_mem.1.ne')
      rw [intervalIntegral.integral_sub hrad_i hang_i, sub_eq_zero] at hint_flux
      rw [setIntegral_sphere_eq_intervalIntegral_polarPoint hs_mem.1,
        setIntegral_sphere_eq_intervalIntegral_polarPoint hs_mem.1, smul_eq_mul, smul_eq_mul]
      simp_rw [show ∀ θ : ℝ, gradSq U (polarPoint s θ) =
          ‖radialDeriv U (polarPoint s θ)‖ ^ 2 + ‖angularDeriv U (polarPoint s θ)‖ ^ 2 / s ^ 2 from
        fun θ ↦ by rw [gradSq_eq_radialDeriv_sq_add_angularDeriv_sq U
          (polarPoint_mem_puncturedBall hs_mem θ).2, norm_polarPoint hs_mem.1.le],
        show ∀ θ : ℝ, angTerm (polarPoint s θ) = ‖angularDeriv U (polarPoint s θ)‖ ^ 2 / s ^ 2 from
        fun θ ↦ by simp [angTerm, norm_polarPoint hs_mem.1.le]]
      rw [intervalIntegral.integral_add hrad_i hang_i, hint_flux]; ring
    rw [hann_ang]; refine setIntegral_mono_on (hang_cont.integrableOn_compact (μ := volume) hK)
      ((continuousOn_gradSq_of_contDiffAt hW1_cd).integrableOn_compact (μ := volume) hK)
      (measurableSet_annulus_plane r₁ r₂) fun x hx ↦ ?_
    have hx_ne : x ≠ 0 := (hA_sub hx).2
    have hdU := (hU1.contDiffAt (hOpen.mem_nhds (hA_sub hx))).differentiableAt one_ne_zero
    have hdh := (contDiffAt_radialHarmonicInterp U r₁ r₂ hx_ne (n := 1)).differentiableAt
      one_ne_zero
    have hangW : angularDeriv W x = angularDeriv U x := by
      change fderiv ℝ (U - h) x (rot90 x) = _
      rw [fderiv_sub hdU hdh, sub_apply, ← angularDeriv_def, ← angularDeriv_def,
        angularDeriv_radialHarmonicInterp U r₁ r₂ hx_ne, sub_zero]
    rw [gradSq_eq_radialDeriv_sq_add_angularDeriv_sq W hx_ne, hangW]
    exact le_add_of_nonneg_left (sq_nonneg _)
  linarith

private lemma nat_lt_two_pow_succ (n : ℕ) : (n : ℝ) < 2 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    push_cast; rw [pow_succ]; linarith [one_le_pow₀ (a := (2 : ℝ)) (n := k + 1) (by norm_num)]

private lemma quarter_setIntegral_annulus_gradSq_le {L : ℕ} {R C_A ε₀ ρ r : ℝ}
    (hε₀ : 0 ≤ ε₀) (hsmall : C_A * (π + 1) * ε₀ ≤ 1 / 4)
    (hρ : 0 < ρ) (hρr : ρ < r) (hr : r < R) {U : Plane → Target (Fin L)}
    (hU_smooth : ContDiffOn ℝ 2 U (Metric.ball 0 R \ {0}))
    (hU_lap : ∀ x ∈ Metric.ball 0 R \ {0}, ‖vecLaplacian U x‖ ≤ C_A * gradSq U x)
    (hU_grad : ∀ x ∈ Metric.ball 0 R \ {0}, gradNorm U x ≤ ε₀ / ‖x‖)
    (hU_flux : ∀ s ∈ Set.Ioo 0 R, pohozaevFlux U s = 0) :
    (1 / 4 : ℝ) * ∫ x in {x : Plane | ρ ≤ ‖x‖ ∧ ‖x‖ ≤ r}, gradSq U x ≤
      (∫ x in Metric.sphere (0 : Plane) r, ⟪radialDeriv U x, U x - circleAverage U r⟫_ℝ ∂μHE[1]) -
      (∫ x in Metric.sphere (0 : Plane) ρ,
        ⟪radialDeriv U x, U x - circleAverage U ρ⟫_ℝ ∂μHE[1]) := by
  have hU1 : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0}) := hU_smooth.of_le (by norm_num)
  have hg_cont := continuousOn_sphere_gradSq hU1
  have hstep : ∀ (n : ℕ) {a b : ℝ}, 0 < a → a < b → b < R → b ≤ 2 ^ (n + 1) * a →
      (1 / 4 : ℝ) * ∫ x in {x : Plane | a ≤ ‖x‖ ∧ ‖x‖ ≤ b}, gradSq U x ≤
        (∫ x in Metric.sphere (0 : Plane) b, ⟪radialDeriv U x, U x - circleAverage U b⟫_ℝ ∂μHE[1]) -
        (∫ x in Metric.sphere (0 : Plane) a,
          ⟪radialDeriv U x, U x - circleAverage U a⟫_ℝ ∂μHE[1]) := by
    intro n; induction n with
    | zero => intro a b ha hab hb hrat; rw [zero_add, pow_one] at hrat
              exact quarter_setIntegral_annulus_gradSq_le_of_le_two_mul hε₀ hsmall ha hab hb hrat
                hU_smooth hU_lap hU_grad hU_flux
    | succ k ih =>
      intro a b ha hab hb hrat; by_cases hb2 : b ≤ 2 * a
      · exact quarter_setIntegral_annulus_gradSq_le_of_le_two_mul hε₀ hsmall ha hab hb hb2
          hU_smooth hU_lap hU_grad hU_flux
      · push Not at hb2; set m := b / 2
        have ham : a < m := by dsimp [m]; linarith
        have hmb : m < b := by dsimp [m]; linarith
        have hmR : m < R := hmb.trans hb
        have h1 := ih ha ham hmR (by dsimp [m]; rw [pow_succ'] at hrat; linarith)
        have h2 := quarter_setIntegral_annulus_gradSq_le_of_le_two_mul hε₀ hsmall
          (ha.trans ham) hmb hb (by dsimp [m]; linarith) hU_smooth hU_lap hU_grad hU_flux
        have hc_ab : ContinuousOn (gradSq U) {x | a ≤ ‖x‖ ∧ ‖x‖ ≤ b} :=
          (continuousOn_gradSq_puncturedBall hU1).mono fun _ hx ↦
            ⟨mem_ball_zero_iff.mpr (hx.2.trans_lt hb), norm_ne_zero_iff.mp (ha.trans_le hx.1).ne'⟩
        have hsplit : ∫ x in {x : Plane | a ≤ ‖x‖ ∧ ‖x‖ ≤ b}, gradSq U x =
            (∫ x in {x : Plane | a ≤ ‖x‖ ∧ ‖x‖ ≤ m}, gradSq U x) +
              (∫ x in {x : Plane | m ≤ ‖x‖ ∧ ‖x‖ ≤ b}, gradSq U x) := by
          rw [setIntegral_annulus_eq_intervalIntegral_sphere ha hab.le hc_ab,
            setIntegral_annulus_eq_intervalIntegral_sphere ha ham.le
              (hc_ab.mono fun _ hx ↦ ⟨hx.1, hx.2.trans hmb.le⟩),
            setIntegral_annulus_eq_intervalIntegral_sphere (ha.trans ham) hmb.le
              (hc_ab.mono fun _ hx ↦ ⟨ham.le.trans hx.1, hx.2⟩)]
          exact (intervalIntegral.integral_add_adjacent_intervals
            ((hg_cont.mono (by rw [Set.uIcc_of_le ham.le]; exact fun _ hs ↦
              ⟨ha.trans_le hs.1, hs.2.trans_lt hmR⟩)).intervalIntegrable)
            ((hg_cont.mono (by rw [Set.uIcc_of_le hmb.le]; exact fun _ hs ↦
              ⟨(ha.trans ham).trans_le hs.1, hs.2.trans_lt hb⟩)).intervalIntegrable)).symm
        rw [hsplit, mul_add]; linarith
  obtain ⟨n, hn⟩ := exists_nat_ge (r / ρ)
  exact hstep n hρ hρr hr ((div_le_iff₀ hρ).mp (hn.trans (nat_lt_two_pow_succ n).le))

/-- **Annular Dirichlet energy bound across arbitrary radii**: for `0 < ρ < r < R`, if `U` is `C²`
on `B_R(0) \ {0}` with `‖vecLaplacian U x‖ ≤ C_A * gradSq U x`, `gradNorm U x ≤ ε₀ / ‖x‖`,
`C_A (π + 1) ε₀ ≤ 1 / 4`, and `pohozaevFlux U s = 0` on `(0, R)`, then
`∫_{{ρ ≤ ‖x‖ ≤ r}} gradSq U x ≤ 2 r ∫_{∂B_r} gradSq U dμHE[1] + 2 ρ ∫_{∂B_ρ} gradSq U dμHE[1]`. -/
theorem setIntegral_annulus_gradSq_le {L : ℕ} {R C_A ε₀ ρ r : ℝ}
    (hε₀ : 0 ≤ ε₀) (hsmall : C_A * (Real.pi + 1) * ε₀ ≤ 1 / 4)
    (hρ : 0 < ρ) (hρr : ρ < r) (hr : r < R)
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)}
    (hU_smooth : ContDiffOn ℝ 2 U (Metric.ball 0 R \ {0}))
    (hU_lap : ∀ x ∈ Metric.ball 0 R \ {0}, ‖vecLaplacian U x‖ ≤ C_A * gradSq U x)
    (hU_grad : ∀ x ∈ Metric.ball 0 R \ {0}, gradNorm U x ≤ ε₀ / ‖x‖)
    (hU_flux : ∀ s ∈ Set.Ioo 0 R, pohozaevFlux U s = 0) :
    ∫ x in {x : EuclideanSpace ℝ (Fin 2) | ρ ≤ ‖x‖ ∧ ‖x‖ ≤ r}, gradSq U x ≤
      2 * r * (∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r, gradSq U x ∂μHE[1]) +
        2 * ρ * (∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) ρ, gradSq U x ∂μHE[1]) := by
  have hU1 : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0}) := hU_smooth.of_le (by norm_num)
  have hq := quarter_setIntegral_annulus_gradSq_le hε₀ hsmall hρ hρr hr
    hU_smooth hU_lap hU_grad hU_flux
  have hb_r := abs_setIntegral_sphere_inner_radialDeriv_sub_circleAverage_le ⟨hρ.trans hρr, hr⟩ hU1
  have hb_ρ := abs_setIntegral_sphere_inner_radialDeriv_sub_circleAverage_le ⟨hρ, hρr.trans hr⟩ hU1
  linarith [le_abs_self (∫ x in Metric.sphere 0 r, ⟪radialDeriv U x, U x - circleAverage U r⟫_ℝ
      ∂μHE[1]),
    neg_le_abs (∫ x in Metric.sphere 0 ρ, ⟪radialDeriv U x, U x - circleAverage U ρ⟫_ℝ ∂μHE[1])]

/-! ### 3. Finite Dirichlet Energy, Differential Inequality, and Initial Power-Law Decay -/

private lemma radius_mul_sphere_gradSq_le {L : ℕ} {R ε₀ s : ℝ} (hs : s ∈ Set.Ioo 0 R)
    {U : Plane → Target (Fin L)} (hU : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0}))
    (hU_grad : ∀ x ∈ Metric.ball 0 R \ {0}, gradNorm U x ≤ ε₀ / ‖x‖) :
    s * (∫ x in Metric.sphere (0 : Plane) s, gradSq U x ∂μHE[1]) ≤ 2 * π * ε₀ ^ 2 := by
  have hs0 : 0 < s := hs.1
  rw [setIntegral_sphere_eq_intervalIntegral_polarPoint hs0, smul_eq_mul, ← mul_assoc, ← sq]
  have hint : IntervalIntegrable (fun θ ↦ gradSq U (polarPoint s θ)) volume (-π) π :=
    ((continuousOn_gradSq_puncturedBall hU).comp_continuous (continuous_polarPoint s)
      (polarPoint_mem_puncturedBall hs)).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint
    (intervalIntegrable_const (c := ε₀ ^ 2 / s ^ 2)) fun θ _ ↦ by
      have hg : gradNorm U (polarPoint s θ) ≤ ε₀ / s := by
        simpa only [norm_polarPoint hs0.le] using hU_grad _ (polarPoint_mem_puncturedBall hs θ)
      rw [← sq_gradNorm, ← div_pow]; exact pow_le_pow_left₀ (gradNorm_nonneg U _) hg 2
  rw [intervalIntegral.integral_const, smul_eq_mul, show π - -π = 2 * π by ring] at hmono
  exact (mul_le_mul_of_nonneg_left hmono (sq_nonneg s)).trans_eq (by field_simp [hs0.ne'])

/-- **Finite Dirichlet energy under small self-similar gradient and zero Pohozaev flux**: for every
`r ∈ (0, R)`, `gradSq U` is integrable on `Metric.ball 0 r` with
`∫_{B_r(0)} gradSq U x ≤ 8 π ε₀²`. -/
theorem integrableOn_gradSq_of_small_selfSimilar {L : ℕ} {R C_A ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀) (hsmall : C_A * (Real.pi + 1) * ε₀ ≤ 1 / 4)
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)}
    (hU_smooth : ContDiffOn ℝ 2 U (Metric.ball 0 R \ {0}))
    (hU_lap : ∀ x ∈ Metric.ball 0 R \ {0}, ‖vecLaplacian U x‖ ≤ C_A * gradSq U x)
    (hU_grad : ∀ x ∈ Metric.ball 0 R \ {0}, gradNorm U x ≤ ε₀ / ‖x‖)
    (hU_flux : ∀ s ∈ Set.Ioo 0 R, pohozaevFlux U s = 0) {r : ℝ} (hr : r ∈ Set.Ioo 0 R) :
    IntegrableOn (gradSq U) (Metric.ball 0 r) ∧
      ∫ x in Metric.ball 0 r, gradSq U x ≤ 8 * Real.pi * ε₀ ^ 2 := by
  have hU1 : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0}) := hU_smooth.of_le (by norm_num)
  let ρSeq : ℕ → ℝ := fun k ↦ r / (k + 2 : ℝ); let ASeq : ℕ → Set Plane := fun k ↦
    {x | ρSeq k ≤ ‖x‖ ∧ ‖x‖ ≤ r}
  have hρ_pos (k : ℕ) : 0 < ρSeq k := div_pos hr.1 (by positivity)
  have hρ_lt (k : ℕ) : ρSeq k < r := div_lt_self hr.1 (by linarith)
  have hASeq_mono : Monotone ASeq := fun j k hjk _ hx ↦
    ⟨(div_le_div_of_nonneg_left hr.1.le (by positivity)
      (by linarith [Nat.cast_le (α := ℝ).mpr hjk])).trans hx.1, hx.2⟩
  let F : ℕ → Plane → ℝ≥0∞ := fun k ↦ (ASeq k).indicator fun x ↦ ENNReal.ofReal (gradSq U x)
  have hF_mono : Monotone F := fun j k hjk x ↦ by
    dsimp only [F]; by_cases hxj : x ∈ ASeq j
    · rw [Set.indicator_of_mem hxj, Set.indicator_of_mem (hASeq_mono hjk hxj)]
    · simp [hxj]
  have hASeq_sub (k : ℕ) : ASeq k ⊆ Metric.ball 0 R \ {0} := fun _ hx ↦
    ⟨mem_ball_zero_iff.mpr (hx.2.trans_lt hr.2), norm_ne_zero_iff.mp ((hρ_pos k).trans_le hx.1).ne'⟩
  have hF_meas (k : ℕ) : AEMeasurable (F k) volume :=
    (aemeasurable_indicator_iff (measurableSet_annulus_plane _ _)).mpr
      ((ENNReal.continuous_ofReal.comp_continuousOn ((continuousOn_gradSq_puncturedBall hU1).mono
        (hASeq_sub k))).aemeasurable (measurableSet_annulus_plane _ _))
  have hiSup_le : ∀ x, (Metric.ball (0 : Plane) r \ {0}).indicator
      (fun y ↦ ENNReal.ofReal (gradSq U y)) x ≤ ⨆ k, F k x := fun x ↦ by
    by_cases hx : x ∈ Metric.ball (0 : Plane) r \ {0}
    · rw [Set.indicator_of_mem hx]; have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
      obtain ⟨k, hk⟩ := exists_nat_ge (r / ‖x‖); have hk_le : (k : ℝ) ≤ k + 2 := by linarith
      have hmem : x ∈ ASeq k := ⟨by
        dsimp [ρSeq]; rw [div_le_iff₀ (by positivity)]
        linarith [(div_le_iff₀ hx0).mp (hk.trans hk_le)], (mem_ball_zero_iff.mp hx.1).le⟩
      exact le_iSup_of_le k (by dsimp only [F]; rw [Set.indicator_of_mem hmem])
    · simp [hx]
  have hF_lint (k : ℕ) : ∫⁻ x, F k x ≤ ENNReal.ofReal (8 * π * ε₀ ^ 2) := by
    rw [lintegral_indicator (measurableSet_annulus_plane _ _)]
    have hint_k : IntegrableOn (gradSq U) (ASeq k) :=
      ((continuousOn_gradSq_puncturedBall hU1).mono (hASeq_sub k)).integrableOn_compact
        (isCompact_annulus_plane _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all _ fun x ↦ gradSq_nonneg U x)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hann := setIntegral_annulus_gradSq_le hε₀ hsmall (hρ_pos k) (hρ_lt k) hr.2
      hU_smooth hU_lap hU_grad hU_flux
    linarith [radius_mul_sphere_gradSq_le hr hU1 hU_grad,
      radius_mul_sphere_gradSq_le ⟨hρ_pos k, (hρ_lt k).trans hr.2⟩ hU1 hU_grad]
  have hlint_punc : ∫⁻ x in Metric.ball 0 r \ {0}, ENNReal.ofReal (gradSq U x) ≤
      ENNReal.ofReal (8 * π * ε₀ ^ 2) := by
    rw [← lintegral_indicator (isOpen_ball.sdiff isClosed_singleton).measurableSet]
    exact (lintegral_mono hiSup_le).trans
      ((lintegral_iSup' hF_meas (ae_of_all _ fun x _ _ hjk ↦ hF_mono hjk x)).trans_le
        (iSup_le hF_lint))
  have hae_ball : (Metric.ball (0 : Plane) r \ {0} : Set _) =ᵐ[volume] Metric.ball 0 r :=
    sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (measure_singleton 0))
  have hasm_punc : AEStronglyMeasurable (gradSq U) (volume.restrict (Metric.ball 0 r \ {0})) :=
    ((continuousOn_gradSq_puncturedBall hU1).mono (fun _ (hx : _ ∈ Metric.ball (0 : Plane) r \ {0})
      ↦ ⟨Metric.ball_subset_ball hr.2.le hx.1, hx.2⟩)).aestronglyMeasurable
      (isOpen_ball.sdiff isClosed_singleton).measurableSet
  have hint_punc : IntegrableOn (gradSq U) (Metric.ball 0 r \ {0}) :=
    ⟨hasm_punc, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun x ↦ gradSq_nonneg U x)).mpr (hlint_punc.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint_punc.congr_set_ae hae_ball.symm, ?_⟩; rw [← setIntegral_congr_set hae_ball,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ gradSq_nonneg U x) hasm_punc]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint_punc

private lemma integrableOn_Ioo_sphere_gradSq {L : ℕ} {r : ℝ} {U : Plane → Target (Fin L)}
    (hint : IntegrableOn (gradSq U) (Metric.ball 0 r)) :
    IntegrableOn (fun s : ℝ ↦ ∫ y in Metric.sphere (0 : Plane) s, gradSq U y ∂μHE[1])
      (Set.Ioo 0 r) := by
  have hIoi := TauCeti.integrableOn_Ioi_setIntegral_sphere (0 : Plane)
    ((integrable_indicator_iff measurableSet_ball).mpr hint)
  rw [show Module.finrank ℝ Plane - 1 = 1 by simp] at hIoi
  refine (hIoi.mono_set Set.Ioo_subset_Ioi_self).congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
  exact setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦
    Set.indicator_of_mem (by rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hy]; exact hs.2) _

private lemma exists_radius_mul_sphere_integral_le {L : ℕ} {R r : ℝ} (hr : r ∈ Set.Ioo 0 R)
    {U : Plane → Target (Fin L)} (hU1 : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0}))
    (hint : IntegrableOn (gradSq U) (Metric.ball 0 r)) {δ η : ℝ}
    (hδ : δ ∈ Set.Ioo 0 r) (hη : 0 < η) :
    ∃ ρ ∈ Set.Ioo 0 δ, ρ * (∫ y in Metric.sphere (0 : Plane) ρ, gradSq U y ∂μHE[1]) ≤ η := by
  by_contra! hbad; let g : ℝ → ℝ := fun s ↦ ∫ y in Metric.sphere (0 : Plane) s, gradSq U y ∂μHE[1]
  have hg_int := integrableOn_Ioo_sphere_gradSq hint; have hg_cont := continuousOn_sphere_gradSq hU1
  set M : ℝ := ∫ s in Set.Ioo 0 r, g s
  have hM_nn : 0 ≤ M := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
    setIntegral_nonneg isClosed_sphere.measurableSet fun _ _ ↦ gradSq_nonneg U _
  set b := δ / 2; have hb_pos : 0 < b := half_pos hδ.1; have hb_δ : b < δ := half_lt_self hδ.1
  set a := b * Real.exp (-(M + 1) / η); have hexp_lt : Real.exp (-(M + 1) / η) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hη)
  have ha_pos : 0 < a := mul_pos hb_pos (Real.exp_pos _)
  have hab : a < b := (mul_lt_mul_of_pos_left hexp_lt hb_pos).trans_eq (mul_one b)
  have hi1 : IntervalIntegrable (fun s ↦ η * s⁻¹) volume a b := ContinuousOn.intervalIntegrable
    (by rw [Set.uIcc_of_le hab.le]
        exact continuousOn_const.mul (continuousOn_id.inv₀ fun _ hs ↦ (ha_pos.trans_le hs.1).ne'))
  have hinv_int : ∫ s in a..b, η * s⁻¹ = M + 1 := by
    have hd : ∀ s ∈ Set.uIcc a b, HasDerivAt (fun t ↦ η * Real.log t) (η * s⁻¹) s := fun s hs ↦ by
      rw [Set.uIcc_of_le hab.le] at hs
      exact (Real.hasDerivAt_log (ha_pos.trans_le hs.1).ne').const_mul η
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi1, ← mul_sub,
      ← Real.log_div hb_pos.ne' ha_pos.ne', show b / a = Real.exp ((M + 1) / η) by
        dsimp [a]; rw [div_mul_eq_div_div, div_self hb_pos.ne', one_div, ← Real.exp_neg,
          neg_div, neg_neg], Real.log_exp]; field_simp [hη.ne']
  have hle_ab : ∫ s in a..b, η * s⁻¹ ≤ ∫ s in a..b, g s := by
    have hi2 : IntervalIntegrable g volume a b :=
      (hg_cont.mono (by rw [Set.uIcc_of_le hab.le]; exact fun _ hs ↦
        ⟨ha_pos.trans_le hs.1, (hs.2.trans_lt hb_δ).trans (hδ.2.trans hr.2)⟩)).intervalIntegrable
    refine intervalIntegral.integral_mono_on hab.le hi1 hi2 fun s hs ↦ ?_
    have hs_pos : 0 < s := ha_pos.trans_le hs.1; rw [mul_comm η, ← div_eq_inv_mul]
    exact (div_le_iff₀' hs_pos).mpr (hbad s ⟨hs_pos, hs.2.trans_lt hb_δ⟩).le
  have hab_le_M : ∫ s in a..b, g s ≤ M := by
    rw [intervalIntegral.integral_of_le hab.le]
    exact setIntegral_mono_set hg_int (ae_of_all _ fun _ ↦ setIntegral_nonneg
      isClosed_sphere.measurableSet fun _ _ ↦ gradSq_nonneg U _)
      (Eventually.of_forall fun _ hs ↦ ⟨ha_pos.trans hs.1, (hs.2.trans_lt hb_δ).trans hδ.2⟩)
  linarith

private lemma tendsto_annulus_gradSq_ball {L : ℕ} {R r : ℝ} (hr : r ∈ Set.Ioo 0 R)
    {U : Plane → Target (Fin L)} (hU1 : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0}))
    (hint : IntegrableOn (gradSq U) (Metric.ball 0 r)) :
    Filter.Tendsto (fun ρ : ℝ ↦ ∫ x in {x : Plane | ρ ≤ ‖x‖ ∧ ‖x‖ ≤ r}, gradSq U x)
      (𝓝[>] 0) (𝓝 (∫ x in Metric.ball 0 r, gradSq U x)) := by
  let G : ℝ → ℝ := (Set.Ioo 0 r).indicator
    fun s ↦ ∫ y in Metric.sphere (0 : Plane) s, gradSq U y ∂μHE[1]
  have hG_int : IntegrableOn G (Set.Ioi 0) := ((integrable_indicator_iff measurableSet_Ioo).mpr
    (integrableOn_Ioo_sphere_gradSq hint)).integrableOn
  have htend0 : Filter.Tendsto (fun ρ : ℝ ↦ ∫ s in Set.Ioi ρ, G s) (𝓝[>] 0)
      (𝓝 (∫ s in Set.Ioi 0, G s)) :=
    hG_int.continuousWithinAt_Ici_primitive_Ioi.tendsto.mono_left
      (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  have hval0 : ∫ s in Set.Ioi 0, G s = ∫ x in Metric.ball 0 r, gradSq U x := by
    rw [setIntegral_indicator measurableSet_Ioo, Set.Ioi_inter_Ioo, max_self]
    have hball := TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere (0 : Plane) r hint
    rw [show Module.finrank ℝ Plane - 1 = 1 by simp] at hball; exact hball.symm
  rw [hval0] at htend0; refine htend0.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr.1] with ρ hρ
  rw [setIntegral_indicator measurableSet_Ioo, Set.Ioi_inter_Ioo, max_eq_left hρ.1.le,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ.2.le]
  exact (setIntegral_annulus_eq_intervalIntegral_sphere hρ.1 hρ.2.le
    ((continuousOn_gradSq_puncturedBall hU1).mono fun _ hx ↦
      ⟨mem_ball_zero_iff.mpr (hx.2.trans_lt hr.2),
        norm_ne_zero_iff.mp (hρ.1.trans_le hx.1).ne'⟩)).symm

private lemma mul_setIntegral_ball_gradSq_le_of_forall_pos {L : ℕ} {R s c B : ℝ}
    (hs : s ∈ Set.Ioo 0 R) {U : Plane → Target (Fin L)}
    (hU1 : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0}))
    (hint : IntegrableOn (gradSq U) (Metric.ball 0 s))
    (hann : ∀ δ ∈ Set.Ioo 0 s, ∀ η > 0, ∃ ρ ∈ Set.Ioo 0 δ,
      c * (∫ x in {x : Plane | ρ ≤ ‖x‖ ∧ ‖x‖ ≤ s}, gradSq U x) ≤ B + η) :
    c * (∫ x in Metric.ball 0 s, gradSq U x) ≤ B := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have htend := (tendsto_annulus_gradSq_ball hs hU1 hint).const_mul c
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend (ε / 2) (half_pos hε)
  set δ := min (s / 2) (δ₁ / 2); have hδ : δ ∈ Set.Ioo 0 s :=
    ⟨lt_min (half_pos hs.1) (half_pos hδ₁_pos), (min_le_left _ _).trans_lt (half_lt_self hs.1)⟩
  obtain ⟨ρ, hρ_mem, hρ_le⟩ := hann δ hδ (ε / 2) (half_pos hε); have hρ_dist : dist ρ 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hρ_mem.1]
    exact (lt_of_lt_of_le hρ_mem.2 (min_le_right _ _)).trans (half_lt_self hδ₁_pos)
  have hclose : |(c * ∫ x in {x | ρ ≤ ‖x‖ ∧ ‖x‖ ≤ s}, gradSq U x) -
      c * ∫ x in Metric.ball 0 s, gradSq U x| < ε / 2 := by
    simpa only [Real.dist_eq] using hδ₁ hρ_mem.1 hρ_dist
  linarith [(abs_lt.mp hclose).1]

/-- **Radial energy differential inequality**: under the small self-similar gradient and zero
Pohozaev flux hypotheses, `∫_{B_r(0)} gradSq U x ≤ 2 r ∫_{∂B_r(0)} gradSq U x dμHE[1]` for every
`r ∈ (0, R)`. -/
theorem setIntegral_ball_gradSq_le_two_mul_radius_sphere {L : ℕ} {R C_A ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀) (hsmall : C_A * (Real.pi + 1) * ε₀ ≤ 1 / 4)
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)}
    (hU_smooth : ContDiffOn ℝ 2 U (Metric.ball 0 R \ {0}))
    (hU_lap : ∀ x ∈ Metric.ball 0 R \ {0}, ‖vecLaplacian U x‖ ≤ C_A * gradSq U x)
    (hU_grad : ∀ x ∈ Metric.ball 0 R \ {0}, gradNorm U x ≤ ε₀ / ‖x‖)
    (hU_flux : ∀ s ∈ Set.Ioo 0 R, pohozaevFlux U s = 0) {r : ℝ} (hr : r ∈ Set.Ioo 0 R) :
    ∫ x in Metric.ball 0 r, gradSq U x ≤
      2 * r * ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r, gradSq U x ∂μHE[1] := by
  have hU1 : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0}) := hU_smooth.of_le (by norm_num)
  have hint := (integrableOn_gradSq_of_small_selfSimilar hε₀ hsmall
    hU_smooth hU_lap hU_grad hU_flux hr).1
  simpa only [one_mul] using mul_setIntegral_ball_gradSq_le_of_forall_pos (c := 1) hr hU1 hint
    fun δ hδ η hη ↦ by
      obtain ⟨ρ, hρ_mem, hρ_le⟩ := exists_radius_mul_sphere_integral_le hr hU1 hint hδ (half_pos hη)
      have hann := setIntegral_annulus_gradSq_le hε₀ hsmall hρ_mem.1
        (hρ_mem.2.trans hδ.2) hr.2 hU_smooth hU_lap hU_grad hU_flux
      exact ⟨ρ, hρ_mem, by linarith⟩

private lemma ball_energy_rpow_decay_of_diff_ineq {L : ℕ} {R β r₀ : ℝ} (hr₀ : r₀ ∈ Set.Ioo 0 R)
    {U : Plane → Target (Fin L)} (hU1 : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0}))
    (hint : IntegrableOn (gradSq U) (Metric.ball 0 r₀))
    (hdiff : ∀ s ∈ Set.Ioo 0 r₀, β * (∫ x in Metric.ball 0 s, gradSq U x) ≤
      s * (∫ y in Metric.sphere (0 : Plane) s, gradSq U y ∂μHE[1])) :
    ∀ r ∈ Set.Ioc 0 r₀, ∫ x in Metric.ball 0 r, gradSq U x ≤
      (r / r₀) ^ β * ∫ x in Metric.ball 0 r₀, gradSq U x := by
  intro r hr; rcases eq_or_lt_of_le hr.2 with rfl | hrr₀
  · rw [div_self hr.1.ne', Real.one_rpow, one_mul]
  let F : ℝ → ℝ := fun s ↦ ∫ x in Metric.ball (0 : Plane) s, gradSq U x
  let g : ℝ → ℝ := fun s ↦ ∫ y in Metric.sphere (0 : Plane) s, gradSq U y ∂μHE[1]
  have hg_cont := continuousOn_sphere_gradSq hU1; have hg_Ioc : IntegrableOn g (Set.Ioc 0 r₀) :=
    (integrableOn_Ioo_sphere_gradSq hint).congr_set_ae Ioo_ae_eq_Ioc.symm
  have hF_polar : ∀ s ∈ Set.Ioc 0 r₀, F s = ∫ t in Set.Ioc 0 s, g t := fun s hs ↦ by
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hball := TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere (0 : Plane) s
      (hint.mono_set (Metric.ball_subset_ball hs.2))
    rwa [show Module.finrank ℝ Plane - 1 = 1 by simp] at hball
  let Φ : ℝ → ℝ := fun s ↦ F r + ∫ t in r..s, g t
  have hΦ_eq : ∀ s ∈ Set.Icc r r₀, Φ s = F s := fun s hs ↦ by
    rw [hF_polar s ⟨hr.1.trans_le hs.1, hs.2⟩, ← Set.Ioc_union_Ioc_eq_Ioc hr.1.le hs.1,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hg_Ioc.mono_set (Set.Ioc_subset_Ioc_right hrr₀.le))
        (hg_Ioc.mono_set fun _ ht ↦ ⟨hr.1.trans ht.1, ht.2.trans hs.2⟩),
      ← hF_polar r hr, ← intervalIntegral.integral_of_le hs.1]
  have hΦ_hd : ∀ s ∈ Set.Icc r r₀, HasDerivAt Φ (g s) s := fun s hs ↦ by
    have hs_Ioo : s ∈ Set.Ioo 0 R := ⟨hr.1.trans_le hs.1, hs.2.trans_lt hr₀.2⟩
    have hi : IntervalIntegrable g volume r s :=
      (hg_cont.mono (by rw [Set.uIcc_of_le hs.1]; exact fun _ ht ↦
        ⟨hr.1.trans_le ht.1, ht.2.trans_lt hs_Ioo.2⟩)).intervalIntegrable
    simpa [Φ] using (intervalIntegral.integral_hasDerivAt_right hi
      (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo s hs_Ioo)
      (hg_cont.continuousAt (isOpen_Ioo.mem_nhds hs_Ioo))).const_add (F r)
  let ψ : ℝ → ℝ := fun s ↦ s ^ (-β) * Φ s; have hψ_hd : ∀ s ∈ Set.Icc r r₀,
      HasDerivAt ψ ((-β) * s ^ (-β - 1) * Φ s + s ^ (-β) * g s) s := fun s hs ↦
    (Real.hasDerivAt_rpow_const (Or.inl (hr.1.trans_le hs.1).ne')).mul (hΦ_hd s hs)
  have hψ_deriv_nn : ∀ s ∈ interior (Set.Icc r r₀), 0 ≤ deriv ψ s := fun s hs ↦ by
    rw [interior_Icc] at hs
    have hs_cc : s ∈ Set.Icc r r₀ := ⟨hs.1.le, hs.2.le⟩; have hs_pos : 0 < s := hr.1.trans hs.1
    rw [(hψ_hd s hs_cc).deriv, hΦ_eq s hs_cc]; have hpow : s ^ (-β) = s ^ (-β - 1) * s := by
      conv_lhs => rw [show -β = (-β - 1) + 1 by ring]; rw [Real.rpow_add hs_pos, Real.rpow_one]
    calc 0 ≤ s ^ (-β - 1) * (s * g s - β * F s) :=
          mul_nonneg (Real.rpow_nonneg hs_pos.le _) (sub_nonneg.mpr (hdiff s ⟨hs_pos, hs.2⟩))
      _ = (-β) * s ^ (-β - 1) * F s + s ^ (-β) * g s := by rw [hpow]; ring
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc r r₀)
    (fun s hs ↦ (hψ_hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hψ_hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    hψ_deriv_nn (left_mem_Icc.mpr hrr₀.le) (right_mem_Icc.mpr hrr₀.le) hrr₀.le
  change r ^ (-β) * Φ r ≤ r₀ ^ (-β) * Φ r₀ at hmono
  rw [hΦ_eq r (left_mem_Icc.mpr hrr₀.le), hΦ_eq r₀ (right_mem_Icc.mpr hrr₀.le)] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hr.1.le β)
  rwa [← mul_assoc, ← Real.rpow_add hr.1, add_neg_cancel, Real.rpow_zero, one_mul,
    ← mul_assoc, Real.rpow_neg hr₀.1.le, ← div_eq_mul_inv, ← Real.div_rpow hr.1.le hr₀.1.le] at hmul

/-- **Initial power-law Dirichlet energy decay (`α = 1 / 4`, `2α = 1 / 2`)**: for every
`r₀ ∈ (0, R)` and `r ∈ (0, r₀]`,
`∫_{B_r(0)} gradSq U x ≤ (r / r₀)^{1/2} ∫_{B_{r₀}(0)} gradSq U x`. -/
theorem setIntegral_ball_gradSq_le_rpow_half {L : ℕ} {R C_A ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀) (hsmall : C_A * (Real.pi + 1) * ε₀ ≤ 1 / 4)
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)}
    (hU_smooth : ContDiffOn ℝ 2 U (Metric.ball 0 R \ {0}))
    (hU_lap : ∀ x ∈ Metric.ball 0 R \ {0}, ‖vecLaplacian U x‖ ≤ C_A * gradSq U x)
    (hU_grad : ∀ x ∈ Metric.ball 0 R \ {0}, gradNorm U x ≤ ε₀ / ‖x‖)
    (hU_flux : ∀ s ∈ Set.Ioo 0 R, pohozaevFlux U s = 0)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Ioo 0 R) {r : ℝ} (hr : r ∈ Set.Ioc 0 r₀) :
    ∫ x in Metric.ball 0 r, gradSq U x ≤
      (r / r₀) ^ (1 / 2 : ℝ) * ∫ x in Metric.ball 0 r₀, gradSq U x := by
  have hint := (integrableOn_gradSq_of_small_selfSimilar hε₀ hsmall
    hU_smooth hU_lap hU_grad hU_flux hr₀).1
  refine ball_energy_rpow_decay_of_diff_ineq hr₀ (hU_smooth.of_le (by norm_num)) hint
    (fun s hs ↦ ?_) r hr
  linarith [setIntegral_ball_gradSq_le_two_mul_radius_sphere hε₀ hsmall
    hU_smooth hU_lap hU_grad hU_flux ⟨hs.1, hs.2.trans hr₀.2⟩]

/-- **Combined Dirichlet energy finiteness, differential inequality, and initial power-law decay**:
for `U ∈ C²(B_R(0) \ {0}, ℝ^L)` satisfying `‖vecLaplacian U x‖ ≤ C_A * gradSq U x`,
`gradNorm U x ≤ ε₀ / ‖x‖`, `C_A (π + 1) ε₀ ≤ 1 / 4`, and `pohozaevFlux U r = 0` on `(0, R)`,
`gradSq U` is integrable on every `B_r(0)` (`0 < r < R`) with integral at most `8 π ε₀²`, satisfies
`∫_{B_r} gradSq U ≤ 2 r ∫_{∂B_r} gradSq U`, and decays as `(r / r₀)^{1/2}`. -/
theorem dirichletEnergy_bound_and_initial_decay {L : ℕ} {R C_A ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀) (hsmall : C_A * (Real.pi + 1) * ε₀ ≤ 1 / 4)
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)}
    (hU_smooth : ContDiffOn ℝ 2 U (Metric.ball 0 R \ {0}))
    (hU_lap : ∀ x ∈ Metric.ball 0 R \ {0}, ‖vecLaplacian U x‖ ≤ C_A * gradSq U x)
    (hU_grad : ∀ x ∈ Metric.ball 0 R \ {0}, gradNorm U x ≤ ε₀ / ‖x‖)
    (hU_flux : ∀ r ∈ Set.Ioo 0 R, pohozaevFlux U r = 0) :
    (∀ r ∈ Set.Ioo 0 R, IntegrableOn (gradSq U) (Metric.ball 0 r) ∧
      ∫ x in Metric.ball 0 r, gradSq U x ≤ 8 * Real.pi * ε₀ ^ 2) ∧
    (∀ r ∈ Set.Ioo 0 R, ∫ x in Metric.ball 0 r, gradSq U x ≤
      2 * r * ∫ x in Metric.sphere 0 r, gradSq U x ∂μHE[1]) ∧
    (∀ {r₀ : ℝ}, r₀ ∈ Set.Ioo 0 R → ∀ r ∈ Set.Ioc 0 r₀, ∫ x in Metric.ball 0 r, gradSq U x ≤
      (r / r₀) ^ (1 / 2 : ℝ) * ∫ x in Metric.ball 0 r₀, gradSq U x) :=
  ⟨fun _ hr ↦ integrableOn_gradSq_of_small_selfSimilar hε₀ hsmall
      hU_smooth hU_lap hU_grad hU_flux hr,
   fun _ hr ↦ setIntegral_ball_gradSq_le_two_mul_radius_sphere hε₀ hsmall
      hU_smooth hU_lap hU_grad hU_flux hr,
   fun hr₀ _ hr ↦ setIntegral_ball_gradSq_le_rpow_half hε₀ hsmall
      hU_smooth hU_lap hU_grad hU_flux hr₀ hr⟩

/-! ### 4. Boosted Subcritical Power-Law Decay (`α = 5 / 6`, `2α = 5 / 3`) -/

/-- **Boosted subcritical Dirichlet energy decay once `U` has a limit at the origin**: if in
addition `U(x) → u₀` as `x → 0` (`x ≠ 0`), then there exists `r₁ ∈ (0, R / 2)` such that
`gradSq U` is integrable on `B_{r₁}(0)` and
`∫_{B_r(0)} gradSq U x ≤ (r / r₁)^{5/3} ∫_{B_{r₁}(0)} gradSq U x` for all `r ∈ (0, r₁]`. -/
theorem exists_subcritical_energy_decay_of_tendsto_zero {L : ℕ} {R C_A ε₀ : ℝ}
    (hR : 0 < R) (hCA : 0 ≤ C_A) (hε₀ : 0 ≤ ε₀) (hsmall : C_A * (Real.pi + 1) * ε₀ ≤ 1 / 4)
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)}
    (hU_smooth : ContDiffOn ℝ 2 U (Metric.ball 0 R \ {0}))
    (hU_lap : ∀ x ∈ Metric.ball 0 R \ {0}, ‖vecLaplacian U x‖ ≤ C_A * gradSq U x)
    (hU_grad : ∀ x ∈ Metric.ball 0 R \ {0}, gradNorm U x ≤ ε₀ / ‖x‖)
    (hU_flux : ∀ r ∈ Set.Ioo 0 R, pohozaevFlux U r = 0)
    (hU_cont : ∃ u₀ : EuclideanSpace ℝ (Fin L), Filter.Tendsto U (nhdsWithin 0 {0}ᶜ) (nhds u₀)) :
    ∃ r₁ ∈ Set.Ioo 0 (R / 2), IntegrableOn (gradSq U) (Metric.ball 0 r₁) ∧
      ∀ r ∈ Set.Ioc 0 r₁, ∫ x in Metric.ball 0 r, gradSq U x ≤
        (r / r₁) ^ (5 / 3 : ℝ) * ∫ x in Metric.ball 0 r₁, gradSq U x := by
  have hOpen : IsOpen (Metric.ball (0 : Plane) R \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hU1 : ContDiffOn ℝ 1 U (Metric.ball 0 R \ {0}) := hU_smooth.of_le (by norm_num)
  obtain ⟨u₀, hu₀⟩ := hU_cont; set δ₀ : ℝ := 1 / (12 * (C_A + 1))
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.tendsto_nhdsWithin_nhds.mp hu₀ δ₀ (by positivity)
  set r₁ := min (R / 4) (η₀ / 2)
  have hr₁_pos : 0 < r₁ := lt_min (by positivity) (half_pos hη₀_pos)
  have hr₁_halfR : r₁ < R / 2 := (min_le_left _ _).trans_lt (by linarith)
  have hr₁_R : r₁ < R := hr₁_halfR.trans (half_lt_self hR)
  have hr₁_η₀ : r₁ < η₀ := (min_le_right _ _).trans_lt (half_lt_self hη₀_pos)
  have hr₁_Ioo : r₁ ∈ Set.Ioo 0 R := ⟨hr₁_pos, hr₁_R⟩
  have hint_r₁ := (integrableOn_gradSq_of_small_selfSimilar hε₀ hsmall
    hU_smooth hU_lap hU_grad hU_flux hr₁_Ioo).1
  have hU_close : ∀ x : Plane, 0 < ‖x‖ → ‖x‖ ≤ r₁ → ‖U x - u₀‖ ≤ δ₀ :=
    fun x hx0 hxr₁ ↦ (dist_eq_norm (U x) u₀ ▸ hη₀ (norm_ne_zero_iff.mp hx0.ne')
      (by rw [dist_zero_right]; exact hxr₁.trans_lt hr₁_η₀)).le
  refine ⟨r₁, ⟨hr₁_pos, hr₁_halfR⟩, hint_r₁,
    ball_energy_rpow_decay_of_diff_ineq hr₁_Ioo hU1 hint_r₁ fun s hs ↦ ?_⟩
  have hs_Ioo : s ∈ Set.Ioo 0 R := ⟨hs.1, hs.2.trans hr₁_R⟩
  have havg_close : ‖circleAverage U s - u₀‖ ≤ δ₀ :=
    norm_circleAverage_sub_const_le hs_Ioo hU1 u₀ fun θ _ ↦
      hU_close (polarPoint s θ) (by rw [norm_polarPoint hs.1.le]; exact hs.1)
        (by rw [norm_polarPoint hs.1.le]; exact hs.2.le)
  have hosc_s : ∀ x : Plane, 0 < ‖x‖ → ‖x‖ ≤ s → ‖U x - circleAverage U s‖ ≤ 2 * δ₀ :=
    fun x hx0 hxs ↦ by
      calc ‖U x - circleAverage U s‖ = ‖(U x - u₀) - (circleAverage U s - u₀)‖ := by congr 1; abel
        _ ≤ ‖U x - u₀‖ + ‖circleAverage U s - u₀‖ := norm_sub_le _ _
        _ ≤ 2 * δ₀ := by linarith [hU_close x hx0 (hxs.trans hs.2.le)]
  have h2δ₀_le_one : 2 * δ₀ ≤ 1 := by
    dsimp [δ₀]; rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hCA_2δ₀ : C_A * (2 * δ₀) ≤ 1 / 6 := by
    dsimp [δ₀]; rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hint_s := hint_r₁.mono_set (Metric.ball_subset_ball hs.2.le)
  let g : ℝ → ℝ := fun t ↦ ∫ y in Metric.sphere (0 : Plane) t, gradSq U y ∂μHE[1]
  have hann_ineq : ∀ {ρ η : ℝ}, ρ ∈ Set.Ioo 0 s → 0 < η →
      (5 / 6 : ℝ) * (∫ x in {x : Plane | ρ ≤ ‖x‖ ∧ ‖x‖ ≤ s}, gradSq U x) ≤
        (s / 2) * g s + (π / η) * (ρ * g ρ) + η / 2 := by
    intro ρ η hρ hη; set A_E := {x : Plane | ρ ≤ ‖x‖ ∧ ‖x‖ ≤ s}
    let W : Plane → Target (Fin L) := fun x ↦ U x - circleAverage U s
    have hfderivW : ∀ x ∈ Metric.ball 0 R \ {0}, fderiv ℝ W x = fderiv ℝ U x := fun x hx ↦ by
      change fderiv ℝ (U - fun _ ↦ circleAverage U s) x = _
      rw [fderiv_sub ((hU1.contDiffAt (hOpen.mem_nhds hx)).differentiableAt one_ne_zero)
        (differentiableAt_const _), fderiv_const_apply, sub_zero]
    have hsub := annulus_gradSq_sub_harmonic_le_bdry (M := 2 * δ₀) (c := 1 / 6)
      (by dsimp [δ₀]; positivity) hCA_2δ₀ hρ.1 hρ.2.le hs_Ioo.2 hU_smooth hU_lap
      (fun _ _ ↦ contDiffAt_const)
      (fun x _ ↦ by rw [vecLaplacian_eq_laplacian contDiffAt_const, laplacian_const, Pi.zero_apply])
      (fun x hx ↦ hosc_s x (hρ.1.trans_le hx.1) hx.2)
    have hgradW_eq : ∫ x in A_E, gradSq W x = ∫ x in A_E, gradSq U x :=
      setIntegral_congr_fun (measurableSet_annulus_plane ρ s) fun x hx ↦ by
        simp only [gradSq_def, hfderivW x ⟨mem_ball_zero_iff.mpr (hx.2.trans_lt hs_Ioo.2),
          norm_ne_zero_iff.mp (hρ.1.trans_le hx.1).ne'⟩]
    rw [hgradW_eq] at hsub
    have hradW_sph {t : ℝ} (ht : t ∈ Set.Ioo 0 R) :
        EqOn (fun x ↦ ⟪radialDeriv W x, W x⟫_ℝ)
          (fun x ↦ ⟪radialDeriv U x, U x - circleAverage U s⟫_ℝ) (Metric.sphere 0 t) :=
      fun x hx ↦ by
        simp only [W, radialDeriv_def, hfderivW x
          ⟨mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hx).symm ▸ ht.2),
            norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hx).symm ▸ ht.1.ne')⟩]
    have houter : ∫ x in Metric.sphere 0 s, ⟪radialDeriv W x, W x⟫_ℝ ∂μHE[1] ≤ (s / 2) * g s := by
      rw [setIntegral_congr_fun isClosed_sphere.measurableSet (hradW_sph hs_Ioo)]
      exact (le_abs_self _).trans
        (abs_setIntegral_sphere_inner_radialDeriv_sub_circleAverage_le hs_Ioo hU1)
    have hinner : -(∫ x in Metric.sphere 0 ρ, ⟪radialDeriv W x, W x⟫_ℝ ∂μHE[1]) ≤
        (π / η) * (ρ * g ρ) + η / 2 := by
      have hρ_Ioo : ρ ∈ Set.Ioo 0 R := ⟨hρ.1, hρ.2.trans hs_Ioo.2⟩
      rw [setIntegral_congr_fun isClosed_sphere.measurableSet (hradW_sph hρ_Ioo)]
      set c := π * ρ / η
      have hc_pos : 0 < c := div_pos (mul_pos Real.pi_pos hρ.1) hη
      have hab : -π ≤ π := by linarith [Real.pi_pos]
      have hrad_c := continuous_radialDeriv_polarPoint hρ_Ioo hU1
      have hU_ρ_c : Continuous (fun θ ↦ U (polarPoint ρ θ)) :=
        hU1.continuousOn.comp_continuous (continuous_polarPoint ρ)
          (polarPoint_mem_puncturedBall hρ_Ioo)
      have hgp_c : Continuous (fun θ ↦ gradSq U (polarPoint ρ θ)) :=
        (continuousOn_gradSq_puncturedBall hU1).comp_continuous (continuous_polarPoint ρ)
          (polarPoint_mem_puncturedBall hρ_Ioo)
      have hi_lhs : IntervalIntegrable (fun θ ↦ 4 * c *
          |⟪radialDeriv U (polarPoint ρ θ), U (polarPoint ρ θ) - circleAverage U s⟫_ℝ|)
          volume (-π) π :=
        (continuous_const.mul ((hrad_c.inner (hU_ρ_c.sub continuous_const)).abs)).intervalIntegrable
          _ _
      have hi_g : IntervalIntegrable (fun θ ↦ 4 * c ^ 2 * gradSq U (polarPoint ρ θ))
          volume (-π) π := (continuous_const.mul hgp_c).intervalIntegrable _ _
      have hmono := intervalIntegral.integral_mono_on hab hi_lhs
        (hi_g.add (intervalIntegrable_const (c := (1 : ℝ)))) fun θ _ ↦ by
          have hnorm1 : ‖U (polarPoint ρ θ) - circleAverage U s‖ ≤ 1 :=
            (hosc_s (polarPoint ρ θ) (by rw [norm_polarPoint hρ.1.le]; exact hρ.1)
              (by rw [norm_polarPoint hρ.1.le]; exact hρ.2.le)).trans h2δ₀_le_one
          have h1 : |⟪radialDeriv U (polarPoint ρ θ),
              U (polarPoint ρ θ) - circleAverage U s⟫_ℝ| ≤ ‖radialDeriv U (polarPoint ρ θ)‖ :=
            (abs_real_inner_le_norm _ _).trans
              ((mul_le_mul_of_nonneg_left hnorm1 (norm_nonneg _)).trans_eq (mul_one _))
          have hrad_le_grad : ‖radialDeriv U (polarPoint ρ θ)‖ ^ 2 ≤ gradSq U (polarPoint ρ θ) := by
            rw [gradSq_eq_radialDeriv_sq_add_angularDeriv_sq U
              (polarPoint_mem_puncturedBall hρ_Ioo θ).2]
            exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _))
          nlinarith [sq_nonneg (2 * c * ‖radialDeriv U (polarPoint ρ θ)‖ - 1)]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hi_g (intervalIntegrable_const (c := (1 : ℝ))),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
        show π - -π = 2 * π by ring] at hmono
      have habs_int := abs_setIntegral_sphere_le_polarPoint hρ.1
        fun x ↦ ⟪radialDeriv U x, U x - circleAverage U s⟫_ℝ
      have hgρ_eq : g ρ = ρ * ∫ θ in -π..π, gradSq U (polarPoint ρ θ) := by
        simpa only [g, smul_eq_mul] using
          setIntegral_sphere_eq_intervalIntegral_polarPoint hρ.1 (gradSq U)
      have h4c_le : 4 * c * |∫ x in Metric.sphere 0 ρ,
            ⟪radialDeriv U x, U x - circleAverage U s⟫_ℝ ∂μHE[1]| ≤
          4 * c ^ 2 * g ρ + 2 * π * ρ := by
        nlinarith [mul_le_mul_of_nonneg_left hmono hρ.1.le]
      have hdiv_eq : (4 * c ^ 2 * g ρ + 2 * π * ρ) / (4 * c) = (π / η) * (ρ * g ρ) + η / 2 := by
        dsimp [c]; field_simp [Real.pi_pos.ne', hρ.1.ne', hη.ne']; ring
      exact (neg_le_abs _).trans
        (hdiv_eq ▸ (le_div_iff₀' (by positivity : 0 < 4 * c)).mpr h4c_le)
    linarith
  have h56_ball : (5 / 6 : ℝ) * (∫ x in Metric.ball 0 s, gradSq U x) ≤ (s / 2) * g s :=
    mul_setIntegral_ball_gradSq_le_of_forall_pos hs_Ioo hU1 hint_s fun δ hδ η hη ↦ by
      obtain ⟨ρ, hρ_mem, hρ_le⟩ := exists_radius_mul_sphere_integral_le hs_Ioo hU1 hint_s hδ
        (by positivity : 0 < η ^ 2 / (2 * π))
      have hterm_ρ : (π / η) * (ρ * g ρ) ≤ η / 2 :=
        (mul_le_mul_of_nonneg_left hρ_le (by positivity)).trans_eq
          (by field_simp [Real.pi_pos.ne', hη.ne'])
      have hann := hann_ineq ⟨hρ_mem.1, hρ_mem.2.trans hδ.2⟩ hη
      exact ⟨ρ, hρ_mem, by linarith⟩
  change (5 / 3 : ℝ) * (∫ x in Metric.ball 0 s, gradSq U x) ≤ s * g s; linarith

/-- **Boosted subcritical Dirichlet energy decay from a continuous extension across `0`**:
convenience form of `exists_subcritical_energy_decay_of_tendsto_zero` when `U` agrees on
`B_R(0) \ {0}` with a map `U_ext` continuous on `B_R(0)`. -/
theorem exists_subcritical_energy_decay_of_continuous_extension {L : ℕ} {R C_A ε₀ : ℝ}
    (hR : 0 < R) (hCA : 0 ≤ C_A) (hε₀ : 0 ≤ ε₀) (hsmall : C_A * (Real.pi + 1) * ε₀ ≤ 1 / 4)
    {U U_ext : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)}
    (hU_smooth : ContDiffOn ℝ 2 U (Metric.ball 0 R \ {0}))
    (hU_lap : ∀ x ∈ Metric.ball 0 R \ {0}, ‖vecLaplacian U x‖ ≤ C_A * gradSq U x)
    (hU_grad : ∀ x ∈ Metric.ball 0 R \ {0}, gradNorm U x ≤ ε₀ / ‖x‖)
    (hU_flux : ∀ r ∈ Set.Ioo 0 R, pohozaevFlux U r = 0)
    (hU_ext : ContinuousOn U_ext (Metric.ball 0 R))
    (hEq : Set.EqOn U_ext U (Metric.ball 0 R \ {0})) :
    ∃ r₁ ∈ Set.Ioo 0 (R / 2), IntegrableOn (gradSq U) (Metric.ball 0 r₁) ∧
      ∀ r ∈ Set.Ioc 0 r₁, ∫ x in Metric.ball 0 r, gradSq U x ≤
        (r / r₁) ^ (5 / 3 : ℝ) * ∫ x in Metric.ball 0 r₁, gradSq U x := by
  refine exists_subcritical_energy_decay_of_tendsto_zero hR hCA hε₀ hsmall
    hU_smooth hU_lap hU_grad hU_flux ⟨U_ext 0, ?_⟩
  refine ((hU_ext.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR))).tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hR)),
    self_mem_nhdsWithin] with x hx_ball hx_ne
  exact hEq ⟨hx_ball, hx_ne⟩

end Papers.arxiv_2503_12804
end
