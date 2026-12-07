module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Yang, "Geometric flows and
   space-periodic solitons on the light-cone", arXiv:2502.06035v1,
   https://arxiv.org/abs/2502.06035, DOI: https://doi.org/10.1016/j.jde.2026.114666. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06035.Defs
public import Papers.arxiv_2502_06035.LightConeGeometry
public import Papers.arxiv_2502_06035.CubicElliptic
public import Papers.arxiv_2502_06035.LorentzSymmetries
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Solitons Rotating Around a Space-Like Axis on the Minkowski Light-Cone

This module formalizes Proposition 4.17 and the explicit global `C^∞` `μ < 0` soliton construction
in Section 4.3 of the source paper on space-periodic solitons of the third-order curvature flow
rotating around a space-like axis (aligned with the `z`-axis `(0, 0, 1)`) on the right light-cone
`LC*` in `𝔼₁³`, under standard Lean axioms. Remark 4.18, asymptotic radial bounds
(Proposition 4.19), and angular cycle monotonicity (Corollary 4.20) are formalized in
`Papers.arxiv_2502_06035.SpacelikeSolitonBounds`.

## Main declarations

* `Papers.arxiv_2502_06035.spacelike_soliton_axis_conservation`,
  `Papers.arxiv_2502_06035.spacelike_soliton_prop412`,
  `Papers.arxiv_2502_06035.spacelike_solitonPeriod_eq_integral`: Proposition 4.17 (`μ < 0`,
  `ψ sin θ = -k_g / √(-μ)`, derivative relation (4.8), zero-point slopes, and elliptic
  period formula).
* `Papers.arxiv_2502_06035.spacelikeSolitonBoost`,
  `Papers.arxiv_2502_06035.spacelikeSolitonWeight`,
  `Papers.arxiv_2502_06035.spacelikeSolitonPsi`,
  `Papers.arxiv_2502_06035.spacelikeSolitonTheta`,
  `Papers.arxiv_2502_06035.spacelikeSolitonCurve`,
  `Papers.arxiv_2502_06035.spacelikeSoliton_exists_global`: explicit global `C^∞` `μ < 0` soliton
  with `ω > 0` and hyperbolic boost symmetry `r(s + T) = spacelikeRotMatrix ω *ᵥ r(s)`.

## Source correspondence

* `cfc250204.tex` (`arXiv:2502.06035v1`): Section 4.3
  (`Solitons rotating around a space-like axis`, equation (4.7), Proposition 4.17,
  equation (4.8), and the global `μ < 0` soliton construction).
-/

public section

namespace Papers.arxiv_2502_06035

open Filter Matrix MeasureTheory Real Set TauCeti.Real
open scoped ContDiff Interval Topology

/-! ### 1. Proposition 4.17: `z`-axis soliton conservation, equation (4.8), and period integral -/

/-- General space-like `z`-axis soliton conservation: if a positively oriented light-cone soliton
curve rotates around the `z`-axis with nonzero Killing generator `c • vec3 0 0 1`, then
`μ = -c² < 0`, `k_g` satisfies the stationary KdV soliton ODE with constant `μ`, and
`ψ sin θ = k_g / c` with `cos θ + ψ_s sin θ = (k_g)_s / c`. -/
theorem spacelike_soliton_axis_conservation {r T Y : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hLift : HasPolarLift r ψ θ) (hLC : HasLightConeFrenet r T Y kg)
    (hCD : ContDiff ℝ 3 kg)
    (hAxis : ∀ s, deriv kg s • r s - kg s • T s = lorentzCross3 (c • vec3 0 0 1) (r s)) :
    -(c ^ 2) < 0 ∧
      (∃ lam : ℝ, SatisfiesSolitonCurvatureODE kg lam (-(c ^ 2))) ∧
      (∀ s, ψ s * sin (θ s) = kg s / c) ∧
      (∀ s, cos (θ s) + deriv ψ s * sin (θ s) = deriv kg s / c) := by
  have hcons := hLift.soliton_axis_conservation hLC hCD hAxis
  rcases hcons with ⟨_, hpol, hvT, _, lam, hODE⟩
  have hinner : lorentzInner3 (c • vec3 0 0 1) (c • vec3 0 0 1) = c ^ 2 := by
    simp only [lorentzInner3_apply, Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two]
    ring
  rw [hinner] at hODE
  refine ⟨neg_lt_zero.mpr (sq_pos_of_ne_zero hc), ⟨lam, hODE⟩, ?_, ?_⟩
  · intro s
    have h := hpol s
    simp only [Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two] at h
    have h1 : c * (ψ s * sin (θ s)) = kg s := by linarith
    exact eq_div_of_mul_eq hc (by linarith)
  · intro s
    have h := hvT s
    rw [hLift.tangent_eq hLC s] at h
    simp only [lorentzInner3_apply, Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two] at h
    exact eq_div_of_mul_eq hc (by linarith)

/-- Proposition 4.17: for a soliton rotating around the space-like `z`-axis with generator
`(-√(-μ)) • vec3 0 0 1` (`μ < 0`), `k_g` solves the stationary KdV soliton ODE with parameter `μ`,
`ψ sin θ = -k_g / √(-μ)`, `cos θ + ψ_s sin θ = -(k_g)_s / √(-μ)` (equation (4.8)), and at every
zero of `k_g`, `sin θ = 0`, `cos θ = ±1`, and `(k_g)_s = -√(-μ) cos θ` (`±√(-μ)`). -/
theorem spacelike_soliton_prop412 {r T Y : ℝ → Fin 3 → ℝ} {kg ψ θ : ℝ → ℝ} {μ : ℝ}
    (hμ : μ < 0) (hLift : HasPolarLift r ψ θ) (hLC : HasLightConeFrenet r T Y kg)
    (hCD : ContDiff ℝ 3 kg)
    (hAxis : ∀ s, deriv kg s • r s - kg s • T s =
      lorentzCross3 ((-√(-μ)) • vec3 0 0 1) (r s)) :
    (∃ lam : ℝ, SatisfiesSolitonCurvatureODE kg lam μ) ∧
      (∀ s, ψ s * sin (θ s) = -kg s / √(-μ)) ∧
      (∀ s, cos (θ s) + deriv ψ s * sin (θ s) = -deriv kg s / √(-μ)) ∧
      (∀ s, kg s = 0 → sin (θ s) = 0 ∧ (cos (θ s) = 1 ∨ cos (θ s) = -1) ∧
        deriv kg s = -√(-μ) * cos (θ s)) := by
  have hrt_pos : 0 < √(-μ) := sqrt_pos.mpr (neg_pos.mpr hμ)
  have hc : -√(-μ) ≠ 0 := neg_ne_zero.mpr hrt_pos.ne'
  obtain ⟨_, ⟨lam, hODE⟩, hsin, hmumd⟩ :=
    spacelike_soliton_axis_conservation hc hLift hLC hCD hAxis
  have hsq : -((-√(-μ)) ^ 2) = μ := by
    rw [neg_sq, sq_sqrt (neg_pos.mpr hμ).le, neg_neg]
  rw [hsq] at hODE
  have hsin' : ∀ s, ψ s * sin (θ s) = -kg s / √(-μ) := fun s ↦ by
    rw [hsin s, div_neg, neg_div]
  have hmumd' : ∀ s, cos (θ s) + deriv ψ s * sin (θ s) = -deriv kg s / √(-μ) := fun s ↦ by
    rw [hmumd s, div_neg, neg_div]
  refine ⟨⟨lam, hODE⟩, hsin', hmumd', fun s hkg0 ↦ ?_⟩
  have hsin0 : sin (θ s) = 0 := by
    have h := hsin' s
    rw [hkg0, neg_zero, zero_div] at h
    exact (mul_eq_zero.mp h).resolve_left (hLift.ψ_pos s).ne'
  have hcos_sq : cos (θ s) ^ 2 = 1 := by
    have htrig := sin_sq_add_cos_sq (θ s)
    rw [hsin0] at htrig; linarith
  have hcos : cos (θ s) = 1 ∨ cos (θ s) = -1 := sq_eq_one_iff.mp hcos_sq
  have hdkg : deriv kg s = -√(-μ) * cos (θ s) := by
    have h := hmumd' s
    rw [hsin0, mul_zero, add_zero] at h
    have h1 := (eq_div_iff hrt_pos.ne').mp h
    linarith
  exact ⟨hsin0, hcos, hdkg⟩

/-- Arc-length period identity in Section 4.3 for `μ < 0` and `HasThreeRealCubicRoots lam μ`:
`T = 2 ∫_{x₁}^{x₂} (x³ - λ x - μ)^{-1/2} dx`. -/
theorem spacelike_solitonPeriod_eq_integral {lam μ : ℝ}
    (hroots : HasThreeRealCubicRoots lam μ) :
    solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ) =
      2 * ∫ x in cubicRoot1 lam μ..cubicRoot2 lam μ,
        1 / √(x ^ 3 - lam * x - μ) := by
  have h := solitonPeriod_eq_integral (cubicRoot_sum (lam := lam) (μ := μ))
    (cubicRoot1_lt_cubicRoot2 hroots) (cubicRoot2_lt_cubicRoot3 hroots)
  rw [cubicRoot_sum_mul hroots, neg_neg, cubicRoot_prod hroots] at h
  exact h

/-! ### 2. Explicit global smooth `μ < 0` soliton with `ω > 0` and Remark 4.18 -/

/-- Auxiliary notation bundle for the depressed cubic roots and curvature of a `μ < 0` soliton. -/
private noncomputable def slKg (lam μ : ℝ) : ℝ → ℝ :=
  jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ)

private noncomputable def slT (lam μ : ℝ) : ℝ :=
  solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ)

private noncomputable def slC (μ : ℝ) : ℝ := √(-μ)

private noncomputable def slJ (lam μ s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, (lam - slKg lam μ t ^ 2) / (deriv (slKg lam μ) t + slC μ)

private noncomputable def slV0 (lam μ s : ℝ) : ℝ :=
  (-cubicRoot1 lam μ / slC μ) * exp (-slJ lam μ s)

private noncomputable def slB0 (lam μ s : ℝ) : ℝ :=
  √(slV0 lam μ s)

private noncomputable def slA0 (lam μ s : ℝ) : ℝ :=
  -slKg lam μ s / (slC μ * slB0 lam μ s)

private noncomputable def slQ (lam μ s : ℝ) : ℝ :=
  (slKg lam μ s ^ 2 - lam) / (deriv (slKg lam μ) s + slC μ)

private noncomputable def slB0' (lam μ s : ℝ) : ℝ :=
  slQ lam μ s / 2 * slB0 lam μ s

private noncomputable def slA0' (lam μ s : ℝ) : ℝ :=
  -(deriv (slKg lam μ) s + slC μ) / (2 * slC μ * slB0 lam μ s)

private lemma slKg_ode {lam μ : ℝ} (hroots : HasThreeRealCubicRoots lam μ) :
    SatisfiesSolitonCurvatureODE (slKg lam μ) lam μ := by
  have h := satisfiesSolitonCurvatureODE_jacobiSolitonCurvature
    (cubicRoot_sum (lam := lam) (μ := μ))
    (cubicRoot1_lt_cubicRoot2 hroots) (cubicRoot2_lt_cubicRoot3 hroots)
  rw [cubicRoot_sum_mul hroots, neg_neg, cubicRoot_prod hroots] at h
  exact h

private lemma slKg_contDiff {lam μ : ℝ} (hroots : HasThreeRealCubicRoots lam μ) :
    ContDiff ℝ (⊤ : ℕ∞) (slKg lam μ) :=
  contDiff_jacobiSolitonCurvature (cubicRoot_sum (lam := lam) (μ := μ))
    (cubicRoot1_lt_cubicRoot2 hroots) (cubicRoot2_lt_cubicRoot3 hroots)

private lemma deriv_slKg_nonneg_on_half {lam μ : ℝ} (hroots : HasThreeRealCubicRoots lam μ)
    {s : ℝ} (hs : s ∈ Icc 0 (slT lam μ / 2)) : 0 ≤ deriv (slKg lam μ) s := by
  have h12 := cubicRoot1_lt_cubicRoot2 hroots
  have h23 := cubicRoot2_lt_cubicRoot3 hroots
  have hmono := strictMonoOn_jacobiSolitonCurvature h12 h23
  rcases eq_or_lt_of_le hs.1 with rfl | hpos
  · rw [slKg, deriv_jacobiSolitonCurvature_zero h12 h23]
  · rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · rw [slKg, slT, deriv_jacobiSolitonCurvature_half_period h12 h23]
    · have hdiff : DifferentiableAt ℝ (slKg lam μ) s :=
        ((slKg_contDiff hroots).differentiable (by simp)) s
      have hnonneg : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 ≤ c⁻¹ * (slKg lam μ (s + c) - slKg lam μ s) := by
        have hmem : Ioo (0 : ℝ) (slT lam μ / 2 - s) ∈ 𝓝[>] (0 : ℝ) :=
          Ioo_mem_nhdsGT (sub_pos.mpr hlt)
        filter_upwards [hmem] with c hc
        have hlt' : s < solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ)
            (cubicRoot3 lam μ) / 2 := hlt
        have hc2' : c < solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ)
            (cubicRoot3 lam μ) / 2 - s := hc.2
        have hst : slKg lam μ s < slKg lam μ (s + c) :=
          hmono ⟨hpos.le, hlt'.le⟩ ⟨by linarith [hc.1], by linarith [hc2']⟩ (by linarith [hc.1])
        exact mul_nonneg (inv_nonneg.mpr hc.1.le) (sub_nonneg.mpr hst.le)
      exact ge_of_tendsto (hdiff.hasDerivAt.tendsto_slope_zero_right)
        (by simpa [slope_def_field] using hnonneg)

private lemma deriv_slKg_add_slC_pos_on_half {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) {s : ℝ} (hs : s ∈ Icc 0 (slT lam μ / 2)) :
    0 < deriv (slKg lam μ) s + slC μ := by
  have hc : 0 < slC μ := sqrt_pos.mpr (neg_pos.mpr hμ)
  linarith [deriv_slKg_nonneg_on_half hroots hs]

private lemma exists_nhd_deriv_slKg_add_slC_pos {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) :
    ∃ ε > 0, ∀ t ∈ Ioo (-ε) (slT lam μ / 2 + ε), 0 < deriv (slKg lam μ) t + slC μ := by
  have hcont : Continuous (fun t ↦ deriv (slKg lam μ) t + slC μ) :=
    ((contDiff_infty_iff_deriv.mp (slKg_contDiff hroots)).2.continuous).add continuous_const
  have hopen : IsOpen {t | 0 < deriv (slKg lam μ) t + slC μ} :=
    isOpen_lt continuous_const hcont
  have hsub : Icc 0 (slT lam μ / 2) ⊆ {t | 0 < deriv (slKg lam μ) t + slC μ} :=
    fun t ht ↦ deriv_slKg_add_slC_pos_on_half hμ hroots ht
  have h0 : ∃ δ₁ > 0, Metric.ball (0 : ℝ) δ₁ ⊆ {t | 0 < deriv (slKg lam μ) t + slC μ} :=
    Metric.isOpen_iff.mp hopen 0 (hsub ⟨le_rfl, (div_pos (solitonPeriod_pos
      (cubicRoot1_lt_cubicRoot2 hroots) (cubicRoot2_lt_cubicRoot3 hroots)) two_pos).le⟩)
  have h1 : ∃ δ₂ > 0,
      Metric.ball (slT lam μ / 2) δ₂ ⊆ {t | 0 < deriv (slKg lam μ) t + slC μ} :=
    Metric.isOpen_iff.mp hopen (slT lam μ / 2) (hsub ⟨(div_pos (solitonPeriod_pos
      (cubicRoot1_lt_cubicRoot2 hroots) (cubicRoot2_lt_cubicRoot3 hroots)) two_pos).le, le_rfl⟩)
  rcases h0 with ⟨δ₁, hδ₁, hB₁⟩
  rcases h1 with ⟨δ₂, hδ₂, hB₂⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht ↦ ?_⟩
  by_cases ht0 : t < 0
  · apply hB₁
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg ht0]
    linarith [ht.1, min_le_left δ₁ δ₂]
  · by_cases ht1 : t ≤ slT lam μ / 2
    · exact hsub ⟨not_lt.mp ht0, ht1⟩
    · apply hB₂
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr (not_le.mp ht1))]
      linarith [ht.2, min_le_right δ₁ δ₂]

private lemma slV0_pos {lam μ : ℝ} (hμ : μ < 0) (hroots : HasThreeRealCubicRoots lam μ) (s : ℝ) :
    0 < slV0 lam μ s := by
  have hx1 : cubicRoot1 lam μ < 0 := cubicRoot1_neg hroots
  have hc : 0 < slC μ := sqrt_pos.mpr (neg_pos.mpr hμ)
  have hneg : 0 < -cubicRoot1 lam μ / slC μ := div_pos (neg_pos.mpr hx1) hc
  exact mul_pos hneg (exp_pos _)

private lemma slB0_pos {lam μ : ℝ} (hμ : μ < 0) (hroots : HasThreeRealCubicRoots lam μ) (s : ℝ) :
    0 < slB0 lam μ s :=
  sqrt_pos.mpr (slV0_pos hμ hroots s)

private lemma slA0_mul_slB0 {lam μ : ℝ} (hμ : μ < 0) (hroots : HasThreeRealCubicRoots lam μ)
    (s : ℝ) : slA0 lam μ s * slB0 lam μ s = -slKg lam μ s / slC μ := by
  have hc : slC μ ≠ 0 := (sqrt_pos.mpr (neg_pos.mpr hμ)).ne'
  have hb : slB0 lam μ s ≠ 0 := (slB0_pos hμ hroots s).ne'
  simp only [slA0]
  field_simp [hc, hb]

private lemma slKg_mul_slQ {lam μ : ℝ} (hμ : μ < 0) (hroots : HasThreeRealCubicRoots lam μ)
    {s : ℝ} (hden : deriv (slKg lam μ) s + slC μ ≠ 0) :
    slKg lam μ s * slQ lam μ s = deriv (slKg lam μ) s - slC μ := by
  have h1 := (satisfiesSolitonCurvatureODE_iff.mp (slKg_ode hroots)).2.2 s
  have hc2 : slC μ ^ 2 = -μ := sq_sqrt (neg_pos.mpr hμ).le
  simp only [slQ]
  field_simp [hden]
  linear_combination -h1 + hc2

private lemma hasDerivAt_slJ {lam μ : ℝ} (hμ : μ < 0) (hroots : HasThreeRealCubicRoots lam μ)
    {s : ℝ} (hs : s ∈ Icc 0 (slT lam μ / 2)) :
    HasDerivAt (slJ lam μ) (-slQ lam μ s) s := by
  obtain ⟨ε, hε, hpos⟩ := exists_nhd_deriv_slKg_add_slC_pos hμ hroots
  let f : ℝ → ℝ := fun t ↦ (lam - slKg lam μ t ^ 2) / (deriv (slKg lam μ) t + slC μ)
  have hf_contOn : ContinuousOn f (Ioo (-ε) (slT lam μ / 2 + ε)) := by
    have hkg_c : Continuous (slKg lam μ) := (slKg_contDiff hroots).continuous
    have hdkg_c : Continuous (deriv (slKg lam μ)) :=
      (contDiff_infty_iff_deriv.mp (slKg_contDiff hroots)).2.continuous
    exact (continuousOn_const.sub (hkg_c.continuousOn.pow 2)).div
      (hdkg_c.continuousOn.add continuousOn_const) (fun t ht ↦ (hpos t ht).ne')
  have hs_in : s ∈ Ioo (-ε) (slT lam μ / 2 + ε) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hint : IntervalIntegrable f volume 0 s := by
    apply ContinuousOn.intervalIntegrable
    refine hf_contOn.mono (fun t ht ↦ ?_)
    have hmin : min 0 s = 0 := min_eq_left hs.1
    have hmax : max 0 s = s := max_eq_right hs.1
    have ht' : 0 ≤ t ∧ t ≤ s := by simpa [Set.uIcc, hmin, hmax] using ht
    exact ⟨by linarith [ht'.1], by linarith [ht'.2, hs.2]⟩
  have hmeas : StronglyMeasurableAtFilter f (𝓝 s) volume :=
    hf_contOn.stronglyMeasurableAtFilter isOpen_Ioo s hs_in
  have hcontAt : ContinuousAt f s := hf_contOn.continuousAt (isOpen_Ioo.mem_nhds hs_in)
  have hd : HasDerivAt (slJ lam μ) (f s) s :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
  convert hd using 1
  simp only [f, slQ]; ring

private lemma hasDerivAt_slB0_and_slA0 {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) {s : ℝ} (hs : s ∈ Icc 0 (slT lam μ / 2)) :
    HasDerivAt (slB0 lam μ) (slB0' lam μ s) s ∧
      HasDerivAt (slA0 lam μ) (slA0' lam μ s) s ∧
      HasDerivAt (slB0' lam μ) (slKg lam μ s / 2 * slB0 lam μ s) s ∧
      HasDerivAt (slA0' lam μ) (slKg lam μ s / 2 * slA0 lam μ s) s := by
  have hc : 0 < slC μ := sqrt_pos.mpr (neg_pos.mpr hμ)
  have hc2 : slC μ ^ 2 = -μ := sq_sqrt (neg_pos.mpr hμ).le
  have hden : 0 < deriv (slKg lam μ) s + slC μ := deriv_slKg_add_slC_pos_on_half hμ hroots hs
  have hv_pos : 0 < slV0 lam μ s := slV0_pos hμ hroots s
  have hb_pos : 0 < slB0 lam μ s := slB0_pos hμ hroots s
  have hJ := hasDerivAt_slJ hμ hroots hs
  have hv : HasDerivAt (slV0 lam μ) (slQ lam μ s * slV0 lam μ s) s := by
    have h1 := ((hJ.neg).exp).const_mul (-cubicRoot1 lam μ / slC μ)
    change HasDerivAt (fun t ↦ -cubicRoot1 lam μ / slC μ * exp (-slJ lam μ t)) _ s
    convert h1 using 1
    simp only [Pi.neg_apply, slV0]; ring
  have hb : HasDerivAt (slB0 lam μ) (slB0' lam μ s) s := by
    refine (hv.sqrt hv_pos.ne').congr_deriv ?_
    have hrt : √(slV0 lam μ s) ≠ 0 := (sqrt_pos.mpr hv_pos).ne'
    have hsq : √(slV0 lam μ s) ^ 2 = slV0 lam μ s := sq_sqrt hv_pos.le
    simp only [slB0', slB0]
    field_simp [hrt]; linear_combination -slQ lam μ s * hsq
  have hkg_d : HasDerivAt (slKg lam μ) (deriv (slKg lam μ) s) s :=
    ((slKg_contDiff hroots).differentiable (by simp) s).hasDerivAt
  have hdkg_d : HasDerivAt (deriv (slKg lam μ)) (deriv (deriv (slKg lam μ)) s) s :=
    (((contDiff_infty_iff_deriv.mp (slKg_contDiff hroots)).2).differentiable (by simp) s).hasDerivAt
  have hode2 := (satisfiesSolitonCurvatureODE_iff.mp (slKg_ode hroots)).2.1 s
  have hode1 := (satisfiesSolitonCurvatureODE_iff.mp (slKg_ode hroots)).2.2 s
  have ha : HasDerivAt (slA0 lam μ) (slA0' lam μ s) s := by
    have h1 := (hkg_d.neg).div (hb.const_mul (slC μ)) (mul_ne_zero hc.ne' hb_pos.ne')
    change HasDerivAt (fun t ↦ -slKg lam μ t / (slC μ * slB0 lam μ t)) _ s
    convert h1 using 1
    have hkq := slKg_mul_slQ hμ hroots hden.ne'
    simp only [Pi.neg_apply, slA0', slB0']
    field_simp [hc.ne', hb_pos.ne']
    linear_combination -hkq
  have hq : HasDerivAt (slQ lam μ)
      ((2 * slKg lam μ s * deriv (slKg lam μ) s * (deriv (slKg lam μ) s + slC μ) -
        (slKg lam μ s ^ 2 - lam) * deriv (deriv (slKg lam μ)) s) /
        (deriv (slKg lam μ) s + slC μ) ^ 2) s := by
    have hnum : HasDerivAt (fun t ↦ slKg lam μ t ^ 2 - lam)
        (2 * slKg lam μ s * deriv (slKg lam μ) s) s := by
      convert (hkg_d.pow 2).sub_const lam using 1; ring
    exact hnum.div (hdkg_d.add_const (slC μ)) hden.ne'
  have hq_ric : (2 * slKg lam μ s * deriv (slKg lam μ) s * (deriv (slKg lam μ) s + slC μ) -
        (slKg lam μ s ^ 2 - lam) * deriv (deriv (slKg lam μ)) s) /
        (deriv (slKg lam μ) s + slC μ) ^ 2 / 2 + slQ lam μ s ^ 2 / 4 = slKg lam μ s / 2 := by
    simp only [slQ]
    field_simp [hden.ne']
    linear_combination
      -(4 * (slKg lam μ s ^ 2 - lam)) * hode2 +
        (4 * slKg lam μ s) * hode1 - (4 * slKg lam μ s) * hc2
  have hb' : HasDerivAt (slB0' lam μ) (slKg lam μ s / 2 * slB0 lam μ s) s := by
    have h1 := (hq.div_const 2).mul hb
    change HasDerivAt (fun t ↦ slQ lam μ t / 2 * slB0 lam μ t) _ s
    convert h1 using 1
    rw [slB0']
    calc slKg lam μ s / 2 * slB0 lam μ s
        = ((2 * slKg lam μ s * deriv (slKg lam μ) s * (deriv (slKg lam μ) s + slC μ) -
            (slKg lam μ s ^ 2 - lam) * deriv (deriv (slKg lam μ)) s) /
            (deriv (slKg lam μ) s + slC μ) ^ 2 / 2 + slQ lam μ s ^ 2 / 4) * slB0 lam μ s := by
          rw [hq_ric]
      _ = _ := by ring
  have ha' : HasDerivAt (slA0' lam μ) (slKg lam μ s / 2 * slA0 lam μ s) s := by
    have h1 := ((hdkg_d.add_const (slC μ)).neg).div (hb.const_mul (2 * slC μ))
      (mul_ne_zero (mul_ne_zero two_ne_zero hc.ne') hb_pos.ne')
    change HasDerivAt (fun t ↦ -(deriv (slKg lam μ) t + slC μ) / (2 * slC μ * slB0 lam μ t)) _ s
    convert h1 using 1
    simp only [Pi.neg_apply, slA0, slB0', slQ]
    field_simp [hc.ne', hb_pos.ne', hden.ne']
    linear_combination 2 * hode2
  exact ⟨hb, ha, hb', ha'⟩

private lemma slA0_slB0_values_zero {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) :
    slB0 lam μ 0 ^ 2 = -cubicRoot1 lam μ / slC μ ∧
      slA0 lam μ 0 = slB0 lam μ 0 ∧
      slA0' lam μ 0 = -1 / (2 * slB0 lam μ 0) ∧
      slB0' lam μ 0 = 1 / (2 * slB0 lam μ 0) := by
  have hc : 0 < slC μ := sqrt_pos.mpr (neg_pos.mpr hμ)
  have hc2 : slC μ ^ 2 = -μ := sq_sqrt (neg_pos.mpr hμ).le
  have hx1 : cubicRoot1 lam μ < 0 := cubicRoot1_neg hroots
  have h12 := cubicRoot1_lt_cubicRoot2 hroots
  have h23 := cubicRoot2_lt_cubicRoot3 hroots
  have hJ0 : slJ lam μ 0 = 0 := intervalIntegral.integral_same
  have hv0 : slV0 lam μ 0 = -cubicRoot1 lam μ / slC μ := by
    simp [slV0, hJ0]
  have hb0_sq : slB0 lam μ 0 ^ 2 = -cubicRoot1 lam μ / slC μ := by
    rw [slB0, sq_sqrt (slV0_pos hμ hroots 0).le, hv0]
  have hb0_pos : 0 < slB0 lam μ 0 := slB0_pos hμ hroots 0
  have hkg0 : slKg lam μ 0 = cubicRoot1 lam μ := jacobiSolitonCurvature_zero _ _ _
  have hdkg0 : deriv (slKg lam μ) 0 = 0 := deriv_jacobiSolitonCurvature_zero h12 h23
  have ha0 : slA0 lam μ 0 = slB0 lam μ 0 := by
    rw [slA0, hkg0, div_eq_iff (mul_ne_zero hc.ne' hb0_pos.ne')]
    calc -cubicRoot1 lam μ = slC μ * (-cubicRoot1 lam μ / slC μ) := by field_simp [hc.ne']
      _ = slC μ * slB0 lam μ 0 ^ 2 := by rw [hb0_sq]
      _ = slB0 lam μ 0 * (slC μ * slB0 lam μ 0) := by ring
  have ha0' : slA0' lam μ 0 = -1 / (2 * slB0 lam μ 0) := by
    simp only [slA0', hdkg0, zero_add]
    field_simp [hc.ne', hb0_pos.ne']
  have hroot1 : cubicRoot1 lam μ ^ 3 - lam * cubicRoot1 lam μ - μ = 0 :=
    cubicRoot1_eq_root hroots
  have hq0 : slQ lam μ 0 = 1 / slB0 lam μ 0 ^ 2 := by
    rw [slQ, hkg0, hdkg0, zero_add, hb0_sq, one_div_div,
      div_eq_div_iff hc.ne' (neg_ne_zero.mpr hx1.ne)]
    linear_combination -hroot1 - hc2
  have hb0' : slB0' lam μ 0 = 1 / (2 * slB0 lam μ 0) := by
    simp only [slB0', hq0]
    field_simp [hb0_pos.ne']
  exact ⟨hb0_sq, ha0, ha0', hb0'⟩

private lemma slA0_slB0_values_half {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) :
    slA0 lam μ (slT lam μ / 2) < 0 ∧
      slA0' lam μ (slT lam μ / 2) = -1 / (2 * slB0 lam μ (slT lam μ / 2)) ∧
      slB0' lam μ (slT lam μ / 2) = 1 / (2 * slA0 lam μ (slT lam μ / 2)) := by
  have hc : 0 < slC μ := sqrt_pos.mpr (neg_pos.mpr hμ)
  have hc2 : slC μ ^ 2 = -μ := sq_sqrt (neg_pos.mpr hμ).le
  have hx2 : 0 < cubicRoot2 lam μ := cubicRoot2_pos_of_mu_neg hroots hμ
  have h12 := cubicRoot1_lt_cubicRoot2 hroots
  have h23 := cubicRoot2_lt_cubicRoot3 hroots
  have hb_pos : 0 < slB0 lam μ (slT lam μ / 2) := slB0_pos hμ hroots _
  have hkg : slKg lam μ (slT lam μ / 2) = cubicRoot2 lam μ :=
    jacobiSolitonCurvature_half_period h12 h23
  have hdkg : deriv (slKg lam μ) (slT lam μ / 2) = 0 :=
    deriv_jacobiSolitonCurvature_half_period h12 h23
  have ha_neg : slA0 lam μ (slT lam μ / 2) < 0 := by
    simp only [slA0, hkg]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hx2) (mul_pos hc hb_pos)
  have ha' : slA0' lam μ (slT lam μ / 2) = -1 / (2 * slB0 lam μ (slT lam μ / 2)) := by
    simp only [slA0', hdkg, zero_add]
    field_simp [hc.ne', hb_pos.ne']
  have hroot2 : cubicRoot2 lam μ ^ 3 - lam * cubicRoot2 lam μ - μ = 0 :=
    cubicRoot2_eq_root hroots
  have hq2 : (cubicRoot2 lam μ ^ 2 - lam) / slC μ = -slC μ / cubicRoot2 lam μ := by
    rw [div_eq_div_iff hc.ne' hx2.ne']
    linear_combination hroot2 + hc2
  have hb' : slB0' lam μ (slT lam μ / 2) = 1 / (2 * slA0 lam μ (slT lam μ / 2)) := by
    rw [slB0', slQ, slA0, hkg, hdkg, zero_add, hq2]
    field_simp [hc.ne', hb_pos.ne', hx2.ne']
  exact ⟨ha_neg, ha', hb'⟩

/-- Sturm comparison on `[0, T / 2]`: `a₀(T / 2) + b₀(T / 2) < 0`, yielding strict positivity of
the hyperbolic boost parameter `ω = 2 log(-a₀(T / 2) / b₀(T / 2)) > 0`. -/
private lemma slA0_add_slB0_half_neg {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) :
    slA0 lam μ (slT lam μ / 2) + slB0 lam μ (slT lam μ / 2) < 0 := by
  have h12 := cubicRoot1_lt_cubicRoot2 hroots
  have h23 := cubicRoot2_lt_cubicRoot3 hroots
  have hx1 : cubicRoot1 lam μ < 0 := cubicRoot1_neg hroots
  have hx2 : 0 < cubicRoot2 lam μ := cubicRoot2_pos_of_mu_neg hroots hμ
  have hsum : cubicRoot1 lam μ + cubicRoot2 lam μ + cubicRoot3 lam μ = 0 := cubicRoot_sum
  have hT2 : 0 < slT lam μ / 2 := div_pos (solitonPeriod_pos h12 h23) two_pos
  set k := √((cubicRoot2 lam μ - cubicRoot1 lam μ) / (cubicRoot3 lam μ - cubicRoot1 lam μ))
  set α := √(cubicRoot3 lam μ - cubicRoot1 lam μ) / 2
  have hk : k ^ 2 < 1 := solitonModulus_sq_lt_one h12 h23
  have hk_sq : k ^ 2 = (cubicRoot2 lam μ - cubicRoot1 lam μ) /
      (cubicRoot3 lam μ - cubicRoot1 lam μ) := sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hα_pos : 0 < α := solitonFreq_pos h12 h23
  have hα_sq : α ^ 2 = (cubicRoot3 lam μ - cubicRoot1 lam μ) / 4 := by
    simp only [α]; rw [div_pow, sq_sqrt (by linarith)]; norm_num
  have hαT2 : α * (slT lam μ / 2) = legendreK k := by
    rw [slT, solitonPeriod_apply]
    have hrt : √(cubicRoot3 lam μ - cubicRoot1 lam μ) ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
    simp only [α, k]; field_simp [hrt]; ring
  let f : ℝ → ℝ := fun s ↦ slA0 lam μ s + slB0 lam μ s
  let f' : ℝ → ℝ := fun s ↦ slA0' lam μ s + slB0' lam μ s
  let y : ℝ → ℝ := fun s ↦ jacobiCn k (α * s)
  let y' : ℝ → ℝ := fun s ↦ -α * jacobiSn k (α * s) * jacobiDn k (α * s)
  have hf_d : ∀ s ∈ Icc 0 (slT lam μ / 2), HasDerivAt f (f' s) s := fun s hs ↦ by
    obtain ⟨hb, ha, _, _⟩ := hasDerivAt_slB0_and_slA0 hμ hroots hs
    exact ha.add hb
  have hf'_d : ∀ s ∈ Icc 0 (slT lam μ / 2),
      HasDerivAt f' (slKg lam μ s / 2 * f s) s := fun s hs ↦ by
    obtain ⟨_, _, hb', ha'⟩ := hasDerivAt_slB0_and_slA0 hμ hroots hs
    convert ha'.add hb' using 1; simp only [f]; ring
  have hy_d : ∀ s, HasDerivAt y (y' s) s := fun s ↦ by
    have hl : HasDerivAt (fun t ↦ α * t) α s := by simpa using (hasDerivAt_id s).const_mul α
    have h1 : HasDerivAt (fun t ↦ jacobiCn k (α * t))
        (-jacobiSn k (α * s) * jacobiDn k (α * s) * α) s :=
      (hasDerivAt_jacobiCn hk (α * s)).comp s hl
    convert h1 using 1; dsimp only [y']; ring
  have hy'_d : ∀ s, HasDerivAt y' ((slKg lam μ s / 2 + cubicRoot2 lam μ / 4) * y s) s := fun s ↦ by
    have hl : HasDerivAt (fun t ↦ α * t) α s := by simpa using (hasDerivAt_id s).const_mul α
    have hsn : HasDerivAt (fun t ↦ jacobiSn k (α * t))
        (jacobiCn k (α * s) * jacobiDn k (α * s) * α) s :=
      (hasDerivAt_jacobiSn hk (α * s)).comp s hl
    have hdn : HasDerivAt (fun t ↦ jacobiDn k (α * t))
        (-k ^ 2 * jacobiSn k (α * s) * jacobiCn k (α * s) * α) s :=
      (hasDerivAt_jacobiDn hk (α * s)).comp s hl
    have h1 := (hsn.mul hdn).const_mul (-α)
    have hfun : y' = fun t ↦ -α * (jacobiSn k (α * t) * jacobiDn k (α * t)) := by
      funext t; simp only [y']; ring
    rw [hfun]
    convert h1 using 1
    have hdn2 : jacobiDn k (α * s) ^ 2 = 1 - k ^ 2 * jacobiSn k (α * s) ^ 2 :=
      jacobiDn_sq hk.le (α * s)
    have h31 : cubicRoot3 lam μ - cubicRoot1 lam μ ≠ 0 := by linarith
    have hkg_eq : slKg lam μ s = cubicRoot1 lam μ +
        (cubicRoot2 lam μ - cubicRoot1 lam μ) * jacobiSn k (α * s) ^ 2 := by
      rw [slKg, jacobiSolitonCurvature_apply]
    have hcoeff : slKg lam μ s / 2 + cubicRoot2 lam μ / 4 =
        -α ^ 2 * (jacobiDn k (α * s) ^ 2 - k ^ 2 * jacobiSn k (α * s) ^ 2) := by
      rw [hkg_eq, hdn2, hα_sq, hk_sq]
      field_simp [h31]
      linear_combination 2 * hsum
    rw [hcoeff]; simp only [y]; ring
  -- Monotonicity of jacobiAm k implies y > 0 on [0, T/2), y(T/2) = 0, y'(T/2) < 0.
  have ham_mono : StrictMono (jacobiAm k) :=
    strictMono_of_deriv_pos (fun u ↦ by
      rw [(hasDerivAt_jacobiAm hk u).deriv]; exact jacobiDn_pos hk u)
  have hy_nonneg : ∀ s ∈ Icc 0 (slT lam μ / 2), 0 ≤ y s := fun s hs ↦ by
    simp only [y, jacobiCn_def]
    have h0 : 0 ≤ jacobiAm k (α * s) := by
      rw [← jacobiAm_zero k]; exact ham_mono.monotone (mul_nonneg hα_pos.le hs.1)
    have h1 : jacobiAm k (α * s) ≤ π / 2 := by
      rw [← jacobiAm_legendreK hk, ← hαT2]
      exact ham_mono.monotone (mul_le_mul_of_nonneg_left hs.2 hα_pos.le)
    exact cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h1⟩
  have hy0 : y 0 = 1 := by simp [y, jacobiCn_zero]
  have hyT2 : y (slT lam μ / 2) = 0 := by
    simp [y, hαT2, jacobiCn_def, jacobiAm_legendreK hk, cos_pi_div_two]
  have hy'T2 : y' (slT lam μ / 2) < 0 := by
    simp only [y', hαT2, jacobiSn_legendreK hk]
    have hdn : 0 < jacobiDn k (legendreK k) := jacobiDn_pos hk _
    nlinarith
  -- Step 1: f cannot remain ≥ 0 throughout [0, T / 2] (Sturm Wronskian comparison).
  have hneg_exists : ∃ s₀ ∈ Icc 0 (slT lam μ / 2), f s₀ < 0 := by
    by_contra hall
    push Not at hall
    let W : ℝ → ℝ := fun s ↦ f' s * y s - f s * y' s
    have hW_d : ∀ s ∈ Icc 0 (slT lam μ / 2),
        HasDerivAt W (-(cubicRoot2 lam μ / 4) * f s * y s) s := fun s hs ↦ by
      have h1 := ((hf'_d s hs).mul (hy_d s)).sub ((hf_d s hs).mul (hy'_d s))
      convert h1 using 1; ring
    have hW0 : W 0 = 0 := by
      obtain ⟨_, ha0, ha0', hb0'⟩ := slA0_slB0_values_zero hμ hroots
      simp only [W, f', y', ha0', hb0', mul_zero, jacobiSn_zero]; ring
    have hW_anti : AntitoneOn W (Icc 0 (slT lam μ / 2)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun s hs ↦ (hW_d s hs).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact (hW_d s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hW_d s (Ioo_subset_Icc_self hs)).deriv]
        have hf_nn := hall s (Ioo_subset_Icc_self hs)
        have hy_nn := hy_nonneg s (Ioo_subset_Icc_self hs)
        have hnn : 0 ≤ (cubicRoot2 lam μ / 4) * f s * y s := by positivity
        linarith
    have hf0_pos : 0 < f 0 := by
      obtain ⟨_, ha0, _, _⟩ := slA0_slB0_values_zero hμ hroots
      simp only [f, ha0]; linarith [slB0_pos hμ hroots 0]
    have hW'0 : HasDerivAt W (-(cubicRoot2 lam μ / 4) * f 0 * 1) 0 := by
      simpa [hy0] using hW_d 0 ⟨le_rfl, hT2.le⟩
    have hW_lt : ∃ t ∈ Ioo 0 (slT lam μ / 2), W t < 0 := by
      rcases (((tendsto_order.mp hW'0.tendsto_slope_zero_right).2 0 (by nlinarith)).and
        (Ioo_mem_nhdsGT hT2)).exists with ⟨t, ht_sl, ht_ioo⟩
      simp only [zero_add, hW0, sub_zero, smul_eq_mul] at ht_sl
      exact ⟨t, ht_ioo, by nlinarith [inv_pos.mpr ht_ioo.1]⟩
    rcases hW_lt with ⟨t, ht, hWt⟩
    have hWT2_neg : W (slT lam μ / 2) < 0 :=
      lt_of_le_of_lt (hW_anti ⟨ht.1.le, ht.2.le⟩ ⟨hT2.le, le_rfl⟩ ht.2.le) hWt
    have hWT2_nn : 0 ≤ W (slT lam μ / 2) := by
      have hfT2 := hall (slT lam μ / 2) ⟨hT2.le, le_rfl⟩
      simp only [W, hyT2, mul_zero, zero_sub]; nlinarith
    linarith
  -- Step 2: Locate the unique zero s₁ ∈ (0, T / 2) of slKg.
  have hkg0 : slKg lam μ 0 = cubicRoot1 lam μ := jacobiSolitonCurvature_zero _ _ _
  have hkgT2 : slKg lam μ (slT lam μ / 2) = cubicRoot2 lam μ :=
    jacobiSolitonCurvature_half_period h12 h23
  have hzero : (0 : ℝ) ∈ slKg lam μ '' Icc 0 (slT lam μ / 2) :=
    intermediate_value_Icc hT2.le (slKg_contDiff hroots).continuous.continuousOn
      ⟨by linarith, by linarith⟩
  rcases hzero with ⟨s₁, hs₁_mem, hs₁_eq⟩
  have hmono_kg := strictMonoOn_jacobiSolitonCurvature h12 h23
  have hf_pos_left : ∀ s ∈ Icc 0 s₁, 0 < f s := fun s hs ↦ by
    have hkg_le : slKg lam μ s ≤ 0 := by
      rw [← hs₁_eq]; exact hmono_kg.monotoneOn ⟨hs.1, le_trans hs.2 hs₁_mem.2⟩ hs₁_mem hs.2
    have hb : 0 < slB0 lam μ s := slB0_pos hμ hroots s
    have ha : 0 ≤ slA0 lam μ s :=
      div_nonneg (neg_nonneg.mpr hkg_le) (mul_pos (sqrt_pos.mpr (neg_pos.mpr hμ)) hb).le
    simp only [f]; linarith
  -- Step 3: On [s₁, T / 2], slKg > 0 on (s₁, T / 2), so f attains its minimum on [s₁, T / 2] at
  -- T/2.
  rcases hneg_exists with ⟨s₀, hs₀_mem, hs₀_neg⟩
  have hs₀_in : s₀ ∈ Icc s₁ (slT lam μ / 2) := ⟨by
    by_contra hlt; push Not at hlt; linarith [hf_pos_left s₀ ⟨hs₀_mem.1, hlt.le⟩], hs₀_mem.2⟩
  obtain ⟨m, hm_mem, hm_min⟩ := isCompact_Icc.exists_isMinOn ⟨s₀, hs₀_in⟩
    (fun s hs ↦ (hf_d s ⟨le_trans hs₁_mem.1 hs.1, hs.2⟩).continuousAt.continuousWithinAt)
  have hfm_neg : f m < 0 := lt_of_le_of_lt (hm_min hs₀_in) hs₀_neg
  have hm_eq_T2 : m = slT lam μ / 2 := by
    by_contra hm_ne
    have hm_ne_s₁ : m ≠ s₁ := fun heq ↦ by subst heq; linarith [hf_pos_left m ⟨hs₁_mem.1, le_rfl⟩]
    have hm_ioo : m ∈ Ioo s₁ (slT lam μ / 2) :=
      ⟨lt_of_le_of_ne hm_mem.1 (Ne.symm hm_ne_s₁), lt_of_le_of_ne hm_mem.2 hm_ne⟩
    have hm_half : m ∈ Icc 0 (slT lam μ / 2) := ⟨le_trans hs₁_mem.1 hm_mem.1, hm_mem.2⟩
    have hf'm : f' m = 0 := by
      rw [← (hf_d m hm_half).deriv]
      exact (hm_min.isLocalMin (Icc_mem_nhds hm_ioo.1 hm_ioo.2)).deriv_eq_zero
    have hkg_m : 0 < slKg lam μ m := by
      rw [← hs₁_eq]; exact hmono_kg hs₁_mem hm_half hm_ioo.1
    have hev2 := (tendsto_order.mp (hf'_d m hm_half).tendsto_slope_zero_right).2 0 (by nlinarith)
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev2
    rcases hev2 with ⟨δ₁, hδ₁, hB⟩
    set δ := min (δ₁ / 2) (slT lam μ / 2 - m)
    have hδ : 0 < δ := lt_min (half_pos hδ₁) (sub_pos.mpr hm_ioo.2)
    have hmδ : m + δ ≤ slT lam μ / 2 := by linarith [min_le_right (δ₁ / 2) (slT lam μ / 2 - m)]
    have hf'_neg : ∀ t ∈ Ioo m (m + δ), f' t < 0 := fun t ht ↦ by
      have htm : t - m ∈ Metric.ball (0 : ℝ) δ₁ ∩ Ioi 0 :=
        ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr ht.1)]
            linarith [ht.2, min_le_left (δ₁ / 2) (slT lam μ / 2 - m)], sub_pos.mpr ht.1⟩
      have hsl : (t - m)⁻¹ • (f' (m + (t - m)) - f' m) < 0 := hB htm
      simp only [add_sub_cancel, hf'm, sub_zero, smul_eq_mul] at hsl
      nlinarith [inv_pos.mpr (sub_pos.mpr ht.1)]
    have hf_strict : StrictAntiOn f (Icc m (m + δ)) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht ↦ (hf_d t ⟨le_trans hm_half.1 ht.1,
        le_trans ht.2 hmδ⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hf_d t ⟨le_trans hm_half.1 ht.1.le, le_trans ht.2.le hmδ⟩).deriv]; exact hf'_neg t ht)
    have hle : f m ≤ f (m + δ) := hm_min ⟨by linarith [hm_mem.1], hmδ⟩
    linarith [hf_strict ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)]
  simpa [f, hm_eq_T2] using hfm_neg

/-! ### 3. Explicit global `C^∞` `μ < 0` space-like soliton (`spacelikeSoliton_exists_global`) -/

/-- Hyperbolic boost parameter `w` over one fundamental curvature period `T` of the canonical
`μ < 0` space-like soliton:
`w = 2 (log(x₂ / (-x₁)) + ∫₀^{T/2} (λ - k_g(t)²) / (k_g'(t) + √(-μ)) dt)`. -/
noncomputable def spacelikeSolitonBoost (lam μ : ℝ) : ℝ :=
  2 * (log (cubicRoot2 lam μ / (-cubicRoot1 lam μ)) +
    ∫ t in (0 : ℝ)..(solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ)
        (cubicRoot3 lam μ) / 2),
      (lam - jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
          (cubicRoot3 lam μ) t ^ 2) /
        (deriv (jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
          (cubicRoot3 lam μ)) t + √(-μ)))

theorem spacelikeSolitonBoost_def (lam μ : ℝ) :
    spacelikeSolitonBoost lam μ = 2 * (log (cubicRoot2 lam μ / (-cubicRoot1 lam μ)) +
      ∫ t in (0 : ℝ)..(solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ)
          (cubicRoot3 lam μ) / 2),
        (lam - jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
            (cubicRoot3 lam μ) t ^ 2) /
          (deriv (jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
            (cubicRoot3 lam μ)) t + √(-μ))) := by rfl

@[simp, grind =] theorem spacelikeSolitonBoost_apply (lam μ : ℝ) :
    spacelikeSolitonBoost lam μ = 2 * (log (cubicRoot2 lam μ / (-cubicRoot1 lam μ)) +
      ∫ t in (0 : ℝ)..(solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ)
          (cubicRoot3 lam μ) / 2),
        (lam - jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
            (cubicRoot3 lam μ) t ^ 2) /
          (deriv (jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
            (cubicRoot3 lam μ)) t + √(-μ))) := by rfl

/-- Half-period positive spinor weight
`V₀(s) = (-x₁ / √(-μ)) exp(-∫₀ˢ (λ - k_g(t)²) / (k_g'(t) + √(-μ)) dt)` for `μ < 0`. -/
noncomputable def spacelikeSolitonWeight (lam μ s : ℝ) : ℝ :=
  (-cubicRoot1 lam μ / √(-μ)) * exp (-(∫ t in (0 : ℝ)..s,
    (lam - jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
        (cubicRoot3 lam μ) t ^ 2) /
      (deriv (jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
        (cubicRoot3 lam μ)) t + √(-μ))))

theorem spacelikeSolitonWeight_def (lam μ : ℝ) :
    spacelikeSolitonWeight lam μ = fun s ↦ (-cubicRoot1 lam μ / √(-μ)) * exp (-(∫ t in (0 : ℝ)..s,
      (lam - jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
          (cubicRoot3 lam μ) t ^ 2) /
        (deriv (jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
          (cubicRoot3 lam μ)) t + √(-μ)))) := by rfl

@[simp, grind =] theorem spacelikeSolitonWeight_apply (lam μ s : ℝ) :
    spacelikeSolitonWeight lam μ s = (-cubicRoot1 lam μ / √(-μ)) * exp (-(∫ t in (0 : ℝ)..s,
      (lam - jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
          (cubicRoot3 lam μ) t ^ 2) /
        (deriv (jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ)
          (cubicRoot3 lam μ)) t + √(-μ)))) := by rfl

/-- Globally smooth, strictly positive radial profile `ψ(s)` of the canonical `μ < 0` space-like
soliton with `ψ(0) = -x₁ / √(-μ)`, `ψ'(0) = 0`, `θ(0) = π / 2`, constructed by Floquet-boost
extension of the half-period spinor pair `(a₀, b₀)` across `ℝ`. -/
noncomputable def spacelikeSolitonPsi (lam μ s : ℝ) : ℝ :=
  let T := solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ)
  let n : ℤ := ⌊(s + T / 2) / T⌋
  let t := s - (n : ℝ) * T
  let w := spacelikeSolitonBoost lam μ
  let kg := jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ)
  if 0 ≤ t then
    (exp ((n : ℝ) * w) * (kg t ^ 2 / (-μ * spacelikeSolitonWeight lam μ t)) +
      exp (-((n : ℝ) * w)) * spacelikeSolitonWeight lam μ t) / 2
  else
    (exp ((n : ℝ) * w) * spacelikeSolitonWeight lam μ (-t) +
      exp (-((n : ℝ) * w)) * (kg (-t) ^ 2 / (-μ * spacelikeSolitonWeight lam μ (-t)))) / 2

theorem spacelikeSolitonPsi_def (lam μ : ℝ) :
    spacelikeSolitonPsi lam μ = fun s ↦
      let T := solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ)
      let n : ℤ := ⌊(s + T / 2) / T⌋; let t := s - (n : ℝ) * T
      let w := spacelikeSolitonBoost lam μ
      let kg := jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ)
      if 0 ≤ t then (exp ((n : ℝ) * w) * (kg t ^ 2 / (-μ * spacelikeSolitonWeight lam μ t)) +
          exp (-((n : ℝ) * w)) * spacelikeSolitonWeight lam μ t) / 2
      else (exp ((n : ℝ) * w) * spacelikeSolitonWeight lam μ (-t) +
          exp (-((n : ℝ) * w)) * (kg (-t) ^ 2 / (-μ * spacelikeSolitonWeight lam μ (-t)))) / 2 :=
  by rfl

@[simp, grind =] theorem spacelikeSolitonPsi_apply (lam μ s : ℝ) :
    spacelikeSolitonPsi lam μ s =
      let T := solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ)
      let n : ℤ := ⌊(s + T / 2) / T⌋; let t := s - (n : ℝ) * T
      let w := spacelikeSolitonBoost lam μ
      let kg := jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ)
      if 0 ≤ t then (exp ((n : ℝ) * w) * (kg t ^ 2 / (-μ * spacelikeSolitonWeight lam μ t)) +
          exp (-((n : ℝ) * w)) * spacelikeSolitonWeight lam μ t) / 2
      else (exp ((n : ℝ) * w) * spacelikeSolitonWeight lam μ (-t) +
          exp (-((n : ℝ) * w)) * (kg (-t) ^ 2 / (-μ * spacelikeSolitonWeight lam μ (-t)))) / 2 :=
  by rfl

/-- Polar angle lift `θ(s) = π / 2 + ∫₀ˢ (ψ(t))⁻¹ dt` of the canonical `μ < 0` space-like
soliton. -/
noncomputable def spacelikeSolitonTheta (lam μ s : ℝ) : ℝ :=
  π / 2 + ∫ t in (0 : ℝ)..s, (spacelikeSolitonPsi lam μ t)⁻¹

theorem spacelikeSolitonTheta_def (lam μ : ℝ) :
    spacelikeSolitonTheta lam μ =
      fun s ↦ π / 2 + ∫ t in (0 : ℝ)..s, (spacelikeSolitonPsi lam μ t)⁻¹ := by rfl

@[simp, grind =] theorem spacelikeSolitonTheta_apply (lam μ s : ℝ) :
    spacelikeSolitonTheta lam μ s =
      π / 2 + ∫ t in (0 : ℝ)..s, (spacelikeSolitonPsi lam μ t)⁻¹ := by rfl

/-- Explicit global smooth curve `r(s) = lightConePolar (ψ(s)) (θ(s))` on `LC*` of the canonical
`μ < 0` space-like soliton. -/
noncomputable def spacelikeSolitonCurve (lam μ s : ℝ) : Fin 3 → ℝ :=
  lightConePolar (spacelikeSolitonPsi lam μ s) (spacelikeSolitonTheta lam μ s)

theorem spacelikeSolitonCurve_def (lam μ : ℝ) :
    spacelikeSolitonCurve lam μ =
      fun s ↦ lightConePolar (spacelikeSolitonPsi lam μ s) (spacelikeSolitonTheta lam μ s) := by rfl

@[simp, grind =] theorem spacelikeSolitonCurve_apply (lam μ s : ℝ) (i : Fin 3) :
    spacelikeSolitonCurve lam μ s i =
      lightConePolar (spacelikeSolitonPsi lam μ s) (spacelikeSolitonTheta lam μ s) i := by rfl

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

private lemma spacelikeSolitonBoost_eq_log_ratio {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) :
    spacelikeSolitonBoost lam μ =
      2 * log (-slA0 lam μ (slT lam μ / 2) / slB0 lam μ (slT lam μ / 2)) := by
  have hx1 : cubicRoot1 lam μ < 0 := cubicRoot1_neg hroots
  have hx2 : 0 < cubicRoot2 lam μ := cubicRoot2_pos_of_mu_neg hroots hμ
  have hc : 0 < slC μ := sqrt_pos.mpr (neg_pos.mpr hμ)
  have hkg : slKg lam μ (slT lam μ / 2) = cubicRoot2 lam μ :=
    jacobiSolitonCurvature_half_period (cubicRoot1_lt_cubicRoot2 hroots)
      (cubicRoot2_lt_cubicRoot3 hroots)
  have hratio : -slA0 lam μ (slT lam μ / 2) / slB0 lam μ (slT lam μ / 2) =
      (cubicRoot2 lam μ / (-cubicRoot1 lam μ)) * exp (slJ lam μ (slT lam μ / 2)) := by
    have hsq : slB0 lam μ (slT lam μ / 2) ^ 2 = slV0 lam μ (slT lam μ / 2) :=
      sq_sqrt (slV0_pos hμ hroots _).le
    have h1 : -slA0 lam μ (slT lam μ / 2) / slB0 lam μ (slT lam μ / 2) =
        cubicRoot2 lam μ / (slC μ * slV0 lam μ (slT lam μ / 2)) := by
      simp only [slA0, hkg]; rw [← hsq]; field_simp [hc.ne', (slB0_pos hμ hroots _).ne']
    rw [h1, slV0, exp_neg]
    field_simp [hc.ne', neg_ne_zero.mpr hx1.ne, (exp_pos _).ne']
  rw [hratio, log_mul (div_pos hx2 (neg_pos.mpr hx1)).ne' (exp_pos _).ne', log_exp]; rfl

/-- Strict positivity `spacelikeSolitonBoost lam μ > 0` for every `μ < 0` and
`HasThreeRealCubicRoots lam μ`. -/
theorem spacelikeSolitonBoost_pos {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) : 0 < spacelikeSolitonBoost lam μ := by
  rw [spacelikeSolitonBoost_eq_log_ratio hμ hroots]
  exact mul_pos two_pos (log_pos ((one_lt_div (slB0_pos hμ hroots _)).mpr
    (by linarith [slA0_add_slB0_half_neg hμ hroots])))

private noncomputable def slCell (lam μ s : ℝ) : ℤ := ⌊(s + slT lam μ / 2) / slT lam μ⌋
private noncomputable def slRem (lam μ s : ℝ) : ℝ := s - (slCell lam μ s : ℝ) * slT lam μ
private noncomputable def slA (lam μ s : ℝ) : ℝ :=
  (-1 : ℝ) ^ (slCell lam μ s) * exp ((slCell lam μ s : ℝ) * (spacelikeSolitonBoost lam μ / 2)) *
    (if 0 ≤ slRem lam μ s then slA0 lam μ (slRem lam μ s) else slB0 lam μ (-slRem lam μ s))
private noncomputable def slB (lam μ s : ℝ) : ℝ :=
  (-1 : ℝ) ^ (slCell lam μ s) * exp (-((slCell lam μ s : ℝ) * (spacelikeSolitonBoost lam μ / 2))) *
    (if 0 ≤ slRem lam μ s then slB0 lam μ (slRem lam μ s) else slA0 lam μ (-slRem lam μ s))
private noncomputable def slA' (lam μ s : ℝ) : ℝ :=
  (-1 : ℝ) ^ (slCell lam μ s) * exp ((slCell lam μ s : ℝ) * (spacelikeSolitonBoost lam μ / 2)) *
    (if 0 ≤ slRem lam μ s then slA0' lam μ (slRem lam μ s) else -slB0' lam μ (-slRem lam μ s))
private noncomputable def slB' (lam μ s : ℝ) : ℝ :=
  (-1 : ℝ) ^ (slCell lam μ s) * exp (-((slCell lam μ s : ℝ) * (spacelikeSolitonBoost lam μ / 2))) *
    (if 0 ≤ slRem lam μ s then slB0' lam μ (slRem lam μ s) else -slA0' lam μ (-slRem lam μ s))

private lemma slHalf_boost_identities {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) :
    let w := spacelikeSolitonBoost lam μ
    let h := slT lam μ / 2;
    -exp (w / 2) * slB0 lam μ h = slA0 lam μ h ∧
      -exp (-(w / 2)) * slA0 lam μ h = slB0 lam μ h ∧
      exp (w / 2) * slB0' lam μ h = slA0' lam μ h ∧
      exp (-(w / 2)) * slA0' lam μ h = slB0' lam μ h := by
  dsimp only
  have hb : 0 < slB0 lam μ (slT lam μ / 2) := slB0_pos hμ hroots _
  obtain ⟨ha_neg, ha', hb'⟩ := slA0_slB0_values_half hμ hroots
  have hratio_pos : 0 < -slA0 lam μ (slT lam μ / 2) / slB0 lam μ (slT lam μ / 2) :=
    div_pos (neg_pos.mpr ha_neg) hb
  have hexp : exp (spacelikeSolitonBoost lam μ / 2) =
      -slA0 lam μ (slT lam μ / 2) / slB0 lam μ (slT lam μ / 2) := by
    rw [show spacelikeSolitonBoost lam μ / 2 =
        log (-slA0 lam μ (slT lam μ / 2) / slB0 lam μ (slT lam μ / 2)) by
      rw [spacelikeSolitonBoost_eq_log_ratio hμ hroots]; ring, exp_log hratio_pos]
  have hexp_neg : exp (-(spacelikeSolitonBoost lam μ / 2)) =
      -slB0 lam μ (slT lam μ / 2) / slA0 lam μ (slT lam μ / 2) := by
    rw [exp_neg, hexp, inv_div, div_neg, neg_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hexp]; field_simp [hb.ne']
  · rw [hexp_neg]; field_simp [ha_neg.ne]
  · rw [hexp, ha', hb']; field_simp [hb.ne', ha_neg.ne]
  · rw [hexp_neg, ha', hb']; field_simp [hb.ne', ha_neg.ne]

private lemma slCell_eq_of_mem_Ico {lam μ s : ℝ} {n : ℤ}
    (hroots : HasThreeRealCubicRoots lam μ)
    (hs : s ∈ Ico ((n : ℝ) * slT lam μ - slT lam μ / 2) ((n : ℝ) * slT lam μ + slT lam μ / 2)) :
    slCell lam μ s = n := by
  have hT : 0 < slT lam μ :=
    solitonPeriod_pos (cubicRoot1_lt_cubicRoot2 hroots) (cubicRoot2_lt_cubicRoot3 hroots)
  rw [slCell, Int.floor_eq_iff]
  exact ⟨(le_div_iff₀ hT).mpr (by linarith [hs.1]), (div_lt_iff₀ hT).mpr (by linarith [hs.2])⟩

private lemma slAB_eq_right_half {lam μ s : ℝ} {n : ℤ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ)
    (hs : s ∈ Icc ((n : ℝ) * slT lam μ) ((n : ℝ) * slT lam μ + slT lam μ / 2)) :
    let T := slT lam μ
    let w := spacelikeSolitonBoost lam μ
    slA lam μ s = (-1 : ℝ) ^ n * exp ((n : ℝ) * (w / 2)) * slA0 lam μ (s - (n : ℝ) * T) ∧
      slB lam μ s = (-1 : ℝ) ^ n * exp (-((n : ℝ) * (w / 2))) * slB0 lam μ (s - (n : ℝ) * T) ∧
      slA' lam μ s = (-1 : ℝ) ^ n * exp ((n : ℝ) * (w / 2)) * slA0' lam μ (s - (n : ℝ) * T) ∧
      slB' lam μ s =
        (-1 : ℝ) ^ n * exp (-((n : ℝ) * (w / 2))) * slB0' lam μ (s - (n : ℝ) * T) := by
  dsimp only
  have hT : 0 < slT lam μ :=
    solitonPeriod_pos (cubicRoot1_lt_cubicRoot2 hroots) (cubicRoot2_lt_cubicRoot3 hroots)
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · have hcell : slCell lam μ ((n : ℝ) * slT lam μ + slT lam μ / 2) = n + 1 :=
      slCell_eq_of_mem_Ico hroots ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hrem : slRem lam μ ((n : ℝ) * slT lam μ + slT lam μ / 2) = -(slT lam μ / 2) := by
      rw [slRem, hcell]; push_cast; ring
    have hneg : ¬ (0 ≤ -(slT lam μ / 2)) := by linarith
    have hsub : (n : ℝ) * slT lam μ + slT lam μ / 2 - (n : ℝ) * slT lam μ = slT lam μ / 2 := by ring
    obtain ⟨h1, h2, h3, h4⟩ := slHalf_boost_identities hμ hroots
    have hpow : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by
      rw [zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring
    have hexp1 : exp (((n + 1 : ℤ) : ℝ) * (spacelikeSolitonBoost lam μ / 2)) =
        exp ((n : ℝ) * (spacelikeSolitonBoost lam μ / 2)) * exp (spacelikeSolitonBoost lam μ / 2) :=
      by rw [← exp_add]; congr 1; push_cast; ring
    have hexp2 : exp (-(((n + 1 : ℤ) : ℝ) * (spacelikeSolitonBoost lam μ / 2))) =
        exp (-((n : ℝ) * (spacelikeSolitonBoost lam μ / 2))) *
          exp (-(spacelikeSolitonBoost lam μ / 2)) := by rw [← exp_add]; congr 1; push_cast; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [slA, hcell, hrem, ite_eq_right_iff.mpr (fun h ↦ absurd h hneg), neg_neg, hsub,
        hpow, hexp1]; rw [← h1]; ring
    · simp only [slB, hcell, hrem, ite_eq_right_iff.mpr (fun h ↦ absurd h hneg), neg_neg, hsub,
        hpow, hexp2]; rw [← h2]; ring
    · simp only [slA', hcell, hrem, ite_eq_right_iff.mpr (fun h ↦ absurd h hneg), neg_neg, hsub,
        hpow, hexp1]; rw [← h3]; ring
    · simp only [slB', hcell, hrem, ite_eq_right_iff.mpr (fun h ↦ absurd h hneg), neg_neg, hsub,
        hpow, hexp2]; rw [← h4]; ring
  · have hcell : slCell lam μ s = n := slCell_eq_of_mem_Ico hroots ⟨by linarith [hs.1], hlt⟩
    have hrem : slRem lam μ s = s - (n : ℝ) * slT lam μ := by rw [slRem, hcell]
    have hnn : 0 ≤ s - (n : ℝ) * slT lam μ := by linarith [hs.1]
    exact ⟨by simp only [slA, hcell, hrem, ite_eq_left_iff.mpr (fun h ↦ absurd hnn h)],
      by simp only [slB, hcell, hrem, ite_eq_left_iff.mpr (fun h ↦ absurd hnn h)],
      by simp only [slA', hcell, hrem, ite_eq_left_iff.mpr (fun h ↦ absurd hnn h)],
      by simp only [slB', hcell, hrem, ite_eq_left_iff.mpr (fun h ↦ absurd hnn h)]⟩

private lemma slAB_eq_left_half {lam μ s : ℝ} {n : ℤ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ)
    (hs : s ∈ Icc ((n : ℝ) * slT lam μ - slT lam μ / 2) ((n : ℝ) * slT lam μ)) :
    let T := slT lam μ
    let w := spacelikeSolitonBoost lam μ
    slA lam μ s = (-1 : ℝ) ^ n * exp ((n : ℝ) * (w / 2)) * slB0 lam μ ((n : ℝ) * T - s) ∧
      slB lam μ s = (-1 : ℝ) ^ n * exp (-((n : ℝ) * (w / 2))) * slA0 lam μ ((n : ℝ) * T - s) ∧
      slA' lam μ s = (-1 : ℝ) ^ n * exp ((n : ℝ) * (w / 2)) * (-slB0' lam μ ((n : ℝ) * T - s)) ∧
      slB' lam μ s =
        (-1 : ℝ) ^ n * exp (-((n : ℝ) * (w / 2))) * (-slA0' lam μ ((n : ℝ) * T - s)) := by
  dsimp only; set T := slT lam μ; set w := spacelikeSolitonBoost lam μ
  have hT : 0 < T :=
    solitonPeriod_pos (cubicRoot1_lt_cubicRoot2 hroots) (cubicRoot2_lt_cubicRoot3 hroots)
  have hcell : slCell lam μ s = n := slCell_eq_of_mem_Ico hroots ⟨hs.1, by linarith [hs.2]⟩
  have hrem : slRem lam μ s = s - (n : ℝ) * T := by rw [slRem, hcell]
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · obtain ⟨_, ha0, ha0', hb0'⟩ := slA0_slB0_values_zero hμ hroots
    have hrem0 : slRem lam μ ((n : ℝ) * T) = 0 := by rw [hrem, sub_self]
    refine ⟨by simp only [slA, hcell, hrem0, le_refl, ↓reduceIte, sub_self, ha0]; rfl,
      by simp only [slB, hcell, hrem0, le_refl, ↓reduceIte, sub_self, ha0]; rfl,
      by simp only [slA', hcell, hrem0, le_refl, ↓reduceIte, sub_self, ha0', hb0']; ring,
      by simp only [slB', hcell, hrem0, le_refl, ↓reduceIte, sub_self, ha0', hb0']; ring⟩
  · have hneg : ¬ (0 ≤ s - (n : ℝ) * T) := by linarith
    have hsub : -(s - (n : ℝ) * T) = (n : ℝ) * T - s := by ring
    exact ⟨by simp only [slA, hcell, hrem, ite_eq_right_iff.mpr (fun h ↦ absurd h hneg), hsub]; rfl,
      by simp only [slB, hcell, hrem, ite_eq_right_iff.mpr (fun h ↦ absurd h hneg), hsub]; rfl,
      by simp only [slA', hcell, hrem, ite_eq_right_iff.mpr (fun h ↦ absurd h hneg), hsub]; rfl,
      by simp only [slB', hcell, hrem, ite_eq_right_iff.mpr (fun h ↦ absurd h hneg), hsub]; rfl⟩

private lemma hasDerivAt_of_Icc_Icc {f fL fR : ℝ → ℝ} {a s₀ b d : ℝ}
    (ha : a < s₀) (hb : s₀ < b)
    (hL : ∀ t ∈ Icc a s₀, f t = fL t) (hR : ∀ t ∈ Icc s₀ b, f t = fR t)
    (hdL : HasDerivAt fL d s₀) (hdR : HasDerivAt fR d s₀) : HasDerivAt f d s₀ :=
  ((hdL.hasDerivWithinAt.congr hL (hL s₀ ⟨ha.le, le_rfl⟩)).union
    (hdR.hasDerivWithinAt.congr hR (hR s₀ ⟨le_rfl, hb.le⟩))).hasDerivAt
    (by rw [Icc_union_Icc_eq_Icc ha.le hb.le]; exact Icc_mem_nhds ha hb)

private lemma sl_glue_deriv {lam μ : ℝ} (hroots : HasThreeRealCubicRoots lam μ)
    {f d : ℝ → ℝ} {gR gL : ℤ → ℝ → ℝ}
    (hR : ∀ (n : ℤ) (t : ℝ), t ∈ Icc ((n : ℝ) * slT lam μ) ((n : ℝ) * slT lam μ + slT lam μ / 2) →
      f t = gR n t ∧ HasDerivAt (gR n) (d t) t)
    (hL : ∀ (n : ℤ) (t : ℝ), t ∈ Icc ((n : ℝ) * slT lam μ - slT lam μ / 2) ((n : ℝ) * slT lam μ) →
      f t = gL n t ∧ HasDerivAt (gL n) (d t) t) (s : ℝ) : HasDerivAt f (d s) s := by
  set T := slT lam μ; set n := slCell lam μ s
  have hT : 0 < T :=
    solitonPeriod_pos (cubicRoot1_lt_cubicRoot2 hroots) (cubicRoot2_lt_cubicRoot3 hroots)
  have hT2 : 0 < T / 2 := half_pos hT
  have hrem_lo : -(T / 2) ≤ slRem lam μ s := by
    have hfl := (le_div_iff₀ hT).mp (Int.floor_le ((s + T / 2) / T))
    simp only [slRem, slCell]; linarith
  have hrem_hi : slRem lam μ s < T / 2 := by
    have hfl := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one ((s + T / 2) / T))
    simp only [slRem, slCell]; linarith
  rcases lt_trichotomy (slRem lam μ s) 0 with hlt0 | heq0 | hgt0
  · rcases eq_or_lt_of_le hrem_lo with hlo_eq | hlo_lt
    · have hs_eq : s = (n : ℝ) * T - T / 2 := by simp only [slRem] at hlo_eq; linarith
      exact hasDerivAt_of_Icc_Icc (a := ((n - 1 : ℤ) : ℝ) * T) (b := (n : ℝ) * T)
        (by push_cast; linarith) (by linarith)
        (fun t ht ↦ (hR (n - 1) t ⟨ht.1, by push_cast; linarith [ht.2]⟩).1)
        (fun t ht ↦ (hL n t ⟨by linarith [ht.1], ht.2⟩).1)
        (hR (n - 1) s ⟨by push_cast; linarith, by push_cast; linarith⟩).2
        (hL n s ⟨by linarith, by linarith⟩).2
    · have hs_ioo : s ∈ Ioo ((n : ℝ) * T - T / 2) ((n : ℝ) * T) :=
        ⟨by simp only [slRem] at hlo_lt; linarith, by simp only [slRem] at hlt0; linarith⟩
      exact (hL n s (Ioo_subset_Icc_self hs_ioo)).2.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hs_ioo.1 hs_ioo.2) fun t ht ↦
          (hL n t (Ioo_subset_Icc_self ht)).1)
  · have hs_eq : s = (n : ℝ) * T := by simp only [slRem] at heq0; linarith
    exact hasDerivAt_of_Icc_Icc (a := (n : ℝ) * T - T / 2) (b := (n : ℝ) * T + T / 2)
      (by linarith) (by linarith)
      (fun t ht ↦ (hL n t ⟨ht.1, by linarith [ht.2]⟩).1)
      (fun t ht ↦ (hR n t ⟨by linarith [ht.1], ht.2⟩).1)
      (hL n s ⟨by linarith, by linarith⟩).2 (hR n s ⟨by linarith, by linarith⟩).2
  · have hs_ioo : s ∈ Ioo ((n : ℝ) * T) ((n : ℝ) * T + T / 2) :=
      ⟨by simp only [slRem] at hgt0; linarith, by simp only [slRem] at hrem_hi; linarith⟩
    exact (hR n s (Ioo_subset_Icc_self hs_ioo)).2.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hs_ioo.1 hs_ioo.2) fun t ht ↦
        (hR n t (Ioo_subset_Icc_self ht)).1)

private lemma slKg_sub_int_mul {lam μ : ℝ} (hroots : HasThreeRealCubicRoots lam μ) (n : ℤ)
    (s : ℝ) : slKg lam μ (s - (n : ℝ) * slT lam μ) = slKg lam μ s := by
  have hper := (periodic_jacobiSolitonCurvature (cubicRoot1_lt_cubicRoot2 hroots)
    (cubicRoot2_lt_cubicRoot3 hroots)).int_mul (-n) s
  simpa [slKg, slT, sub_eq_add_neg, neg_mul] using hper

private lemma slKg_int_mul_sub {lam μ : ℝ} (hroots : HasThreeRealCubicRoots lam μ) (n : ℤ)
    (s : ℝ) : slKg lam μ ((n : ℝ) * slT lam μ - s) = slKg lam μ s := by
  rw [show (n : ℝ) * slT lam μ - s = -(s - (n : ℝ) * slT lam μ) by ring,
    slKg, jacobiSolitonCurvature_neg]
  exact slKg_sub_int_mul hroots n s

private lemma hasDerivAt_slAB_all {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) (s : ℝ) :
    HasDerivAt (slA lam μ) (slA' lam μ s) s ∧
      HasDerivAt (slB lam μ) (slB' lam μ s) s ∧
      HasDerivAt (slA' lam μ) (slKg lam μ s / 2 * slA lam μ s) s ∧
      HasDerivAt (slB' lam μ) (slKg lam μ s / 2 * slB lam μ s) s := by
  let T := slT lam μ
  let w := spacelikeSolitonBoost lam μ
  let cA : ℤ → ℝ := fun n ↦ (-1 : ℝ) ^ n * exp ((n : ℝ) * (w / 2))
  let cB : ℤ → ℝ := fun n ↦ (-1 : ℝ) ^ n * exp (-((n : ℝ) * (w / 2)))
  refine ⟨sl_glue_deriv hroots (d := slA' lam μ)
      (gR := fun n x ↦ cA n * slA0 lam μ (x - (n : ℝ) * T))
      (gL := fun n x ↦ cA n * slB0 lam μ ((n : ℝ) * T - x)) (fun n t ht ↦ ?_) (fun n t ht ↦ ?_) s,
    sl_glue_deriv hroots (d := slB' lam μ)
      (gR := fun n x ↦ cB n * slB0 lam μ (x - (n : ℝ) * T))
      (gL := fun n x ↦ cB n * slA0 lam μ ((n : ℝ) * T - x)) (fun n t ht ↦ ?_) (fun n t ht ↦ ?_) s,
    sl_glue_deriv hroots (d := fun t ↦ slKg lam μ t / 2 * slA lam μ t)
      (gR := fun n x ↦ cA n * slA0' lam μ (x - (n : ℝ) * T))
      (gL := fun n x ↦ cA n * (-slB0' lam μ ((n : ℝ) * T - x)))
      (fun n t ht ↦ ?_) (fun n t ht ↦ ?_) s,
    sl_glue_deriv hroots (d := fun t ↦ slKg lam μ t / 2 * slB lam μ t)
      (gR := fun n x ↦ cB n * slB0' lam μ (x - (n : ℝ) * T))
      (gL := fun n x ↦ cB n * (-slA0' lam μ ((n : ℝ) * T - x)))
      (fun n t ht ↦ ?_) (fun n t ht ↦ ?_) s⟩
  · obtain ⟨hA, _, hA', _⟩ := slAB_eq_right_half hμ hroots ht
    obtain ⟨_, ha, _, _⟩ := hasDerivAt_slB0_and_slA0 (s := t - (n : ℝ) * T) hμ hroots
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨hA, ?_⟩; rw [hA']
    have h := (ha.comp t ((hasDerivAt_id' t).sub_const ((n : ℝ) * T))).const_mul (cA n)
    exact h.congr_deriv (by dsimp only [cA, T, w]; ring)
  · obtain ⟨hA, _, hA', _⟩ := slAB_eq_left_half hμ hroots ht
    obtain ⟨hb, _, _, _⟩ := hasDerivAt_slB0_and_slA0 (s := (n : ℝ) * T - t) hμ hroots
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨hA, ?_⟩; rw [hA']
    have h := (hb.comp t ((hasDerivAt_id' t).const_sub ((n : ℝ) * T))).const_mul (cA n)
    exact h.congr_deriv (by dsimp only [cA, T, w]; ring)
  · obtain ⟨_, hB, _, hB'⟩ := slAB_eq_right_half hμ hroots ht
    obtain ⟨hb, _, _, _⟩ := hasDerivAt_slB0_and_slA0 (s := t - (n : ℝ) * T) hμ hroots
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨hB, ?_⟩; rw [hB']
    have h := (hb.comp t ((hasDerivAt_id' t).sub_const ((n : ℝ) * T))).const_mul (cB n)
    exact h.congr_deriv (by dsimp only [cB, T, w]; ring)
  · obtain ⟨_, hB, _, hB'⟩ := slAB_eq_left_half hμ hroots ht
    obtain ⟨_, ha, _, _⟩ := hasDerivAt_slB0_and_slA0 (s := (n : ℝ) * T - t) hμ hroots
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨hB, ?_⟩; rw [hB']
    have h := (ha.comp t ((hasDerivAt_id' t).const_sub ((n : ℝ) * T))).const_mul (cB n)
    exact h.congr_deriv (by dsimp only [cB, T, w]; ring)
  · obtain ⟨hA, _, hA', _⟩ := slAB_eq_right_half hμ hroots ht
    obtain ⟨_, _, _, ha'⟩ := hasDerivAt_slB0_and_slA0 (s := t - (n : ℝ) * T) hμ hroots
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨hA', ?_⟩; rw [hA]
    have h := (ha'.comp t ((hasDerivAt_id' t).sub_const ((n : ℝ) * T))).const_mul (cA n)
    exact h.congr_deriv (by dsimp only [cA, T, w]; rw [slKg_sub_int_mul hroots n t]; ring)
  · obtain ⟨hA, _, hA', _⟩ := slAB_eq_left_half hμ hroots ht
    obtain ⟨_, _, hb', _⟩ := hasDerivAt_slB0_and_slA0 (s := (n : ℝ) * T - t) hμ hroots
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨hA', ?_⟩; rw [hA]
    have h := ((hb'.comp t ((hasDerivAt_id' t).const_sub ((n : ℝ) * T))).neg).const_mul (cA n)
    exact h.congr_deriv (by dsimp only [cA, T, w]; rw [slKg_int_mul_sub hroots n t]; ring)
  · obtain ⟨_, hB, _, hB'⟩ := slAB_eq_right_half hμ hroots ht
    obtain ⟨_, _, hb', _⟩ := hasDerivAt_slB0_and_slA0 (s := t - (n : ℝ) * T) hμ hroots
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨hB', ?_⟩; rw [hB]
    have h := (hb'.comp t ((hasDerivAt_id' t).sub_const ((n : ℝ) * T))).const_mul (cB n)
    exact h.congr_deriv (by dsimp only [cB, T, w]; rw [slKg_sub_int_mul hroots n t]; ring)
  · obtain ⟨_, hB, _, hB'⟩ := slAB_eq_left_half hμ hroots ht
    obtain ⟨_, _, _, ha'⟩ := hasDerivAt_slB0_and_slA0 (s := (n : ℝ) * T - t) hμ hroots
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨hB', ?_⟩; rw [hB]
    have h := ((ha'.comp t ((hasDerivAt_id' t).const_sub ((n : ℝ) * T))).neg).const_mul (cB n)
    exact h.congr_deriv (by dsimp only [cB, T, w]; rw [slKg_int_mul_sub hroots n t]; ring)

private lemma contDiff_of_hill {f f' q : ℝ → ℝ} (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hf : ∀ s, HasDerivAt f (f' s) s) (hf' : ∀ s, HasDerivAt f' (q s * f s) s) :
    ContDiff ℝ (⊤ : ℕ∞) f := by
  rw [contDiff_infty]; intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun s ↦ (hf s).continuousAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hf s).differentiableAt, by simp, ?_⟩
    rw [show deriv f = f' from funext fun s ↦ (hf s).deriv]
    cases k with
    | zero =>
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun s ↦ (hf' s).continuousAt
    | succ m =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun s ↦ (hf' s).differentiableAt, by simp, ?_⟩
      rw [show deriv f' = fun s ↦ q s * f s from funext fun s ↦ (hf' s).deriv]
      exact (hq.of_le (by simp)).mul (ih.of_le (by exact_mod_cast Nat.le_succ m))

private lemma contDiff_slA {lam μ : ℝ} (hμ : μ < 0) (hroots : HasThreeRealCubicRoots lam μ) :
    ContDiff ℝ (⊤ : ℕ∞) (slA lam μ) :=
  contDiff_of_hill ((slKg_contDiff hroots).div_const 2)
    (fun s ↦ (hasDerivAt_slAB_all hμ hroots s).1)
    (fun s ↦ (hasDerivAt_slAB_all hμ hroots s).2.2.1)

private lemma contDiff_slB {lam μ : ℝ} (hμ : μ < 0) (hroots : HasThreeRealCubicRoots lam μ) :
    ContDiff ℝ (⊤ : ℕ∞) (slB lam μ) :=
  contDiff_of_hill ((slKg_contDiff hroots).div_const 2)
    (fun s ↦ (hasDerivAt_slAB_all hμ hroots s).2.1)
    (fun s ↦ (hasDerivAt_slAB_all hμ hroots s).2.2.2)

private lemma slA_mul_slB {lam μ : ℝ} (hμ : μ < 0) (hroots : HasThreeRealCubicRoots lam μ)
    (s : ℝ) : slA lam μ s * slB lam μ s = -slKg lam μ s / slC μ := by
  set n := slCell lam μ s
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_zpow]; norm_num
  have hexp : exp ((n : ℝ) * (spacelikeSolitonBoost lam μ / 2)) *
      exp (-((n : ℝ) * (spacelikeSolitonBoost lam μ / 2))) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  simp only [slA, slB]; split_ifs
  · calc _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
          (exp ((n : ℝ) * (spacelikeSolitonBoost lam μ / 2)) *
            exp (-((n : ℝ) * (spacelikeSolitonBoost lam μ / 2)))) *
          (slA0 lam μ (slRem lam μ s) * slB0 lam μ (slRem lam μ s)) := by ring
      _ = -slKg lam μ s / slC μ := by
          rw [hsign, hexp, one_mul, one_mul, slA0_mul_slB0 hμ hroots, slRem,
            slKg_sub_int_mul hroots]
  · calc _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
          (exp ((n : ℝ) * (spacelikeSolitonBoost lam μ / 2)) *
            exp (-((n : ℝ) * (spacelikeSolitonBoost lam μ / 2)))) *
          (slA0 lam μ (-slRem lam μ s) * slB0 lam μ (-slRem lam μ s)) := by ring
      _ = -slKg lam μ s / slC μ := by
          rw [hsign, hexp, one_mul, one_mul, slA0_mul_slB0 hμ hroots, slRem,
            show -(s - (slCell lam μ s : ℝ) * slT lam μ) =
              (slCell lam μ s : ℝ) * slT lam μ - s by ring, slKg_int_mul_sub hroots]

private lemma slAB_zero {lam μ : ℝ} (hμ : μ < 0) (hroots : HasThreeRealCubicRoots lam μ) :
    slA lam μ 0 = slB0 lam μ 0 ∧ slB lam μ 0 = slB0 lam μ 0 ∧
      slA' lam μ 0 = -1 / (2 * slB0 lam μ 0) ∧ slB' lam μ 0 = 1 / (2 * slB0 lam μ 0) := by
  have hT : 0 < slT lam μ :=
    solitonPeriod_pos (cubicRoot1_lt_cubicRoot2 hroots) (cubicRoot2_lt_cubicRoot3 hroots)
  obtain ⟨hA0, hB0, hA'0, hB'0⟩ :=
    slAB_eq_right_half (s := 0) (n := 0) hμ hroots ⟨by simp, by simp [(half_pos hT).le]⟩
  obtain ⟨_, ha0, ha0', hb0'⟩ := slA0_slB0_values_zero hμ hroots
  simp only [Int.cast_zero, zero_mul, sub_zero, zpow_zero, neg_zero, exp_zero, one_mul, ha0, ha0',
    hb0'] at hA0 hB0 hA'0 hB'0
  exact ⟨hA0, hB0, hA'0, hB'0⟩

private lemma slAB_wronskian {lam μ : ℝ} (hμ : μ < 0) (hroots : HasThreeRealCubicRoots lam μ)
    (s : ℝ) : slA lam μ s * slB' lam μ s - slA' lam μ s * slB lam μ s = 1 := by
  let W : ℝ → ℝ := fun t ↦ slA lam μ t * slB' lam μ t - slA' lam μ t * slB lam μ t
  have hWd : ∀ t, HasDerivAt W 0 t := fun t ↦ by
    obtain ⟨ha, hb, ha', hb'⟩ := hasDerivAt_slAB_all hμ hroots t
    convert (ha.mul hb').sub (ha'.mul hb) using 1; ring
  have hW0 : W 0 = 1 := by
    obtain ⟨hA0, hB0, hA'0, hB'0⟩ := slAB_zero hμ hroots
    simp only [W, hA0, hB0, hA'0, hB'0]; field_simp [(slB0_pos hμ hroots 0).ne']; ring
  rw [show slA lam μ s * slB' lam μ s - slA' lam μ s * slB lam μ s = W s from rfl,
    is_const_of_deriv_eq_zero (fun t ↦ (hWd t).differentiableAt) (fun t ↦ (hWd t).deriv) s 0, hW0]

private lemma slAB_add_period {lam μ : ℝ} (hroots : HasThreeRealCubicRoots lam μ) (s : ℝ) :
    slA lam μ (s + slT lam μ) = -exp (spacelikeSolitonBoost lam μ / 2) * slA lam μ s ∧
      slB lam μ (s + slT lam μ) = -exp (-(spacelikeSolitonBoost lam μ / 2)) * slB lam μ s := by
  have hT : 0 < slT lam μ :=
    solitonPeriod_pos (cubicRoot1_lt_cubicRoot2 hroots) (cubicRoot2_lt_cubicRoot3 hroots)
  have hcell : slCell lam μ (s + slT lam μ) = slCell lam μ s + 1 := by
    simp only [slCell]
    rw [show (s + slT lam μ + slT lam μ / 2) / slT lam μ =
      (s + slT lam μ / 2) / slT lam μ + 1 by field_simp [hT.ne']; ring, Int.floor_add_one]
  have hrem : slRem lam μ (s + slT lam μ) = slRem lam μ s := by
    simp only [slRem, hcell]; push_cast; ring
  have hpow : (-1 : ℝ) ^ (slCell lam μ s + 1) = -((-1 : ℝ) ^ (slCell lam μ s)) := by
    rw [zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring
  refine ⟨?_, ?_⟩
  · simp only [slA, hcell, hrem, hpow]
    rw [show ((slCell lam μ s + 1 : ℤ) : ℝ) * (spacelikeSolitonBoost lam μ / 2) =
      (slCell lam μ s : ℝ) * (spacelikeSolitonBoost lam μ / 2) +
        spacelikeSolitonBoost lam μ / 2 by push_cast; ring, exp_add]; ring
  · simp only [slB, hcell, hrem, hpow]
    rw [show -(((slCell lam μ s + 1 : ℤ) : ℝ) * (spacelikeSolitonBoost lam μ / 2)) =
      -((slCell lam μ s : ℝ) * (spacelikeSolitonBoost lam μ / 2)) +
        -(spacelikeSolitonBoost lam μ / 2) by push_cast; ring, exp_add]; ring

private lemma spacelikeSolitonPsi_eq_spinor {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) (s : ℝ) :
    spacelikeSolitonPsi lam μ s = (slA lam μ s ^ 2 + slB lam μ s ^ 2) / 2 := by
  set n := slCell lam μ s; set t := slRem lam μ s; set w := spacelikeSolitonBoost lam μ
  have hc2 : slC μ ^ 2 = -μ := sq_sqrt (neg_pos.mpr hμ).le
  have hsign2 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [sq, ← mul_zpow]; norm_num
  have hexp1 : exp ((n : ℝ) * (w / 2)) ^ 2 = exp ((n : ℝ) * w) := by
    rw [sq, ← exp_add]; congr 1; ring
  have hexp2 : exp (-((n : ℝ) * (w / 2))) ^ 2 = exp (-((n : ℝ) * w)) := by
    rw [sq, ← exp_add]; congr 1; ring
  have hA0_sq : ∀ u, slA0 lam μ u ^ 2 = slKg lam μ u ^ 2 / (-μ * slV0 lam μ u) := fun u ↦ by
    rw [slA0, div_pow, neg_sq, mul_pow, hc2, slB0, sq_sqrt (slV0_pos hμ hroots u).le]
  have hB0_sq : ∀ u, slB0 lam μ u ^ 2 = slV0 lam μ u := fun u ↦ sq_sqrt (slV0_pos hμ hroots u).le
  have hW_eq : ∀ u, spacelikeSolitonWeight lam μ u = slV0 lam μ u := fun _ ↦ rfl
  simp only [spacelikeSolitonPsi_apply, slA, slB, hW_eq]; change (if 0 ≤ t then _ else _) = _
  split_ifs
  · rw [mul_pow, mul_pow, hsign2, hexp1, one_mul, mul_pow, mul_pow, hsign2, hexp2, one_mul,
      hA0_sq t, hB0_sq t]; rfl
  · rw [mul_pow, mul_pow, hsign2, hexp1, one_mul, mul_pow, mul_pow, hsign2, hexp2, one_mul,
      hB0_sq (-t), hA0_sq (-t)]; rfl

/-- Strict positivity `0 < spacelikeSolitonPsi lam μ s` for all `s ∈ ℝ`. -/
theorem spacelikeSolitonPsi_pos {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) (s : ℝ) : 0 < spacelikeSolitonPsi lam μ s := by
  rw [spacelikeSolitonPsi_eq_spinor hμ hroots s]; have hw := slAB_wronskian hμ hroots s
  by_contra hle; push Not at hle
  have hA0 : slA lam μ s = 0 := by nlinarith [sq_nonneg (slA lam μ s), sq_nonneg (slB lam μ s)]
  have hB0 : slB lam μ s = 0 := by nlinarith [sq_nonneg (slA lam μ s), sq_nonneg (slB lam μ s)]
  rw [hA0, hB0] at hw; norm_num at hw

/-- Smoothness (`C^∞`) of `spacelikeSolitonPsi lam μ` on `ℝ`. -/
theorem contDiff_spacelikeSolitonPsi {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) :
    ContDiff ℝ (⊤ : ℕ∞) (spacelikeSolitonPsi lam μ) := by
  rw [show spacelikeSolitonPsi lam μ = fun s ↦ (slA lam μ s ^ 2 + slB lam μ s ^ 2) / 2 from
    funext (spacelikeSolitonPsi_eq_spinor hμ hroots)]
  exact (((contDiff_slA hμ hroots).pow 2).add ((contDiff_slB hμ hroots).pow 2)).div_const 2

private lemma hasDerivAt_spacelikeSolitonPsi {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) (s : ℝ) :
    HasDerivAt (spacelikeSolitonPsi lam μ)
      (slA lam μ s * slA' lam μ s + slB lam μ s * slB' lam μ s) s := by
  rw [show spacelikeSolitonPsi lam μ = fun t ↦ (slA lam μ t ^ 2 + slB lam μ t ^ 2) / 2 from
    funext (spacelikeSolitonPsi_eq_spinor hμ hroots)]
  obtain ⟨ha, hb, _, _⟩ := hasDerivAt_slAB_all hμ hroots s
  convert (((ha.pow 2).add (hb.pow 2)).div_const 2) using 1; ring

/-- Initial radial value `spacelikeSolitonPsi lam μ 0 = -cubicRoot1 lam μ / √(-μ)`. -/
theorem spacelikeSolitonPsi_zero {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) :
    spacelikeSolitonPsi lam μ 0 = -cubicRoot1 lam μ / √(-μ) := by
  rw [spacelikeSolitonPsi_eq_spinor hμ hroots 0]
  obtain ⟨hA0, hB0, _, _⟩ := slAB_zero hμ hroots
  obtain ⟨hb0_sq, _, _, _⟩ := slA0_slB0_values_zero hμ hroots
  simp only [slC] at hb0_sq; rw [hA0, hB0]; linarith

/-- Initial radial derivative `deriv (spacelikeSolitonPsi lam μ) 0 = 0`. -/
theorem deriv_spacelikeSolitonPsi_zero {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) : deriv (spacelikeSolitonPsi lam μ) 0 = 0 := by
  rw [(hasDerivAt_spacelikeSolitonPsi hμ hroots 0).deriv]
  obtain ⟨hA0, hB0, hA'0, hB'0⟩ := slAB_zero hμ hroots
  rw [hA0, hB0, hA'0, hB'0]; ring

/-- Derivative of `spacelikeSolitonTheta lam μ`: `θ'(s) = (ψ(s))⁻¹`. -/
theorem hasDerivAt_spacelikeSolitonTheta {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) (s : ℝ) :
    HasDerivAt (spacelikeSolitonTheta lam μ) ((spacelikeSolitonPsi lam μ s)⁻¹) s := by
  have hcont : Continuous (fun t ↦ (spacelikeSolitonPsi lam μ t)⁻¹) :=
    (contDiff_spacelikeSolitonPsi hμ hroots).continuous.inv₀
      fun t ↦ (spacelikeSolitonPsi_pos hμ hroots t).ne'
  have hint := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 s)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  convert hint.const_add (π / 2) using 1; ext t; exact spacelikeSolitonTheta_apply lam μ t

/-- Smoothness (`C^∞`) of `spacelikeSolitonTheta lam μ` on `ℝ`. -/
theorem contDiff_spacelikeSolitonTheta {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) :
    ContDiff ℝ (⊤ : ℕ∞) (spacelikeSolitonTheta lam μ) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_spacelikeSolitonTheta hμ hroots s).differentiableAt, ?_⟩
  rw [show deriv (spacelikeSolitonTheta lam μ) = fun s ↦ (spacelikeSolitonPsi lam μ s)⁻¹ from
    funext fun s ↦ (hasDerivAt_spacelikeSolitonTheta hμ hroots s).deriv]
  exact (contDiff_spacelikeSolitonPsi hμ hroots).inv
    fun s ↦ (spacelikeSolitonPsi_pos hμ hroots s).ne'

/-- Initial polar angle `spacelikeSolitonTheta lam μ 0 = π / 2`. -/
theorem spacelikeSolitonTheta_zero (lam μ : ℝ) : spacelikeSolitonTheta lam μ 0 = π / 2 := by
  rw [spacelikeSolitonTheta_apply, intervalIntegral.integral_same, add_zero]

/-- `HasPolarLift` for the explicit global `μ < 0` space-like soliton. -/
theorem hasPolarLift_spacelikeSolitonCurve {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) :
    HasPolarLift (spacelikeSolitonCurve lam μ) (spacelikeSolitonPsi lam μ)
      (spacelikeSolitonTheta lam μ) where
  contDiff_ψ := contDiff_spacelikeSolitonPsi hμ hroots
  contDiff_θ := contDiff_spacelikeSolitonTheta hμ hroots
  ψ_pos := spacelikeSolitonPsi_pos hμ hroots
  eq_polar _ := rfl
  hasDerivAt_θ := hasDerivAt_spacelikeSolitonTheta hμ hroots

private lemma spacelikeSolitonCurve_eq_spinor {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) (s : ℝ) :
    spacelikeSolitonCurve lam μ s =
      vec3 ((slA lam μ s ^ 2 + slB lam μ s ^ 2) / 2)
        ((slA lam μ s ^ 2 - slB lam μ s ^ 2) / 2) (slA lam μ s * slB lam μ s) := by
  let ψ := spacelikeSolitonPsi lam μ; let θ := spacelikeSolitonTheta lam μ
  let u : ℝ → ℝ := fun t ↦ (slA lam μ t ^ 2 - slB lam μ t ^ 2) / (2 * ψ t)
  let v : ℝ → ℝ := fun t ↦ (slA lam μ t * slB lam μ t) / ψ t
  have hψne : ∀ t, ψ t ≠ 0 := fun t ↦ (spacelikeSolitonPsi_pos hμ hroots t).ne'
  have hu_d : ∀ t, HasDerivAt u (-(v t) / ψ t) t := fun t ↦ by
    obtain ⟨ha, hb, _, _⟩ := hasDerivAt_slAB_all hμ hroots t
    have hnum : HasDerivAt (fun x ↦ slA lam μ x ^ 2 - slB lam μ x ^ 2)
        (2 * slA lam μ t * slA' lam μ t - 2 * slB lam μ t * slB' lam μ t) t := by
      convert (ha.pow 2).sub (hb.pow 2) using 1; ring
    have hden : HasDerivAt (fun x ↦ 2 * ψ x)
        (2 * (slA lam μ t * slA' lam μ t + slB lam μ t * slB' lam μ t)) t :=
      (hasDerivAt_spacelikeSolitonPsi hμ hroots t).const_mul 2
    convert hnum.div hden (mul_ne_zero two_ne_zero (hψne t)) using 1
    have hw := slAB_wronskian hμ hroots t; simp only [v]; field_simp [hψne t]
    rw [show ψ t = (slA lam μ t ^ 2 + slB lam μ t ^ 2) / 2 from
      spacelikeSolitonPsi_eq_spinor hμ hroots t]
    linear_combination 2 * slA lam μ t * slB lam μ t * hw
  have hv_d : ∀ t, HasDerivAt v (u t / ψ t) t := fun t ↦ by
    obtain ⟨ha, hb, _, _⟩ := hasDerivAt_slAB_all hμ hroots t
    convert (ha.mul hb).div (hasDerivAt_spacelikeSolitonPsi hμ hroots t) (hψne t) using 1
    have hw := slAB_wronskian hμ hroots t
    have hne : spacelikeSolitonPsi lam μ t ≠ 0 := hψne t
    simp only [u, Pi.mul_apply, ψ]; field_simp [hne]
    rw [spacelikeSolitonPsi_eq_spinor hμ hroots t]
    linear_combination -(slA lam μ t ^ 2 - slB lam μ t ^ 2) * hw
  let E : ℝ → ℝ := fun t ↦ (u t - cos (θ t)) ^ 2 + (v t - sin (θ t)) ^ 2
  have hE_d : ∀ t, HasDerivAt E 0 t := fun t ↦ by
    have hθd := hasDerivAt_spacelikeSolitonTheta hμ hroots t
    convert (((hu_d t).sub ((hasDerivAt_cos (θ t)).comp t hθd)).pow 2).add
      (((hv_d t).sub ((hasDerivAt_sin (θ t)).comp t hθd)).pow 2) using 1
    · rfl
    · have hne := hψne t; dsimp only [Pi.sub_apply, Function.comp_apply, ψ] at hne ⊢
      field_simp; ring
  have hE0 : E 0 = 0 := by
    obtain ⟨hA0, hB0, _, _⟩ := slAB_zero hμ hroots
    have hψ0 := spacelikeSolitonPsi_eq_spinor hμ hroots 0
    rw [hA0, hB0] at hψ0
    have hψ_val : ψ 0 = slB0 lam μ 0 ^ 2 := by dsimp only [ψ]; linarith
    simp only [E, u, v, θ, spacelikeSolitonTheta_zero, cos_pi_div_two, sin_pi_div_two,
      hA0, hB0, hψ_val]
    field_simp [(slB0_pos hμ hroots 0).ne']; ring
  have hEs : E s = 0 := by
    rw [is_const_of_deriv_eq_zero (fun t ↦ (hE_d t).differentiableAt)
      (fun t ↦ (hE_d t).deriv) s 0, hE0]
  have hu_eq : u s = cos (θ s) := by
    linarith [sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v s - sin (θ s)), hEs] :
      (u s - cos (θ s)) ^ 2 = 0)]
  have hv_eq : v s = sin (θ s) := by
    linarith [sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u s - cos (θ s)), hEs] :
      (v s - sin (θ s)) ^ 2 = 0)]
  ext i; rcases fin3_cases i with rfl | rfl | rfl
  · simp only [spacelikeSolitonCurve_apply, lightConePolar_zero, vec3_zero]
    exact spacelikeSolitonPsi_eq_spinor hμ hroots s
  · simp only [spacelikeSolitonCurve_apply, lightConePolar_one, vec3_one]
    have h := congrArg (· * ψ s) hu_eq; simp only [u] at h
    have hne := hψne s; field_simp [hne] at h ⊢; linarith
  · simp only [spacelikeSolitonCurve_apply, lightConePolar_two, vec3_two]
    have h := congrArg (· * ψ s) hv_eq
    simp only [v, div_mul_cancel₀ _ (hψne s)] at h; dsimp only [ψ, θ] at h; linarith

/-- Global polar profile relation `ψ(s) sin θ(s) = -k_g(s) / √(-μ)` for the canonical `μ < 0`
space-like soliton. -/
theorem spacelikeSolitonPsi_mul_sin_theta {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) (s : ℝ) :
    spacelikeSolitonPsi lam μ s * sin (spacelikeSolitonTheta lam μ s) =
      -jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ) s /
        √(-μ) := by
  have h2 := congrFun (spacelikeSolitonCurve_eq_spinor hμ hroots s) 2
  simp only [spacelikeSolitonCurve_apply, lightConePolar_two, vec3_two] at h2
  rw [h2, slA_mul_slB hμ hroots s]; rfl

/-- Hyperbolic boost periodicity over one fundamental curvature period `T`:
`r(s + T) = spacelikeRotMatrix (spacelikeSolitonBoost lam μ) *ᵥ r(s)` for all `s ∈ ℝ`. -/
theorem spacelikeSolitonCurve_add_period {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) (s : ℝ) :
    spacelikeSolitonCurve lam μ
        (s + solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ)) =
      (spacelikeRotMatrix (spacelikeSolitonBoost lam μ)).mulVec
        (spacelikeSolitonCurve lam μ s) := by
  rw [spacelikeSolitonCurve_eq_spinor hμ hroots, spacelikeSolitonCurve_eq_spinor hμ hroots,
    spacelikeRotMatrix_mulVec]
  obtain ⟨hA, hB⟩ := slAB_add_period hroots s
  simp only [slT] at hA hB
  set w := spacelikeSolitonBoost lam μ
  have hexp1 : exp (w / 2) ^ 2 = exp w := by rw [sq, ← exp_add]; congr 1; ring
  have hexp2 : exp (-(w / 2)) ^ 2 = exp (-w) := by rw [sq, ← exp_add]; congr 1; ring
  have hexp_mul : exp (w / 2) * exp (-(w / 2)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  ext i; rcases fin3_cases i with rfl | rfl | rfl
  · simp only [vec3_zero, vec3_one, hA, hB, cosh_eq, sinh_eq]
    rw [mul_pow, neg_sq, hexp1, mul_pow, neg_sq, hexp2]; ring
  · simp only [vec3_zero, vec3_one, hA, hB, cosh_eq, sinh_eq]
    rw [mul_pow, neg_sq, hexp1, mul_pow, neg_sq, hexp2]; ring
  · simp only [vec3_two, hA, hB]
    linear_combination (slA lam μ s * slB lam μ s) * hexp_mul

/-- The radial profile `spacelikeSolitonPsi lam μ` solves the second-order radial soliton ODE
(`secod-ode`, `SatisfiesSolitonPsiODE`). -/
theorem satisfiesSolitonPsiODE_spacelikeSolitonPsi {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) :
    SatisfiesSolitonPsiODE
      (jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ))
      (spacelikeSolitonPsi lam μ) := by
  rw [satisfiesSolitonPsiODE_iff]
  refine ⟨(contDiff_spacelikeSolitonPsi hμ hroots).of_le (by simp),
    spacelikeSolitonPsi_pos hμ hroots, fun s ↦ ?_⟩
  have hdψ : deriv (spacelikeSolitonPsi lam μ) = fun t ↦
      slA lam μ t * slA' lam μ t + slB lam μ t * slB' lam μ t :=
    funext fun t ↦ (hasDerivAt_spacelikeSolitonPsi hμ hroots t).deriv
  have hddψ : HasDerivAt (deriv (spacelikeSolitonPsi lam μ))
      ((slA' lam μ s ^ 2 + slB' lam μ s ^ 2) +
        slKg lam μ s * ((slA lam μ s ^ 2 + slB lam μ s ^ 2) / 2)) s := by
    rw [hdψ]; obtain ⟨ha, hb, ha', hb'⟩ := hasDerivAt_slAB_all hμ hroots s
    convert (ha.mul ha').add (hb.mul hb') using 1; ring
  have hψeq := spacelikeSolitonPsi_eq_spinor hμ hroots s
  have hψpos := spacelikeSolitonPsi_pos hμ hroots s
  have hw2 : (slA lam μ s * slB' lam μ s - slA' lam μ s * slB lam μ s) ^ 2 = 1 := by
    rw [slAB_wronskian hμ hroots s]; norm_num
  rw [hddψ.deriv, (hasDerivAt_spacelikeSolitonPsi hμ hroots s).deriv]
  field_simp [hψpos.ne']; rw [hψeq]; simp only [slKg]; linear_combination hw2

/-- Explicit global smooth `μ < 0` space-like soliton construction: for every `μ < 0` and
`HasThreeRealCubicRoots lam μ`, `spacelikeSolitonCurve lam μ` is a `C^∞` light-cone soliton curve
rotating around the space-like `z`-axis with Killing generator `(-√(-μ)) • vec3 0 0 1`, curvature
`jacobiSolitonCurvature x₁ x₂ x₃`, polar lift `(spacelikeSolitonPsi lam μ,
spacelikeSolitonTheta lam μ)`, strictly positive boost `w = spacelikeSolitonBoost lam μ > 0`,
period-boost identity `r(s + T) = spacelikeRotMatrix w *ᵥ r(s)`, and initial conditions
`θ(0) = π / 2`, `ψ(0) = -x₁ / √(-μ)`, `ψ'(0) = 0`. -/
theorem spacelikeSoliton_exists_global {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) :
    let kg := jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ)
    let ψ := spacelikeSolitonPsi lam μ
    let θ := spacelikeSolitonTheta lam μ
    let r := spacelikeSolitonCurve lam μ
    let T_vec : ℝ → Fin 3 → ℝ := fun s ↦
      vec3 (deriv ψ s) (deriv ψ s * cos (θ s) - sin (θ s))
        (deriv ψ s * sin (θ s) + cos (θ s))
    let Y_vec : ℝ → Fin 3 → ℝ := fun s ↦
      (2 * ψ s)⁻¹ • vec3 (-(1 + deriv ψ s ^ 2))
        ((1 - deriv ψ s ^ 2) * cos (θ s) + 2 * deriv ψ s * sin (θ s))
        (-(2 * deriv ψ s) * cos (θ s) + (1 - deriv ψ s ^ 2) * sin (θ s))
    let T₀ := solitonPeriod (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ)
    let w := spacelikeSolitonBoost lam μ
    0 < w ∧ HasPolarLift r ψ θ ∧ HasLightConeFrenet r T_vec Y_vec kg ∧
      IsLightConeSolitonCurve r T_vec Y_vec kg ∧
      (∀ s, deriv kg s • r s - kg s • T_vec s =
        lorentzCross3 ((-√(-μ)) • vec3 0 0 1) (r s)) ∧
      (∀ s, r (s + T₀) = (spacelikeRotMatrix w).mulVec (r s)) ∧
      θ 0 = π / 2 ∧ ψ 0 = -cubicRoot1 lam μ / √(-μ) ∧ deriv ψ 0 = 0 ∧
      (∀ s, ψ s * sin (θ s) = -kg s / √(-μ)) := by
  set kg := jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ)
  set ψ := spacelikeSolitonPsi lam μ; set θ := spacelikeSolitonTheta lam μ
  set r := spacelikeSolitonCurve lam μ
  set T_vec : ℝ → Fin 3 → ℝ := fun s ↦
    vec3 (deriv ψ s) (deriv ψ s * cos (θ s) - sin (θ s)) (deriv ψ s * sin (θ s) + cos (θ s))
  set Y_vec : ℝ → Fin 3 → ℝ := fun s ↦
    (2 * ψ s)⁻¹ • vec3 (-(1 + deriv ψ s ^ 2))
      ((1 - deriv ψ s ^ 2) * cos (θ s) + 2 * deriv ψ s * sin (θ s))
      (-(2 * deriv ψ s) * cos (θ s) + (1 - deriv ψ s ^ 2) * sin (θ s))
  have hLift := hasPolarLift_spacelikeSolitonCurve hμ hroots
  have hLC := hasLightConeFrenet_of_polar_profile hLift.contDiff_ψ hLift.ψ_pos hLift.hasDerivAt_θ
  have hode_ψ := (satisfiesSolitonPsiODE_iff.mp
    (satisfiesSolitonPsiODE_spacelikeSolitonPsi hμ hroots)).2.2
  have hkg_eq : (fun s ↦ (deriv (deriv ψ) s - (deriv ψ s ^ 2 + 1) / (2 * ψ s)) / ψ s) = kg :=
    funext fun s ↦ (div_eq_iff (hLift.ψ_pos s).ne').mpr (by linarith [hode_ψ s])
  rw [hkg_eq] at hLC
  have hAxis : ∀ s, deriv kg s • r s - kg s • T_vec s =
      lorentzCross3 ((-√(-μ)) • vec3 0 0 1) (r s) := fun s ↦ by
    have hrt : 0 < √(-μ) := sqrt_pos.mpr (neg_pos.mpr hμ)
    have hkg_s : ∀ t, kg t = -√(-μ) * (ψ t * sin (θ t)) := fun t ↦ by
      have h := spacelikeSolitonPsi_mul_sin_theta hμ hroots t; field_simp [hrt.ne'] at h; linarith
    have hdkg_s : deriv kg s = -√(-μ) * (deriv ψ s * sin (θ s) + cos (θ s)) := by
      have hψd := (hLift.contDiff_ψ.differentiable (by simp) s).hasDerivAt
      have hsd := (hasDerivAt_sin (θ s)).comp s (hLift.hasDerivAt_θ s)
      have hprod : HasDerivAt (fun t ↦ -√(-μ) * (ψ t * sin (θ t)))
          (-√(-μ) * (deriv ψ s * sin (θ s) + ψ s * (cos (θ s) * (ψ s)⁻¹))) s :=
        (hψd.mul hsd).const_mul (-√(-μ))
      rw [show kg = fun t ↦ -√(-μ) * (ψ t * sin (θ t)) from funext hkg_s, hprod.deriv]
      have hψne : ψ s ≠ 0 := (hLift.ψ_pos s).ne'; field_simp [hψne]
    have htrig := sin_sq_add_cos_sq (θ s)
    rw [lorentzCross3_smul_left, ← killingSpacelike_eq_cross]
    ext i; rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [r, T_vec, spacelikeSolitonCurve_apply, lightConePolar_zero, lightConePolar_one,
        lightConePolar_two, killingSpacelike_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        vec3_zero, vec3_one, vec3_two, hkg_s s, hdkg_s]
    · ring
    · linear_combination -√(-μ) * ψ s * htrig
    · ring
  have hψ_cd := hLift.contDiff_ψ
  have hdψ_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ_cd).2
  have hcos_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ cos (θ s)) := contDiff_cos.comp hLift.contDiff_θ
  have hsin_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ sin (θ s)) := contDiff_sin.comp hLift.contDiff_θ
  have hr_cd : ContDiff ℝ (⊤ : ℕ∞) r := contDiff_pi.mpr fun i ↦ by
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [r, spacelikeSolitonCurve_apply, lightConePolar_zero, lightConePolar_one,
        lightConePolar_two]
    exacts [hψ_cd, hψ_cd.mul hcos_cd, hψ_cd.mul hsin_cd]
  have hT_cd : ContDiff ℝ (⊤ : ℕ∞) T_vec := contDiff_pi.mpr fun i ↦ by
    rcases fin3_cases i with rfl | rfl | rfl <;> simp only [T_vec, vec3_zero, vec3_one, vec3_two]
    exacts [hdψ_cd, (hdψ_cd.mul hcos_cd).sub hsin_cd, (hdψ_cd.mul hsin_cd).add hcos_cd]
  have hY_cd : ContDiff ℝ (⊤ : ℕ∞) Y_vec := contDiff_pi.mpr fun i ↦ by
    have h2ψ : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ (2 * ψ s)⁻¹) :=
      (contDiff_const.mul hψ_cd).inv fun s ↦ by positivity [hLift.ψ_pos s]
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ deriv ψ s ^ 2) := hdψ_cd.pow 2
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [Y_vec, Pi.smul_apply, smul_eq_mul, vec3_zero, vec3_one, vec3_two]
    exacts [h2ψ.mul (contDiff_const.add h2).neg,
      h2ψ.mul (((contDiff_const.sub h2).mul hcos_cd).add ((contDiff_const.mul hdψ_cd).mul hsin_cd)),
      h2ψ.mul ((((contDiff_const.mul hdψ_cd).neg).mul hcos_cd).add ((contDiff_const.sub h2).mul
        hsin_cd))]
  exact ⟨spacelikeSolitonBoost_pos hμ hroots, hLift, hLC,
    ⟨hr_cd, hT_cd, hY_cd, slKg_contDiff hroots, hLC, ⟨(-√(-μ)) • vec3 0 0 1, hAxis⟩⟩, hAxis,
    spacelikeSolitonCurve_add_period hμ hroots, spacelikeSolitonTheta_zero lam μ,
    spacelikeSolitonPsi_zero hμ hroots, deriv_spacelikeSolitonPsi_zero hμ hroots,
    spacelikeSolitonPsi_mul_sin_theta hμ hroots⟩

end Papers.arxiv_2502_06035
