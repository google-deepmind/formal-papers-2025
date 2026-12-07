module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhun Gou, Nan-Jing Huang, Jian-Hao Kang,
   Jen-Chih Yao, "Nash Equilibria of Noncooperative/Mixed Differential Games with Density
   Constraints in Infinite Dimensions", arXiv:2508.07623 (v2), https://arxiv.org/abs/2508.07623.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07623.NoncooperativeEquilibrium
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.Order.IntermediateValue

/-!
# Water-Filling Projection and Lagrange Multiplier Convergence for Noncooperative Equilibria

This module formalizes the water-filling threshold extraction, metric projection characterization
onto the density simplex product, convergence of water-filling Lagrange multipliers, and the
sign erratum counterexample for noncooperative Nash equilibria of infinite-dimensional
differential games with density constraints, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_07623.densityThresholdFn`, `Papers.arxiv_2508_07623.densityThreshold`,
  `Papers.arxiv_2508_07623.existsUnique_densityThreshold_eq`,
  `Papers.arxiv_2508_07623.existsUnique_densityThreshold`,
  `Papers.arxiv_2508_07623.continuous_densityThreshold`:
  water-filling threshold integral, unique threshold existence, and continuity on `SpatialL2`.
- `Papers.arxiv_2508_07623.orthantProj`,
  `Papers.arxiv_2508_07623.orthantProj_eq_hilbertProjection`,
  `Papers.arxiv_2508_07623.marketProjection_eq_orthantProj`,
  `Papers.arxiv_2508_07623.marketProjection_eq_orthantProj_explicit`:
  explicit nonnegative orthant projection formula and unique water-filling multiplier theorem.
- `Papers.arxiv_2508_07623.projAffineLagrangeSeq`,
  `Papers.arxiv_2508_07623.projAffineIterSeq_succ_eq_waterFilling`,
  `Papers.arxiv_2508_07623.tendsto_projAffineLagrangeSeq`,
  `Papers.arxiv_2508_07623.nneLagrangeSeq`,
  `Papers.arxiv_2508_07623.nneIterSeq_succ_eq_waterFilling`,
  `Papers.arxiv_2508_07623.tendsto_nneLagrangeSeq`:
  water-filling multiplier iterates and convergence to the equilibrium Lagrange multipliers.
- `Papers.arxiv_2508_07623.linearPayoffBCF`, `Papers.arxiv_2508_07623.linearPayoffL2`,
  `Papers.arxiv_2508_07623.nneSignErratumGame`,
  `Papers.arxiv_2508_07623.not_exists_lagrange_add_const_eq_nneStepMap`:
  explicit differential game with non-constant `Q` showing the necessity of subtracting `ε₀ • Q`
  and `λ^{(m)}` in the pointwise multiplier equation.

## Source correspondence

Anchored to `Gou-2025_Cournot_game.tex` (`arXiv:2508.07623v2`):

- Lemma 3.1, Theorem 3.6, and Theorem 3.7:
  `densityThresholdFn`, `existsUnique_densityThreshold_eq`, `existsUnique_densityThreshold`,
  `densityThreshold`, `continuous_densityThreshold`, `orthantProj`,
  `marketProjection_eq_orthantProj`, `projAffineLagrangeSeq`, `nneLagrangeSeq`,
  `tendsto_projAffineLagrangeSeq`, `tendsto_nneLagrangeSeq`, and the Errata Item 2 counterexample
  (`nneSignErratumGame`).

## Formalization notes

- Theorem 3.6: line 429 defines `u^{(m)}_\lambda` with `+ \epsilon_0 Q + \lambda`
  whereas line 471 and Theorem 3.7 (line 486) subtract `\epsilon_0 Q` and `\lambda`;
  `nneSignErratumGame` constructs an explicit non-constant `Q` where the additive sign fails to
  represent the metric projection.
-/

public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2508_07623

/-! ### Water-Filling Threshold, Metric Projection Characterization, and Multiplier Convergence -/

/-- Water-filling threshold integral `g_θ(σ) = ∫ x in Icc a b, max (θ x - σ) 0` for
`θ : SpatialL2 a b` and threshold `σ : ℝ`. -/
@[expose]
noncomputable def densityThresholdFn (a b : ℝ) (θ : SpatialL2 a b) (σ : ℝ) : ℝ :=
  ∫ x in Icc a b, max (θ x - σ) 0

/-- Definitional unfolding of `densityThresholdFn`. -/
theorem densityThresholdFn_def (a b : ℝ) (θ : SpatialL2 a b) (σ : ℝ) :
    densityThresholdFn a b θ σ = ∫ x in Icc a b, max (θ x - σ) 0 :=
  rfl

private lemma integrable_max_sub (a b : ℝ) (θ : SpatialL2 a b) (σ : ℝ) :
    Integrable (fun x ↦ max (θ x - σ) 0) (spatialMeasure a b) :=
  ((integrable_spatialL2 a b θ).sub (integrable_const σ)).sup (integrable_const 0)

/-- Nonnegativity of `densityThresholdFn a b θ σ`. -/
theorem densityThresholdFn_nonneg (a b : ℝ) (θ : SpatialL2 a b) (σ : ℝ) :
    0 ≤ densityThresholdFn a b θ σ :=
  integral_nonneg fun _ ↦ le_max_right _ _

/-- Antitonicity of `σ ↦ densityThresholdFn a b θ σ`. -/
theorem antitone_densityThresholdFn (a b : ℝ) (θ : SpatialL2 a b) :
    Antitone (densityThresholdFn a b θ) := by
  intro σ₁ σ₂ hσ
  refine integral_mono (integrable_max_sub a b θ σ₂) (integrable_max_sub a b θ σ₁) fun x ↦ ?_
  exact max_le_max (by linarith) le_rfl

/-- Lipschitz continuity of `σ ↦ densityThresholdFn a b θ σ` with constant `b - a` when
`a ≤ b`. -/
theorem lipschitzWith_densityThresholdFn {a b : ℝ} (hab : a ≤ b) (θ : SpatialL2 a b) :
    LipschitzWith ⟨b - a, sub_nonneg.mpr hab⟩ (densityThresholdFn a b θ) := by
  refine (lipschitzWith_iff_dist_le_mul.mpr fun σ₁ σ₂ ↦ ?_)
  rw [Real.dist_eq]
  change |densityThresholdFn a b θ σ₁ - densityThresholdFn a b θ σ₂| ≤ (b - a) * |σ₁ - σ₂|
  calc |densityThresholdFn a b θ σ₁ - densityThresholdFn a b θ σ₂|
      = |∫ x in Icc a b, (max (θ x - σ₁) 0 - max (θ x - σ₂) 0)| := by
        rw [densityThresholdFn_def, densityThresholdFn_def,
          integral_sub (integrable_max_sub a b θ σ₁) (integrable_max_sub a b θ σ₂)]
    _ ≤ ∫ x in Icc a b, |max (θ x - σ₁) 0 - max (θ x - σ₂) 0| := abs_integral_le_integral_abs
    _ ≤ ∫ _ in Icc a b, |σ₁ - σ₂| := by
        refine integral_mono ((integrable_max_sub a b θ σ₁).sub
          (integrable_max_sub a b θ σ₂)).abs (integrable_const |σ₁ - σ₂|) fun x ↦ ?_
        rw [abs_sub_le_iff]
        constructor <;> cases le_total (θ x - σ₁) 0 <;> cases le_total (θ x - σ₂) 0 <;>
          simp [*] <;>
          linarith [neg_abs_le (σ₁ - σ₂), le_abs_self (σ₁ - σ₂)]
    _ = (b - a) * |σ₁ - σ₂| := by
        change ∫ _, |σ₁ - σ₂| ∂spatialMeasure a b = (b - a) * |σ₁ - σ₂|
        rw [MeasureTheory.integral_const, spatialMeasure_real_univ hab, smul_eq_mul]

/-- Continuity of `σ ↦ densityThresholdFn a b θ σ` for any `a, b : ℝ`. -/
theorem continuous_densityThresholdFn (a b : ℝ) (θ : SpatialL2 a b) :
    Continuous (densityThresholdFn a b θ) := by
  rcases le_or_gt a b with hab | hba
  · exact (lipschitzWith_densityThresholdFn hab θ).continuous
  · have heq : densityThresholdFn a b θ = fun _ ↦ 0 := by
      ext σ
      have hempty : Icc a b = ∅ := Icc_eq_empty_of_lt hba
      simp [densityThresholdFn_def, hempty]
    rw [heq]
    exact continuous_const

private lemma max_sub_le_sq_div {y σ : ℝ} (hσ : 0 < σ) :
    max (y - σ) 0 ≤ y ^ 2 / (4 * σ) := by
  rcases le_total y σ with hy | hy
  · rw [max_eq_right (sub_nonpos.mpr hy)]
    positivity
  · rw [max_eq_left (sub_nonneg.mpr hy), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (y - 2 * σ)]

private lemma densityThresholdFn_upper_bound {a b : ℝ} (θ : SpatialL2 a b)
    {σ : ℝ} (hσ : 0 < σ) :
    densityThresholdFn a b θ σ ≤ ‖θ‖ ^ 2 / (4 * σ) := by
  have hint_sq : Integrable (fun x ↦ θ x ^ 2 / (4 * σ)) (spatialMeasure a b) :=
    (Lp.memLp θ).integrable_sq.div_const (4 * σ)
  calc densityThresholdFn a b θ σ
      ≤ ∫ x in Icc a b, θ x ^ 2 / (4 * σ) :=
        integral_mono (integrable_max_sub a b θ σ) hint_sq fun _ ↦ max_sub_le_sq_div hσ
    _ = (∫ x in Icc a b, θ x ^ 2) / (4 * σ) := integral_div _ _
    _ = ‖θ‖ ^ 2 / (4 * σ) := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hsq : ∫ x, ⟪(θ : ℝ → ℝ) x, (θ : ℝ → ℝ) x⟫ ∂spatialMeasure a b =
            ∫ x in Icc a b, θ x ^ 2 := by
          congr 1
          ext x
          simp [sq]
        rw [hsq]

private lemma densityThresholdFn_lower_bound {a b : ℝ} (hab : a ≤ b) (θ : SpatialL2 a b) (σ : ℝ) :
    -Real.sqrt (b - a) * ‖θ‖ - (b - a) * σ ≤ densityThresholdFn a b θ σ := by
  have hle : ∫ x in Icc a b, (θ x - σ) ≤ densityThresholdFn a b θ σ :=
    integral_mono ((integrable_spatialL2 a b θ).sub (integrable_const σ))
      (integrable_max_sub a b θ σ) fun _ ↦ le_max_left _ _
  have hcs : |∫ x in Icc a b, θ x| ≤ Real.sqrt (b - a) * ‖θ‖ := by
    rw [← inner_constL2_one_right]
    have hle' := abs_real_inner_le_norm θ (constL2 a b 1)
    have hnorm : ‖constL2 a b 1‖ = Real.sqrt (b - a) := by
      have hnonneg : 0 ≤ ‖constL2 a b 1‖ := norm_nonneg _
      have hsq2 : ‖constL2 a b 1‖ ^ 2 = (Real.sqrt (b - a)) ^ 2 := by
        have := norm_constL2_sq hab 1
        rw [one_pow, mul_one] at this
        rw [this, Real.sq_sqrt (sub_nonneg.mpr hab)]
      nlinarith [Real.sqrt_nonneg (b - a)]
    rw [hnorm, mul_comm] at hle'
    exact hle'
  have hsub_int : ∫ x in Icc a b, (θ x - σ) = (∫ x in Icc a b, θ x) - (b - a) * σ := by
    rw [integral_sub (integrable_spatialL2 a b θ) (integrable_const σ)]
    congr 1
    change ∫ _, σ ∂spatialMeasure a b = (b - a) * σ
    rw [MeasureTheory.integral_const, spatialMeasure_real_univ hab, smul_eq_mul]
  linarith [neg_abs_le (∫ x in Icc a b, θ x)]

/-- Unique existence of the water-filling threshold `σ` solving `densityThresholdFn a b θ σ = c`
for any `a < b`, `θ : SpatialL2 a b`, and positive mass `0 < c`. -/
theorem existsUnique_densityThreshold_eq {a b : ℝ} (hab : a < b) (θ : SpatialL2 a b)
    {c : ℝ} (hc : 0 < c) :
    ∃! σ : ℝ, densityThresholdFn a b θ σ = c := by
  have hsub_pos : 0 < b - a := sub_pos.mpr hab
  let σ₃ : ℝ := (‖θ‖ ^ 2 + 1) / c
  have hσ₃_pos : 0 < σ₃ := by positivity
  have hupper : densityThresholdFn a b θ σ₃ < c := by
    have hb := densityThresholdFn_upper_bound θ hσ₃_pos
    have hlt : ‖θ‖ ^ 2 / (4 * σ₃) < c := by
      rw [div_lt_iff₀ (by positivity)]
      have h4 : 4 * σ₃ * c = 4 * (‖θ‖ ^ 2 + 1) := by
        dsimp only [σ₃]
        field_simp [hc.ne']
      nlinarith [sq_nonneg ‖θ‖]
    exact lt_of_le_of_lt hb hlt
  let σ₄ : ℝ := -(Real.sqrt (b - a) * ‖θ‖ + c + 1) / (b - a)
  have hlower : c < densityThresholdFn a b θ σ₄ := by
    have hb := densityThresholdFn_lower_bound hab.le θ σ₄
    have heq : -(b - a) * σ₄ = Real.sqrt (b - a) * ‖θ‖ + c + 1 := by
      dsimp only [σ₄]
      field_simp [hsub_pos.ne']
    linarith
  have hle34 : σ₄ ≤ σ₃ := by
    by_contra hlt
    have hanti := antitone_densityThresholdFn a b θ (not_le.mp hlt).le
    linarith
  have hiv := isPreconnected_Icc.intermediate_value
    (right_mem_Icc.mpr hle34) (left_mem_Icc.mpr hle34)
    (continuous_densityThresholdFn a b θ).continuousOn
  obtain ⟨σ, -, hσ_eq⟩ := hiv ⟨hupper.le, hlower.le⟩
  refine ⟨σ, hσ_eq, fun τ hτ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdiff_nonneg : ∀ x, 0 ≤ max (θ x - τ) 0 - max (θ x - σ) 0 := fun x ↦
      sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
    have hdiff_int : Integrable (fun x ↦ max (θ x - τ) 0 - max (θ x - σ) 0) (spatialMeasure a b) :=
      (integrable_max_sub a b θ τ).sub (integrable_max_sub a b θ σ)
    have hdiff_zero : ∫ x, (max (θ x - τ) 0 - max (θ x - σ) 0) ∂spatialMeasure a b = 0 := by
      change ∫ x in Icc a b, (max (θ x - τ) 0 - max (θ x - σ) 0) = 0
      rw [integral_sub (integrable_max_sub a b θ τ) (integrable_max_sub a b θ σ)]
      change densityThresholdFn a b θ τ - densityThresholdFn a b θ σ = 0
      rw [hτ, hσ_eq, sub_self]
    have hae0 : (fun x ↦ max (θ x - τ) 0 - max (θ x - σ) 0) =ᵐ[spatialMeasure a b] 0 :=
      (integral_eq_zero_iff_of_nonneg hdiff_nonneg hdiff_int).mp hdiff_zero
    have hae_le : ∀ᵐ x ∂spatialMeasure a b, θ x ≤ τ := by
      filter_upwards [hae0] with x hx
      have hsub : max (θ x - τ) 0 - max (θ x - σ) 0 = 0 := hx
      by_contra hxgt
      push Not at hxgt
      rcases le_or_gt (θ x) σ with hσx | hσx
      · rw [max_eq_left (sub_nonneg.mpr hxgt.le), max_eq_right (sub_nonpos.mpr hσx), sub_zero]
          at hsub
        linarith
      · rw [max_eq_left (sub_nonneg.mpr hxgt.le), max_eq_left (sub_nonneg.mpr hσx.le)] at hsub
        linarith
    have hgtau0 : densityThresholdFn a b θ τ = 0 := by
      change ∫ x, max (θ x - τ) 0 ∂spatialMeasure a b = 0
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae_le] with x hx
      exact max_eq_right (sub_nonpos.mpr hx)
    linarith
  · have hdiff_nonneg : ∀ x, 0 ≤ max (θ x - σ) 0 - max (θ x - τ) 0 := fun x ↦
      sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
    have hdiff_int : Integrable (fun x ↦ max (θ x - σ) 0 - max (θ x - τ) 0) (spatialMeasure a b) :=
      (integrable_max_sub a b θ σ).sub (integrable_max_sub a b θ τ)
    have hdiff_zero : ∫ x, (max (θ x - σ) 0 - max (θ x - τ) 0) ∂spatialMeasure a b = 0 := by
      change ∫ x in Icc a b, (max (θ x - σ) 0 - max (θ x - τ) 0) = 0
      rw [integral_sub (integrable_max_sub a b θ σ) (integrable_max_sub a b θ τ)]
      change densityThresholdFn a b θ σ - densityThresholdFn a b θ τ = 0
      rw [hσ_eq, hτ, sub_self]
    have hae0 : (fun x ↦ max (θ x - σ) 0 - max (θ x - τ) 0) =ᵐ[spatialMeasure a b] 0 :=
      (integral_eq_zero_iff_of_nonneg hdiff_nonneg hdiff_int).mp hdiff_zero
    have hae_le : ∀ᵐ x ∂spatialMeasure a b, θ x ≤ σ := by
      filter_upwards [hae0] with x hx
      have hsub : max (θ x - σ) 0 - max (θ x - τ) 0 = 0 := hx
      by_contra hxgt
      push Not at hxgt
      rcases le_or_gt (θ x) τ with hτx | hτx
      · rw [max_eq_left (sub_nonneg.mpr hxgt.le), max_eq_right (sub_nonpos.mpr hτx), sub_zero]
          at hsub
        linarith
      · rw [max_eq_left (sub_nonneg.mpr hxgt.le), max_eq_left (sub_nonneg.mpr hτx.le)] at hsub
        linarith
    have hgsig0 : densityThresholdFn a b θ σ = 0 := by
      change ∫ x, max (θ x - σ) 0 ∂spatialMeasure a b = 0
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae_le] with x hx
      exact max_eq_right (sub_nonpos.mpr hx)
    linarith

/-- Unique existence of the unit-mass water-filling threshold solving
`densityThresholdFn a b θ σ = 1` when `a < b`. -/
theorem existsUnique_densityThreshold {a b : ℝ} (hab : a < b) (θ : SpatialL2 a b) :
    ∃! σ : ℝ, densityThresholdFn a b θ σ = 1 :=
  existsUnique_densityThreshold_eq hab θ one_pos

/-- Canonical water-filling threshold `λ(θ) : ℝ` satisfying `densityThresholdFn a b θ (λ(θ)) = 1`
when `a < b`. -/
@[expose]
noncomputable def densityThreshold {a b : ℝ} (hab : a < b) (θ : SpatialL2 a b) : ℝ :=
  (existsUnique_densityThreshold hab θ).choose

/-- Definitional characterization: `densityThreshold hab θ` solves
`densityThresholdFn a b θ (densityThreshold hab θ) = 1`. -/
theorem densityThresholdFn_densityThreshold {a b : ℝ} (hab : a < b) (θ : SpatialL2 a b) :
    densityThresholdFn a b θ (densityThreshold hab θ) = 1 :=
  (existsUnique_densityThreshold hab θ).choose_spec.1

/-- Uniqueness of `densityThreshold hab θ`: any `σ` with `densityThresholdFn a b θ σ = 1` equals
`densityThreshold hab θ`. -/
theorem eq_densityThreshold_of_eq_one {a b : ℝ} (hab : a < b) (θ : SpatialL2 a b) {σ : ℝ}
    (hσ : densityThresholdFn a b θ σ = 1) :
    σ = densityThreshold hab θ :=
  (existsUnique_densityThreshold hab θ).choose_spec.2 σ hσ

private lemma densityThresholdFn_strict_around {a b : ℝ} (hab : a < b) (θ : SpatialL2 a b)
    {δ : ℝ} (hδ : 0 < δ) :
    densityThresholdFn a b θ (densityThreshold hab θ + δ) < 1 ∧
      1 < densityThresholdFn a b θ (densityThreshold hab θ - δ) := by
  have hanti := antitone_densityThresholdFn a b θ
  have heq := densityThresholdFn_densityThreshold hab θ
  constructor
  · have hle : densityThresholdFn a b θ (densityThreshold hab θ + δ) ≤ 1 := by
      rw [← heq]
      exact hanti (by linarith)
    refine lt_of_le_of_ne hle fun h ↦ ?_
    have := eq_densityThreshold_of_eq_one hab θ h
    linarith
  · have hge : 1 ≤ densityThresholdFn a b θ (densityThreshold hab θ - δ) := by
      rw [← heq]
      exact hanti (by linarith)
    refine lt_of_le_of_ne hge fun h ↦ ?_
    have := eq_densityThreshold_of_eq_one hab θ h.symm
    linarith

private lemma abs_densityThresholdFn_sub_le {a b : ℝ} (hab : a ≤ b) (θ₁ θ₂ : SpatialL2 a b)
    (s : ℝ) :
    |densityThresholdFn a b θ₁ s - densityThresholdFn a b θ₂ s| ≤
      Real.sqrt (b - a) * ‖θ₁ - θ₂‖ := by
  have hdiff : densityThresholdFn a b θ₁ s - densityThresholdFn a b θ₂ s =
      ∫ x in Icc a b, (max (θ₁ x - s) 0 - max (θ₂ x - s) 0) := by
    rw [densityThresholdFn_def, densityThresholdFn_def,
      integral_sub (integrable_max_sub a b θ₁ s) (integrable_max_sub a b θ₂ s)]
  have hpt : ∀ x, |max (θ₁ x - s) 0 - max (θ₂ x - s) 0| ≤ |θ₁ x - θ₂ x| := by
    intro x
    rw [abs_sub_le_iff]
    constructor <;> cases le_total (θ₁ x - s) 0 <;> cases le_total (θ₂ x - s) 0 <;>
      simp [*] <;>
      linarith [neg_abs_le (θ₁ x - θ₂ x), le_abs_self (θ₁ x - θ₂ x)]
  have h1 : |densityThresholdFn a b θ₁ s - densityThresholdFn a b θ₂ s| ≤
      ∫ x in Icc a b, |θ₁ x - θ₂ x| := by
    rw [hdiff]
    calc |∫ x in Icc a b, (max (θ₁ x - s) 0 - max (θ₂ x - s) 0)|
        ≤ ∫ x in Icc a b, |max (θ₁ x - s) 0 - max (θ₂ x - s) 0| := abs_integral_le_integral_abs
      _ ≤ ∫ x in Icc a b, |θ₁ x - θ₂ x| :=
          integral_mono ((integrable_max_sub a b θ₁ s).sub (integrable_max_sub a b θ₂ s)).abs
            ((integrable_spatialL2 a b θ₁).sub (integrable_spatialL2 a b θ₂)).abs hpt
  have h2 : ∫ x in Icc a b, |θ₁ x - θ₂ x| ≤ Real.sqrt (b - a) * ‖θ₁ - θ₂‖ := by
    have hcoe : (fun x ↦ |((θ₁ - θ₂ : SpatialL2 a b) : ℝ → ℝ) x|) =ᵐ[spatialMeasure a b]
        fun x ↦ |θ₁ x - θ₂ x| := by
      filter_upwards [Lp.coeFn_sub θ₁ θ₂] with x hx
      rw [hx, Pi.sub_apply]
    have hinner : ∫ x in Icc a b, |θ₁ x - θ₂ x| = ⟪constL2 a b 1, |θ₁ - θ₂|⟫ := by
      rw [inner_constL2_one_left]
      exact integral_congr_ae (hcoe.symm.trans (Lp.coeFn_abs (θ₁ - θ₂)).symm)
    rw [hinner]
    have hcs := real_inner_le_norm (constL2 a b 1) |θ₁ - θ₂|
    have hnorm_c : ‖constL2 a b 1‖ = Real.sqrt (b - a) := by
      have hnonneg : 0 ≤ ‖constL2 a b 1‖ := norm_nonneg _
      have hsq : ‖constL2 a b 1‖ ^ 2 = (Real.sqrt (b - a)) ^ 2 := by
        have := norm_constL2_sq hab 1
        rw [one_pow, mul_one] at this
        rw [this, Real.sq_sqrt (sub_nonneg.mpr hab)]
      nlinarith [Real.sqrt_nonneg (b - a)]
    have hnorm_abs : ‖|θ₁ - θ₂|‖ = ‖θ₁ - θ₂‖ := by
      have hsq : ‖|θ₁ - θ₂|‖ ^ 2 = ‖θ₁ - θ₂‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_abs (θ₁ - θ₂)] with x hx
        have hpt : ((|θ₁ - θ₂| : SpatialL2 a b) : ℝ → ℝ) x =
            |((θ₁ - θ₂ : SpatialL2 a b) : ℝ → ℝ) x| := hx
        rw [hpt]
        simp only [RCLike.inner_apply, conj_trivial]
        exact abs_mul_abs_self _
      nlinarith [norm_nonneg (|θ₁ - θ₂|), norm_nonneg (θ₁ - θ₂)]
    rw [hnorm_c, hnorm_abs] at hcs
    exact hcs
  exact h1.trans h2

/-- Continuity of the water-filling threshold map `θ ↦ densityThreshold hab θ` on
`SpatialL2 a b` when `a < b`. -/
theorem continuous_densityThreshold {a b : ℝ} (hab : a < b) :
    Continuous (densityThreshold hab) := by
  rw [continuous_iff_continuousAt]
  intro θ₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨hup, hlo⟩ := densityThresholdFn_strict_around hab θ₀ hε
  let η : ℝ := min (1 - densityThresholdFn a b θ₀ (densityThreshold hab θ₀ + ε))
    (densityThresholdFn a b θ₀ (densityThreshold hab θ₀ - ε) - 1)
  have hη_pos : 0 < η := lt_min (sub_pos.mpr hup) (sub_pos.mpr hlo)
  have hsqrt_pos : 0 < Real.sqrt (b - a) := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  refine ⟨η / Real.sqrt (b - a), div_pos hη_pos hsqrt_pos, fun {θ} hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hnorm_lt : Real.sqrt (b - a) * ‖θ - θ₀‖ < η := by
    rw [dist_eq_norm] at hdist
    calc Real.sqrt (b - a) * ‖θ - θ₀‖
        < Real.sqrt (b - a) * (η / Real.sqrt (b - a)) :=
          mul_lt_mul_of_pos_left hdist hsqrt_pos
      _ = η := mul_div_cancel₀ _ hsqrt_pos.ne'
  have hub_plus := abs_densityThresholdFn_sub_le hab.le θ θ₀ (densityThreshold hab θ₀ + ε)
  have hub_minus := abs_densityThresholdFn_sub_le hab.le θ θ₀ (densityThreshold hab θ₀ - ε)
  have h1_plus : densityThresholdFn a b θ (densityThreshold hab θ₀ + ε) < 1 := by
    have hle := (abs_lt.mp (lt_of_le_of_lt hub_plus hnorm_lt)).2
    have hη1 : η ≤ 1 - densityThresholdFn a b θ₀ (densityThreshold hab θ₀ + ε) := min_le_left _ _
    linarith
  have h1_minus : 1 < densityThresholdFn a b θ (densityThreshold hab θ₀ - ε) := by
    have hle := (abs_lt.mp (lt_of_le_of_lt hub_minus hnorm_lt)).1
    have hη2 : η ≤ densityThresholdFn a b θ₀ (densityThreshold hab θ₀ - ε) - 1 := min_le_right _ _
    linarith
  have hanti := antitone_densityThresholdFn a b θ
  have heqθ := densityThresholdFn_densityThreshold hab θ
  constructor
  · by_contra hle
    push Not at hle
    have := hanti (by linarith : densityThreshold hab θ ≤ densityThreshold hab θ₀ - ε)
    linarith
  · by_contra hle
    push Not at hle
    have := hanti (by linarith : densityThreshold hab θ₀ + ε ≤ densityThreshold hab θ)
    linarith

/-- Pointwise coordinatewise nonnegative orthant projection `P_{\mathbb{R}^n_+}` on
`EuclideanSpace ℝ (Fin n)`. -/
@[expose]
noncomputable def orthantProj {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ max (v i) 0)

/-- Definitional unfolding of `orthantProj`. -/
theorem orthantProj_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    orthantProj v = WithLp.toLp 2 (fun i ↦ max (v i) 0) :=
  rfl

@[simp, grind =]
theorem orthantProj_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    orthantProj v i = max (v i) 0 :=
  rfl

/-- Nonnegativity of every coordinate of `orthantProj v`. -/
theorem orthantProj_nonneg {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 ≤ orthantProj v i :=
  le_max_right _ _

/-- Continuity of `orthantProj` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_orthantProj (n : ℕ) : Continuous (@orthantProj n) := by
  refine PiLp.continuous_toLp 2 _ |>.comp ?_
  refine continuous_pi fun i ↦ ?_
  exact ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).max continuous_const)

/-- `orthantProj v` equals the Hilbert metric projection of `v` onto the nonnegative orthant
`{w | ∀ i, 0 ≤ w i}`. -/
theorem orthantProj_eq_hilbertProjection {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    let K : Set (EuclideanSpace ℝ (Fin n)) := {w | ∀ i, 0 ≤ w i}
    have hne : K.Nonempty := ⟨0, fun _ ↦ le_rfl⟩
    have hcl : IsClosed K := by
      have : K = ⋂ i : Fin n, {w : EuclideanSpace ℝ (Fin n) | (0 : ℝ) ≤ w i} := by
        ext w
        simp [K]
      rw [this]
      exact isClosed_iInter fun i ↦
        isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)
    have hconv : Convex ℝ K := fun x hx y hy a b ha hb _ i ↦
      add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
    orthantProj v = GameTheory.hilbertProjection K hne hcl.isComplete hconv v := by
  intro K hne hcl hconv
  rw [GameTheory.eq_hilbertProjection_iff hne hcl.isComplete hconv]
  refine ⟨fun i ↦ orthantProj_nonneg v i, fun y hy ↦ ?_⟩
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  change (y i - max (v i) 0) * (v i - max (v i) 0) ≤ 0
  rcases le_total (v i) 0 with hvi | hvi
  · rw [max_eq_right hvi, sub_zero, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (hy i) hvi
  · rw [max_eq_left hvi, sub_self, mul_zero]

/-- Explicit pointwise water-filling characterization of `marketProjection hab n w`:
there exists a unique Lagrange multiplier vector `λ : EuclideanSpace ℝ (Fin n)` (given by
`λ i = densityThreshold hab (w i)`) such that for every `i`,
`marketProjection hab n w i` equals `(w i - constL2 a b (λ i)) ⊔ 0` in `SpatialL2 a b` (and hence
a.e. `(marketProjection hab n w i) x = max (w i x - λ i) 0` and
`⟪marketProjection hab n w, marketBasisConst a b n i⟫ = 1`). -/
theorem marketProjection_eq_orthantProj {a b : ℝ} (hab : a < b) (n : ℕ) (w : MarketL2 a b n) :
    ∃! lam : EuclideanSpace ℝ (Fin n),
      (∀ i : Fin n, marketProjection hab n w i = (w i - constL2 a b (lam i)) ⊔ 0) ∧
      (∀ i : Fin n, ⟪marketProjection hab n w, marketBasisConst a b n i⟫ = 1) := by
  let lam₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ densityThreshold hab (w i))
  let p : MarketL2 a b n := WithLp.toLp 2 (fun i ↦ (w i - constL2 a b (lam₀ i)) ⊔ 0)
  have hp_ae : ∀ i : Fin n, (p i : ℝ → ℝ) =ᵐ[spatialMeasure a b]
      fun x ↦ max (w i x - lam₀ i) 0 := by
    intro i
    change ((w i - constL2 a b (lam₀ i)) ⊔ 0 : SpatialL2 a b) =ᵐ[spatialMeasure a b] _
    filter_upwards [Lp.coeFn_sup (w i - constL2 a b (lam₀ i)) 0,
      Lp.coeFn_sub (w i) (constL2 a b (lam₀ i)), coeFn_constL2 a b (lam₀ i),
      Lp.coeFn_zero ℝ 2 (spatialMeasure a b)] with x hsup hsub hconst h0
    have hpt : (((w i - constL2 a b (lam₀ i)) ⊔ 0 : SpatialL2 a b) : ℝ → ℝ) x =
        max (w i x - lam₀ i) 0 := by
      rw [hsup, Pi.sup_apply, hsub, Pi.sub_apply, hconst, h0, Pi.zero_apply]
    exact hpt
  have hp_mem : p ∈ admissibleMarketSet a b n := by
    rw [mem_admissibleMarketSet_iff]
    intro i
    rw [mem_admissibleDensitySet_iff, inner_constL2_one_right]
    refine ⟨?_, ?_⟩
    · change ∫ x, (p i : ℝ → ℝ) x ∂spatialMeasure a b = 1
      rw [integral_congr_ae (hp_ae i)]
      change densityThresholdFn a b (w i) (lam₀ i) = 1
      exact densityThresholdFn_densityThreshold hab (w i)
    · filter_upwards [hp_ae i] with x hx
      rw [hx]
      exact le_max_right _ _
  have hp_proj : p = marketProjection hab n w := by
    rw [eq_marketProjection_iff]
    refine ⟨hp_mem, fun y hy ↦ ?_⟩
    rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [PiLp.sub_apply, PiLp.sub_apply, L2.inner_def]
    have hae_nonpos : (fun x ↦ ⟪((w i - p i : SpatialL2 a b) : ℝ → ℝ) x,
        ((y i - p i : SpatialL2 a b) : ℝ → ℝ) x⟫) ≤ᵐ[spatialMeasure a b]
        fun x ↦ lam₀ i * (y i x - p i x) := by
      filter_upwards [Lp.coeFn_sub (w i) (p i), Lp.coeFn_sub (y i) (p i), hp_ae i,
        admissibleDensitySet_ae_nonneg ((mem_admissibleMarketSet_iff.mp hy) i)]
        with x hsub1 hsub2 hpx hyx
      have h1 : ((w i - p i : SpatialL2 a b) : ℝ → ℝ) x = w i x - p i x := hsub1
      have h2 : ((y i - p i : SpatialL2 a b) : ℝ → ℝ) x = y i x - p i x := hsub2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, hpx]
      rcases le_total (w i x - lam₀ i) 0 with hle | hge
      · rw [max_eq_right hle, sub_zero, sub_zero]
        have : w i x ≤ lam₀ i := by linarith
        rw [mul_comm (lam₀ i)]
        exact mul_le_mul_of_nonneg_left this hyx
      · rw [max_eq_left hge]
        have heq : w i x - (w i x - lam₀ i) = lam₀ i := by ring
        rw [heq, mul_comm]
    have hint_lhs : Integrable (fun x ↦ ⟪((w i - p i : SpatialL2 a b) : ℝ → ℝ) x,
        ((y i - p i : SpatialL2 a b) : ℝ → ℝ) x⟫) (spatialMeasure a b) :=
      L2.integrable_inner (𝕜 := ℝ) (w i - p i) (y i - p i)
    have hint_rhs : Integrable (fun x ↦ lam₀ i * (y i x - p i x)) (spatialMeasure a b) :=
      ((integrable_spatialL2 a b (y i)).sub (integrable_spatialL2 a b (p i))).const_mul (lam₀ i)
    have hle := integral_mono_ae hint_lhs hint_rhs hae_nonpos
    rw [integral_const_mul,
      integral_sub (integrable_spatialL2 a b (y i)) (integrable_spatialL2 a b (p i))] at hle
    have hy1 : ∫ x, (y i : ℝ → ℝ) x ∂spatialMeasure a b = 1 :=
      admissibleDensitySet_integral_eq_one ((mem_admissibleMarketSet_iff.mp hy) i)
    have hp1 : ∫ x, (p i : ℝ → ℝ) x ∂spatialMeasure a b = 1 :=
      admissibleDensitySet_integral_eq_one ((mem_admissibleMarketSet_iff.mp hp_mem) i)
    rw [hy1, hp1, sub_self, mul_zero] at hle
    exact hle
  refine ⟨lam₀, ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun lam ⟨hlam, _⟩ ↦ ?_⟩
  · exact (congrArg (fun q : MarketL2 a b n ↦ q i) hp_proj).symm
  · exact (mem_admissibleMarketSet_iff_basis.mp (marketProjection_mem hab n w) i).1
  · refine PiLp.ext fun i ↦ ?_
    have hint : ∫ x in Icc a b, (marketProjection hab n w i : ℝ → ℝ) x = 1 :=
      admissibleDensitySet_integral_eq_one
        ((mem_admissibleMarketSet_iff.mp (marketProjection_mem hab n w)) i)
    have hae_lam : (marketProjection hab n w i : ℝ → ℝ) =ᵐ[spatialMeasure a b]
        fun x ↦ max (w i x - lam i) 0 := by
      rw [hlam i]
      filter_upwards [Lp.coeFn_sup (w i - constL2 a b (lam i)) 0,
        Lp.coeFn_sub (w i) (constL2 a b (lam i)), coeFn_constL2 a b (lam i),
        Lp.coeFn_zero ℝ 2 (spatialMeasure a b)] with x hsup hsub hconst h0
      have hpt : (((w i - constL2 a b (lam i)) ⊔ 0 : SpatialL2 a b) : ℝ → ℝ) x =
          max (w i x - lam i) 0 := by
        rw [hsup, Pi.sup_apply, hsub, Pi.sub_apply, hconst, h0, Pi.zero_apply]
      exact hpt
    have hg_eq : densityThresholdFn a b (w i) (lam i) = 1 := by
      change ∫ x, max (w i x - lam i) 0 ∂spatialMeasure a b = 1
      rw [← integral_congr_ae hae_lam]
      exact hint
    exact eq_densityThreshold_of_eq_one hab (w i) hg_eq

/-- Explicit formula for the unique water-filling multiplier `λ` of `marketProjection hab n w`. -/
theorem marketProjection_eq_orthantProj_explicit {a b : ℝ} (hab : a < b) (n : ℕ)
    (w : MarketL2 a b n) (i : Fin n) :
    marketProjection hab n w i = (w i - constL2 a b (densityThreshold hab (w i))) ⊔ 0 := by
  obtain ⟨lam, ⟨hlam, -⟩, huniq⟩ := marketProjection_eq_orthantProj hab n w
  have hint : ∀ j, densityThresholdFn a b (w j) (lam j) = 1 := by
    intro j
    have hj := hlam j
    have hae : (marketProjection hab n w j : ℝ → ℝ) =ᵐ[spatialMeasure a b]
        fun x ↦ max (w j x - lam j) 0 := by
      rw [hj]
      filter_upwards [Lp.coeFn_sup (w j - constL2 a b (lam j)) 0,
        Lp.coeFn_sub (w j) (constL2 a b (lam j)), coeFn_constL2 a b (lam j),
        Lp.coeFn_zero ℝ 2 (spatialMeasure a b)] with x hsup hsub hconst h0
      have hpt : (((w j - constL2 a b (lam j)) ⊔ 0 : SpatialL2 a b) : ℝ → ℝ) x =
          max (w j x - lam j) 0 := by
        rw [hsup, Pi.sup_apply, hsub, Pi.sub_apply, hconst, h0, Pi.zero_apply]
      exact hpt
    change ∫ x, max (w j x - lam j) 0 ∂spatialMeasure a b = 1
    rw [← integral_congr_ae hae]
    exact admissibleDensitySet_integral_eq_one
      ((mem_admissibleMarketSet_iff.mp (marketProjection_mem hab n w)) j)
  have heq : lam i = densityThreshold hab (w i) := eq_densityThreshold_of_eq_one hab (w i) (hint i)
  rw [← heq]
  exact hlam i

/-- Water-filling Lagrange multiplier vector `λ^{(m)} ∈ ℝ^n` at step `m` of `projAffineIterSeq`. -/
@[expose]
noncomputable def projAffineLagrangeSeq {a b : ℝ} (hab : a < b) {n : ℕ}
    (P : MarketL2 a b n →L[ℝ] MarketL2 a b n) (Q : MarketL2 a b n) (ε₀ : ℝ)
    (u₀ : MarketL2 a b n) (m : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    let u_m := projAffineIterSeq hab P Q ε₀ u₀ m
    densityThreshold hab ((u_m - ε₀ • (P u_m + Q)) i)

/-- Definitional unfolding of `projAffineLagrangeSeq`. -/
theorem projAffineLagrangeSeq_def {a b : ℝ} (hab : a < b) {n : ℕ}
    (P : MarketL2 a b n →L[ℝ] MarketL2 a b n) (Q : MarketL2 a b n) (ε₀ : ℝ)
    (u₀ : MarketL2 a b n) (m : ℕ) :
    projAffineLagrangeSeq hab P Q ε₀ u₀ m =
      WithLp.toLp 2 fun i ↦
        densityThreshold hab
          ((projAffineIterSeq hab P Q ε₀ u₀ m -
            ε₀ • (P (projAffineIterSeq hab P Q ε₀ u₀ m) + Q)) i) :=
  rfl

/-- Water-filling representation of the `(m + 1)`-th iterate
`projAffineIterSeq hab P Q ε₀ u₀ (m + 1)` with unique multiplier
`λ^{(m)} = projAffineLagrangeSeq hab P Q ε₀ u₀ m` and repaired sign
`u_λ^{(m)} = u^{(m)} - ε₀ • (P u^{(m)} + Q) - vecConstL2 a b λ^{(m)}`. -/
theorem projAffineIterSeq_succ_eq_waterFilling {a b : ℝ} (hab : a < b) {n : ℕ}
    (P : MarketL2 a b n →L[ℝ] MarketL2 a b n) (Q : MarketL2 a b n) (ε₀ : ℝ)
    (u₀ : MarketL2 a b n) (m : ℕ) :
    let u_m := projAffineIterSeq hab P Q ε₀ u₀ m
    let u_next := projAffineIterSeq hab P Q ε₀ u₀ (m + 1)
    let lam := projAffineLagrangeSeq hab P Q ε₀ u₀ m
    (∀ i : Fin n,
      u_next i = ((u_m - ε₀ • (P u_m + Q) - vecConstL2 a b lam) i) ⊔ 0) ∧
    (∀ i : Fin n, ⟪u_next, marketBasisConst a b n i⟫ = 1) ∧
    ∀ lam' : EuclideanSpace ℝ (Fin n),
      (∀ i : Fin n, u_next i = ((u_m - ε₀ • (P u_m + Q) - vecConstL2 a b lam') i) ⊔ 0) →
        lam' = lam := by
  intro u_m u_next lam
  have hnext : u_next = marketProjection hab n (u_m - ε₀ • (P u_m + Q)) := by
    rw [show u_next = projAffineIterSeq hab P Q ε₀ u₀ (m + 1) from rfl,
      projAffineIterSeq_succ, projAffineStep_def]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun lam' hlam' ↦ ?_⟩
  · change u_next i = ((u_m - ε₀ • (P u_m + Q)) i - vecConstL2 a b lam i) ⊔ 0
    rw [hnext, marketProjection_eq_orthantProj_explicit hab n _ i, vecConstL2_apply]
    rfl
  · rw [hnext]
    exact (mem_admissibleMarketSet_iff_basis.mp (marketProjection_mem hab n _) i).1
  · obtain ⟨lam_u, -, huniq⟩ := marketProjection_eq_orthantProj hab n (u_m - ε₀ • (P u_m + Q))
    have hbasis : ∀ i, ⟪marketProjection hab n (u_m - ε₀ • (P u_m + Q)),
        marketBasisConst a b n i⟫ = 1 := fun i ↦
      (mem_admissibleMarketSet_iff_basis.mp (marketProjection_mem hab n _) i).1
    have h1 : lam' = lam_u := huniq lam' ⟨fun i ↦ by
        rw [← hnext, hlam' i, PiLp.sub_apply, vecConstL2_apply], hbasis⟩
    have h2 : lam = lam_u := huniq lam ⟨fun i ↦ by
        rw [← hnext, hnext, marketProjection_eq_orthantProj_explicit hab n _ i]
        rfl, hbasis⟩
    exact h1.trans h2.symm

/-- Convergence of the water-filling multipliers `projAffineLagrangeSeq hab P Q ε₀ u₀` to the
unique equilibrium multiplier vector `λ` satisfying the fixed-point water-filling equation. -/
theorem tendsto_projAffineLagrangeSeq {a b : ℝ} (hab : a < b) {n : ℕ} [NeZero n]
    {ε_P : ℝ} (hεP : 0 < ε_P) {P : MarketL2 a b n →L[ℝ] MarketL2 a b n}
    (hP : IsCoerciveOperator ε_P P) (Q : MarketL2 a b n) {ε₀ : ℝ}
    (hε₀ : ε₀ ∈ Ioo 0 (2 * ε_P * ‖P‖⁻¹ ^ 2)) (u₀ : MarketL2 a b n)
    {u : MarketL2 a b n} (hu : projAffineStep hab P Q ε₀ u = u) :
    ∃! lam : EuclideanSpace ℝ (Fin n),
      (∀ i : Fin n, u i = ((u - ε₀ • (P u + Q) - vecConstL2 a b lam) i) ⊔ 0) ∧
      (∀ i : Fin n, ⟪u, marketBasisConst a b n i⟫ = 1) ∧
      Tendsto (projAffineLagrangeSeq hab P Q ε₀ u₀) atTop (𝓝 lam) := by
  let lam : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i ↦ densityThreshold hab ((u - ε₀ • (P u + Q)) i)
  have hu_proj : u = marketProjection hab n (u - ε₀ • (P u + Q)) := hu.symm
  have htend_u : Tendsto (projAffineIterSeq hab P Q ε₀ u₀) atTop (𝓝 u) :=
    tendsto_projAffineIterSeq hab hεP hP Q hε₀ u₀ hu
  have htend_w : Tendsto (fun m ↦ projAffineIterSeq hab P Q ε₀ u₀ m -
      ε₀ • (P (projAffineIterSeq hab P Q ε₀ u₀ m) + Q)) atTop (𝓝 (u - ε₀ • (P u + Q))) :=
    htend_u.sub ((P.continuous.tendsto u |>.comp htend_u |>.add tendsto_const_nhds).const_smul ε₀)
  have htend_lam : Tendsto (projAffineLagrangeSeq hab P Q ε₀ u₀) atTop (𝓝 lam) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).continuousAt.tendsto.comp ?_
    rw [tendsto_pi_nhds]
    intro i
    exact (continuous_densityThreshold hab).continuousAt.tendsto.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ SpatialL2 a b) i).continuousAt.tendsto.comp
        htend_w)
  obtain ⟨lam_u, ⟨hlam_u, hbasis_u⟩, huniq_u⟩ :=
    marketProjection_eq_orthantProj hab n (u - ε₀ • (P u + Q))
  have hlam_eq : lam = lam_u := huniq_u lam ⟨fun i ↦ by
      rw [marketProjection_eq_orthantProj_explicit hab n _ i],
    fun i ↦ (mem_admissibleMarketSet_iff_basis.mp
      (marketProjection_mem hab n (u - ε₀ • (P u + Q))) i).1⟩
  refine ⟨lam, ⟨fun i ↦ ?_, fun i ↦ ?_, htend_lam⟩, fun lam' ⟨hlam', _⟩ ↦ ?_⟩
  · conv_lhs => rw [hu_proj]
    change marketProjection hab n (u - ε₀ • (P u + Q)) i =
      ((u - ε₀ • (P u + Q)) i - vecConstL2 a b lam i) ⊔ 0
    rw [marketProjection_eq_orthantProj_explicit hab n _ i, vecConstL2_apply]
  · rw [hu_proj]
    exact (mem_admissibleMarketSet_iff_basis.mp (marketProjection_mem hab n _) i).1
  · rw [hlam_eq]
    refine huniq_u lam' ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [← hu_proj, hlam' i, PiLp.sub_apply, vecConstL2_apply]
    · rw [← hu_proj]
      exact (mem_admissibleMarketSet_iff_basis.mp
        (hu_proj ▸ marketProjection_mem hab n (u - ε₀ • (P u + Q))) i).1

/-- Water-filling Lagrange multiplier sequence `λ^{(m)} ∈ ℝ^n` for the noncooperative game `G`. -/
@[expose]
noncomputable def nneLagrangeSeq {a b s T : ℝ} (hab : a < b) {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) (ε₀ : ℝ) (m : ℕ) : EuclideanSpace ℝ (Fin n) :=
  projAffineLagrangeSeq hab (nneGameOperator G hsT) (gamePayoffConst G hsT) ε₀
    (WithLp.toLp 2 fun _ ↦ constL2 a b 1) m

/-- Definitional unfolding of `nneLagrangeSeq`. -/
theorem nneLagrangeSeq_def {a b s T : ℝ} (hab : a < b) {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) (ε₀ : ℝ) (m : ℕ) :
    nneLagrangeSeq hab G hsT ε₀ m =
      projAffineLagrangeSeq hab (nneGameOperator G hsT) (gamePayoffConst G hsT) ε₀
        (WithLp.toLp 2 fun _ ↦ constL2 a b 1) m :=
  rfl

/-- Water-filling characterization of `nneIterSeq` with unique multiplier `nneLagrangeSeq`. -/
theorem nneIterSeq_succ_eq_waterFilling {a b s T : ℝ} (hab : a < b) {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) (ε₀ : ℝ) (m : ℕ) :
    let u_m := nneIterSeq hab G hsT ε₀ m
    let u_next := nneIterSeq hab G hsT ε₀ (m + 1)
    let lam := nneLagrangeSeq hab G hsT ε₀ m
    (∀ i : Fin n,
      u_next i = ((u_m - ε₀ • (nneGameOperator G hsT u_m + gamePayoffConst G hsT) -
        vecConstL2 a b lam) i) ⊔ 0) ∧
    (∀ i : Fin n, ⟪u_next, marketBasisConst a b n i⟫ = 1) ∧
    ∀ lam' : EuclideanSpace ℝ (Fin n),
      (∀ i : Fin n,
        u_next i = ((u_m - ε₀ • (nneGameOperator G hsT u_m + gamePayoffConst G hsT) -
          vecConstL2 a b lam') i) ⊔ 0) →
        lam' = lam :=
  projAffineIterSeq_succ_eq_waterFilling hab (nneGameOperator G hsT) (gamePayoffConst G hsT) ε₀
    (WithLp.toLp 2 fun _ ↦ constL2 a b 1) m

/-- Convergence of the noncooperative differential game Lagrange multiplier sequence
`nneLagrangeSeq hab G hsT ε₀` to the unique equilibrium multiplier solving the fixed-point
water-filling equation. -/
theorem tendsto_nneLagrangeSeq {a b s T : ℝ} (hab : a < b) {n : ℕ} [NeZero n]
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) {ε_P : ℝ} (hεP : 0 < ε_P)
    (hP : IsCoerciveOperator ε_P (nneGameOperator G hsT))
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Ioo 0 (2 * ε_P * ‖nneGameOperator G hsT‖⁻¹ ^ 2))
    {u : MarketL2 a b n} (hu : nneStepMap hab G hsT ε₀ u = u) :
    ∃! lam : EuclideanSpace ℝ (Fin n),
      (∀ i : Fin n,
        u i = ((u - ε₀ • (nneGameOperator G hsT u + gamePayoffConst G hsT) -
          vecConstL2 a b lam) i) ⊔ 0) ∧
      (∀ i : Fin n, ⟪u, marketBasisConst a b n i⟫ = 1) ∧
      Tendsto (nneLagrangeSeq hab G hsT ε₀) atTop (𝓝 lam) :=
  tendsto_projAffineLagrangeSeq hab hεP hP (gamePayoffConst G hsT) hε₀ _ hu

/-! ### Errata Item 2: Sign of `ε₀ • Q` and `λ^{(m)}` in the Water-Filling Formula -/

/-- Bounded continuous representative of `x ↦ 4x - 2` clamped to `[-2, 2]`. -/
@[expose]
noncomputable def linearPayoffBCF : BoundedContinuousFunction ℝ ℝ :=
  ⟨⟨fun x : ℝ ↦ max (-2 : ℝ) (min 2 (4 * x - 2)), by fun_prop⟩, 4, fun x y ↦ by
    rw [Real.dist_eq]
    have h1 : |max (-2 : ℝ) (min 2 (4 * x - 2))| ≤ 2 :=
      abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have h2 : |max (-2 : ℝ) (min 2 (4 * y - 2))| ≤ 2 :=
      abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    linarith [abs_sub (max (-2 : ℝ) (min 2 (4 * x - 2))) (max (-2 : ℝ) (min 2 (4 * y - 2)))]⟩

/-- Spatial payoff `x ↦ 4x - 2` embedded in `SpatialL2 0 1` for `nneSignErratumGame`. -/
@[expose]
noncomputable def linearPayoffL2 : SpatialL2 0 1 :=
  BoundedContinuousFunction.toLp 2 (spatialMeasure 0 1) ℝ linearPayoffBCF

private lemma linearPayoffL2_coeFn :
    (linearPayoffL2 : ℝ → ℝ) =ᵐ[spatialMeasure 0 1] fun x ↦ 4 * x - 2 := by
  have h1 := BoundedContinuousFunction.coeFn_toLp 2 (spatialMeasure 0 1) ℝ linearPayoffBCF
  have hmem : ∀ᵐ x ∂spatialMeasure 0 1, x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  filter_upwards [h1, hmem] with x hx hIcc
  have hdef : (linearPayoffL2 : ℝ → ℝ) x = linearPayoffBCF x := hx
  rw [hdef]
  simp only [linearPayoffBCF, BoundedContinuousFunction.coe_mk]
  have hlo : -2 ≤ 4 * x - 2 := by linarith [hIcc.1]
  have hhi : 4 * x - 2 ≤ 2 := by linarith [hIcc.2]
  rw [min_eq_right hhi, max_eq_right hlo]

/-- One-market game with non-constant `Q(x) = 4x - 2` on `[0, 1]` and `P = id`, demonstrating the
necessity of subtracting `ε₀ • Q` and `λ^{(m)}` in the water-filling projection formula. -/
@[expose]
noncomputable def nneSignErratumGame : DifferentialGame 0 1 0 1 1 where
  stateOp := fun _ ↦ ContinuousMap.const _ 0
  controlOp := fun _ _ ↦ ContinuousMap.const _ 0
  drift := fun _ ↦ ContinuousMap.const _ 0
  initDemand := fun _ ↦ 0
  basePayoff := fun _ ↦ linearPayoffL2
  runningStatePayoff := fun _ ↦ ContinuousMap.const _ 0
  runningControlPayoff := fun _ ↦ ContinuousMap.const _ (ContinuousLinearMap.id ℝ (SpatialL2 0 1))
  terminalPayoff := fun _ ↦ 0

private lemma backwardOperator_nneSignErratumGame :
    backwardOperator nneSignErratumGame zero_le_one 0 = ContinuousMap.const _ 0 := by
  symm
  refine eq_backwardOperator_of_isBackwardStrongSolution ?_
  rw [isBackwardStrongSolution_iff_iccIntegral]
  intro t
  have hcurve : backwardDriftCurve nneSignErratumGame 0 (ContinuousMap.const _ 0) = 0 := by
    refine ContinuousMap.ext fun τ ↦ ?_
    simp [backwardDriftCurve_apply, nneSignErratumGame]
  rw [hcurve, iccIntegral_zero, add_zero]
  rfl

private lemma nneGameOperator_nneSignErratumGame :
    nneGameOperator nneSignErratumGame zero_le_one =
      ContinuousLinearMap.id ℝ (MarketL2 0 1 1) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  have hbw := backwardOperator_nneSignErratumGame
  rw [nneGameOperator_apply_coord]
  change (∑ j : Fin 1, iccIntegral zero_le_one
      ⟨fun t ↦ backwardOperator nneSignErratumGame zero_le_one 0 t
          (nneSignErratumGame.controlOp 0 j t (u j)),
        by fun_prop⟩ 0 1) +
      iccIntegral zero_le_one
        ⟨fun t ↦ nneSignErratumGame.runningControlPayoff 0 t (u 0), by fun_prop⟩ 0 1 = u 0
  rw [Finset.univ_unique, Finset.sum_singleton]
  have h0 :
      (⟨fun t ↦ backwardOperator nneSignErratumGame zero_le_one 0 t
          (nneSignErratumGame.controlOp 0 default t (u default)),
        by fun_prop⟩ : C(Icc (0 : ℝ) 1, SpatialL2 0 1)) = 0 := by
    refine ContinuousMap.ext fun t ↦ ?_
    rw [hbw]
    simp [nneSignErratumGame]
  have hid : (⟨fun t ↦ nneSignErratumGame.runningControlPayoff 0 t (u 0),
      by fun_prop⟩ : C(Icc (0 : ℝ) 1, SpatialL2 0 1)) = ContinuousMap.const _ (u 0) := by
    refine ContinuousMap.ext fun _ ↦ ?_
    simp [nneSignErratumGame]
  rw [h0, iccIntegral_zero, zero_add, hid, iccIntegral_const]
  simp

private lemma gamePayoffConst_nneSignErratumGame :
    gamePayoffConst nneSignErratumGame zero_le_one = WithLp.toLp 2 (fun _ ↦ linearPayoffL2) := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  have hbw := backwardOperator_nneSignErratumGame
  rw [gamePayoffConst_apply]
  have hdrift0 :
      (⟨fun t ↦ backwardOperator nneSignErratumGame zero_le_one 0 t
          (nneSignErratumGame.drift 0 t),
        by fun_prop⟩ : C(Icc (0 : ℝ) 1, SpatialL2 0 1)) = 0 := by
    refine ContinuousMap.ext fun t ↦ ?_
    rw [hbw]
    simp [nneSignErratumGame]
  change nneSignErratumGame.basePayoff 0 +
      backwardOperator nneSignErratumGame zero_le_one 0 ⟨0, left_mem_Icc.mpr zero_le_one⟩
        (nneSignErratumGame.initDemand 0) +
      iccIntegral zero_le_one
        ⟨fun t ↦ backwardOperator nneSignErratumGame zero_le_one 0 t
            (nneSignErratumGame.drift 0 t), by fun_prop⟩ 0 1 = linearPayoffL2
  rw [hdrift0, iccIntegral_zero, hbw]
  simp [nneSignErratumGame]

/-- For `nneSignErratumGame` with `P = id`, `ε₀ = 1 ∈ (0, 2)`, and `u₀ = constL2 0 1 1`, there
exists no multiplier `λ : EuclideanSpace ℝ (Fin 1)` such that
`((u₀ - ε₀ • P u₀ + ε₀ • Q + vecConstL2 0 1 λ) 0) ⊔ 0 = nneStepMap ... 1 u₀ 0`. -/
theorem not_exists_lagrange_add_const_eq_nneStepMap :
    let P := nneGameOperator nneSignErratumGame zero_le_one
    let Q := gamePayoffConst nneSignErratumGame zero_le_one
    let u₀ : MarketL2 0 1 1 := WithLp.toLp 2 fun _ ↦ constL2 0 1 1
    let ε₀ : ℝ := 1
    IsCoerciveOperator 1 P ∧
      ε₀ ∈ Ioo 0 (2 * 1 * ‖P‖⁻¹ ^ 2) ∧
      u₀ ∈ admissibleMarketSet 0 1 1 ∧
      ¬ ∃ lam : EuclideanSpace ℝ (Fin 1),
        ((u₀ - ε₀ • P u₀ + ε₀ • Q + vecConstL2 0 1 lam) 0 ⊔ 0) =
          nneStepMap (zero_lt_one (α := ℝ)) nneSignErratumGame zero_le_one ε₀ u₀ 0 := by
  intro P Q u₀ ε₀
  have hP_id : P = ContinuousLinearMap.id ℝ (MarketL2 0 1 1) := nneGameOperator_nneSignErratumGame
  have hcoer : IsCoerciveOperator 1 P := by
    rw [isCoerciveOperator_iff, hP_id]
    intro Z
    rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul]
  have hP_norm : ‖P‖ = 1 := by
    have hnt := nontrivial_marketL2 (zero_lt_one (α := ℝ)) (n := 1)
    rw [hP_id, ContinuousLinearMap.norm_id]
  have hε₀_mem : ε₀ ∈ Ioo 0 (2 * 1 * ‖P‖⁻¹ ^ 2) := by
    rw [hP_norm]
    norm_num [ε₀]
  have hu₀_mem : u₀ ∈ admissibleMarketSet 0 1 1 := by
    rw [mem_admissibleMarketSet_iff]
    intro i
    fin_cases i
    simpa [u₀] using constL2_inv_sub_mem_admissibleDensitySet (zero_lt_one (α := ℝ))
  refine ⟨hcoer, hε₀_mem, hu₀_mem, ?_⟩
  rintro ⟨lam, hlam⟩
  have hQ0 : Q 0 = linearPayoffL2 := by
    change gamePayoffConst nneSignErratumGame zero_le_one 0 = linearPayoffL2
    rw [gamePayoffConst_nneSignErratumGame]
  have hstep : nneStepMap (zero_lt_one (α := ℝ)) nneSignErratumGame zero_le_one ε₀ u₀ 0 =
      (-linearPayoffL2 - constL2 0 1
        (densityThreshold (zero_lt_one (α := ℝ)) (-linearPayoffL2))) ⊔ 0 := by
    rw [nneStepMap_def, projAffineStep_def, marketProjection_eq_orthantProj_explicit]
    have hw : (u₀ - ε₀ • (P u₀ + Q)) 0 = -linearPayoffL2 := by
      rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, hP_id, ContinuousLinearMap.id_apply,
        one_smul, hQ0]
      change constL2 0 1 1 - (constL2 0 1 1 + linearPayoffL2) = -linearPayoffL2
      abel
    rw [hw]
  have hlhs : ((u₀ - ε₀ • P u₀ + ε₀ • Q + vecConstL2 0 1 lam) 0 ⊔ 0) =
      (linearPayoffL2 + constL2 0 1 (lam 0)) ⊔ 0 := by
    rw [PiLp.add_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
      hP_id, ContinuousLinearMap.id_apply, one_smul, one_smul, hQ0, vecConstL2_apply]
    change (constL2 0 1 1 - constL2 0 1 1 + linearPayoffL2 + constL2 0 1 (lam 0)) ⊔ 0 = _
    rw [sub_self, zero_add]
  rw [hstep, hlhs] at hlam
  set σ : ℝ := densityThreshold (zero_lt_one (α := ℝ)) (-linearPayoffL2)
  have hσ_eq : σ = 2 - 2 * Real.sqrt 2 := by
    symm
    refine eq_densityThreshold_of_eq_one (zero_lt_one (α := ℝ)) (-linearPayoffL2) ?_
    rw [densityThresholdFn_def]
    have hae : (fun x ↦ max (((-linearPayoffL2 : SpatialL2 0 1) : ℝ → ℝ) x -
        (2 - 2 * Real.sqrt 2)) 0) =ᵐ[spatialMeasure 0 1]
        fun x ↦ max (2 - 4 * x - (2 - 2 * Real.sqrt 2)) 0 := by
      filter_upwards [Lp.coeFn_neg linearPayoffL2, linearPayoffL2_coeFn] with x hneg hx
      have hneg' : ((-linearPayoffL2 : SpatialL2 0 1) : ℝ → ℝ) x = -(linearPayoffL2 : ℝ → ℝ) x :=
        hneg
      rw [hneg', hx]
      ring_nf
    change ∫ x, max (((-linearPayoffL2 : SpatialL2 0 1) : ℝ → ℝ) x -
      (2 - 2 * Real.sqrt 2)) 0 ∂spatialMeasure 0 1 = 1
    rw [integral_congr_ae hae]
    have hsplit : (fun x ↦ max (2 - 4 * x - (2 - 2 * Real.sqrt 2)) 0) =ᵐ[spatialMeasure 0 1]
        (Icc (0 : ℝ) (Real.sqrt 2 / 2)).indicator
          (fun x ↦ 2 - 4 * x - (2 - 2 * Real.sqrt 2)) := by
      have hmem : ∀ᵐ x ∂spatialMeasure 0 1, x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
      filter_upwards [hmem] with x hx
      by_cases hxle : x ≤ Real.sqrt 2 / 2
      · have hxIcc : x ∈ Icc (0 : ℝ) (Real.sqrt 2 / 2) := ⟨hx.1, hxle⟩
        rw [Set.indicator_of_mem hxIcc, max_eq_left]
        linarith
      · have hxnot : x ∉ Icc (0 : ℝ) (Real.sqrt 2 / 2) := fun h ↦ hxle h.2
        rw [Set.indicator_of_notMem hxnot, max_eq_right]
        linarith
    have hc_le : Real.sqrt 2 / 2 ≤ 1 := by
      have hsq : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      linarith
    have hc_pos : 0 < Real.sqrt 2 / 2 := by positivity
    rw [integral_congr_ae hsplit, integral_indicator measurableSet_Icc, Measure.restrict_restrict
      measurableSet_Icc]
    have hinter : Icc (0 : ℝ) (Real.sqrt 2 / 2) ∩ Icc (0 : ℝ) 1 =
        Icc (0 : ℝ) (Real.sqrt 2 / 2) :=
      inter_eq_left.mpr (Icc_subset_Icc_right hc_le)
    rw [hinter, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hc_pos.le]
    let c : ℝ := Real.sqrt 2 / 2
    have hint : ∫ x in (0 : ℝ)..c, (2 - 4 * x - (2 - 2 * Real.sqrt 2)) =
        (2 * Real.sqrt 2) * c - 4 * (c ^ 2 / 2) := by
      have hrew : (fun x : ℝ ↦ 2 - 4 * x - (2 - 2 * Real.sqrt 2)) =
          fun x ↦ 2 * Real.sqrt 2 - 4 * x := by
        ext x
        ring
      have hx_int : ∫ x in (0 : ℝ)..c, x = c ^ 2 / 2 := by
        have hcomp : ∫ x in (0 : ℝ)..c, (c - x) = ∫ x in (0 : ℝ)..c, x := by
          simpa [sub_zero, sub_self] using
            intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x) c (a := 0) (b := c)
        have hadd := intervalIntegral.integral_add (f := fun x : ℝ ↦ x) (g := fun x : ℝ ↦ c - x)
          (continuous_id.intervalIntegrable (μ := volume) 0 c)
          ((continuous_const.sub continuous_id).intervalIntegrable (μ := volume) 0 c)
        have hsum : (fun x : ℝ ↦ x + (c - x)) = fun _ ↦ c := by
          ext x
          ring
        rw [hcomp, hsum, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hadd
        linarith
      rw [hrew, intervalIntegral.integral_sub (f := fun _ : ℝ ↦ 2 * Real.sqrt 2)
          (g := fun x : ℝ ↦ 4 * x) (continuous_const.intervalIntegrable _ _)
          ((continuous_const.mul continuous_id).intervalIntegrable _ _),
        intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul (f := fun x : ℝ ↦ x) (μ := volume),
        hx_int]
      ring
    rw [hint]
    dsimp only [c]
    have hsqrt_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hexpand : 2 * Real.sqrt 2 * (Real.sqrt 2 / 2) - 4 * ((Real.sqrt 2 / 2) ^ 2 / 2) =
        (Real.sqrt 2) ^ 2 / 2 := by
      ring
    rw [hexpand, hsqrt_sq]
    norm_num
  have hae_eq : (((linearPayoffL2 + constL2 0 1 (lam 0)) ⊔ 0 : SpatialL2 0 1) : ℝ → ℝ)
      =ᵐ[spatialMeasure 0 1]
      (((-linearPayoffL2 - constL2 0 1 σ) ⊔ 0 : SpatialL2 0 1) : ℝ → ℝ) := by
    rw [hlam]
  have hae_formula : (fun x : ℝ ↦ max (4 * x - 2 + lam 0) 0) =ᵐ[spatialMeasure 0 1]
      fun x : ℝ ↦ max (2 - 4 * x - σ) 0 := by
    filter_upwards [hae_eq,
      Lp.coeFn_sup (linearPayoffL2 + constL2 0 1 (lam 0)) 0,
      Lp.coeFn_add linearPayoffL2 (constL2 0 1 (lam 0)), coeFn_constL2 0 1 (lam 0),
      Lp.coeFn_sup (-linearPayoffL2 - constL2 0 1 σ) 0,
      Lp.coeFn_sub (-linearPayoffL2) (constL2 0 1 σ),
      Lp.coeFn_neg linearPayoffL2, coeFn_constL2 0 1 σ,
      Lp.coeFn_zero ℝ 2 (spatialMeasure 0 1), linearPayoffL2_coeFn]
      with x hx hsup1 hadd1 hc1 hsup2 hsub2 hneg2 hc2 h0 hlin
    have hsup1' : (((linearPayoffL2 + constL2 0 1 (lam 0)) ⊔ 0 : SpatialL2 0 1) : ℝ → ℝ) x =
        max (((linearPayoffL2 + constL2 0 1 (lam 0) : SpatialL2 0 1) : ℝ → ℝ) x)
          ((0 : SpatialL2 0 1) x) := hsup1
    have hadd1' : ((linearPayoffL2 + constL2 0 1 (lam 0) : SpatialL2 0 1) : ℝ → ℝ) x =
        linearPayoffL2 x + constL2 0 1 (lam 0) x := hadd1
    have hl : (((linearPayoffL2 + constL2 0 1 (lam 0)) ⊔ 0 : SpatialL2 0 1) : ℝ → ℝ) x =
        max (4 * x - 2 + lam 0) 0 := by
      rw [hsup1', hadd1', hlin, hc1, h0]
      rfl
    have hsup2' : (((-linearPayoffL2 - constL2 0 1 σ) ⊔ 0 : SpatialL2 0 1) : ℝ → ℝ) x =
        max (((-linearPayoffL2 - constL2 0 1 σ : SpatialL2 0 1) : ℝ → ℝ) x)
          ((0 : SpatialL2 0 1) x) := hsup2
    have hsub2' : ((-linearPayoffL2 - constL2 0 1 σ : SpatialL2 0 1) : ℝ → ℝ) x =
        ((-linearPayoffL2 : SpatialL2 0 1) : ℝ → ℝ) x - constL2 0 1 σ x := hsub2
    have hneg2' : ((-linearPayoffL2 : SpatialL2 0 1) : ℝ → ℝ) x = -linearPayoffL2 x := hneg2
    have hr : (((-linearPayoffL2 - constL2 0 1 σ) ⊔ 0 : SpatialL2 0 1) : ℝ → ℝ) x =
        max (2 - 4 * x - σ) 0 := by
      rw [hsup2', hsub2', hneg2', hlin, hc2, h0]
      simp only [Pi.zero_apply]
      ring_nf
    rw [← hl, ← hr, hx]
  rcases le_or_gt (lam 0) 0 with hlam_le | hlam_pos
  · have hnull : ∀ᵐ x ∂spatialMeasure 0 1, x ∉ Ioo (0 : ℝ) (1 / 4) := by
      filter_upwards [hae_formula] with x hx hxIoo
      have hsqrt1 : 1 < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      have hpos : 0 < max (2 - 4 * x - σ) 0 := by
        rw [hσ_eq]
        exact lt_max_of_lt_left (by linarith [hxIoo.2])
      have hzero : max (4 * x - 2 + lam 0) 0 = 0 := by
        rw [max_eq_right]
        linarith [hxIoo.2]
      linarith
    have h0 : spatialMeasure 0 1 (Ioo (0 : ℝ) (1 / 4)) = 0 :=
      measure_mono_null (fun _ hx ↦ not_not.mpr hx) (ae_iff.mp hnull)
    have hinter : Ioo (0 : ℝ) (1 / 4) ∩ Icc (0 : ℝ) 1 = Ioo (0 : ℝ) (1 / 4) :=
      inter_eq_left.mpr (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num)))
    change (volume.restrict (Icc (0 : ℝ) 1)) (Ioo (0 : ℝ) (1 / 4)) = 0 at h0
    rw [Measure.restrict_apply measurableSet_Ioo, hinter, Real.volume_Ioo] at h0
    norm_num at h0
  · have hpos_rhs' : ∀ x ∈ Ioo (99 / 100 : ℝ) 1, 2 - 4 * x - σ ≤ 0 := by
      intro x hx
      rw [hσ_eq]
      have hsq : Real.sqrt 2 < 29 / 20 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      linarith [hx.1]
    have hnull : ∀ᵐ x ∂spatialMeasure 0 1, x ∉ Ioo (99 / 100 : ℝ) 1 := by
      filter_upwards [hae_formula] with x hx hxIoo
      have hr : max (2 - 4 * x - σ) 0 = 0 := max_eq_right (hpos_rhs' x hxIoo)
      have hl : 0 < max (4 * x - 2 + lam 0) 0 := lt_max_of_lt_left (by linarith [hxIoo.1])
      linarith
    have h0 : spatialMeasure 0 1 (Ioo (99 / 100 : ℝ) 1) = 0 :=
      measure_mono_null (fun _ hx ↦ not_not.mpr hx) (ae_iff.mp hnull)
    have hinter : Ioo (99 / 100 : ℝ) 1 ∩ Icc (0 : ℝ) 1 = Ioo (99 / 100 : ℝ) 1 :=
      inter_eq_left.mpr (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num)))
    change (volume.restrict (Icc (0 : ℝ) 1)) (Ioo (99 / 100 : ℝ) 1) = 0 at h0
    rw [Measure.restrict_apply measurableSet_Ioo, hinter, Real.volume_Ioo] at h0
    norm_num at h0

end Papers.arxiv_2508_07623
