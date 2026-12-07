module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Martin, "Possibilistic inferential
   models: a review", arXiv:2507.09007 (v2), https://arxiv.org/abs/2507.09007, DOI:
   https://doi.org/10.1080/01621459.2025.2606127. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.InferentialModel.CredalSet
public import Papers.arxiv_2507_09007.Defs
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Statistics.Asymptotic.UniformSLLN
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Moments.Pi

/-!
# Gaussian Possibility Contours and Parametric Regularity Conditions

Gaussian possibility contours (`gaussianIMContour`, `stdGaussianIMContour`, built on
`ProbabilityTheory.gaussianPossibilityContour`) and single-observation parametric regularity classes
(`IsRegularIIDModel`, `HasTwiceDiffLikelihood`) for the possibilistic Bernstein-von Mises
asymptotics (`imreview.tex`, `arXiv:2507.09007v2`, Section 3.3.2, Theorem 3).

## Main declarations

- `Papers.arxiv_2507_09007.gaussianIMContour`, `Papers.arxiv_2507_09007.stdGaussianIMContour`,
  `Papers.arxiv_2507_09007.gaussianIMContour_eq_one_sub_cdf_chiSquared`,
  `Papers.arxiv_2507_09007.stdGaussianIMContour_eq_one_sub_cdf_chiSquared`,
  `Papers.arxiv_2507_09007.uniformContinuous_one_sub_cdf_chiSquared`
- `Papers.arxiv_2507_09007.iidLaw`, `Papers.arxiv_2507_09007.sampleDensity`,
  `Papers.arxiv_2507_09007.sampleLogLik`, `Papers.arxiv_2507_09007.sampleDeviance`,
  `Papers.arxiv_2507_09007.mleSeq`, `Papers.arxiv_2507_09007.possibilisticIMContourOnTT`
- `Papers.arxiv_2507_09007.IsRegularIIDModel`, `Papers.arxiv_2507_09007.HasTwiceDiffLikelihood`
- `Papers.arxiv_2507_09007.possibilisticIMContour_eq_measureReal_sampleDeviance_ge`,
  `Papers.arxiv_2507_09007.isStronglyValidContour_possibilisticIM_iid`,
  `Papers.arxiv_2507_09007.abs_log_density_increment_sub_score_le`,
  `Papers.arxiv_2507_09007.abs_integral_log_density_sub_score_add_quad_le`,
  `Papers.arxiv_2507_09007.integral_obsInfoOne_eq_fisherInfo`

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09007

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Gaussian Possibility Contours and Closed-Form Chi-Squared Representation -/

section GaussianContour

/-- The `d`-dimensional Gaussian possibility contour
`γ_{m, v}(y) = N_d(m, v){ w | g_{m, v}(w) ≤ g_{m, v}(y) }` (`gaussianPossibilityContour`). -/
def gaussianIMContour {d : ℕ} (m : EuclideanSpace ℝ (Fin d)) (v : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gaussianPossibilityContour m v y

lemma gaussianIMContour_def {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    (v : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    gaussianIMContour m v y = (multivariateGaussian m v).real
      {w | multivariateGaussianPDFReal m v w ≤ multivariateGaussianPDFReal m v y} :=
  gaussianPossibilityContour_apply m v y

@[simp, grind =]
lemma gaussianIMContour_eq_gaussianPossibilityContour {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    (v : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    gaussianIMContour m v y = gaussianPossibilityContour m v y := by rfl

/-- The standard `d`-dimensional Gaussian possibility contour `γ(u) = γ_{0, I_d}(u)`. -/
def stdGaussianIMContour {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : ℝ := gaussianIMContour 0 1 u

lemma stdGaussianIMContour_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    stdGaussianIMContour u = gaussianIMContour 0 1 u := by rfl

lemma stdGaussianIMContour_eq_gaussianIMContour {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    stdGaussianIMContour u = gaussianIMContour 0 1 u := by rfl

lemma gaussianIMContour_nonneg {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    (v : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gaussianIMContour m v y := by
  rw [gaussianIMContour_def]; exact measureReal_nonneg

lemma gaussianIMContour_le_one {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    (v : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    gaussianIMContour m v y ≤ 1 := by
  rw [gaussianIMContour_def]; exact measureReal_le_one

/-- At its mean vector `m`, the Gaussian possibility contour of `hv : v.PosDef` attains `1`. -/
theorem gaussianIMContour_self {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    {v : Matrix (Fin d) (Fin d) ℝ} (hv : v.PosDef) : gaussianIMContour m v m = 1 :=
  gaussianPossibilityContour_self m hv

@[simp, grind =]
theorem stdGaussianIMContour_zero {d : ℕ} :
    stdGaussianIMContour (0 : EuclideanSpace ℝ (Fin d)) = 1 :=
  gaussianIMContour_self 0 Matrix.PosDef.one

/-- For any covariance matrix `v`, `gaussianIMContour m v` is a possibility contour. -/
theorem isPossibilityContour_gaussianIMContour {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    (v : Matrix (Fin d) (Fin d) ℝ) :
    IsPossibilityContour (gaussianIMContour m v) :=
  isPossibilityContour_gaussianPossibilityContour m v

/-- The standard Gaussian contour `stdGaussianIMContour` is a possibility contour. -/
theorem isPossibilityContour_stdGaussianIMContour {d : ℕ} :
    IsPossibilityContour (stdGaussianIMContour (d := d)) :=
  isPossibilityContour_gaussianIMContour 0 1

/-- Survival probability of `chiSquaredMeasure d` at `t` equals
`1 - cdf (chiSquaredMeasure d) t`. -/
theorem measureReal_Ici_chiSquaredMeasure (d : ℕ) [NeZero d] (t : ℝ) :
    (chiSquaredMeasure d).real (Ici t) = 1 - cdf (chiSquaredMeasure d) t := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  let _ : IsProbabilityMeasure (chiSquaredMeasure d) :=
    isProbabilityMeasure_chiSquaredMeasure hd_pos.le
  let _ : NullSingletonClass (chiSquaredMeasure d) := nullSingletonClass_chiSquaredMeasure hd_pos
  exact (measureReal_congr Ioi_ae_eq_Ici.symm).trans (Measure.measureReal_Ioi_eq_one_sub_cdf _ t)

/-- **Closed-form chi-squared representation of `gaussianIMContour`**. -/
theorem gaussianIMContour_eq_one_sub_cdf_chiSquared {d : ℕ} [NeZero d]
    (m : EuclideanSpace ℝ (Fin d)) {v : Matrix (Fin d) (Fin d) ℝ} (hv : v.PosDef)
    (y : EuclideanSpace ℝ (Fin d)) :
    gaussianIMContour m v y = 1 - cdf (chiSquaredMeasure d) (mahalanobisForm v (y - m)) := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  simpa [Fintype.card_fin] using gaussianPossibilityContour_eq_one_sub_cdf_chiSquared m hv y

/-- **Closed-form chi-squared representation of `stdGaussianIMContour`**. -/
theorem stdGaussianIMContour_eq_one_sub_cdf_chiSquared {d : ℕ} [NeZero d]
    (u : EuclideanSpace ℝ (Fin d)) :
    stdGaussianIMContour u = 1 - cdf (chiSquaredMeasure d) (‖u‖ ^ 2) := by
  rw [stdGaussianIMContour_def,
    gaussianIMContour_eq_one_sub_cdf_chiSquared 0 Matrix.PosDef.one u, sub_zero,
    mahalanobisForm_one]

/-- Global uniform continuity of `t ↦ 1 - cdf (chiSquaredMeasure d) t` on `ℝ` for `d ≥ 1`. -/
theorem uniformContinuous_one_sub_cdf_chiSquared (d : ℕ) [NeZero d] :
    UniformContinuous fun t : ℝ ↦ 1 - cdf (chiSquaredMeasure d) t := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  let μ : Measure ℝ := chiSquaredMeasure d
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_chiSquaredMeasure hd_pos.le
  let _ : NullSingletonClass μ := nullSingletonClass_chiSquaredMeasure hd_pos
  have hcont : Continuous fun t : ℝ ↦ 1 - cdf μ t :=
    continuous_const.sub (Measure.continuous_cdf_of_noAtoms μ)
  rw [Metric.uniformContinuous_iff]; intro ε hε
  obtain ⟨a, ha⟩ := eventually_atBot.mp
    ((tendsto_cdf_atBot μ).eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 3)))
  obtain ⟨b, hb⟩ := eventually_atTop.mp
    ((tendsto_cdf_atTop μ).eventually (Metric.ball_mem_nhds 1 (by positivity : 0 < ε / 3)))
  let L : ℝ := min a 0 - 1; let U : ℝ := max b 0 + 1
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (L - 1) (U + 1))
      hcont.continuousOn) ε hε
  refine ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, fun x y hxy ↦ ?_⟩
  have hxy1 : |x - y| < 1 := (Real.dist_eq x y ▸ hxy).trans_le (min_le_right _ _)
  by_cases hxL : x < L
  · have h1 : |cdf μ x| < ε / 3 := by
      simpa [Real.dist_eq] using ha x (by dsimp [L] at hxL; linarith [min_le_left a 0])
    have h2 : |cdf μ y| < ε / 3 := by
      simpa [Real.dist_eq] using
        ha y (by dsimp [L] at hxL; linarith [min_le_left a 0, (abs_lt.mp hxy1).1])
    rw [Real.dist_eq, show (1 - cdf μ x) - (1 - cdf μ y) = cdf μ y - cdf μ x by ring]
    linarith [abs_sub (cdf μ y) (cdf μ x)]
  · by_cases hxU : U < x
    · have h1 : |cdf μ x - 1| < ε / 3 := by
        simpa [Real.dist_eq] using hb x (by dsimp [U] at hxU; linarith [le_max_left b 0])
      have h2 : |cdf μ y - 1| < ε / 3 := by
        simpa [Real.dist_eq] using
          hb y (by dsimp [U] at hxU; linarith [le_max_left b 0, (abs_lt.mp hxy1).2])
      rw [Real.dist_eq, show (1 - cdf μ x) - (1 - cdf μ y) = (cdf μ y - 1) - (cdf μ x - 1) by ring]
      linarith [abs_sub (cdf μ y - 1) (cdf μ x - 1)]
    · push Not at hxL hxU
      exact hδ₀ x ⟨by linarith, by linarith⟩
        y ⟨by linarith [(abs_lt.mp hxy1).2], by linarith [(abs_lt.mp hxy1).1]⟩
        (hxy.trans_le (min_le_left _ _))

end GaussianContour

/-! ### 2. Product-Sample Parametric Carriers and Single-Observation Regularity Classes -/

section IIDModelAndRegularity

variable {Z Θ : Type*}

/-- The `n`-fold i.i.d. product sampling law `P_θ^{⊗ n}` on `Fin n → Z`. -/
def iidLaw [MeasurableSpace Z] (P : Θ → Measure Z) (n : ℕ) (θ : Θ) : Measure (Fin n → Z) :=
  Measure.pi fun _ : Fin n ↦ P θ

lemma iidLaw_def [MeasurableSpace Z] (P : Θ → Measure Z) (n : ℕ) (θ : Θ) :
    iidLaw P n θ = Measure.pi fun _ : Fin n ↦ P θ := by rfl

instance isProbabilityMeasure_iidLaw [MeasurableSpace Z] (P : Θ → Measure Z) (n : ℕ) (θ : Θ)
    [IsProbabilityMeasure (P θ)] : IsProbabilityMeasure (iidLaw P n θ) := by
  rw [iidLaw_def]; infer_instance

/-- The `n`-sample product likelihood `p_n(θ, z^n) = ∏_{i=1}^n p_θ(z_i)`. -/
def sampleDensity (p : Θ → Z → ℝ) (n : ℕ) (θ : Θ) (z : Fin n → Z) : ℝ := ∏ i : Fin n, p θ (z i)

lemma sampleDensity_def (p : Θ → Z → ℝ) (n : ℕ) (θ : Θ) (z : Fin n → Z) :
    sampleDensity p n θ z = ∏ i : Fin n, p θ (z i) := by rfl

/-- The `n`-sample log-likelihood `ℓ_n(z^n, θ) = ∑_{i=1}^n log p_θ(z_i)`. -/
def sampleLogLik (p : Θ → Z → ℝ) (n : ℕ) (θ : Θ) (z : Fin n → Z) : ℝ :=
  ∑ i : Fin n, Real.log (p θ (z i))

lemma sampleLogLik_def (p : Θ → Z → ℝ) (n : ℕ) (θ : Θ) (z : Fin n → Z) :
    sampleLogLik p n θ z = ∑ i : Fin n, Real.log (p θ (z i)) := by rfl

lemma sampleDensity_pos {p : Θ → Z → ℝ} {n : ℕ} {θ : Θ} (hp : ∀ z, 0 < p θ z)
    (z : Fin n → Z) : 0 < sampleDensity p n θ z := Finset.prod_pos fun i _ ↦ hp (z i)

lemma exp_sampleLogLik_eq_sampleDensity {p : Θ → Z → ℝ} {n : ℕ} {θ : Θ}
    (hp : ∀ z, 0 < p θ z) (z : Fin n → Z) :
    Real.exp (sampleLogLik p n θ z) = sampleDensity p n θ z := by
  rw [sampleLogLik_def, sampleDensity_def, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ ↦ Real.exp_log (hp (z i))

/-- The Wilks deviance `D_n(z^n, θ) = 2 (sup_{ϑ ∈ TT} ℓ_n(z^n, ϑ) - ℓ_n(z^n, θ))`. -/
def sampleDeviance {d : ℕ} (TT : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → Z → ℝ) (n : ℕ) (z : Fin n → Z)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * (sSup ((fun ϑ ↦ sampleLogLik p n ϑ z) '' TT) - sampleLogLik p n θ z)

lemma sampleDeviance_def {d : ℕ} (TT : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → Z → ℝ) (n : ℕ) (z : Fin n → Z)
    (θ : EuclideanSpace ℝ (Fin d)) :
    sampleDeviance TT p n z θ =
      2 * (sSup ((fun ϑ ↦ sampleLogLik p n ϑ z) '' TT) - sampleLogLik p n θ z) := by rfl

/-- Maximum likelihood estimator selector `θ̂_{z^n}` over `TT` (`0` if unattained). -/
def mleSeq {d : ℕ} (TT : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → Z → ℝ) (n : ℕ) (z : Fin n → Z) : EuclideanSpace ℝ (Fin d) :=
  by classical exact
    if h : ∃ θ ∈ TT, ∀ ϑ ∈ TT, sampleDensity p n ϑ z ≤ sampleDensity p n θ z then h.choose else 0

lemma mleSeq_def {d : ℕ} (TT : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → Z → ℝ) (n : ℕ) (z : Fin n → Z) :
    mleSeq TT p n z = (by classical exact
      if h : ∃ θ ∈ TT, ∀ ϑ ∈ TT, sampleDensity p n ϑ z ≤ sampleDensity p n θ z
      then h.choose else 0) := by rfl

/-- Attainment specification for `mleSeq TT p n z`. -/
theorem mleSeq_mem_and_le_of_exists {d : ℕ} {TT : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → Z → ℝ} {n : ℕ} {z : Fin n → Z}
    (hex : ∃ θ ∈ TT, ∀ ϑ ∈ TT, sampleDensity p n ϑ z ≤ sampleDensity p n θ z) :
    mleSeq TT p n z ∈ TT ∧
      ∀ ϑ ∈ TT, sampleDensity p n ϑ z ≤ sampleDensity p n (mleSeq TT p n z) z := by
  classical rw [mleSeq_def, dite_eq_left_of_eq_true (eq_true hex)]; exact hex.choose_spec

/-- Ambient-space extension of the `TT`-restricted i.i.d. possibilistic IM contour. -/
def possibilisticIMContourOnTT [MeasurableSpace Z] {d : ℕ}
    (TT : Set (EuclideanSpace ℝ (Fin d))) (P : EuclideanSpace ℝ (Fin d) → Measure Z)
    (p : EuclideanSpace ℝ (Fin d) → Z → ℝ) (n : ℕ) (z : Fin n → Z)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  by classical exact if hθ : θ ∈ TT then
    (possibilisticIMContour (fun ϑ : TT ↦ iidLaw P n ϑ.1)
      (fun ϑ : TT ↦ sampleDensity p n ϑ.1) z ⟨θ, hθ⟩) else 0

lemma possibilisticIMContourOnTT_def [MeasurableSpace Z] {d : ℕ}
    (TT : Set (EuclideanSpace ℝ (Fin d))) (P : EuclideanSpace ℝ (Fin d) → Measure Z)
    (p : EuclideanSpace ℝ (Fin d) → Z → ℝ) (n : ℕ) (z : Fin n → Z)
    (θ : EuclideanSpace ℝ (Fin d)) :
    possibilisticIMContourOnTT TT P p n z θ = (by classical exact if hθ : θ ∈ TT then
      (possibilisticIMContour (fun ϑ : TT ↦ iidLaw P n ϑ.1)
        (fun ϑ : TT ↦ sampleDensity p n ϑ.1) z ⟨θ, hθ⟩) else 0) := by rfl

@[simp, grind =]
lemma possibilisticIMContourOnTT_of_mem [MeasurableSpace Z] {d : ℕ}
    {TT : Set (EuclideanSpace ℝ (Fin d))} (P : EuclideanSpace ℝ (Fin d) → Measure Z)
    (p : EuclideanSpace ℝ (Fin d) → Z → ℝ) (n : ℕ) (z : Fin n → Z)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ TT) :
    possibilisticIMContourOnTT TT P p n z θ =
      possibilisticIMContour (fun ϑ : TT ↦ iidLaw P n ϑ.1)
        (fun ϑ : TT ↦ sampleDensity p n ϑ.1) z ⟨θ, hθ⟩ := by
  classical rw [possibilisticIMContourOnTT_def, dite_eq_left_of_eq_true (eq_true hθ)]

@[simp, grind =]
lemma possibilisticIMContourOnTT_of_notMem [MeasurableSpace Z] {d : ℕ}
    {TT : Set (EuclideanSpace ℝ (Fin d))} (P : EuclideanSpace ℝ (Fin d) → Measure Z)
    (p : EuclideanSpace ℝ (Fin d) → Z → ℝ) (n : ℕ) (z : Fin n → Z)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∉ TT) :
    possibilisticIMContourOnTT TT P p n z θ = 0 := by
  classical rw [possibilisticIMContourOnTT_def, dite_eq_right_of_eq_false (eq_false hθ)]

/-- **Single-observation regularity conditions for parametric i.i.d. models**:
first-order log-likelihood differentiability on an open parameter set `TT ⊆ ℝ^d` with positive
densities wrt `μ`, centered score with positive-definite continuous Fisher information covariance,
local Lipschitz score and concavity curvature envelopes, and Wald outer separation. Twice
differentiability of `ϑ ↦ log (p ϑ z)` is not assumed. -/
structure IsRegularIIDModel [MeasurableSpace Z] {d : ℕ} (μ : Measure Z)
    (P : EuclideanSpace ℝ (Fin d) → Measure Z) (TT : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (score : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (fisherInfo : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop where
  isOpen_paramSet : IsOpen TT
  pos_density : ∀ θ ∈ TT, ∀ z, 0 < p θ z
  measurable_density : ∀ θ ∈ TT, Measurable (p θ)
  eq_withDensity : ∀ θ ∈ TT, P θ = μ.withDensity fun z ↦ ENNReal.ofReal (p θ z)
  isProb : ∀ θ ∈ TT, IsProbabilityMeasure (P θ)
  hasFDerivAt_log_density : ∀ θ ∈ TT, ∀ z,
    HasFDerivAt (fun ϑ ↦ Real.log (p ϑ z)) (innerSL ℝ (score θ z)) θ
  continuousOn_log_density : ∀ z, ContinuousOn (fun ϑ ↦ Real.log (p ϑ z)) TT
  measurable_score : ∀ θ ∈ TT, Measurable (score θ)
  integral_score_eq_zero : ∀ θ ∈ TT, ∫ z, score θ z ∂(P θ) = 0
  covMatrix_score : ∀ θ ∈ TT, TauCeti.covMatrix ((P θ).map (score θ)) = fisherInfo θ
  posDef_fisherInfo : ∀ θ ∈ TT, (fisherInfo θ).PosDef
  continuousOn_fisherInfo : ContinuousOn fisherInfo TT
  score_cube_bound : ∀ K, K ⊆ TT → IsCompact K → ∃ C₃ : ℝ,
    (∀ θ ∈ K, Integrable (fun z ↦ ‖score θ z‖ ^ 3) (P θ)) ∧
      ∀ θ ∈ K, ∫ z, ‖score θ z‖ ^ 3 ∂(P θ) ≤ C₃
  local_score_and_concavity : ∀ θ_star ∈ TT, ∃ r > 0, Metric.closedBall θ_star r ⊆ TT ∧
    ∃ (M κ : Z → ℝ) (C_M C_exp c_κ C_κ : ℝ),
      Measurable M ∧ (∀ z, 0 ≤ M z) ∧ Measurable κ ∧ 0 < c_κ ∧ 0 ≤ C_exp ∧
      (∀ θ ∈ Metric.closedBall θ_star r,
        Integrable (fun z ↦ (M z) ^ 2) (P θ) ∧ ∫ z, (M z) ^ 2 ∂(P θ) ≤ C_M) ∧
      (∀ θ ∈ Metric.closedBall θ_star r,
        Integrable (fun z ↦ (κ z) ^ 2) (P θ) ∧
          c_κ ≤ ∫ z, κ z ∂(P θ) ∧ ∫ z, (κ z) ^ 2 ∂(P θ) ≤ C_κ) ∧
      (∀ z, ∀ θ₁ ∈ Metric.closedBall θ_star r, ∀ θ₂ ∈ Metric.closedBall θ_star r,
        ‖score θ₁ z - score θ₂ z‖ ≤ M z * ‖θ₁ - θ₂‖) ∧
      (∀ θ ∈ Metric.closedBall θ_star r, ∀ ϑ ∈ Metric.closedBall θ_star r,
        ‖(∫ z, (score ϑ z - score θ z) ∂(P θ)) + (fisherInfo θ).toEuclideanLin (ϑ - θ)‖ ≤
          C_exp * ‖ϑ - θ‖ ^ 2) ∧
      (∀ z, ∀ θ₁ ∈ Metric.closedBall θ_star r, ∀ θ₂ ∈ Metric.closedBall θ_star r,
        Real.log (p θ₂ z) - Real.log (p θ₁ z) - ⟪θ₂ - θ₁, score θ₁ z⟫ ≤
          -(1 / 2) * κ z * ‖θ₂ - θ₁‖ ^ 2)
  wald_outer_separation : ∀ K, K ⊆ TT → IsCompact K → ∀ δ > 0,
    ∃ η > 0, ∃ K_out, K ⊆ K_out ∧ K_out ⊆ TT ∧ IsCompact K_out ∧
      ∃ (g_out L_out : Z → ℝ) (C_g C_L C_v : ℝ),
        Measurable g_out ∧ Measurable L_out ∧ (∀ z, 0 ≤ L_out z) ∧
        (∀ θ ∈ K, Integrable (fun z ↦ (g_out z) ^ 2) (P θ) ∧
          ∫ z, (g_out z) ^ 2 ∂(P θ) ≤ C_g ∧ ∫ z, g_out z ∂(P θ) ≤ -2 * η) ∧
        (∀ θ ∈ K, Integrable (fun z ↦ (L_out z) ^ 2) (P θ) ∧
          ∫ z, (L_out z) ^ 2 ∂(P θ) ≤ C_L) ∧
        (∀ θ ∈ K, ∀ ϑ ∈ TT \ K_out, ∀ z, Real.log (p ϑ z) - Real.log (p θ z) ≤ g_out z) ∧
        (∀ ϑ₁ ∈ K_out, ∀ ϑ₂ ∈ K_out, ∀ z,
          |Real.log (p ϑ₁ z) - Real.log (p ϑ₂ z)| ≤ L_out z * ‖ϑ₁ - ϑ₂‖) ∧
        (∀ θ ∈ K, ∀ ϑ ∈ K_out,
          Integrable (fun z ↦ (Real.log (p ϑ z) - Real.log (p θ z)) ^ 2) (P θ) ∧
            ∫ z, (Real.log (p ϑ z) - Real.log (p θ z)) ^ 2 ∂(P θ) ≤ C_v) ∧
        (∀ θ ∈ K, ∀ ϑ ∈ K_out, δ ≤ ‖ϑ - θ‖ →
          ∫ z, (Real.log (p ϑ z) - Real.log (p θ z)) ∂(P θ) ≤ -2 * η)

/-- **Single-observation twice-differentiable likelihood condition** around `θ₀`:
`ϑ ↦ score ϑ z` is Fréchet differentiable on a closed ball around `θ₀` with negative Jacobian equal
to the symmetric single-observation observed information matrix `obsInfoOne θ z`. -/
structure HasTwiceDiffLikelihood [MeasurableSpace Z] {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → Measure Z) (TT : Set (EuclideanSpace ℝ (Fin d)))
    (score : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d))
    (obsInfoOne : EuclideanSpace ℝ (Fin d) → Z → Matrix (Fin d) (Fin d) ℝ) : Prop where
  exists_nhds_twiceDiff : ∃ r₀ > 0, Metric.closedBall θ₀ r₀ ⊆ TT ∧
    (∀ z, ∀ θ ∈ Metric.closedBall θ₀ r₀,
      HasFDerivAt (fun ϑ ↦ score ϑ z) (-Matrix.toEuclideanCLM (𝕜 := ℝ) (obsInfoOne θ z)) θ) ∧
    (∀ θ ∈ Metric.closedBall θ₀ r₀, ∀ z, (obsInfoOne θ z).IsSymm) ∧
    (∀ a b, Measurable fun z ↦ obsInfoOne θ₀ z a b) ∧
    (∀ a b, Integrable (fun z ↦ (obsInfoOne θ₀ z a b) ^ 2) (P θ₀)) ∧
    ∃ M₂ : Z → ℝ, Measurable M₂ ∧ (∀ z, 0 ≤ M₂ z) ∧ Integrable M₂ (P θ₀) ∧
      ∀ z, ∀ θ ∈ Metric.closedBall θ₀ r₀, ∀ a b,
        |obsInfoOne θ z a b - obsInfoOne θ₀ z a b| ≤ M₂ z * ‖θ - θ₀‖

end IIDModelAndRegularity

/-! ### 3. Regularity Consequences, Measurability, and Information Identities -/

section RegularityConsequences

variable {Z : Type*} [MeasurableSpace Z] {d : ℕ}
  {μ : Measure Z} {P : EuclideanSpace ℝ (Fin d) → Measure Z}
  {TT : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → Z → ℝ}
  {score : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
  {fisherInfo : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- Under `IsRegularIIDModel`, `ϑ ↦ Real.log (p ϑ z)` is bounded above on `TT`. -/
theorem bddAbove_log_density_on_paramSet
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) (hne : TT.Nonempty) (z : Z) :
    BddAbove ((fun ϑ ↦ Real.log (p ϑ z)) '' TT) := by
  obtain ⟨θ₀, hθ₀⟩ := hne
  obtain ⟨_, _, K_out, _, hK_sub, hK_comp, g_out, _, _, _, _, _, _, _, _, _, houter, _, _, _⟩ :=
    hreg.wald_outer_separation {θ₀} (singleton_subset_iff.mpr hθ₀) isCompact_singleton 1 zero_lt_one
  obtain ⟨M₁, hM₁⟩ :=
    (hK_comp.image_of_continuousOn ((hreg.continuousOn_log_density z).mono hK_sub)).bddAbove
  refine ⟨max M₁ (Real.log (p θ₀ z) + g_out z), ?_⟩; rintro _ ⟨ϑ, hϑ, rfl⟩
  by_cases hϑK : ϑ ∈ K_out
  · exact (hM₁ (mem_image_of_mem _ hϑK)).trans (le_max_left _ _)
  · exact (by linarith [houter θ₀ (mem_singleton θ₀) ϑ ⟨hϑ, hϑK⟩ z] :
      Real.log (p ϑ z) ≤ Real.log (p θ₀ z) + g_out z).trans (le_max_right _ _)

/-- Under `IsRegularIIDModel`, `ϑ ↦ sampleLogLik p n ϑ w` is bounded above on `TT`. -/
theorem bddAbove_sampleLogLik_on_paramSet
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) (hne : TT.Nonempty) (n : ℕ)
    (w : Fin n → Z) :
    BddAbove ((fun ϑ ↦ sampleLogLik p n ϑ w) '' TT) := by
  choose B hB using fun i : Fin n ↦ bddAbove_log_density_on_paramSet hreg hne (w i)
  refine ⟨∑ i : Fin n, B i, ?_⟩; rintro _ ⟨ϑ, hϑ, rfl⟩; dsimp only; rw [sampleLogLik_def]
  exact Finset.sum_le_sum fun i _ ↦ hB i (mem_image_of_mem _ hϑ)

/-- Under `IsRegularIIDModel`, `sSup` of `sampleDensity` equals `exp` of `sSup` of
`sampleLogLik`. -/
theorem sSup_sampleDensity_eq_exp_sSup_sampleLogLik
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) (hne : TT.Nonempty) (n : ℕ)
    (w : Fin n → Z) :
    BddAbove (range fun ϑ : TT ↦ sampleDensity p n ϑ.1 w) ∧
      sSup (range fun ϑ : TT ↦ sampleDensity p n ϑ.1 w) =
        Real.exp (sSup ((fun ϑ ↦ sampleLogLik p n ϑ w) '' TT)) := by
  obtain ⟨M, hM⟩ := bddAbove_sampleLogLik_on_paramSet hreg hne n w
  have ⟨θ₀, hθ₀⟩ := hne; let _ : Nonempty TT := ⟨⟨θ₀, hθ₀⟩⟩
  have hpt (ϑ : TT) : sampleDensity p n ϑ.1 w = Real.exp (sampleLogLik p n ϑ.1 w) :=
    (exp_sampleLogLik_eq_sampleDensity (hreg.pos_density ϑ.1 ϑ.2) w).symm
  have hbdd_d : BddAbove (range fun ϑ : TT ↦ sampleDensity p n ϑ.1 w) :=
    ⟨Real.exp M, by rintro _ ⟨ϑ, rfl⟩; dsimp only; rw [hpt]; exact
      Real.exp_le_exp.mpr (hM (mem_image_of_mem _ ϑ.2))⟩
  have hsup_pos : 0 < sSup (range fun ϑ : TT ↦ sampleDensity p n ϑ.1 w) :=
    lt_of_lt_of_le (sampleDensity_pos (hreg.pos_density θ₀ hθ₀) w)
      (le_csSup hbdd_d (mem_range_self (⟨θ₀, hθ₀⟩ : TT)))
  refine ⟨hbdd_d, le_antisymm (csSup_le (range_nonempty _) ?_) ?_⟩
  · rintro _ ⟨ϑ, rfl⟩; dsimp only; rw [hpt]
    exact Real.exp_le_exp.mpr (le_csSup ⟨M, hM⟩ (mem_image_of_mem _ ϑ.2))
  · rw [← Real.le_log_iff_exp_le hsup_pos]; refine csSup_le (hne.image _) ?_
    rintro _ ⟨ϑ, hϑ, rfl⟩; dsimp only; rw [Real.le_log_iff_exp_le hsup_pos, ← hpt ⟨ϑ, hϑ⟩]
    exact le_csSup hbdd_d (mem_range_self (⟨ϑ, hϑ⟩ : TT))

/-- Separable-subspace measurability of `w ↦ sSup (range fun ϑ : TT ↦ sampleDensity p n ϑ.1 w)`. -/
theorem measurable_sSup_sampleDensity
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) (n : ℕ) :
    Measurable fun w : Fin n → Z ↦ sSup (range fun ϑ : TT ↦ sampleDensity p n ϑ.1 w) := by
  rcases TT.eq_empty_or_nonempty with rfl | ⟨θ₀, hθ₀⟩
  · have hempty (w : Fin n → Z) :
        (range fun ϑ : (∅ : Set (EuclideanSpace ℝ (Fin d))) ↦ sampleDensity p n ϑ.1 w) = ∅ :=
      eq_empty_of_forall_notMem fun _ ⟨ϑ, _⟩ ↦ ϑ.2
    simp_rw [hempty, Real.sSup_empty]; exact measurable_const
  · let _ : Nonempty TT := ⟨⟨θ₀, hθ₀⟩⟩
    let seq : ℕ → TT := TopologicalSpace.denseSeq TT
    have hdense : DenseRange seq := TopologicalSpace.denseRange_denseSeq TT
    have hmeas_pt (ϑ : TT) : Measurable fun w : Fin n → Z ↦ sampleDensity p n ϑ.1 w := by
      simp_rw [sampleDensity_def]; exact Finset.measurable_prod Finset.univ fun i _ ↦
        (hreg.measurable_density ϑ.1 ϑ.2).comp (measurable_pi_apply i)
    have hfn_eq : (fun w : Fin n → Z ↦ sSup (range fun ϑ : TT ↦ sampleDensity p n ϑ.1 w)) =
        fun w ↦ (⨆ k : ℕ, ENNReal.ofReal (sampleDensity p n (seq k).1 w)).toReal := by
      ext w
      obtain ⟨hbdd, _⟩ := sSup_sampleDensity_eq_exp_sSup_sampleLogLik hreg ⟨θ₀, hθ₀⟩ n w
      have hsup_nn : 0 ≤ sSup (range fun ϑ : TT ↦ sampleDensity p n ϑ.1 w) :=
        le_trans (sampleDensity_pos (hreg.pos_density θ₀ hθ₀) w).le
          (le_csSup hbdd (mem_range_self (⟨θ₀, hθ₀⟩ : TT)))
      suffices heq : (⨆ k : ℕ, ENNReal.ofReal (sampleDensity p n (seq k).1 w)) =
          ENNReal.ofReal (sSup (range fun ϑ : TT ↦ sampleDensity p n ϑ.1 w)) by
        rw [heq, ENNReal.toReal_ofReal hsup_nn]
      refine le_antisymm (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal
        (le_csSup hbdd (mem_range_self (seq k)))) ?_
      have hcont_w : Continuous fun ϑ : TT ↦ ENNReal.ofReal (sampleDensity p n ϑ.1 w) := by
        have hcont_log : Continuous fun ϑ : TT ↦ sampleLogLik p n ϑ.1 w := by
          simp_rw [sampleLogLik_def]; exact continuous_finsetSum Finset.univ fun i _ ↦
            continuousOn_iff_continuous_domRestrict.mp (hreg.continuousOn_log_density (w i))
        have hfn : (fun ϑ : TT ↦ ENNReal.ofReal (sampleDensity p n ϑ.1 w)) =
            fun ϑ : TT ↦ ENNReal.ofReal (Real.exp (sampleLogLik p n ϑ.1 w)) := by
          ext ϑ; rw [exp_sampleLogLik_eq_sampleDensity (hreg.pos_density ϑ.1 ϑ.2)]
        rw [hfn]; exact ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp hcont_log)
      have hle_all (ϑ : TT) : ENNReal.ofReal (sampleDensity p n ϑ.1 w) ≤
          ⨆ k : ℕ, ENNReal.ofReal (sampleDensity p n (seq k).1 w) := by
        refine (isClosed_le hcont_w continuous_const).closure_subset_iff.mpr ?_ (hdense ϑ)
        rintro _ ⟨k, rfl⟩
        exact le_iSup (fun m : ℕ ↦ ENNReal.ofReal (sampleDensity p n (seq m).1 w)) k
      obtain ⟨B, hB⟩ := hbdd
      have hfin : (⨆ k : ℕ, ENNReal.ofReal (sampleDensity p n (seq k).1 w)) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (hB (mem_range_self (seq k))))
      rw [← ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin, ENNReal.toReal_ofReal hsup_nn]
      refine csSup_le (range_nonempty _) ?_; rintro _ ⟨ϑ, rfl⟩; dsimp only
      rw [← ENNReal.toReal_ofReal (sampleDensity_pos (hreg.pos_density ϑ.1 ϑ.2) w).le]
      exact ENNReal.toReal_mono hfin (hle_all ϑ)
    rw [hfn_eq]
    exact ENNReal.measurable_toReal.comp (Measurable.iSup fun k ↦ (hmeas_pt (seq k)).ennreal_ofReal)

/-- Measurability of `w ↦ relativeLikelihood (fun ϑ : TT ↦ sampleDensity p n ϑ.1) w θ`. -/
theorem measurable_relativeLikelihood_iid
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) (n : ℕ) (θ : TT) :
    Measurable fun w : Fin n → Z ↦
      relativeLikelihood (fun ϑ : TT ↦ sampleDensity p n ϑ.1) w θ := by
  simp_rw [relativeLikelihood_def]
  refine Measurable.div ?_ (measurable_sSup_sampleDensity hreg n)
  change Measurable fun w : Fin n → Z ↦ sampleDensity p n θ.1 w; simp_rw [sampleDensity_def]
  exact Finset.measurable_prod Finset.univ fun i _ ↦
    (hreg.measurable_density θ.1 θ.2).comp (measurable_pi_apply i)

/-- Measurability of `w ↦ sampleDeviance TT p n w θ` for `θ ∈ TT`. -/
theorem measurable_sampleDeviance
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) (n : ℕ) {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ TT) : Measurable fun w : Fin n → Z ↦ sampleDeviance TT p n w θ := by
  have hfn : (fun w : Fin n → Z ↦ sampleDeviance TT p n w θ) =
      fun w ↦ 2 * (Real.log (sSup (range fun ϑ : TT ↦ sampleDensity p n ϑ.1 w)) -
        sampleLogLik p n θ w) := by
    ext w; obtain ⟨_, hsup_eq⟩ := sSup_sampleDensity_eq_exp_sSup_sampleLogLik hreg ⟨θ, hθ⟩ n w
    rw [sampleDeviance_def, hsup_eq, Real.log_exp]
  rw [hfn]
  have hmeas_ll : Measurable fun w : Fin n → Z ↦ sampleLogLik p n θ w := by
    simp_rw [sampleLogLik_def]; exact Finset.measurable_sum Finset.univ fun i _ ↦
      Real.measurable_log.comp ((hreg.measurable_density θ hθ).comp (measurable_pi_apply i))
  exact measurable_const.mul ((Real.measurable_log.comp (measurable_sSup_sampleDensity hreg n)).sub
    hmeas_ll)

/-- Exact rewriting of the `n`-sample possibilistic IM contour via `sampleDeviance`. -/
theorem possibilisticIMContour_eq_measureReal_sampleDeviance_ge
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) (n : ℕ) (z : Fin n → Z) (θ : TT) :
    possibilisticIMContour (fun ϑ : TT ↦ iidLaw P n ϑ.1)
        (fun ϑ : TT ↦ sampleDensity p n ϑ.1) z θ =
      (iidLaw P n θ.1).real
        {w : Fin n → Z | sampleDeviance TT p n z θ.1 ≤ sampleDeviance TT p n w θ.1} := by
  rw [possibilisticIMContour_def]; congr 1; ext w
  obtain ⟨_, hsup_w⟩ := sSup_sampleDensity_eq_exp_sSup_sampleLogLik hreg ⟨θ.1, θ.2⟩ n w
  obtain ⟨_, hsup_z⟩ := sSup_sampleDensity_eq_exp_sSup_sampleLogLik hreg ⟨θ.1, θ.2⟩ n z
  have hrel (x : Fin n → Z) (hsup_x : sSup (range fun ϑ : TT ↦ sampleDensity p n ϑ.1 x) =
      Real.exp (sSup ((fun ϑ ↦ sampleLogLik p n ϑ x) '' TT))) :
      relativeLikelihood (fun ϑ : TT ↦ sampleDensity p n ϑ.1) x θ =
        Real.exp (-sampleDeviance TT p n x θ.1 / 2) := by
    rw [relativeLikelihood_def, hsup_x,
      ← exp_sampleLogLik_eq_sampleDensity (hreg.pos_density θ.1 θ.2) x, ← Real.exp_sub,
      sampleDeviance_def]; congr 1; ring
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hrel w hsup_w, hrel z hsup_z, Real.exp_le_exp]
  constructor <;> intro h <;> linarith

/-- Under `IsRegularIIDModel`, the `n`-sample possibilistic IM contour on `TT` is strongly valid. -/
theorem isStronglyValidContour_possibilisticIM_iid
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) (n : ℕ) :
    IsStronglyValidContour (fun ϑ : TT ↦ iidLaw P n ϑ.1)
      (possibilisticIMContour (fun ϑ : TT ↦ iidLaw P n ϑ.1)
        (fun ϑ : TT ↦ sampleDensity p n ϑ.1)) := by
  let _ (ϑ : TT) : IsProbabilityMeasure (P ϑ.1) := hreg.isProb ϑ.1 ϑ.2
  rw [isStronglyValidContour_iff_forall]; intro α hα θ
  simpa only [possibilisticIMContour_eq_scoreContour] using
    measureReal_scoreContour_le (fun ϑ : TT ↦ iidLaw P n ϑ.1)
      (relativeLikelihood (fun ϑ : TT ↦ sampleDensity p n ϑ.1)) θ
      (measurable_relativeLikelihood_iid hreg n θ).aemeasurable hα.1

/-- **Gibbs' Kullback-Leibler nonpositivity**: `∫ z, (log (p ϑ z) - log (p θ z)) ∂(P θ) ≤ 0`. -/
theorem integral_log_density_ratio_nonpos
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo) {θ ϑ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ TT) (hϑ : ϑ ∈ TT)
    (hint : Integrable (fun z ↦ Real.log (p ϑ z) - Real.log (p θ z)) (P θ)) :
    ∫ z, (Real.log (p ϑ z) - Real.log (p θ z)) ∂(P θ) ≤ 0 := by
  let _ : IsProbabilityMeasure (P θ) := hreg.isProb θ hθ
  let _ : IsProbabilityMeasure (P ϑ) := hreg.isProb ϑ hϑ
  have hle_pt (z : Z) : Real.log (p ϑ z) - Real.log (p θ z) ≤ p ϑ z / p θ z - 1 := by
    linarith [Real.log_sub_div_le_log_sub_one (hreg.pos_density θ hθ z) (hreg.pos_density ϑ hϑ z)]
  have hmeas_ratio : Measurable fun z ↦ p ϑ z / p θ z :=
    (hreg.measurable_density ϑ hϑ).div (hreg.measurable_density θ hθ)
  have hlint : ∫⁻ z, ENNReal.ofReal (p ϑ z / p θ z) ∂(P θ) = 1 := by
    rw [hreg.eq_withDensity θ hθ, lintegral_withDensity_eq_lintegral_mul _
      (hreg.measurable_density θ hθ).ennreal_ofReal hmeas_ratio.ennreal_ofReal]
    have hmul : (fun z ↦ ENNReal.ofReal (p θ z) * ENNReal.ofReal (p ϑ z / p θ z)) =
        fun z ↦ ENNReal.ofReal (p ϑ z) := funext fun z ↦ by
      have hpθ := hreg.pos_density θ hθ z
      rw [← ENNReal.ofReal_mul hpθ.le, mul_div_cancel₀ _ hpθ.ne']
    simp only [Pi.mul_apply, hmul]; have huniv : (P ϑ) univ = 1 := measure_univ
    rwa [hreg.eq_withDensity ϑ hϑ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      at huniv
  have hint_ratio : Integrable (fun z ↦ p ϑ z / p θ z) (P θ) := by
    refine ⟨hmeas_ratio.aestronglyMeasurable, ?_⟩
    have heq : (fun z ↦ ‖p ϑ z / p θ z‖ₑ) = fun z ↦ ENNReal.ofReal (p ϑ z / p θ z) :=
      funext fun z ↦ Real.eNorm_eq_ofReal
        (div_nonneg (hreg.pos_density ϑ hϑ z).le (hreg.pos_density θ hθ z).le)
    rw [hasFiniteIntegral_def]; simp_rw [heq]; rw [hlint]; exact ENNReal.one_lt_top
  have hint_eq : ∫ z, (p ϑ z / p θ z) ∂(P θ) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun z ↦ div_nonneg (hreg.pos_density ϑ hϑ z).le (hreg.pos_density θ hθ z).le)
      hmeas_ratio.aestronglyMeasurable, hlint, ENNReal.toReal_one]
  calc
    ∫ z, (Real.log (p ϑ z) - Real.log (p θ z)) ∂(P θ)
        ≤ ∫ z, (p ϑ z / p θ z - 1) ∂(P θ) :=
          integral_mono hint (hint_ratio.sub (integrable_const 1)) hle_pt
    _ = (∫ z, (p ϑ z / p θ z) ∂(P θ)) - ∫ _, (1 : ℝ) ∂(P θ) :=
          integral_sub hint_ratio (integrable_const 1)
    _ = 0 := by simp [hint_eq]

/-- Second-moment Chebyshev inequality for i.i.d. empirical averages. -/
theorem measureReal_iid_avg_sub_integral_ge_le {ν : Measure Z} [IsProbabilityMeasure ν]
    {f : Z → ℝ} (hf_meas : Measurable f) (hf_sq : Integrable (fun z ↦ (f z) ^ 2) ν)
    {C : ℝ} (hC : ∫ z, (f z) ^ 2 ∂ν ≤ C) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin (n + 1) ↦ ν).real
        {w : Fin (n + 1) → Z |
          t ≤ |((n + 1 : ℝ))⁻¹ * (∑ i : Fin (n + 1), f (w i)) - ∫ z, f z ∂ν|} ≤
      max C 0 / ((n + 1 : ℝ) * t ^ 2) := by
  have hf_mem : MemLp f 2 ν := (memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable).mpr hf_sq
  have hvar_le : Var[f; ν] ≤ max C 0 := by
    rw [variance_eq_sub hf_mem]; change (∫ z, (f z) ^ 2 ∂ν) - (∫ z, f z ∂ν) ^ 2 ≤ max C 0
    linarith [hC, sq_nonneg (∫ z, f z ∂ν), le_max_left C 0]
  have hpi := TauCeti.meas_ge_le_variance_div_card_mul_sq_pi (ι := Fin (n + 1)) hf_mem ht
  have hset_eq : {x : Fin (n + 1) → Z |
        t ≤ |(∑ j : Fin (n + 1), f (x j)) / (Fintype.card (Fin (n + 1)) : ℝ) - ∫ a, f a ∂ν|} =
      {w : Fin (n + 1) → Z |
        t ≤ |((n + 1 : ℝ))⁻¹ * (∑ i : Fin (n + 1), f (w i)) - ∫ z, f z ∂ν|} := by
    ext w; simp [Fintype.card_fin, div_eq_inv_mul]
  rw [hset_eq] at hpi; have hden_pos : 0 < (n + 1 : ℝ) * t ^ 2 := by positivity
  have hbound_enn : (Measure.pi fun _ : Fin (n + 1) ↦ ν)
        {w : Fin (n + 1) → Z |
          t ≤ |((n + 1 : ℝ))⁻¹ * (∑ i : Fin (n + 1), f (w i)) - ∫ z, f z ∂ν|} ≤
      ENNReal.ofReal (max C 0 / ((n + 1 : ℝ) * t ^ 2)) :=
    hpi.trans <| ENNReal.ofReal_le_ofReal <| by
      rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      exact div_le_div_of_nonneg_right hvar_le hden_pos.le
  rw [Measure.real, ← ENNReal.toReal_ofReal (div_nonneg (le_max_right C 0) hden_pos.le)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound_enn

/-- Score-centered Lipschitz increment bound on a closed ball with Lipschitz score modulus `M`. -/
theorem abs_log_density_increment_sub_score_le
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo)
    {θ_star θ θ₁ θ₂ : EuclideanSpace ℝ (Fin d)} {r : ℝ} {M : Z → ℝ}
    (hball : Metric.closedBall θ_star r ⊆ TT) (hM_nn : ∀ z, 0 ≤ M z)
    (hlip : ∀ z, ∀ u₁ ∈ Metric.closedBall θ_star r, ∀ u₂ ∈ Metric.closedBall θ_star r,
      ‖score u₁ z - score u₂ z‖ ≤ M z * ‖u₁ - u₂‖)
    (hθ : θ ∈ Metric.closedBall θ_star r) (hθ₁ : θ₁ ∈ Metric.closedBall θ_star r)
    (hθ₂ : θ₂ ∈ Metric.closedBall θ_star r) (z : Z) :
    |(Real.log (p θ₂ z) - Real.log (p θ z) - ⟪θ₂ - θ, score θ z⟫) -
        (Real.log (p θ₁ z) - Real.log (p θ z) - ⟪θ₁ - θ, score θ z⟫)| ≤
      M z * max ‖θ₁ - θ‖ ‖θ₂ - θ‖ * ‖θ₂ - θ₁‖ := by
  let δ : EuclideanSpace ℝ (Fin d) := θ₂ - θ₁
  let φ : ℝ → ℝ := fun t ↦ Real.log (p (θ₁ + t • δ) z) - t * ⟪δ, score θ z⟫
  have hmem_seg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : θ₁ + t • δ ∈ Metric.closedBall θ_star r := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hθ₁ hθ₂ ⊢
    have hsplit : θ₁ + t • δ - θ_star = (1 - t) • (θ₁ - θ_star) + t • (θ₂ - θ_star) := by
      dsimp [δ]; module
    rw [hsplit]; refine (norm_add_le _ _).trans ?_
    have h01 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2; have ht0 : 0 ≤ t := ht.1
    rw [norm_smul, norm_smul, Real.norm_of_nonneg h01, Real.norm_of_nonneg ht0]; nlinarith
  have hderiv {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt φ ⟪δ, score (θ₁ + t • δ) z - score θ z⟫ t := by
    have hlin : HasDerivAt (fun u : ℝ ↦ θ₁ + u • δ) δ t :=
      (((hasDerivAt_id t).smul_const δ).const_add θ₁).congr_deriv (one_smul ℝ δ)
    have hsub := ((hreg.hasFDerivAt_log_density (θ₁ + t • δ) (hball (hmem_seg ht))
      z).comp_hasDerivAt t hlin).sub ((hasDerivAt_id t).mul_const ⟪δ, score θ z⟫)
    exact hsub.congr_deriv (by simp [innerSL_apply_apply, real_inner_comm, inner_sub_right])
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Icc (0 : ℝ) 1) (C := M z * max ‖θ₁ - θ‖ ‖θ₂ - θ‖ * ‖δ‖)
    (fun t ht ↦ (hderiv ht).hasDerivWithinAt)
    (fun t ht ↦ by
      have h01 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2; have ht0 : 0 ≤ t := ht.1
      have hdist : ‖θ₁ + t • δ - θ‖ ≤ max ‖θ₁ - θ‖ ‖θ₂ - θ‖ := by
        have hsplit : θ₁ + t • δ - θ = (1 - t) • (θ₁ - θ) + t • (θ₂ - θ) := by dsimp [δ]; module
        rw [hsplit]; refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h01, Real.norm_of_nonneg ht0]
        nlinarith [le_max_left ‖θ₁ - θ‖ ‖θ₂ - θ‖, le_max_right ‖θ₁ - θ‖ ‖θ₂ - θ‖]
      calc
        ‖⟪δ, score (θ₁ + t • δ) z - score θ z⟫‖
            ≤ ‖δ‖ * ‖score (θ₁ + t • δ) z - score θ z‖ := by
              rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
        _ ≤ ‖δ‖ * (M z * ‖θ₁ + t • δ - θ‖) :=
              mul_le_mul_of_nonneg_left (hlip z (θ₁ + t • δ) (hmem_seg ht) θ hθ) (norm_nonneg δ)
        _ ≤ ‖δ‖ * (M z * max ‖θ₁ - θ‖ ‖θ₂ - θ‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist (hM_nn z)) (norm_nonneg δ)
        _ = M z * max ‖θ₁ - θ‖ ‖θ₂ - θ‖ * ‖δ‖ := by ring)
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hφ_diff : φ 1 - φ 0 = (Real.log (p θ₂ z) - Real.log (p θ z) - ⟪θ₂ - θ, score θ z⟫) -
      (Real.log (p θ₁ z) - Real.log (p θ z) - ⟪θ₁ - θ, score θ z⟫) := by
    have h1 : θ₁ + (1 : ℝ) • δ = θ₂ := by dsimp [δ]; simp
    have h0 : θ₁ + (0 : ℝ) • δ = θ₁ := by simp
    have hd : δ = (θ₂ - θ) - (θ₁ - θ) := (sub_sub_sub_cancel_right θ₂ θ₁ θ).symm
    dsimp only [φ]; rw [h1, h0, hd, inner_sub_left]; ring
  simpa only [hφ_diff, Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hmvt

/-- Expected second-order Taylor remainder on open sub-balls `Metric.ball θ_star r`:
`|E_θ[log p_ϑ - log p_θ - ⟪ϑ - θ, s_θ⟫] + ½ ⟪ϑ - θ, I_θ (ϑ - θ)⟫| ≤ C_exp ‖ϑ - θ‖³`. -/
theorem abs_integral_log_density_sub_score_add_quad_le
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo)
    {θ_star θ ϑ : EuclideanSpace ℝ (Fin d)} {r C_exp : ℝ} {M : Z → ℝ}
    (hball : Metric.closedBall θ_star r ⊆ TT) (hM_meas : Measurable M) (hM_nn : ∀ z, 0 ≤ M z)
    (hM_sq : Integrable (fun z ↦ (M z) ^ 2) (P θ)) (hC_exp : 0 ≤ C_exp)
    (hlip : ∀ z, ∀ u₁ ∈ Metric.closedBall θ_star r, ∀ u₂ ∈ Metric.closedBall θ_star r,
      ‖score u₁ z - score u₂ z‖ ≤ M z * ‖u₁ - u₂‖)
    (hexp : ∀ u ∈ Metric.closedBall θ_star r,
      ‖(∫ z, (score u z - score θ z) ∂(P θ)) + (fisherInfo θ).toEuclideanLin (u - θ)‖ ≤
        C_exp * ‖u - θ‖ ^ 2)
    (hθ : θ ∈ Metric.ball θ_star r) (hϑ : ϑ ∈ Metric.ball θ_star r) :
    |(∫ z, (Real.log (p ϑ z) - Real.log (p θ z) - ⟪ϑ - θ, score θ z⟫) ∂(P θ)) +
        (1 / 2) * ⟪ϑ - θ, (fisherInfo θ).toEuclideanLin (ϑ - θ)⟫| ≤
      C_exp * ‖ϑ - θ‖ ^ 3 := by
  have hθ_cb : θ ∈ Metric.closedBall θ_star r := Metric.ball_subset_closedBall hθ
  let _ : IsProbabilityMeasure (P θ) := hreg.isProb θ (hball hθ_cb)
  have hM_int : Integrable M (P θ) :=
    ((memLp_two_iff_integrable_sq hM_meas.aestronglyMeasurable).mpr hM_sq).integrable one_le_two
  let δ : EuclideanSpace ℝ (Fin d) := ϑ - θ
  let rem (u : EuclideanSpace ℝ (Fin d)) (z : Z) : ℝ :=
    Real.log (p u z) - Real.log (p θ z) - ⟪u - θ, score θ z⟫
  have hrem_int {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.closedBall θ_star r) :
      Integrable (rem u) (P θ) := by
    have hm : Measurable (rem u) :=
      ((Real.measurable_log.comp (hreg.measurable_density u (hball hu))).sub
        (Real.measurable_log.comp (hreg.measurable_density θ (hball hθ_cb)))).sub
        ((innerSL ℝ (u - θ)).continuous.measurable.comp (hreg.measurable_score θ (hball hθ_cb)))
    refine Integrable.mono' (hM_int.mul_const (‖u - θ‖ ^ 2)) hm.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    have h0 := abs_log_density_increment_sub_score_le hreg hball hM_nn hlip hθ_cb hθ_cb hu z
    simpa [rem, Real.norm_eq_abs, sq, mul_assoc] using h0
  let Q : ℝ := ⟪δ, (fisherInfo θ).toEuclideanLin δ⟫
  let γ : ℝ → ℝ := fun t ↦ (∫ z, rem (θ + t • δ) z ∂(P θ)) + (t ^ 2 / 2) * Q
  have hseg_ball {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : θ + t • δ ∈ Metric.ball θ_star r := by
    have hsplit : θ + t • δ = (1 - t) • θ + t • ϑ := by dsimp [δ]; module
    rw [hsplit]
    exact (convex_ball θ_star r) hθ hϑ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hderiv_γ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt γ ⟪δ, (∫ z, (score (θ + t • δ) z - score θ z) ∂(P θ)) +
        t • (fisherInfo θ).toEuclideanLin δ⟫ t := by
    let u_t : EuclideanSpace ℝ (Fin d) := θ + t • δ
    have hu_ball : u_t ∈ Metric.ball θ_star r := hseg_ball ht
    have hu_cb : u_t ∈ Metric.closedBall θ_star r := Metric.ball_subset_closedBall hu_ball
    have hdiff_int : Integrable (fun z ↦ score u_t z - score θ z) (P θ) :=
      Integrable.mono' (hM_int.mul_const ‖u_t - θ‖)
        ((hreg.measurable_score u_t (hball hu_cb)).sub
          (hreg.measurable_score θ (hball hθ_cb))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ hlip z u_t hu_cb θ hθ_cb)
    have hG_deriv : HasDerivAt (fun s ↦ ∫ z, rem (θ + s • δ) z ∂(P θ))
        ⟪δ, ∫ z, (score u_t z - score θ z) ∂(P θ)⟫ t := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      have hopen : ∀ᶠ h : ℝ in 𝓝 0, θ + (t + h) • δ ∈ Metric.closedBall θ_star r := by
        have hcont : ContinuousAt (fun h : ℝ ↦ θ + (t + h) • δ) 0 := by fun_prop
        have hmem : Metric.ball θ_star r ∈ 𝓝 (θ + (t + 0) • δ) := by
          simpa [u_t] using Metric.isOpen_ball.mem_nhds hu_ball
        exact (hcont.tendsto.eventually hmem).mono fun _ hh ↦ Metric.ball_subset_closedBall hh
      have ho : (fun h : ℝ ↦ h ^ 2) =o[𝓝 0] fun h : ℝ ↦ h := by
        rw [Asymptotics.isLittleO_iff]; intro c hc
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
        simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_pow] at hh ⊢
        nlinarith [abs_nonneg h]
      refine Asymptotics.IsBigO.trans_isLittleO ?_ ho
      refine Asymptotics.IsBigO.of_bound ((∫ z, M z ∂(P θ)) * ‖δ‖ ^ 2) (hopen.mono fun h hh ↦ ?_)
      have hpt_eq (z : Z) : rem (θ + (t + h) • δ) z - rem u_t z -
            h * ⟪δ, score u_t z - score θ z⟫ =
          Real.log (p (θ + (t + h) • δ) z) - Real.log (p u_t z) - ⟪h • δ, score u_t z⟫ := by
        dsimp [rem, u_t]
        rw [add_sub_cancel_left, add_sub_cancel_left, add_smul, inner_add_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, inner_sub_right]; ring
      have hint_sc : Integrable (fun z ↦ ⟪δ, score u_t z - score θ z⟫) (P θ) :=
        (innerSL ℝ δ).integrable_comp hdiff_int
      have hinner_comm : ⟪δ, ∫ z, (score u_t z - score θ z) ∂(P θ)⟫ =
          ∫ z, ⟪δ, score u_t z - score θ z⟫ ∂(P θ) := by
        simpa [innerSL_apply_apply] using ((innerSL ℝ δ).integral_comp_comm hdiff_int).symm
      have hint_comb : (∫ z, rem (θ + (t + h) • δ) z ∂(P θ)) - (∫ z, rem u_t z ∂(P θ)) -
            h • ⟪δ, ∫ z, (score u_t z - score θ z) ∂(P θ)⟫ =
          ∫ z, (Real.log (p (θ + (t + h) • δ) z) - Real.log (p u_t z) -
            ⟪h • δ, score u_t z⟫) ∂(P θ) := by
        rw [smul_eq_mul, hinner_comm, ← integral_const_mul,
          ← integral_sub (hrem_int hh) (hrem_int hu_cb),
          ← integral_sub (f := fun z ↦ rem (θ + (t + h) • δ) z - rem u_t z)
            ((hrem_int hh).sub (hrem_int hu_cb)) (hint_sc.const_mul h)]
        exact integral_congr_ae (ae_of_all _ hpt_eq)
      rw [hint_comb]
      refine (Real.norm_eq_abs _).trans_le (abs_integral_le_integral_abs.trans ?_)
      have hint_rhs : Integrable
          (fun z ↦ Real.log (p (θ + (t + h) • δ) z) - Real.log (p u_t z) -
            ⟪h • δ, score u_t z⟫) (P θ) :=
        (((hrem_int hh).sub (hrem_int hu_cb)).sub (hint_sc.const_mul h)).congr
          (ae_of_all _ hpt_eq)
      refine (integral_mono hint_rhs.abs (hM_int.mul_const (‖δ‖ ^ 2 * h ^ 2)) fun z ↦ ?_).trans ?_
      · have hinc := abs_log_density_increment_sub_score_le hreg hball hM_nn hlip hu_cb hu_cb hh z
        have hstep : (θ + (t + h) • δ) - u_t = h • δ := by dsimp [u_t]; module
        rw [sub_self, sub_self, inner_zero_left, sub_zero, sub_zero, norm_zero, hstep,
          max_eq_right (norm_nonneg _), norm_smul, Real.norm_eq_abs] at hinc
        exact hinc.trans_eq (by
          have habs : |h| * |h| = h ^ 2 := by rw [← sq, sq_abs]
          linear_combination M z * ‖δ‖ ^ 2 * habs)
      · rw [integral_mul_const, Real.norm_of_nonneg (sq_nonneg h)]; linarith
    have hq_deriv : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) * Q) (t * Q) t :=
      (((hasDerivAt_pow 2 t).div_const 2).mul_const Q).congr_deriv (by ring)
    exact (hG_deriv.add hq_deriv).congr_deriv (by dsimp [Q]; rw [inner_add_right,
      real_inner_smul_right])
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Icc (0 : ℝ) 1) (C := C_exp * ‖δ‖ ^ 3)
    (fun t ht ↦ (hderiv_γ ht).hasDerivWithinAt)
    (fun t ht ↦ by
      have hu_cb : θ + t • δ ∈ Metric.closedBall θ_star r :=
        Metric.ball_subset_closedBall (hseg_ball ht)
      have hsub : (θ + t • δ) - θ = t • δ := by simp
      have ht_norm : ‖(θ + t • δ) - θ‖ ≤ ‖δ‖ := by
        rw [hsub, norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg δ) ht.2
      have hlin_sub : t • (fisherInfo θ).toEuclideanLin δ =
          (fisherInfo θ).toEuclideanLin ((θ + t • δ) - θ) := by simp
      rw [Real.norm_eq_abs, hlin_sub]
      calc
        |⟪δ, (∫ z, (score (θ + t • δ) z - score θ z) ∂(P θ)) +
            (fisherInfo θ).toEuclideanLin ((θ + t • δ) - θ)⟫|
            ≤ ‖δ‖ * ‖(∫ z, (score (θ + t • δ) z - score θ z) ∂(P θ)) +
                (fisherInfo θ).toEuclideanLin ((θ + t • δ) - θ)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖δ‖ * (C_exp * ‖(θ + t • δ) - θ‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (hexp _ hu_cb) (norm_nonneg δ)
        _ ≤ ‖δ‖ * (C_exp * ‖δ‖ ^ 2) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht_norm 2) hC_exp)
              (norm_nonneg δ)
        _ = C_exp * ‖δ‖ ^ 3 := by ring)
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hγ0 : γ 0 = 0 := by simp [γ, rem]
  have hγ1 : γ 1 = (∫ z, (Real.log (p ϑ z) - Real.log (p θ z) - ⟪ϑ - θ, score θ z⟫) ∂(P θ)) +
      (1 / 2) * Q := by dsimp [γ, rem, δ]; rw [one_smul, add_sub_cancel]; ring
  dsimp only [δ] at hmvt
  rw [hγ1, hγ0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one] at hmvt
  exact hmvt

/-- **Bartlett's observed information identity**: under `IsRegularIIDModel` and
`HasTwiceDiffLikelihood` at `θ₀ ∈ TT`, `∫ z, obsInfoOne θ₀ z a b ∂(P θ₀) = fisherInfo θ₀ a b`. -/
theorem integral_obsInfoOne_eq_fisherInfo
    (hreg : IsRegularIIDModel μ P TT p score fisherInfo)
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hθ₀ : θ₀ ∈ TT)
    {obsInfoOne : EuclideanSpace ℝ (Fin d) → Z → Matrix (Fin d) (Fin d) ℝ}
    (htwice : HasTwiceDiffLikelihood P TT score θ₀ obsInfoOne) (a b : Fin d) :
    ∫ z, obsInfoOne θ₀ z a b ∂(P θ₀) = fisherInfo θ₀ a b := by
  let _ : IsProbabilityMeasure (P θ₀) := hreg.isProb θ₀ hθ₀
  obtain ⟨r₁, hr₁_pos, hball₁, M, _, _, C_exp, _, _, hM_meas, _, _, _, _, hM_sq, _, hlip_s,
    hexp_s, _⟩ := hreg.local_score_and_concavity θ₀ hθ₀
  obtain ⟨r₀, hr₀_pos, _, hfderiv_s, _, hobs_meas, hobs_sq, M₂, _, hM₂_nn, hM₂_int, hlip_obs⟩ :=
    htwice.exists_nhds_twiceDiff
  let r_m : ℝ := min r₁ r₀; have hr_pos : 0 < r_m := lt_min hr₁_pos hr₀_pos
  have hM_int : Integrable M (P θ₀) :=
    ((memLp_two_iff_integrable_sq hM_meas.aestronglyMeasurable).mpr
      (hM_sq θ₀ (Metric.mem_closedBall_self hr₁_pos.le)).1).integrable one_le_two
  have hobs_int : Integrable (fun z ↦ obsInfoOne θ₀ z a b) (P θ₀) :=
    ((memLp_two_iff_integrable_sq (hobs_meas a b).aestronglyMeasurable).mpr
      (hobs_sq a b)).integrable one_le_two
  let e_a : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single a (1 : ℝ)
  let e_b : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single b (1 : ℝ)
  have heb_norm : ‖e_b‖ = 1 := by simp [e_b]
  suffices hle_t : ∀ t : ℝ, 0 < t → t ≤ r_m →
      |(∫ z, obsInfoOne θ₀ z a b ∂(P θ₀)) - fisherInfo θ₀ a b| ≤
        (C_exp + ∫ z, M₂ z ∂(P θ₀)) * t by
    have hk : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have hlim : Tendsto (fun k : ℕ ↦ (C_exp + ∫ z, M₂ z ∂(P θ₀)) * (r_m / (k + 1 : ℝ)))
        atTop (𝓝 0) := by
      simpa [mul_zero, div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_const_nhds.mul hk)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
      fun k ↦ hle_t (r_m / (k + 1 : ℝ)) (by positivity)
        (div_le_self hr_pos.le (by exact_mod_cast Nat.le_add_left 1 k))))
  intro t ht_pos ht_le
  let ϑ : EuclideanSpace ℝ (Fin d) := θ₀ + t • e_b
  have hϑ_dist : ‖ϑ - θ₀‖ = t := by
    dsimp [ϑ]; rw [add_sub_cancel_left, norm_smul, heb_norm, Real.norm_of_nonneg ht_pos.le, mul_one]
  have hϑ_b1 : ϑ ∈ Metric.closedBall θ₀ r₁ := by
    rw [Metric.mem_closedBall, dist_eq_norm, hϑ_dist]; exact ht_le.trans (min_le_left _ _)
  have hdiff_int : Integrable (fun z ↦ score ϑ z - score θ₀ z) (P θ₀) :=
    Integrable.mono' (hM_int.mul_const ‖ϑ - θ₀‖)
      ((hreg.measurable_score ϑ (hball₁ hϑ_b1)).sub
        (hreg.measurable_score θ₀ hθ₀)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ hlip_s z ϑ hϑ_b1 θ₀ (Metric.mem_closedBall_self hr₁_pos.le))
  have hb1 : |(t⁻¹ * ∫ z, ⟪e_a, score ϑ z - score θ₀ z⟫ ∂(P θ₀)) +
      fisherInfo θ₀ a b| ≤ C_exp * t := by
    have hcoord := (PiLp.norm_apply_le (p := 2)
      ((∫ z, (score ϑ z - score θ₀ z) ∂(P θ₀)) + (fisherInfo θ₀).toEuclideanLin (ϑ - θ₀)) a).trans
      (hexp_s θ₀ (Metric.mem_closedBall_self hr₁_pos.le) ϑ hϑ_b1)
    have hproj : ((∫ z, (score ϑ z - score θ₀ z) ∂(P θ₀)).ofLp a) =
        ∫ z, ⟪e_a, score ϑ z - score θ₀ z⟫ ∂(P θ₀) := by
      have h1 : ((∫ z, (score ϑ z - score θ₀ z) ∂(P θ₀)).ofLp a) =
          ⟪e_a, ∫ z, (score ϑ z - score θ₀ z) ∂(P θ₀)⟫ := by
        simp [e_a, EuclideanSpace.inner_single_left]
      rw [h1]; simpa [innerSL_apply_apply] using ((innerSL ℝ e_a).integral_comp_comm hdiff_int).symm
    have hmat : ((fisherInfo θ₀).toEuclideanLin (ϑ - θ₀)).ofLp a = t * fisherInfo θ₀ a b := by
      have hsub : ϑ - θ₀ = t • e_b := by simp [ϑ]
      rw [hsub, map_smul]; simp [e_b, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [PiLp.add_apply, hproj, hmat, hϑ_dist, Real.norm_eq_abs] at hcoord
    have hmul := mul_le_mul_of_nonneg_left hcoord (inv_nonneg.mpr ht_pos.le)
    have hleft : |t⁻¹ * (∫ z, ⟪e_a, score ϑ z - score θ₀ z⟫ ∂(P θ₀)) + fisherInfo θ₀ a b| =
        t⁻¹ * |(∫ z, ⟪e_a, score ϑ z - score θ₀ z⟫ ∂(P θ₀)) + t * fisherInfo θ₀ a b| := by
      calc
        |t⁻¹ * (∫ z, ⟪e_a, score ϑ z - score θ₀ z⟫ ∂(P θ₀)) + fisherInfo θ₀ a b|
            = |t⁻¹ * ((∫ z, ⟪e_a, score ϑ z - score θ₀ z⟫ ∂(P θ₀)) + t * fisherInfo θ₀ a b)| := by
              congr 1; field_simp [ht_pos.ne']
        _ = t⁻¹ * |(∫ z, ⟪e_a, score ϑ z - score θ₀ z⟫ ∂(P θ₀)) + t * fisherInfo θ₀ a b| := by
              rw [abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
    rw [← hleft, show t⁻¹ * (C_exp * t ^ 2) = C_exp * t by field_simp [ht_pos.ne']] at hmul
    exact hmul
  have hb2 : |(t⁻¹ * ∫ z, ⟪e_a, score ϑ z - score θ₀ z⟫ ∂(P θ₀)) +
      ∫ z, obsInfoOne θ₀ z a b ∂(P θ₀)| ≤ (∫ z, M₂ z ∂(P θ₀)) * t := by
    have hpt (z : Z) : |t⁻¹ * ⟪e_a, score ϑ z - score θ₀ z⟫ + obsInfoOne θ₀ z a b| ≤
        M₂ z * t := by
      let ψ : ℝ → ℝ := fun s ↦ ⟪e_a, score (θ₀ + s • e_b) z + s • (obsInfoOne θ₀ z a b • e_a)⟫
      have hmem_s {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) : θ₀ + s • e_b ∈ Metric.closedBall θ₀ r₀ := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, heb_norm,
          Real.norm_of_nonneg hs.1, mul_one]
        exact hs.2.trans (ht_le.trans (min_le_right _ _))
      have hd_ψ {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
          HasDerivAt ψ (-obsInfoOne (θ₀ + s • e_b) z a b + obsInfoOne θ₀ z a b) s := by
        have hlin : HasDerivAt (fun u : ℝ ↦ θ₀ + u • e_b) e_b s :=
          (((hasDerivAt_id s).smul_const e_b).const_add θ₀).congr_deriv (one_smul ℝ e_b)
        have hsc1 := (hfderiv_s z (θ₀ + s • e_b) (hmem_s hs)).comp_hasDerivAt s hlin
        have hsc2 : HasDerivAt (fun u : ℝ ↦ u • (obsInfoOne θ₀ z a b • e_a))
            (obsInfoOne θ₀ z a b • e_a) s :=
          ((hasDerivAt_id s).smul_const (obsInfoOne θ₀ z a b • e_a)).congr_deriv (one_smul ℝ _)
        exact ((innerSL ℝ e_a).hasFDerivAt.comp_hasDerivAt s (hsc1.add hsc2)).congr_deriv (by
          simp [innerSL_apply_apply, inner_add_right, e_a, e_b, EuclideanSpace.inner_single_left,
            Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
            Matrix.col_apply])
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Icc (0 : ℝ) t) (C := M₂ z * t)
        (fun s hs ↦ (hd_ψ hs).hasDerivWithinAt)
        (fun s hs ↦ by
          rw [Real.norm_eq_abs,
            show -obsInfoOne (θ₀ + s • e_b) z a b + obsInfoOne θ₀ z a b =
              -(obsInfoOne (θ₀ + s • e_b) z a b - obsInfoOne θ₀ z a b) by ring, abs_neg]
          refine (hlip_obs z (θ₀ + s • e_b) (hmem_s hs) a b).trans ?_
          rw [add_sub_cancel_left, norm_smul, heb_norm, Real.norm_of_nonneg hs.1, mul_one]
          exact mul_le_mul_of_nonneg_left hs.2 (hM₂_nn z))
        (convex_Icc 0 t) ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩
      have hψ_diff : ψ t - ψ 0 = ⟪e_a, score ϑ z - score θ₀ z⟫ + t * obsInfoOne θ₀ z a b := by
        dsimp [ψ, ϑ]
        simp [inner_add_right, inner_sub_right, e_a, EuclideanSpace.inner_single_left]; ring
      rw [hψ_diff, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos ht_pos] at hmvt
      have hmul := mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr ht_pos.le)
      have hleft : |t⁻¹ * ⟪e_a, score ϑ z - score θ₀ z⟫ + obsInfoOne θ₀ z a b| =
          t⁻¹ * |⟪e_a, score ϑ z - score θ₀ z⟫ + t * obsInfoOne θ₀ z a b| := by
        calc
          |t⁻¹ * ⟪e_a, score ϑ z - score θ₀ z⟫ + obsInfoOne θ₀ z a b|
              = |t⁻¹ * (⟪e_a, score ϑ z - score θ₀ z⟫ + t * obsInfoOne θ₀ z a b)| := by
                congr 1; field_simp [ht_pos.ne']
          _ = t⁻¹ * |⟪e_a, score ϑ z - score θ₀ z⟫ + t * obsInfoOne θ₀ z a b| := by
                rw [abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
      rw [← hleft, show t⁻¹ * (M₂ z * t * t) = M₂ z * t by field_simp [ht_pos.ne']] at hmul
      exact hmul
    have hint_sc_a : Integrable (fun z ↦ ⟪e_a, score ϑ z - score θ₀ z⟫) (P θ₀) :=
      (innerSL ℝ e_a).integrable_comp hdiff_int
    rw [← integral_const_mul, ← integral_add (hint_sc_a.const_mul t⁻¹) hobs_int]
    exact abs_integral_le_integral_abs.trans
      ((integral_mono ((hint_sc_a.const_mul t⁻¹).add hobs_int).abs (hM₂_int.mul_const t) hpt
        ).trans_eq (integral_mul_const t M₂))
  have hsub : (∫ z, obsInfoOne θ₀ z a b ∂(P θ₀)) - fisherInfo θ₀ a b =
      ((t⁻¹ * ∫ z, ⟪e_a, score ϑ z - score θ₀ z⟫ ∂(P θ₀)) + ∫ z, obsInfoOne θ₀ z a b ∂(P θ₀)) -
      ((t⁻¹ * ∫ z, ⟪e_a, score ϑ z - score θ₀ z⟫ ∂(P θ₀)) + fisherInfo θ₀ a b) := by ring
  rw [hsub]
  linarith [abs_sub ((t⁻¹ * ∫ z, ⟪e_a, score ϑ z - score θ₀ z⟫ ∂(P θ₀)) +
      ∫ z, obsInfoOne θ₀ z a b ∂(P θ₀))
    ((t⁻¹ * ∫ z, ⟪e_a, score ϑ z - score θ₀ z⟫ ∂(P θ₀)) + fisherInfo θ₀ a b)]

end RegularityConsequences

end Papers.arxiv_2507_09007
