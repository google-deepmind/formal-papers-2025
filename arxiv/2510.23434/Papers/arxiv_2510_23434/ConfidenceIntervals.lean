module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristotelis Epanomeritakis, Davide Viviano,
   "Learning What to Learn: Experimental Design when Combining Experimental with Observational
   Evidence", arXiv:2510.23434 (v6), https://arxiv.org/abs/2510.23434v6. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2510_23434.Setup
public import Papers.arxiv_2510_23434.GaussianAudience
public import Papers.arxiv_2510_23434.LinearRegret
public import Papers.arxiv_2510_23434.FrontierGeometry
public import Papers.arxiv_2510_23434.AudienceFrontier
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# One-Sided Bias-Aware Confidence Intervals

Formalization of Section 5.1 of `arXiv:2510.23434v6`:
1. `lowerConfBound` and `lowerConfBound_eq`: worst-case `(1 - \eta)` one-sided lower confidence
   bound under ambiguity set `C`.
2. `expectedExcessLengthFn`, `worstCaseExcessLength`, and `oracleExcessLength`: expected excess
   length functional `G_z(a, b)`, its monotonicity and positive homogeneity, and exact worst-case
   and oracle characterizations (`worstCaseExcessLength_eq`).
3. `ciProportionalRegret`: closed-form max characterization (`ciProportionalRegret_eq_max`) and
   coincidence of optimal design-estimator pairs with MSE proportional regret for point-identified
   targets (`ciProportionalRegret_argmin_eq_mse`).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped RealInnerProductSpace ENNReal Topology NNReal

namespace Papers.arxiv_2510_23434

/-! ### Section 5.1: One-sided bias-aware confidence intervals -/

section ConfidenceIntervals

variable {p_o p p_e : ℕ}

/-- One-sided `(1 - \eta)` worst-case lower confidence bound `\iota_B(\mathcal{E}, \Sigma, W)`. -/
noncomputable def lowerConfBound
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (C : UncertaintySet p_o) (ω₀ : ℝ) (ωUnder : EuclideanSpace ℝ (Fin p)) (z B : ℝ)
    (d : ExperimentDesign p_o p_e)
    (W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ)
    (S : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments)) : ℝ :=
  sInf ((fun b : EuclideanSpace ℝ (Fin p_o) ↦
    (ω₀ + ⟪ωUnder, linearEstimatorThetaHat (Λ d.experiments) W S⟫) -
      ⟪obsPart (linearEstimatorWeights (Λ d.experiments) W ωUnder), b⟫ -
      z * √(alphaVar d.cov (linearEstimatorWeights (Λ d.experiments) W ωUnder))) ''
    uncertaintyBall C B)

lemma lowerConfBound_def
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (C : UncertaintySet p_o) (ω₀ : ℝ) (ωUnder : EuclideanSpace ℝ (Fin p)) (z B : ℝ)
    (d : ExperimentDesign p_o p_e)
    (W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ)
    (S : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments)) :
    lowerConfBound Λ C ω₀ ωUnder z B d W S =
      sInf ((fun b : EuclideanSpace ℝ (Fin p_o) ↦
        (ω₀ + ⟪ωUnder, linearEstimatorThetaHat (Λ d.experiments) W S⟫) -
          ⟪obsPart (linearEstimatorWeights (Λ d.experiments) W ωUnder), b⟫ -
          z * √(alphaVar d.cov (linearEstimatorWeights (Λ d.experiments) W ωUnder))) ''
        uncertaintyBall C B) := rfl

private lemma sInf_const_sub_image {U : Set ℝ} (hne : U.Nonempty) (hbdd : BddAbove U) (c : ℝ) :
    sInf ((fun x : ℝ ↦ c - x) '' U) = c - sSup U := by
  refine le_antisymm ?_ (le_csInf (hne.image _) fun _ ⟨x, hx, h⟩ ↦
    h ▸ sub_le_sub_left (le_csSup hbdd hx) c)
  rw [le_sub_comm]; refine csSup_le hne fun x hx ↦ ?_; rw [le_sub_comm]; obtain ⟨M, hM⟩ := hbdd
  exact csInf_le ⟨c - M, by rintro _ ⟨y, hy, rfl⟩; linarith [hM hy]⟩ ⟨x, hx, rfl⟩

/-- Closed form of the conservative lower confidence bound under symmetric uncertainty `\mathcal{C}`
and nonnegative bias radius `B \ge 0`. -/
theorem lowerConfBound_eq
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    {C : UncertaintySet p_o} (hC : C.IsSymmetric) (ω₀ : ℝ)
    (ωUnder : EuclideanSpace ℝ (Fin p)) (z : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (d : ExperimentDesign p_o p_e)
    (W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ)
    (S : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments)) :
    lowerConfBound Λ C ω₀ ωUnder z B d W S =
      (ω₀ + ⟪ωUnder, linearEstimatorThetaHat (Λ d.experiments) W S⟫) -
        z * √(alphaVar d.cov (linearEstimatorWeights (Λ d.experiments) W ωUnder)) -
        B * √(betaSens C (linearEstimatorWeights (Λ d.experiments) W ωUnder)) := by
  rw [lowerConfBound_def]; set aUnder := linearEstimatorWeights (Λ d.experiments) W ωUnder
  set c : ℝ :=
    (ω₀ + ⟪ωUnder, linearEstimatorThetaHat (Λ d.experiments) W S⟫) - z * √(alphaVar d.cov aUnder)
  have himg : ((fun b : EuclideanSpace ℝ (Fin p_o) ↦
        (ω₀ + ⟪ωUnder, linearEstimatorThetaHat (Λ d.experiments) W S⟫) -
          ⟪obsPart aUnder, b⟫ - z * √(alphaVar d.cov aUnder)) '' uncertaintyBall C B) =
      (fun x : ℝ ↦ c - x) '' ((fun b : EuclideanSpace ℝ (Fin p_o) ↦ ⟪obsPart aUnder, b⟫) ''
        uncertaintyBall C B) := by
    ext y; simp only [mem_image]
    exact ⟨fun ⟨b, hb, h⟩ ↦ ⟨⟪obsPart aUnder, b⟫, ⟨b, hb, rfl⟩, by linarith⟩,
      fun ⟨_, ⟨b, hb, rfl⟩, h⟩ ↦ ⟨b, hb, by linarith⟩⟩
  rw [himg, sInf_const_sub_image ((uncertaintyBall_nonempty C B).image _)
    ((isCompact_uncertaintyBall C B).image (by fun_prop)).bddAbove c,
    sSup_uncertaintyBall_inner_eq hC (obsPart aUnder) hB, betaSens_def]

lemma lowerConfBound_eq_inner
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    {C : UncertaintySet p_o} (hC : C.IsSymmetric) (ω₀ : ℝ)
    (ωUnder : EuclideanSpace ℝ (Fin p)) (z : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (d : ExperimentDesign p_o p_e)
    {W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ}
    (hW : IsAdmissibleWeightMatrix (Λ d.experiments) W)
    (S : EuclideanSpace ℝ (Fin p_o ⊕ d.experiments)) :
    lowerConfBound Λ C ω₀ ωUnder z B d W S =
      (ω₀ + ⟪linearEstimatorWeights (Λ d.experiments) W ωUnder, S⟫) -
        z * √(alphaVar d.cov (linearEstimatorWeights (Λ d.experiments) W ωUnder)) -
        B * √(betaSens C (linearEstimatorWeights (Λ d.experiments) W ωUnder)) := by
  rw [lowerConfBound_eq Λ hC ω₀ ωUnder z hB d W S, linearEstimator_inner_eq hW]

/-- Expected absolute excess length functional
`G(z, x, y) = \int_{\mathbb{R}} |x(z - w) + 2y| \, \mathrm{d}\Phi(w)`
under `W \sim \mathcal{N}(0, 1)`. -/
noncomputable def expectedExcessLengthFn (z x y : ℝ) : ℝ :=
  ∫ w : ℝ, |x * (z - w) + 2 * y| ∂(gaussianReal 0 1)

lemma expectedExcessLengthFn_def (z x y : ℝ) :
    expectedExcessLengthFn z x y = ∫ w : ℝ, |x * (z - w) + 2 * y| ∂(gaussianReal 0 1) := rfl

private lemma integrable_of_abs_le_linear {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (gaussianReal 0 1)) (a b : ℝ) (h : ∀ w : ℝ, |f w| ≤ a + b * ‖w‖) :
    Integrable f (gaussianReal 0 1) :=
  Integrable.mono' ((integrable_const a).add
    ((IsGaussian.memLp_two_id (μ := gaussianReal (0 : ℝ) 1)).integrable one_le_two |>.norm.const_mul
      b)) hf (Eventually.of_forall fun w ↦ (Real.norm_eq_abs _).trans_le (h w))

private lemma abs_sub_add_abs_add (u v : ℝ) : |u - v| + |u + v| = 2 * max |u| |v| := by
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hu, abs_of_nonneg hv, abs_of_nonneg (add_nonneg hu hv)]
    rcases le_total u v with h | h <;> [rw [abs_of_nonpos (sub_nonpos.2 h), max_eq_right h];
      rw [abs_of_nonneg (sub_nonneg.2 h), max_eq_left h]] <;> ring
  · rw [abs_of_nonneg hu, abs_of_nonpos hv, abs_of_nonneg (sub_nonneg.2 (hv.trans hu))]
    rcases le_total u (-v) with h | h <;> [rw [abs_of_nonpos (by linarith), max_eq_right h];
      rw [abs_of_nonneg (by linarith), max_eq_left h]] <;> ring
  · rw [abs_of_nonpos hu, abs_of_nonneg hv, abs_of_nonpos (sub_nonpos.2 (hu.trans hv))]
    rcases le_total (-u) v with h | h <;> [rw [abs_of_nonneg (by linarith), max_eq_right h];
      rw [abs_of_nonpos (by linarith), max_eq_left h]] <;> ring
  · rw [abs_of_nonpos hu, abs_of_nonpos hv, abs_of_nonpos (add_nonpos hu hv)]
    rcases le_total (-u) (-v) with h | h <;> [rw [abs_of_nonneg (by linarith), max_eq_right h];
      rw [abs_of_nonpos (by linarith), max_eq_left h]] <;> ring

private lemma integral_abs_sub_mul_eq_max (a b : ℝ) :
    ∫ w : ℝ, |a - b * w| ∂(gaussianReal 0 1) =
      ∫ w : ℝ, max |a| |b * w| ∂(gaussianReal 0 1) := by
  let γ := gaussianReal (0 : ℝ) 1
  have hneg : γ.map (fun w : ℝ ↦ -w) = γ :=
    ProbabilityTheory.IsGaussian.map_neg_eq_self γ (by rw [integral_id_gaussianReal])
  have hsub : Integrable (fun w : ℝ ↦ |a - b * w|) γ :=
    integrable_of_abs_le_linear (by fun_prop) |a| |b| fun w ↦ by
      rw [abs_abs]; calc |a - b * w| ≤ |a| + |-(b * w)| := abs_add_le _ _
        _ = |a| + |b| * ‖w‖ := by rw [abs_neg, abs_mul, Real.norm_eq_abs]
  have hadd : Integrable (fun w : ℝ ↦ |a + b * w|) γ :=
    integrable_of_abs_le_linear (by fun_prop) |a| |b| fun w ↦ by
      rw [abs_abs]; calc |a + b * w| ≤ |a| + |b * w| := abs_add_le _ _
        _ = |a| + |b| * ‖w‖ := by rw [abs_mul, Real.norm_eq_abs]
  have heq : ∫ w : ℝ, |a - b * w| ∂γ = ∫ w : ℝ, |a + b * w| ∂γ := by
    conv_lhs => rw [← hneg, integral_map (by fun_prop) (by fun_prop)]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ by ring_nf)
  refine mul_left_cancel₀ two_ne_zero ?_
  calc 2 * ∫ w : ℝ, |a - b * w| ∂γ = (∫ w : ℝ, |a - b * w| ∂γ) + ∫ w : ℝ, |a + b * w| ∂γ := by
          linarith
    _ = ∫ w : ℝ, (|a - b * w| + |a + b * w|) ∂γ := (integral_add hsub hadd).symm
    _ = ∫ w : ℝ, 2 * max |a| |b * w| ∂γ :=
          integral_congr_ae (Eventually.of_forall fun w ↦ abs_sub_add_abs_add a (b * w))
    _ = 2 * ∫ w : ℝ, max |a| |b * w| ∂γ := integral_const_mul 2 _

private lemma integrable_max_abs (a b : ℝ) :
    Integrable (fun w : ℝ ↦ max |a| |b * w|) (gaussianReal 0 1) :=
  integrable_of_abs_le_linear (by fun_prop) |a| |b| fun w ↦ by
    rw [abs_of_nonneg (le_trans (abs_nonneg a) (le_max_left _ _)), abs_mul, ← Real.norm_eq_abs w]
    exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (abs_nonneg a))

/-- Reflection symmetry representation `G(z, x, y) = \mathbb{E}[\max(|xz + 2y|, |xW|)]` for
`W \sim \mathcal{N}(0, 1)`. -/
theorem expectedExcessLengthFn_eq_integral_max (z x y : ℝ) : expectedExcessLengthFn z x y =
      ∫ w : ℝ, max |x * z + 2 * y| |x * w| ∂(gaussianReal 0 1) := by
  rw [expectedExcessLengthFn_def,
    show (fun w : ℝ ↦ |x * (z - w) + 2 * y|) = fun w : ℝ ↦ |(x * z + 2 * y) - x * w| from by
      ext w; ring_nf]
  exact integral_abs_sub_mul_eq_max (x * z + 2 * y) x

/-- Joint monotonicity of `(x, y) \mapsto G(z, x, y)` on `\mathbb{R}_{\ge 0}^2` whenever
`z \ge 0`. -/
theorem expectedExcessLengthFn_mono {z x₁ x₂ y₁ y₂ : ℝ} (hz : 0 ≤ z)
    (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) :
    expectedExcessLengthFn z x₁ y₁ ≤ expectedExcessLengthFn z x₂ y₂ := by
  rw [expectedExcessLengthFn_eq_integral_max, expectedExcessLengthFn_eq_integral_max]
  refine integral_mono (integrable_max_abs _ _) (integrable_max_abs _ _) fun w ↦ max_le_max ?_ ?_
  · rw [abs_of_nonneg (add_nonneg (mul_nonneg hx₁ hz) (mul_nonneg zero_le_two hy₁)),
      abs_of_nonneg (add_nonneg (mul_nonneg (hx₁.trans hx) hz)
        (mul_nonneg zero_le_two (hy₁.trans hy)))]
    gcongr
  · rw [abs_mul, abs_mul, abs_of_nonneg hx₁, abs_of_nonneg (hx₁.trans hx)]; gcongr

/-- Positive homogeneity `G(z, rx, ry) = r G(z, x, y)` for `r \ge 0`. -/
theorem expectedExcessLengthFn_smul (z : ℝ) {r : ℝ} (hr : 0 ≤ r) (x y : ℝ) :
    expectedExcessLengthFn z (r * x) (r * y) = r * expectedExcessLengthFn z x y := by
  rw [expectedExcessLengthFn_def, expectedExcessLengthFn_def, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun w ↦ by
    dsimp only; rw [show r * x * (z - w) + 2 * (r * y) = r * (x * (z - w) + 2 * y) from by ring,
      abs_mul, abs_of_nonneg hr])

private lemma expectedExcessLengthFn_right_zero (z : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    expectedExcessLengthFn z x 0 = x * expectedExcessLengthFn z 1 0 := by
  simpa using expectedExcessLengthFn_smul z hx 1 0

/-- Evaluation of `G(z, 0, y) = 2y` for `y \ge 0`. -/
theorem expectedExcessLengthFn_zero_left (z : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    expectedExcessLengthFn z 0 y = 2 * y := by
  simp [expectedExcessLengthFn_def, abs_of_nonneg (by positivity : 0 ≤ 2 * y)]

/-- Strict positivity of `G(z, 1, 0)` for all `z \in \mathbb{R}`. -/
theorem expectedExcessLengthFn_one_zero_pos (z : ℝ) : 0 < expectedExcessLengthFn z 1 0 := by
  rw [expectedExcessLengthFn_def]
  have hint : Integrable (fun w : ℝ ↦ |1 * (z - w) + 2 * 0|) (gaussianReal 0 1) :=
    integrable_of_abs_le_linear (by fun_prop) |z| 1 fun w ↦ by
      rw [abs_abs]; calc |1 * (z - w) + 2 * 0| = |z - w| := by ring_nf
        _ ≤ |z| + |-w| := abs_add_le _ _
        _ = |z| + 1 * ‖w‖ := by rw [abs_neg, one_mul, Real.norm_eq_abs]
  have hnn : 0 ≤ᵐ[gaussianReal 0 1] fun w : ℝ ↦ |1 * (z - w) + 2 * 0| :=
    Eventually.of_forall fun _ ↦ abs_nonneg _
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun h0 ↦ ?_
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 h0.symm
  have hid : (id : ℝ → ℝ) =ᵐ[gaussianReal 0 1] fun _ ↦ z := by
    filter_upwards [hae] with w hw; change |1 * (z - w) + 2 * 0| = 0 at hw
    rw [one_mul, mul_zero, add_zero, abs_eq_zero, sub_eq_zero] at hw; exact hw.symm
  have hvar0 : Var[id; gaussianReal (0 : ℝ) 1] = 0 := by
    rw [variance_congr hid, variance_eq_integral aemeasurable_const]; simp
  have hvar1 : Var[id; gaussianReal (0 : ℝ) 1] = 1 := by simp
  linarith

private lemma expectedExcessLengthFn_le_add (z : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    expectedExcessLengthFn z x y ≤ x * expectedExcessLengthFn z 1 0 + 2 * y := by
  rw [expectedExcessLengthFn_def, expectedExcessLengthFn_def, ← integral_const_mul]
  have hint1 : Integrable (fun w : ℝ ↦ x * |1 * (z - w) + 2 * 0|) (gaussianReal 0 1) :=
    integrable_of_abs_le_linear (by fun_prop) (x * |z|) x fun w ↦ by
      rw [abs_mul, abs_of_nonneg hx, abs_abs]
      calc x * |1 * (z - w) + 2 * 0| = x * |z - w| := by ring_nf
        _ ≤ x * (|z| + |-w|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hx
        _ = x * |z| + x * ‖w‖ := by rw [abs_neg, Real.norm_eq_abs]; ring
  have hint2 : Integrable (fun _ : ℝ ↦ 2 * y) (gaussianReal 0 1) := integrable_const _
  have hconst : (∫ _ : ℝ, 2 * y ∂gaussianReal 0 1) = 2 * y := by simp
  nth_rw 2 [← hconst]; rw [← integral_add hint1 hint2]
  refine integral_mono (integrable_of_abs_le_linear (by fun_prop) (x * |z| + 2 * y) x fun w ↦ by
    rw [abs_abs]; calc |x * (z - w) + 2 * y| ≤ |x * (z - w)| + |2 * y| := abs_add_le _ _
      _ ≤ x * (|z| + |-w|) + 2 * y := by
          rw [abs_mul, abs_of_nonneg hx, abs_of_nonneg (by positivity : 0 ≤ 2 * y)]
          gcongr; exact abs_add_le _ _
      _ = (x * |z| + 2 * y) + x * ‖w‖ := by rw [abs_neg, Real.norm_eq_abs]; ring)
    (hint1.add hint2) fun w ↦ ?_
  calc |x * (z - w) + 2 * y| ≤ |x * (z - w)| + |2 * y| := abs_add_le _ _
    _ = x * |1 * (z - w) + 2 * 0| + 2 * y := by
        rw [abs_mul, abs_of_nonneg hx, abs_of_nonneg (by positivity : 0 ≤ 2 * y)]; ring_nf

private lemma expectedExcessLengthFn_ge_two_mul {z x y : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x)
    (hy : 0 ≤ y) : 2 * y ≤ expectedExcessLengthFn z x y :=
  (expectedExcessLengthFn_zero_left z hy).symm.trans_le
    (expectedExcessLengthFn_mono hz le_rfl hx hy le_rfl)

/-- Standard normal `(1 - \eta)`-quantile is strictly positive for `\eta \in (0, 1/2)`. -/
lemma standardNormalQuantile_pos {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    0 < (gaussianReal 0 1).quantile (1 - η) := by
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one ⟨by linarith, by linarith⟩]
  refine mul_pos (Real.sqrt_pos.2 zero_lt_two) ?_; rw [← Real.erfInv_zero]
  exact Real.strictMonoOn_erfInv ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)

/-- Worst-case expected excess length `\mathrm{Len}_B(\mathcal{E}, \Sigma, W)`. -/
noncomputable def worstCaseExcessLength
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (C : UncertaintySet p_o) (ω₀ : ℝ) (ωUnder θ : EuclideanSpace ℝ (Fin p)) (z B : ℝ)
    (d : ExperimentDesign p_o p_e)
    (W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ) : ℝ :=
  sSup ((fun b : EuclideanSpace ℝ (Fin p_o) ↦
    ∫ s, |(ω₀ + ⟪ωUnder, θ⟫) - lowerConfBound Λ C ω₀ ωUnder z B d W s|
      ∂multivariateGaussian (meanVec Λ d.experiments θ b) d.cov) '' uncertaintyBall C B)

lemma worstCaseExcessLength_def
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (C : UncertaintySet p_o) (ω₀ : ℝ) (ωUnder θ : EuclideanSpace ℝ (Fin p)) (z B : ℝ)
    (d : ExperimentDesign p_o p_e)
    (W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ) :
    worstCaseExcessLength Λ C ω₀ ωUnder θ z B d W = sSup ((fun b : EuclideanSpace ℝ (Fin p_o) ↦
        ∫ s, |(ω₀ + ⟪ωUnder, θ⟫) - lowerConfBound Λ C ω₀ ωUnder z B d W s|
          ∂multivariateGaussian (meanVec Λ d.experiments θ b) d.cov) ''
        uncertaintyBall C B) := rfl

private lemma inner_toEuclideanLin_eq_alphaVar {E : Finset (Fin p_e)}
    (covM : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ) (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) :
    ⟪a, covM.toEuclideanLin a⟫ = alphaVar covM a := by
  rw [alphaVar_def, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma integral_excessLength_fixed_bias
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    {C : UncertaintySet p_o} (hC : C.IsSymmetric) (ω₀ : ℝ)
    (ωUnder θ : EuclideanSpace ℝ (Fin p)) (z : ℝ) {B : ℝ} (hB : 0 ≤ B)
    {d : ExperimentDesign p_o p_e} (hcov : d.cov.PosSemidef)
    {W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ}
    (hW : IsAdmissibleWeightMatrix (Λ d.experiments) W) (b : EuclideanSpace ℝ (Fin p_o)) :
    (∫ s, |(ω₀ + ⟪ωUnder, θ⟫) - lowerConfBound Λ C ω₀ ωUnder z B d W s|
      ∂multivariateGaussian (meanVec Λ d.experiments θ b) d.cov) =
      ∫ w : ℝ, max |√(alphaVar d.cov (linearEstimatorWeights (Λ d.experiments) W ωUnder)) * z +
          (B * √(betaSens C (linearEstimatorWeights (Λ d.experiments) W ωUnder)) -
            ⟪obsPart (linearEstimatorWeights (Λ d.experiments) W ωUnder), b⟫)|
        |√(alphaVar d.cov (linearEstimatorWeights (Λ d.experiments) W ωUnder)) * w|
        ∂(gaussianReal 0 1) := by
  set a := linearEstimatorWeights (Λ d.experiments) W ωUnder
  set x : ℝ := √(alphaVar d.cov a); set y : ℝ := B * √(betaSens C a)
  set u : ℝ := ⟪obsPart a, b⟫; set m : ℝ := ⟪a, meanVec Λ d.experiments θ b⟫
  have hm_eq : m = ⟪ωUnder, θ⟫ + u := by
    dsimp only [m, u]; rw [meanVec_def, inner_meanVec_eq,
      show WithLp.toLp 2 ((Λ d.experiments)ᵀ *ᵥ a.ofLp) = ωUnder from by
        ext j; exact congrFun (linearEstimatorWeights_transpose_mulVec hW ωUnder) j]
  have hvar_eq : (⟪a, d.cov.toEuclideanLin a⟫).toNNReal = NNReal.mk (x ^ 2) (sq_nonneg x) := by
    rw [inner_toEuclideanLin_eq_alphaVar]; ext; rw [Real.coe_toNNReal _ (alphaVar_nonneg hcov a)]
    exact (Real.sq_sqrt (alphaVar_nonneg hcov a)).symm
  have hmap_eq : (multivariateGaussian (meanVec Λ d.experiments θ b) d.cov).map
        (fun s ↦ ⟪a, s⟫) = (gaussianReal (0 : ℝ) 1).map (fun w : ℝ ↦ m + x * w) := by
    rw [TauCeti.Probability.map_inner_multivariateGaussian _ a hcov, hvar_eq,
      TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero, mul_one]
  let g : ℝ → ℝ := fun r ↦ |x * z + y + ⟪ωUnder, θ⟫ - r|
  have hint_s : (∫ s, |(ω₀ + ⟪ωUnder, θ⟫) - lowerConfBound Λ C ω₀ ωUnder z B d W s|
      ∂multivariateGaussian (meanVec Λ d.experiments θ b) d.cov) =
      ∫ s, g ⟪a, s⟫ ∂multivariateGaussian (meanVec Λ d.experiments θ b) d.cov := by
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_); dsimp only
    rw [lowerConfBound_eq_inner Λ hC ω₀ ωUnder z hB d hW s]
    change |(ω₀ + ⟪ωUnder, θ⟫) - ((ω₀ + ⟪a, s⟫) - z * x - y)| = |x * z + y + ⟪ωUnder, θ⟫ - ⟪a, s⟫|
    ring_nf
  rw [hint_s, ← integral_map (by fun_prop) (by fun_prop), hmap_eq,
    integral_map (by fun_prop) (by fun_prop),
    show (fun w : ℝ ↦ g (m + x * w)) = fun w : ℝ ↦ |(x * z + (y - u)) - x * w| from by
      ext w; dsimp only [g]; rw [hm_eq]; ring_nf]
  exact integral_abs_sub_mul_eq_max (x * z + (y - u)) x

/-- Closed-form worst-case expected excess length:
`\mathrm{Len}_B(\mathcal{E}, \Sigma, W) = G(z, \sqrt{\alpha(\mathcal{E}, \Sigma, \underline{a}_W)},
B \sqrt{\beta(\mathcal{E}, \underline{a}_W)})`. -/
theorem worstCaseExcessLength_eq
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    {C : UncertaintySet p_o} (hC : C.IsSymmetric) (ω₀ : ℝ)
    (ωUnder θ : EuclideanSpace ℝ (Fin p)) {z B : ℝ} (hz : 0 ≤ z) (hB : 0 ≤ B)
    {d : ExperimentDesign p_o p_e} (hcov : d.cov.PosSemidef)
    {W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ}
    (hW : IsAdmissibleWeightMatrix (Λ d.experiments) W) :
    worstCaseExcessLength Λ C ω₀ ωUnder θ z B d W = expectedExcessLengthFn z
        √(alphaVar d.cov (linearEstimatorWeights (Λ d.experiments) W ωUnder))
        (B * √(betaSens C (linearEstimatorWeights (Λ d.experiments) W ωUnder))) := by
  rw [worstCaseExcessLength_def]; set a := linearEstimatorWeights (Λ d.experiments) W ωUnder
  set x : ℝ := √(alphaVar d.cov a); set y : ℝ := B * √(betaSens C a)
  have hx_nn : 0 ≤ x := Real.sqrt_nonneg _; have hy_nn : 0 ≤ y := mul_nonneg hB (Real.sqrt_nonneg _)
  have hupper : ∀ b ∈ uncertaintyBall C B,
      (∫ s, |(ω₀ + ⟪ωUnder, θ⟫) - lowerConfBound Λ C ω₀ ωUnder z B d W s|
        ∂multivariateGaussian (meanVec Λ d.experiments θ b) d.cov) ≤
        expectedExcessLengthFn z x y := by
    intro b hb
    rw [integral_excessLength_fixed_bias Λ hC ω₀ ωUnder θ z hB hcov hW b,
      expectedExcessLengthFn_eq_integral_max]
    have hu_le : |⟪obsPart a, b⟫| ≤ y := by
      rcases hb with ⟨u, hu, rfl⟩; rw [real_inner_smul_right, abs_mul, abs_of_nonneg hB]
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_sq_eq_abs ⟪obsPart a, u⟫ ▸ Real.sqrt_le_sqrt (inner_sq_le_dualSeminormSq C _ hu))
        hB
    refine integral_mono (integrable_max_abs _ _) (integrable_max_abs _ _) fun w ↦
      max_le_max ?_ le_rfl
    change |x * z + (y - ⟪obsPart a, b⟫)| ≤ |x * z + 2 * y|
    rw [abs_of_nonneg (add_nonneg (mul_nonneg hx_nn hz) (sub_nonneg.2 (abs_le.1 hu_le).2)),
      abs_of_nonneg (add_nonneg (mul_nonneg hx_nn hz) (mul_nonneg zero_le_two hy_nn))]
    linarith [(abs_le.1 hu_le).1]
  obtain ⟨bStar, hbStar_mem, hbStar_eq⟩ := exists_mem_uncertaintyBall_inner_eq_neg hC (obsPart a) B
  have hattain : (∫ s, |(ω₀ + ⟪ωUnder, θ⟫) - lowerConfBound Λ C ω₀ ωUnder z B d W s|
      ∂multivariateGaussian (meanVec Λ d.experiments θ bStar) d.cov) =
      expectedExcessLengthFn z x y := by
    rw [integral_excessLength_fixed_bias Λ hC ω₀ ωUnder θ z hB hcov hW bStar,
      expectedExcessLengthFn_eq_integral_max, hbStar_eq]
    change (∫ w : ℝ, max |x * z + (y - -(B * √(betaSens C a)))| |x * w| ∂gaussianReal 0 1) =
      ∫ w : ℝ, max |x * z + 2 * y| |x * w| ∂gaussianReal 0 1
    exact integral_congr_ae (Eventually.of_forall fun w ↦ by dsimp only [y]; ring_nf)
  refine le_antisymm (csSup_le ((uncertaintyBall_nonempty C B).image _) fun _ ⟨b, hb, h⟩ ↦
    h ▸ hupper b hb) ?_
  rw [← hattain]
  exact le_csSup ⟨expectedExcessLengthFn z x y, by rintro _ ⟨b, hb, rfl⟩; exact hupper b hb⟩
    ⟨bStar, hbStar_mem, rfl⟩

/-- Oracle minimum worst-case excess length `\delta(t)`. -/
noncomputable def oracleExcessLength
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) (Wset : (d : ExperimentDesign p_o p_e) →
      Set (Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ))
    (C : UncertaintySet p_o) (ω₀ : ℝ) (ωUnder θ : EuclideanSpace ℝ (Fin p)) (z t : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ d ∈ D, ∃ W ∈ Wset d, r = worstCaseExcessLength Λ C ω₀ ωUnder θ z t d W }

lemma oracleExcessLength_def
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) (Wset : (d : ExperimentDesign p_o p_e) →
      Set (Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ))
    (C : UncertaintySet p_o) (ω₀ : ℝ) (ωUnder θ : EuclideanSpace ℝ (Fin p)) (z t : ℝ) :
    oracleExcessLength Λ D Wset C ω₀ ωUnder θ z t = sInf { r : ℝ | ∃ d ∈ D, ∃ W ∈ Wset d,
        r = worstCaseExcessLength Λ C ω₀ ωUnder θ z t d W } := rfl

/-- Confidence interval proportional regret `\mathcal{R}^{\mathrm{CI}}(\mathcal{E}, \Sigma, W)`. -/
noncomputable def ciProportionalRegret
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) (Wset : (d : ExperimentDesign p_o p_e) →
      Set (Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ))
    (C : UncertaintySet p_o) (ω₀ : ℝ) (ωUnder θ : EuclideanSpace ℝ (Fin p)) (z : ℝ)
    (d : ExperimentDesign p_o p_e)
    (W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ) : ℝ≥0∞ :=
  ⨆ (B : ℝ) (_ : 0 ≤ B), regretRatio (worstCaseExcessLength Λ C ω₀ ωUnder θ z B d W)
      (oracleExcessLength Λ D Wset C ω₀ ωUnder θ z B)

lemma ciProportionalRegret_def
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (D : Set (ExperimentDesign p_o p_e)) (Wset : (d : ExperimentDesign p_o p_e) →
      Set (Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ))
    (C : UncertaintySet p_o) (ω₀ : ℝ) (ωUnder θ : EuclideanSpace ℝ (Fin p)) (z : ℝ)
    (d : ExperimentDesign p_o p_e)
    (W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ) :
    ciProportionalRegret Λ D Wset C ω₀ ωUnder θ z d W = ⨆ (B : ℝ) (_ : 0 ≤ B),
        regretRatio (worstCaseExcessLength Λ C ω₀ ωUnder θ z B d W)
          (oracleExcessLength Λ D Wset C ω₀ ωUnder θ z B) := rfl

section CIHelpers

variable {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
  {D : Set (ExperimentDesign p_o p_e)}
  {Wset : (d : ExperimentDesign p_o p_e) →
    Set (Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ)}
  {C : UncertaintySet p_o}

private noncomputable def ciG
    (Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ) (C : UncertaintySet p_o)
    (ωUnder : EuclideanSpace ℝ (Fin p)) (z t : ℝ) (d : ExperimentDesign p_o p_e)
    (W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ) : ℝ :=
  expectedExcessLengthFn z √(alphaVar d.cov (linearEstimatorWeights (Λ d.experiments) W ωUnder))
    (t * √(betaSens C (linearEstimatorWeights (Λ d.experiments) W ωUnder)))

private lemma alphaStar_nonneg (hD : IsFeasibleDesignSet Λ D)
    (hWset : IsFeasibleWeightSet Λ D Wset) (ω : EuclideanSpace ℝ (Fin p)) :
    0 ≤ alphaStar C Λ D Wset ω := by
  obtain ⟨d₀, hd₀, W₀, hW₀⟩ := hWset.2; rw [alphaStar_eq_sInf]
  exact le_csInf ⟨_, ⟨d₀, hd₀, W₀, hW₀, rfl⟩⟩ fun _ ⟨d, hd, _, _, r⟩ ↦
    r ▸ alphaVar_nonneg (hD.cov_posSemidef hd) _

private lemma betaStar_nonneg (hWset : IsFeasibleWeightSet Λ D Wset)
    (ω : EuclideanSpace ℝ (Fin p)) : 0 ≤ betaStar C Λ D Wset ω := by
  obtain ⟨d₀, hd₀, W₀, hW₀⟩ := hWset.2; rw [betaStar_def]
  exact le_csInf ⟨_, ⟨d₀, hd₀, W₀, hW₀, rfl⟩⟩ fun _ ⟨_, _, _, _, r⟩ ↦ r ▸ betaSens_nonneg C _

private lemma alphaStar_le_of_mem (hD : IsFeasibleDesignSet Λ D) (ω : EuclideanSpace ℝ (Fin p))
    {d : ExperimentDesign p_o p_e} (hd : d ∈ D)
    {W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ} (hW : W ∈ Wset d) :
    alphaStar C Λ D Wset ω ≤ alphaVar d.cov (linearEstimatorWeights (Λ d.experiments) W ω) := by
  rw [alphaStar_eq_sInf]
  exact csInf_le ⟨0, fun _ ⟨d', hd', _, _, r⟩ ↦ r ▸ alphaVar_nonneg (hD.cov_posSemidef hd') _⟩
    ⟨d, hd, W, hW, rfl⟩

private lemma betaStar_le_of_mem (ω : EuclideanSpace ℝ (Fin p)) {d : ExperimentDesign p_o p_e}
    (hd : d ∈ D) {W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ}
    (hW : W ∈ Wset d) :
    betaStar C Λ D Wset ω ≤ betaSens C (linearEstimatorWeights (Λ d.experiments) W ω) := by
  rw [betaStar_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, _, _, r⟩ ↦ r ▸ betaSens_nonneg C _⟩ ⟨d, hd, W, hW, rfl⟩

private lemma oracleExcessLength_eq_sInf_G (hD : IsFeasibleDesignSet Λ D)
    (hWset : IsFeasibleWeightSet Λ D Wset) (hC : C.IsSymmetric) (ω₀ : ℝ)
    (ωUnder θ : EuclideanSpace ℝ (Fin p)) {z t : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t) :
    oracleExcessLength Λ D Wset C ω₀ ωUnder θ z t =
      sInf { r : ℝ | ∃ d ∈ D, ∃ W ∈ Wset d, r = ciG Λ C ωUnder z t d W } := by
  rw [oracleExcessLength_def]; congr 1; ext r; simp only [mem_ofPred_eq, ciG]
  exact ⟨fun ⟨d, hd, W, hW, h⟩ ↦ ⟨d, hd, W, hW, h.trans
      (worstCaseExcessLength_eq Λ hC ω₀ ωUnder θ hz ht (hD.cov_posSemidef hd) (hWset.1 d hd W hW))⟩,
    fun ⟨d, hd, W, hW, h⟩ ↦ ⟨d, hd, W, hW, h.trans
      (worstCaseExcessLength_eq Λ hC ω₀ ωUnder θ hz ht (hD.cov_posSemidef hd)
        (hWset.1 d hd W hW)).symm⟩⟩

private lemma oracleExcessLength_pos (hD : IsFeasibleDesignSet Λ D)
    (hWset : IsFeasibleWeightSet Λ D Wset) (hC : C.IsSymmetric) (ω₀ : ℝ)
    {ωUnder : EuclideanSpace ℝ (Fin p)} (hω : ωUnder ≠ 0) (θ : EuclideanSpace ℝ (Fin p))
    {z t : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t) :
    0 < oracleExcessLength Λ D Wset C ω₀ ωUnder θ z t := by
  rw [oracleExcessLength_eq_sInf_G hD hWset hC ω₀ ωUnder θ hz ht]
  obtain ⟨d₀, hd₀, W₀, hW₀⟩ := hWset.2
  have hG_pos : 0 < √(alphaStar C Λ D Wset ωUnder) * expectedExcessLengthFn z 1 0 :=
    mul_pos (Real.sqrt_pos.2 (alphaStar_pos C hD hWset hω)) (expectedExcessLengthFn_one_zero_pos z)
  refine lt_of_lt_of_le hG_pos (le_csInf ⟨_, ⟨d₀, hd₀, W₀, hW₀, rfl⟩⟩ ?_)
  rintro _ ⟨d, hd, W, hW, rfl⟩
  rw [ciG, ← expectedExcessLengthFn_right_zero z (Real.sqrt_nonneg _)]
  exact expectedExcessLengthFn_mono hz (by positivity)
    (Real.sqrt_le_sqrt (alphaStar_le_of_mem hD ωUnder hd hW)) le_rfl
    (mul_nonneg ht (Real.sqrt_nonneg _))

private lemma oracleExcessLength_zero (hD : IsFeasibleDesignSet Λ D)
    (hWset : IsFeasibleWeightSet Λ D Wset) (hC : C.IsSymmetric) (ω₀ : ℝ)
    (ωUnder θ : EuclideanSpace ℝ (Fin p)) {z : ℝ} (hz : 0 ≤ z) :
    oracleExcessLength Λ D Wset C ω₀ ωUnder θ z 0 =
      √(alphaStar C Λ D Wset ωUnder) * expectedExcessLengthFn z 1 0 := by
  rw [oracleExcessLength_eq_sInf_G hD hWset hC ω₀ ωUnder θ hz le_rfl]
  obtain ⟨d₀, hd₀, W₀, hW₀⟩ := hWset.2; have hG_pos := expectedExcessLengthFn_one_zero_pos z
  have hα_nn := alphaStar_nonneg (Λ := Λ) (D := D) (Wset := Wset) (C := C) hD hWset ωUnder
  have hrew : ∀ d (W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ),
      ciG Λ C ωUnder z 0 d W =
      √(alphaVar d.cov (linearEstimatorWeights (Λ d.experiments) W ωUnder)) *
        expectedExcessLengthFn z 1 0 := fun d W ↦ by
    rw [ciG, zero_mul, expectedExcessLengthFn_right_zero z (Real.sqrt_nonneg _)]
  refine le_antisymm ?_ (le_csInf ⟨_, ⟨d₀, hd₀, W₀, hW₀, rfl⟩⟩ fun _ ⟨d, hd, W, hW, h⟩ ↦ by
    rw [h, hrew]; exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (alphaStar_le_of_mem hD ωUnder hd hW)) hG_pos.le)
  rw [← div_le_iff₀ hG_pos]; by_contra! hlt
  set T : Set ℝ := { r : ℝ | ∃ d ∈ D, ∃ W ∈ Wset d, r = ciG Λ C ωUnder z 0 d W }
  have hdiv_pos : 0 < sInf T / expectedExcessLengthFn z 1 0 :=
    lt_of_le_of_lt (Real.sqrt_nonneg _) hlt
  have hlt_sq : alphaStar C Λ D Wset ωUnder < (sInf T / expectedExcessLengthFn z 1 0) ^ 2 := by
    rw [← Real.sq_sqrt hα_nn]
    exact sq_lt_sq' ((neg_neg_of_pos hdiv_pos).trans_le (Real.sqrt_nonneg _)) hlt
  have hbdd_α : BddBelow { r : ℝ | ∃ d ∈ D, ∃ W ∈ Wset d,
      r = alphaVar d.cov (linearEstimatorWeights (Λ d.experiments) W ωUnder) } :=
    ⟨0, fun _ hr ↦ by rw [mem_ofPred_eq] at hr; rcases hr with ⟨d', hd', _, _, rfl⟩
                      exact alphaVar_nonneg (hD.cov_posSemidef hd') _⟩
  rw [alphaStar_eq_sInf] at hlt_sq
  rcases (csInf_lt_iff hbdd_α
    ⟨_, by rw [mem_ofPred_eq]; exact ⟨d₀, hd₀, W₀, hW₀, rfl⟩⟩).1 hlt_sq with ⟨r', hr', hα_lt⟩
  rw [mem_ofPred_eq] at hr'; rcases hr' with ⟨d, hd, W, hW, rfl⟩
  have hsqrt_lt : ciG Λ C ωUnder z 0 d W < sInf T := by
    rw [hrew]; exact (lt_div_iff₀ hG_pos).1 (Real.sqrt_lt' hdiv_pos |>.2 hα_lt)
  have hbdd_T : BddBelow T := ⟨0, fun _ hr ↦ by
    rw [mem_ofPred_eq] at hr; rcases hr with ⟨d', hd', W', hW', rfl⟩
    rw [hrew]; exact mul_nonneg (Real.sqrt_nonneg _) hG_pos.le⟩
  linarith [csInf_le hbdd_T (show _ ∈ T by rw [mem_ofPred_eq]; exact ⟨d, hd, W, hW, rfl⟩)]

private lemma regretRatio_sq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (regretRatio u v) ^ 2 = regretRatio (u ^ 2) (v ^ 2) := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · rcases eq_or_lt_of_le hu with rfl | hu_pos
    · simp
    · rw [regretRatio_pos_zero hu_pos, zero_pow two_ne_zero,
        regretRatio_pos_zero (sq_pos_of_pos hu_pos)]; simp
  · rw [regretRatio_eq_of_pos hv_pos, regretRatio_eq_of_pos (sq_pos_of_pos hv_pos),
      ← ENNReal.ofReal_pow (div_nonneg hu hv_pos.le), div_pow]

private lemma worstCaseExcessLength_le_mul_oracle (hD : IsFeasibleDesignSet Λ D)
    (hWset : IsFeasibleWeightSet Λ D Wset) (hC : C.IsSymmetric) (ω₀ : ℝ)
    (ωUnder θ : EuclideanSpace ℝ (Fin p)) {z B : ℝ} (hz : 0 ≤ z) (hB : 0 ≤ B)
    {d : ExperimentDesign p_o p_e} (hd : d ∈ D)
    {W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ} (hW : W ∈ Wset d)
    {r : ℝ} (hr_pos : 0 < r)
    (hα_mul : √(alphaVar d.cov (linearEstimatorWeights (Λ d.experiments) W ωUnder)) ≤
      r * √(alphaStar C Λ D Wset ωUnder))
    (hβ_mul : B * √(betaSens C (linearEstimatorWeights (Λ d.experiments) W ωUnder)) ≤
      r * (B * √(betaStar C Λ D Wset ωUnder))) :
    worstCaseExcessLength Λ C ω₀ ωUnder θ z B d W ≤
      r * oracleExcessLength Λ D Wset C ω₀ ωUnder θ z B := by
  rw [worstCaseExcessLength_eq Λ hC ω₀ ωUnder θ hz hB (hD.cov_posSemidef hd)
    (hWset.1 d hd W hW), oracleExcessLength_eq_sInf_G hD hWset hC ω₀ ωUnder θ hz hB,
    ← div_le_iff₀' hr_pos]
  obtain ⟨d₀, hd₀, W₀, hW₀⟩ := hWset.2
  refine le_csInf ⟨_, ⟨d₀, hd₀, W₀, hW₀, rfl⟩⟩ fun _ ⟨d', hd', W', hW', h⟩ ↦ ?_
  rw [h, ciG, div_le_iff₀' hr_pos, ← expectedExcessLengthFn_smul z hr_pos.le]
  exact expectedExcessLengthFn_mono hz (Real.sqrt_nonneg _)
    (hα_mul.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (alphaStar_le_of_mem hD ωUnder hd' hW')) hr_pos.le))
    (mul_nonneg hB (Real.sqrt_nonneg _))
    (hβ_mul.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (betaStar_le_of_mem ωUnder hd' hW')) hB) hr_pos.le))

private lemma exists_ciRatio_gt (hD : IsFeasibleDesignSet Λ D)
    (hWset : IsFeasibleWeightSet Λ D Wset) (hC : C.IsSymmetric) (ω₀ : ℝ)
    {ωUnder : EuclideanSpace ℝ (Fin p)} (hω : ωUnder ≠ 0) (θ : EuclideanSpace ℝ (Fin p))
    {z : ℝ} (hz : 0 ≤ z) {d : ExperimentDesign p_o p_e} (hd : d ∈ D)
    {W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ} (hW : W ∈ Wset d)
    {r : ℝ} (hr_pos : 0 < r) (hgap : r * √(betaStar C Λ D Wset ωUnder) <
      √(betaSens C (linearEstimatorWeights (Λ d.experiments) W ωUnder))) :
    ∃ B : ℝ, 0 ≤ B ∧ ENNReal.ofReal r <
      regretRatio (worstCaseExcessLength Λ C ω₀ ωUnder θ z B d W)
        (oracleExcessLength Λ D Wset C ω₀ ωUnder θ z B) := by
  set a := linearEstimatorWeights (Λ d.experiments) W ωUnder; set y := √(betaSens C a)
  obtain ⟨d₀, hd₀, W₀, hW₀⟩ := hWset.2
  have hy_pos : 0 < y := lt_of_le_of_lt (mul_nonneg hr_pos.le (Real.sqrt_nonneg _)) hgap
  have hdiv_pos : 0 < y / r := div_pos hy_pos hr_pos
  have hlt_sq : betaStar C Λ D Wset ωUnder < (y / r) ^ 2 := by
    rw [← Real.sq_sqrt (betaStar_nonneg (Λ := Λ) (D := D) (Wset := Wset) (C := C) hWset ωUnder)]
    exact sq_lt_sq' ((neg_neg_of_pos hdiv_pos).trans_le (Real.sqrt_nonneg _))
      ((lt_div_iff₀' hr_pos).2 hgap)
  have hbdd_β : BddBelow { r : ℝ | ∃ d ∈ D, ∃ W ∈ Wset d,
      r = betaSens C (linearEstimatorWeights (Λ d.experiments) W ωUnder) } :=
    ⟨0, fun _ hr ↦ by rw [mem_ofPred_eq] at hr; rcases hr with ⟨_, _, _, _, rfl⟩
                      exact betaSens_nonneg C _⟩
  rw [betaStar_def] at hlt_sq
  rcases (csInf_lt_iff hbdd_β
    ⟨_, by rw [mem_ofPred_eq]; exact ⟨d₀, hd₀, W₀, hW₀, rfl⟩⟩).1 hlt_sq with ⟨r', hr', hβ'_lt⟩
  rw [mem_ofPred_eq] at hr'; rcases hr' with ⟨d', hd', W', hW', rfl⟩
  set a' := linearEstimatorWeights (Λ d'.experiments) W' ωUnder
  set y' := √(betaSens C a'); set x' := √(alphaVar d'.cov a')
  have hy'_lt : r * y' < y := (lt_div_iff₀' hr_pos).1 ((Real.sqrt_lt' hdiv_pos).2 hβ'_lt)
  have hden_pos : 0 < 2 * (y - r * y') := mul_pos zero_lt_two (sub_pos.2 hy'_lt)
  have hG_pos := expectedExcessLengthFn_one_zero_pos z
  let B : ℝ := (r * x' * expectedExcessLengthFn z 1 0 + 1) / (2 * (y - r * y'))
  have hB_pos : 0 < B := div_pos (by positivity) hden_pos
  have hlen_ge : 2 * B * y ≤ worstCaseExcessLength Λ C ω₀ ωUnder θ z B d W := by
    rw [worstCaseExcessLength_eq Λ hC ω₀ ωUnder θ hz hB_pos.le (hD.cov_posSemidef hd)
      (hWset.1 d hd W hW), mul_assoc]
    exact expectedExcessLengthFn_ge_two_mul hz (Real.sqrt_nonneg _)
      (mul_nonneg hB_pos.le (Real.sqrt_nonneg _))
  have horacle_le : oracleExcessLength Λ D Wset C ω₀ ωUnder θ z B ≤
      x' * expectedExcessLengthFn z 1 0 + 2 * B * y' := by
    rw [oracleExcessLength_eq_sInf_G hD hWset hC ω₀ ωUnder θ hz hB_pos.le]
    have hbdd_G : BddBelow { r : ℝ | ∃ d ∈ D, ∃ W ∈ Wset d, r = ciG Λ C ωUnder z B d W } :=
      ⟨0, fun _ hr ↦ by rw [mem_ofPred_eq] at hr; rcases hr with ⟨_, _, _, _, rfl⟩
                        exact integral_nonneg fun _ ↦ abs_nonneg _⟩
    refine (csInf_le hbdd_G (show _ ∈ _ by rw [mem_ofPred_eq]; exact ⟨d', hd', W', hW', rfl⟩)).trans
      ?_
    rw [ciG, mul_assoc 2 B y']
    exact expectedExcessLengthFn_le_add z (Real.sqrt_nonneg _)
      (mul_nonneg hB_pos.le (Real.sqrt_nonneg _))
  have hcalc : B * (2 * (y - r * y')) = r * x' * expectedExcessLengthFn z 1 0 + 1 := by
    dsimp only [B]; field_simp
  have hstrict : r * oracleExcessLength Λ D Wset C ω₀ ωUnder θ z B <
      worstCaseExcessLength Λ C ω₀ ωUnder θ z B d W :=
    (mul_le_mul_of_nonneg_left horacle_le hr_pos.le).trans_lt ((by linarith :
      r * (x' * expectedExcessLengthFn z 1 0 + 2 * B * y') < 2 * B * y).trans_le hlen_ge)
  have hpos_O := oracleExcessLength_pos hD hWset hC ω₀ hω θ hz hB_pos.le
  refine ⟨B, hB_pos.le, ?_⟩
  rw [regretRatio_eq_of_pos hpos_O,
    ENNReal.ofReal_lt_ofReal_iff (div_pos (lt_trans (mul_pos hr_pos hpos_O) hstrict) hpos_O),
    lt_div_iff₀ hpos_O]
  exact hstrict

end CIHelpers

/-- Closed-form characterization of squared confidence-interval proportional regret for
partially identified targets:
`\mathcal{R}^{\mathrm{CI}}(\mathcal{E}, \Sigma, W)^2 =
\max\{\alpha(\mathcal{E}, \Sigma, \underline{a}_W) / \alpha_{\underline{\omega}}^\star,
\beta(\mathcal{E}, \underline{a}_W) / \beta_{\underline{\omega}}^\star\}`. -/
theorem ciProportionalRegret_eq_max {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    {Wset : (d : ExperimentDesign p_o p_e) →
      Set (Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ)}
    (hWset : IsFeasibleWeightSet Λ D Wset) {C : UncertaintySet p_o} (hC : C.IsSymmetric)
    (ω₀ : ℝ) {ωUnder : EuclideanSpace ℝ (Fin p)} (hω : ωUnder ≠ 0)
    (θ : EuclideanSpace ℝ (Fin p)) {z : ℝ} (hz : 0 ≤ z) {d : ExperimentDesign p_o p_e}
    (hd : d ∈ D) {W : Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ}
    (hW : W ∈ Wset d) : (ciProportionalRegret Λ D Wset C ω₀ ωUnder θ z d W) ^ 2 = max
        (regretRatio (alphaVar d.cov (linearEstimatorWeights (Λ d.experiments) W ωUnder))
          (alphaStar C Λ D Wset ωUnder))
        (regretRatio (betaSens C (linearEstimatorWeights (Λ d.experiments) W ωUnder))
          (betaStar C Λ D Wset ωUnder)) := by
  let a := linearEstimatorWeights (Λ d.experiments) W ωUnder
  let α_d := alphaVar d.cov a; let β_d := betaSens C a
  let αS := alphaStar C Λ D Wset ωUnder; let βS := betaStar C Λ D Wset ωUnder
  have hα_nn : 0 ≤ α_d := alphaVar_nonneg (hD.cov_posSemidef hd) a
  have hβ_nn : 0 ≤ β_d := betaSens_nonneg C a
  have hαS_pos : 0 < αS := alphaStar_pos C hD hWset hω
  have hβS_nn : 0 ≤ βS := betaStar_nonneg (Λ := Λ) (D := D) (Wset := Wset) (C := C) hWset ωUnder
  have hαS_le : αS ≤ α_d := alphaStar_le_of_mem hD ωUnder hd hW
  have hG_pos := expectedExcessLengthFn_one_zero_pos z
  let ratioB : (B : ℝ) → 0 ≤ B → ℝ≥0∞ := fun B _ ↦
    regretRatio (worstCaseExcessLength Λ C ω₀ ωUnder θ z B d W)
      (oracleExcessLength Λ D Wset C ω₀ ωUnder θ z B)
  have h0_eq : ratioB 0 le_rfl = regretRatio √α_d √αS := by
    dsimp only [ratioB]
    rw [worstCaseExcessLength_eq Λ hC ω₀ ωUnder θ hz le_rfl (hD.cov_posSemidef hd)
      (hWset.1 d hd W hW), zero_mul, expectedExcessLengthFn_right_zero z (Real.sqrt_nonneg _),
      oracleExcessLength_zero hD hWset hC ω₀ ωUnder θ hz,
      regretRatio_eq_of_pos (mul_pos (Real.sqrt_pos.2 hαS_pos) hG_pos),
      regretRatio_eq_of_pos (Real.sqrt_pos.2 hαS_pos), mul_div_mul_right _ _ hG_pos.ne']
  have h1_le : (1 : ℝ≥0∞) ≤ regretRatio √α_d √αS := regretRatio_self (Real.sqrt_nonneg αS) ▸
      regretRatio_mono_left (Real.sqrt_le_sqrt hαS_le) (Real.sqrt_nonneg αS)
  have hci_eq : ciProportionalRegret Λ D Wset C ω₀ ωUnder θ z d W =
      max (regretRatio √α_d √αS) (regretRatio √β_d √βS) := by
    refine le_antisymm (iSup₂_le fun B hB ↦ ?_)
      (max_le (h0_eq ▸ le_iSup₂ (f := ratioB) 0 le_rfl) ?_)
    · rcases eq_or_lt_of_le hβS_nn with hβS0 | hβS_pos
      · rcases eq_or_lt_of_le hβ_nn with hβ0 | hβ_pos
        · have hsqrt_β0 : √β_d = 0 := by rw [← hβ0, Real.sqrt_zero]
          have hsqrt_βS0 : √βS = 0 := by rw [← hβS0, Real.sqrt_zero]
          rw [hsqrt_β0, hsqrt_βS0, regretRatio_zero_zero, max_eq_left h1_le]
          let r : ℝ := √α_d / √αS
          have hr_pos : 0 < r := div_pos (Real.sqrt_pos.2 (lt_of_lt_of_le hαS_pos hαS_le))
            (Real.sqrt_pos.2 hαS_pos)
          have hlen_le := worstCaseExcessLength_le_mul_oracle hD hWset hC ω₀ ωUnder θ hz hB hd hW
            hr_pos (by dsimp only [r]; rw [div_mul_cancel₀ _ (Real.sqrt_pos.2 hαS_pos).ne'])
            (by rw [hsqrt_β0, hsqrt_βS0]; simp)
          have hpos_O := oracleExcessLength_pos hD hWset hC ω₀ hω θ hz hB
          rw [regretRatio_eq_of_pos hpos_O, regretRatio_eq_of_pos (Real.sqrt_pos.2 hαS_pos)]
          exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hpos_O).2 hlen_le)
        · have hsqrt_βS0 : √βS = 0 := by rw [← hβS0, Real.sqrt_zero]
          rw [hsqrt_βS0, regretRatio_pos_zero (Real.sqrt_pos.2 hβ_pos), max_eq_right le_top]
          exact le_top
      · let r : ℝ := max (√α_d / √αS) (√β_d / √βS)
        have hr_pos : 0 < r := zero_lt_one.trans_le
          (le_trans ((one_le_div (Real.sqrt_pos.2 hαS_pos)).2 (Real.sqrt_le_sqrt hαS_le))
            (le_max_left _ _))
        have hα_mul : √α_d ≤ r * √αS := (div_le_iff₀ (Real.sqrt_pos.2 hαS_pos)).1 (le_max_left _ _)
        have hβ_mul : B * √β_d ≤ r * (B * √βS) := by
          have hdiv : √β_d ≤ r * √βS :=
            (div_le_iff₀ (Real.sqrt_pos.2 hβS_pos)).1 (le_max_right _ _)
          exact (mul_le_mul_of_nonneg_left hdiv hB).trans_eq (by ring)
        have hlen_le := worstCaseExcessLength_le_mul_oracle hD hWset hC ω₀ ωUnder θ hz hB hd hW
          hr_pos hα_mul hβ_mul
        have hpos_O := oracleExcessLength_pos hD hWset hC ω₀ hω θ hz hB
        rw [regretRatio_eq_of_pos hpos_O, regretRatio_eq_of_pos (Real.sqrt_pos.2 hαS_pos),
          regretRatio_eq_of_pos (Real.sqrt_pos.2 hβS_pos), ← Monotone.map_max ENNReal.ofReal_mono]
        exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hpos_O).2 hlen_le)
    · rcases eq_or_lt_of_le hβ_nn with hβ0 | hβ_pos
      · have hsqrt_β0 : √β_d = 0 := by rw [← hβ0, Real.sqrt_zero]
        rw [hsqrt_β0]
        have hle1 : regretRatio 0 √βS ≤ 1 := by
          rcases eq_or_lt_of_le hβS_nn with h | h
          · rw [← h, Real.sqrt_zero, regretRatio_zero_zero]
          · rw [regretRatio_eq_of_pos (Real.sqrt_pos.2 h), zero_div, ENNReal.ofReal_zero]
            exact zero_le_one
        exact hle1.trans (h1_le.trans (h0_eq ▸ le_iSup₂ (f := ratioB) 0 le_rfl))
      · have hsqrt_β_pos : 0 < √β_d := Real.sqrt_pos.2 hβ_pos
        rcases eq_or_lt_of_le hβS_nn with hβS0 | hβS_pos
        · have hsqrt_βS0 : √βS = 0 := by rw [← hβS0, Real.sqrt_zero]
          rw [hsqrt_βS0, regretRatio_pos_zero hsqrt_β_pos, top_le_iff]; by_contra hne
          obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
          obtain ⟨B, hB_nn, hB_gt⟩ := exists_ciRatio_gt hD hWset hC ω₀ hω θ hz hd hW
            (r := (n : ℝ) + 1) (by positivity) (by rw [hsqrt_βS0, mul_zero]; exact hsqrt_β_pos)
          have hn_le : (n : ℝ≥0∞) ≤ ENNReal.ofReal ((n : ℝ) + 1) := by
            rw [← ENNReal.ofReal_natCast n]; exact ENNReal.ofReal_le_ofReal (by linarith)
          exact absurd hn (not_lt_of_ge (hn_le.trans
            (hB_gt.le.trans (le_iSup₂ (f := ratioB) B hB_nn))))
        · have hsqrt_βS_pos : 0 < √βS := Real.sqrt_pos.2 hβS_pos
          rw [regretRatio_eq_of_pos hsqrt_βS_pos]
          set S := ciProportionalRegret Λ D Wset C ω₀ ωUnder θ z d W; by_cases hStop : S = ⊤
          · rw [hStop]; exact le_top
          · rw [← ENNReal.ofReal_toReal hStop]; refine ENNReal.ofReal_le_ofReal ?_
            by_contra! hlt_S; let r : ℝ := (S.toReal + √β_d / √βS) / 2
            have hr_pos : 0 < r := by
              have := ENNReal.toReal_nonneg (a := S)
              have := div_pos hsqrt_β_pos hsqrt_βS_pos; positivity
            obtain ⟨B, hB_nn, hB_gt⟩ := exists_ciRatio_gt hD hWset hC ω₀ hω θ hz hd hW hr_pos
              ((lt_div_iff₀ hsqrt_βS_pos).1 (by dsimp only [r]; linarith))
            have hB_le : ratioB B hB_nn ≤ ENNReal.ofReal S.toReal :=
              (le_iSup₂ (f := ratioB) B hB_nn).trans_eq (ENNReal.ofReal_toReal hStop).symm
            have hr_lt : r < S.toReal := by
              by_contra! hle
              exact absurd (hB_gt.trans_le hB_le) (not_lt_of_ge (ENNReal.ofReal_le_ofReal hle))
            dsimp only [r] at hr_lt; linarith
  rw [hci_eq]
  have hmax_sq : (max (regretRatio √α_d √αS) (regretRatio √β_d √βS)) ^ 2 =
      max ((regretRatio √α_d √αS) ^ 2) ((regretRatio √β_d √βS) ^ 2) := by
    rcases le_total (regretRatio √α_d √αS) (regretRatio √β_d √βS) with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left' h 2)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left' h 2)]
  rw [hmax_sq, regretRatio_sq (Real.sqrt_nonneg α_d) (Real.sqrt_nonneg αS),
    regretRatio_sq (Real.sqrt_nonneg β_d) (Real.sqrt_nonneg βS),
    Real.sq_sqrt hα_nn, Real.sq_sqrt hαS_pos.le, Real.sq_sqrt hβ_nn, Real.sq_sqrt hβS_nn]

private lemma ennreal_sq_le_sq_iff {x y : ℝ≥0∞} : x ^ 2 ≤ y ^ 2 ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ pow_le_pow_left' h 2⟩; by_contra! hyx
  rcases eq_or_ne x ⊤ with rfl | hx_top
  · have hlt : y ^ 2 < (⊤ : ℝ≥0∞) ^ 2 := by
      rw [ENNReal.top_pow two_ne_zero]; exact ENNReal.pow_lt_top (hyx.trans_le le_top)
    exact absurd h (not_le_of_gt hlt)
  · have hy_top : y ≠ ⊤ := (hyx.trans_le le_top).ne_top
    lift x to ℝ≥0 using hx_top; lift y to ℝ≥0 using hy_top; rw [ENNReal.coe_lt_coe] at hyx
    have hx_pos : (0 : ℝ) < x := NNReal.coe_pos.2 (bot_lt_of_lt hyx)
    have hlt : (y : ℝ) ^ 2 < (x : ℝ) ^ 2 :=
      sq_lt_sq' ((neg_neg_of_pos hx_pos).trans_le y.coe_nonneg) (NNReal.coe_lt_coe.2 hyx)
    exact absurd h (not_le_of_gt (by exact_mod_cast hlt))

/-- Coincidence of optimal design-estimator pairs under confidence-interval proportional regret and
MSE proportional regret for point-identified targets (`\underline{\omega} = \omega`). -/
theorem ciProportionalRegret_argmin_eq_mse
    {Λ : (E : Finset (Fin p_e)) → Matrix (Fin p_o ⊕ E) (Fin p) ℝ}
    {D : Set (ExperimentDesign p_o p_e)} (hD : IsFeasibleDesignSet Λ D)
    {Wset : (d : ExperimentDesign p_o p_e) →
      Set (Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ)}
    (hWset : IsFeasibleWeightSet Λ D Wset) {C : UncertaintySet p_o} (hC : C.IsSymmetric)
    (ω₀ : ℝ) {ωUnder ω : EuclideanSpace ℝ (Fin p)} (hω_eq : ωUnder = ω) (hω : ω ≠ 0)
    (θ : EuclideanSpace ℝ (Fin p)) {z : ℝ} (hz : 0 ≤ z) :
    { dw : Σ d : ExperimentDesign p_o p_e,
        Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ |
      dw.1 ∈ D ∧ dw.2 ∈ Wset dw.1 ∧
        IsMinOn (fun x ↦ ciProportionalRegret Λ D Wset C ω₀ ωUnder θ z x.1 x.2)
          { x | x.1 ∈ D ∧ x.2 ∈ Wset x.1 } dw } =
    { dw : Σ d : ExperimentDesign p_o p_e,
        Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ |
      dw.1 ∈ D ∧ dw.2 ∈ Wset dw.1 ∧
        IsMinOn (fun x ↦ mseProportionalRegret C Λ D Wset ω x.1 x.2)
          { x | x.1 ∈ D ∧ x.2 ∈ Wset x.1 } dw } := by
  subst hω_eq
  have hsq : ∀ x : Σ d : ExperimentDesign p_o p_e,
      Matrix (Fin p_o ⊕ d.experiments) (Fin p_o ⊕ d.experiments) ℝ,
      x.1 ∈ D → x.2 ∈ Wset x.1 →
      (ciProportionalRegret Λ D Wset C ω₀ ωUnder θ z x.1 x.2) ^ 2 =
        mseProportionalRegret C Λ D Wset ωUnder x.1 x.2 := fun x hx1 hx2 ↦ by
    rw [ciProportionalRegret_eq_max hD hWset hC ω₀ hω θ hz hx1 hx2,
      mseProportionalRegret_eq_max C hD hWset hω hx1 hx2]
  ext dw; simp only [mem_ofPred_eq, IsMinOn, IsMinFilter, eventually_principal]
  refine and_congr_right fun h1 ↦ and_congr_right fun h2 ↦ ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · have h' := h (x := y) hy
    rw [← ennreal_sq_le_sq_iff, hsq dw h1 h2, hsq y hy.1 hy.2] at h'; exact h'
  · rw [← ennreal_sq_le_sq_iff, hsq dw h1 h2, hsq y hy.1 hy.2]; exact h (x := y) hy

end ConfidenceIntervals

end Papers.arxiv_2510_23434
