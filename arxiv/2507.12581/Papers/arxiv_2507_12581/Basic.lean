module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juraj Bodik, Yaxuan Huang, Bin Yu,
   "Cross-World Assumption and Refining Prediction Intervals for Individual Treatment Effects",
   arXiv:2507.12581 (v2), https://arxiv.org/abs/2507.12581. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.PotentialOutcome
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Cross-World Correlation, $CW(\rho)$ Prediction Intervals, and Latent-Structure Benchmarks

Core definitions and elementary properties from Sections 1–4 of Bodik, Huang, and Yu,
*Cross-World Assumption and Refining Prediction Intervals for Individual Treatment Effects*
(`arXiv:2507.12581v2`).

## Main declarations

* `Papers.arxiv_2507_12581.crossWorldCorr`: the cross-world conditional correlation
  $\rho(x) = \mathrm{cor}(Y(1), Y(0) \mid X = x)$ defined via `ProbabilityTheory.pearsonCorr` and
  `ProbabilityTheory.condDistrib`.
* `Papers.arxiv_2507_12581.corrAdjEuclidDist`: the correlation-adjusted Euclidean distance
  $D_\rho(x, y) = \sqrt{x^2 + y^2 - 2 \rho x y}$ (`D_rho_intervals_definition`), together
  with nonnegativity, exact evaluations at $\rho \in \{0, -1, 1\}$, and antitonicity in $\rho$.
* `Papers.arxiv_2507_12581.cwInterval`, `Papers.arxiv_2507_12581.cwUpper`,
  `Papers.arxiv_2507_12581.cwPlusCIInterval`, `Papers.arxiv_2507_12581.cwPlusCIUpper`: the
  $CW(\rho)$ and $CW^{+CI}(\rho)$ ITE prediction intervals and upper bounds
  (`sections/3.tex`, `sections/4.tex`).
* `Papers.arxiv_2507_12581.measureReal_eq_integral_condDistrib`,
  `Papers.arxiv_2507_12581.marginal_coverage_of_cond_coverage`: disintegration of marginal
  coverage probabilities and conditional-implies-marginal validity (`sections/1_Introduction.tex`,
  `sections/3.tex`).
* `Papers.arxiv_2507_12581.cwVarWeight`, `Papers.arxiv_2507_12581.cwTangentWeight`,
  `Papers.arxiv_2507_12581.rhoLowerUnrestricted`, `Papers.arxiv_2507_12581.rhoLowerPosCov`:
  auxiliary-data lower bounds (`sections/2.tex`) and coverage-variance weights (`sections/4.tex`).
* `Papers.arxiv_2507_12581.crossWorldCorr_additive_exogenous`,
  `Papers.arxiv_2507_12581.crossWorldCorr_eq_one_of_const_effect`,
  `Papers.arxiv_2507_12581.crossWorldCorr_latent_additive`,
  `Papers.arxiv_2507_12581.crossWorldCorr_nonadditive_gaussian_sq_eq_zero`,
  `Papers.arxiv_2507_12581.avgTreatmentEffect_eq_zero_of_sharp_null`,
  `Papers.arxiv_2507_12581.exists_avgTreatmentEffect_eq_zero_and_not_sharp_null`: Section 1–2
  causal and domain-reasoning benchmarks.

## Source correspondence

* `rho_definition` (`sections/1_Introduction.tex:12-23`): `crossWorldCorr`,
  `crossWorldCorr_additive_exogenous`.
* `marginal_coverage_definition`, `def_cond_coverage`
  (`sections/1_Introduction.tex:41-49`, `sections/3.tex:10-18`):
  `measureReal_eq_integral_condDistrib`, `marginal_coverage_of_cond_coverage`.
* `sections/2.tex:23-24` (Fisher sharp null vs. Neyman null):
  `avgTreatmentEffect_eq_zero_of_sharp_null`,
  `exists_avgTreatmentEffect_eq_zero_and_not_sharp_null`.
* `sections/2.tex:46-48` (nonadditive SCM example):
  `crossWorldCorr_nonadditive_gaussian_sq_eq_zero`.
* `sections/2.tex:68-86` (constant-effect & latent-structure benchmarks):
  `crossWorldCorr_eq_one_of_const_effect`, `crossWorldCorr_latent_additive`.
* `D_rho_intervals_definition` (`sections/3.tex:39-50`), `Naive_definition`
  (`sections/appendix_C_simulations.tex:8-9`): `corrAdjEuclidDist`, `cwInterval`, `cwUpper`,
  `naiveITEInterval`, `cwInterval_neg_one_eq_naiveITEInterval`.
* `sections/4.tex:66-76` ($CW^{+CI}(\rho)$ definition): `cwPlusCIInterval`, `cwPlusCIUpper`.

## Formalization notes

In `sections/4.tex:72`, the upper endpoint of $CW^{+CI}(\rho)$ contains the typographical label
`\hat \tau_u(x)` in place of `\hat \tau(x)`; `cwPlusCIInterval` uses the consistent center
`\hat \tau(x)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2507_12581

/-! ### 1. Cross-World Correlation -/

section CrossWorldCorr

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- The cross-world conditional correlation $\rho(x) = \mathrm{cor}(Y(1), Y(0) \mid X = x)$ under
regular conditional distribution `ProbabilityTheory.condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x`.
Evaluates to `0` when either conditional variance vanishes or fails to be square-integrable. -/
def crossWorldCorr (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α)
    (Y₀ Y₁ : Ω → ℝ) (x : α) : ℝ :=
  pearsonCorr Prod.fst Prod.snd (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)

/-- Definitional equality for `crossWorldCorr`. -/
theorem crossWorldCorr_def (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α)
    (Y₀ Y₁ : Ω → ℝ) :
    crossWorldCorr P X Y₀ Y₁ = fun x ↦
      pearsonCorr Prod.fst Prod.snd (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x) := by rfl

/-- Pointwise evaluation of `crossWorldCorr`. -/
@[simp, grind =] theorem crossWorldCorr_apply (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α)
    (Y₀ Y₁ : Ω → ℝ) (x : α) :
    crossWorldCorr P X Y₀ Y₁ x =
      pearsonCorr Prod.fst Prod.snd (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x) := by rfl

/-- The cross-world correlation lies in `[-1, 1]` whenever both potential outcomes are conditionally
square-integrable given `X = x`. -/
theorem crossWorldCorr_mem_Icc (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α)
    (Y₀ Y₁ : Ω → ℝ) (x : α)
    (hY₀ : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x))
    (hY₁ : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x)) :
    crossWorldCorr P X Y₀ Y₁ x ∈ Set.Icc (-1) 1 :=
  pearsonCorr_mem_Icc hY₀ hY₁

/-- Symmetry of `crossWorldCorr` in `(Y₀, Y₁)`. -/
theorem crossWorldCorr_comm (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α)
    (Y₀ Y₁ : Ω → ℝ) (hX : AEMeasurable X P) (hY₀ : AEMeasurable Y₀ P)
    (hY₁ : AEMeasurable Y₁ P) :
    (fun x ↦ crossWorldCorr P X Y₀ Y₁ x) =ᵐ[P.map X]
      fun x ↦ crossWorldCorr P X Y₁ Y₀ x := by
  have hcomp :
      condDistrib (fun ω ↦ (Y₁ ω, Y₀ ω)) X P =ᵐ[P.map X]
        (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P).map Prod.swap := by
    have hmap : (fun ω ↦ (Y₁ ω, Y₀ ω)) = Prod.swap ∘ (fun ω ↦ (Y₀ ω, Y₁ ω)) := rfl
    rw [hmap]
    exact condDistrib_comp hX (hY₀.prodMk hY₁) measurable_swap
  filter_upwards [hcomp] with x hx
  rw [crossWorldCorr_apply, crossWorldCorr_apply, hx, pearsonCorr_def, pearsonCorr_def,
    Kernel.map_apply _ measurable_swap,
    covariance_map measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
      measurable_swap.aemeasurable,
    variance_map measurable_fst.aemeasurable measurable_swap.aemeasurable,
    variance_map measurable_snd.aemeasurable measurable_swap.aemeasurable]
  simp only [Function.comp_def, Prod.fst_swap, Prod.snd_swap, covariance_comm, mul_comm]

end CrossWorldCorr

/-! ### 2. Correlation-Adjusted Euclidean Distance and $CW(\rho)$ / $CW^{+CI}(\rho)$ Intervals -/

section DistanceAndIntervals

/-- Correlation-adjusted Euclidean distance $D_\rho(x, y) = \sqrt{x^2 + y^2 - 2\rho x y}$.
Totalizes to `0` by `Real.sqrt` if the radicand is negative (e.g. for `|\rho| > 1`). -/
def corrAdjEuclidDist (ρ x y : ℝ) : ℝ :=
  √(x ^ 2 + y ^ 2 - 2 * ρ * x * y)

/-- Definitional unfolding of `corrAdjEuclidDist`. -/
theorem corrAdjEuclidDist_def (ρ : ℝ) :
    corrAdjEuclidDist ρ = fun x y ↦ √(x ^ 2 + y ^ 2 - 2 * ρ * x * y) := by rfl

/-- Pointwise evaluation of `corrAdjEuclidDist`. -/
@[simp, grind =] theorem corrAdjEuclidDist_apply (ρ x y : ℝ) :
    corrAdjEuclidDist ρ x y = √(x ^ 2 + y ^ 2 - 2 * ρ * x * y) := by rfl

/-- `corrAdjEuclidDist ρ x y` is always nonnegative. -/
theorem corrAdjEuclidDist_nonneg (ρ x y : ℝ) : 0 ≤ corrAdjEuclidDist ρ x y :=
  Real.sqrt_nonneg _

/-- Symmetry of `corrAdjEuclidDist` in `(x, y)`. -/
theorem corrAdjEuclidDist_comm (ρ x y : ℝ) :
    corrAdjEuclidDist ρ x y = corrAdjEuclidDist ρ y x := by
  simp only [corrAdjEuclidDist_apply]; ring_nf

/-- When `|ρ| ≤ 1`, the radicand `x^2 + y^2 - 2 * ρ * x * y` is nonnegative. -/
theorem radicand_nonneg_of_abs_le_one {ρ : ℝ} (hρ : |ρ| ≤ 1) (x y : ℝ) :
    0 ≤ x ^ 2 + y ^ 2 - 2 * ρ * x * y := by
  obtain ⟨hρ1, hρ2⟩ := abs_le.mp hρ
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y),
    mul_nonneg (by linarith : 0 ≤ 1 - ρ) (sq_nonneg (x - y)),
    mul_nonneg (by linarith : 0 ≤ 1 + ρ) (sq_nonneg (x + y))]

/-- Squaring `corrAdjEuclidDist` recovers `x^2 + y^2 - 2 * ρ * x * y` when `|ρ| ≤ 1`. -/
theorem corrAdjEuclidDist_sq {ρ : ℝ} (hρ : |ρ| ≤ 1) (x y : ℝ) :
    corrAdjEuclidDist ρ x y ^ 2 = x ^ 2 + y ^ 2 - 2 * ρ * x * y :=
  Real.sq_sqrt (radicand_nonneg_of_abs_le_one hρ x y)

/-- At `ρ = 0`, `D_0(x, y) = √(x^2 + y^2)` is the Euclidean norm. -/
theorem corrAdjEuclidDist_zero (x y : ℝ) :
    corrAdjEuclidDist 0 x y = √(x ^ 2 + y ^ 2) := by
  simp [corrAdjEuclidDist_apply]

/-- At `ρ = -1`, `D_{-1}(x, y) = x + y` for `0 ≤ x + y`. -/
theorem corrAdjEuclidDist_neg_one {x y : ℝ} (hxy : 0 ≤ x + y) :
    corrAdjEuclidDist (-1) x y = x + y := by
  rw [corrAdjEuclidDist_apply]
  have h : x ^ 2 + y ^ 2 - 2 * (-1) * x * y = (x + y) ^ 2 := by ring
  rw [h, Real.sqrt_sq hxy]

/-- At `ρ = 1`, `D_1(x, y) = |x - y|`. -/
theorem corrAdjEuclidDist_one (x y : ℝ) :
    corrAdjEuclidDist 1 x y = |x - y| := by
  rw [corrAdjEuclidDist_apply]
  have h : x ^ 2 + y ^ 2 - 2 * 1 * x * y = (x - y) ^ 2 := by ring
  rw [h, Real.sqrt_sq_eq_abs]

/-- For nonnegative `x, y`, `D_ρ(x, y)` is antitone in `ρ`: if `ρ₂ ≤ ρ₁`, then
`D_{ρ₁}(x, y) ≤ D_{ρ₂}(x, y)`. -/
theorem corrAdjEuclidDist_antitone {ρ₁ ρ₂ x y : ℝ} (hρ : ρ₂ ≤ ρ₁) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    corrAdjEuclidDist ρ₁ x y ≤ corrAdjEuclidDist ρ₂ x y := by
  apply Real.sqrt_le_sqrt
  have hxy : 0 ≤ 2 * x * y := by positivity
  nlinarith

/-- Lower bound `|x - y| ≤ D_ρ(x, y)` for `ρ ≤ 1` and `x, y ≥ 0`. -/
theorem abs_sub_le_corrAdjEuclidDist {ρ x y : ℝ} (hρ : ρ ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x - y| ≤ corrAdjEuclidDist ρ x y := by
  simpa only [corrAdjEuclidDist_one] using corrAdjEuclidDist_antitone hρ hx hy

/-- Upper bound `D_ρ(x, y) ≤ x + y` for `-1 ≤ ρ` and `x, y ≥ 0`. -/
theorem corrAdjEuclidDist_le_add {ρ x y : ℝ} (hρ : -1 ≤ ρ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    corrAdjEuclidDist ρ x y ≤ x + y := by
  simpa only [corrAdjEuclidDist_neg_one (add_nonneg hx hy)] using
    corrAdjEuclidDist_antitone hρ hx hy

/-- The $CW(\rho)$ prediction interval
$[\hat\tau(x) - D_\rho(l_1(x), u_0(x)),\, \hat\tau(x) + D_\rho(l_0(x), u_1(x))]$. -/
def cwInterval (ρ τHat l₀ u₀ l₁ u₁ : ℝ) : Set ℝ :=
  Set.Icc (τHat - corrAdjEuclidDist ρ l₁ u₀) (τHat + corrAdjEuclidDist ρ l₀ u₁)

/-- Definitional unfolding of `cwInterval`. -/
theorem cwInterval_def (ρ τHat l₀ u₀ l₁ u₁ : ℝ) :
    cwInterval ρ τHat l₀ u₀ l₁ u₁ =
      Set.Icc (τHat - corrAdjEuclidDist ρ l₁ u₀) (τHat + corrAdjEuclidDist ρ l₀ u₁) := by rfl

/-- Membership characterization of `cwInterval`. -/
@[simp, grind =] theorem mem_cwInterval_iff (ρ τHat l₀ u₀ l₁ u₁ y : ℝ) :
    y ∈ cwInterval ρ τHat l₀ u₀ l₁ u₁ ↔
      τHat - corrAdjEuclidDist ρ l₁ u₀ ≤ y ∧ y ≤ τHat + corrAdjEuclidDist ρ l₀ u₁ := by
  rw [cwInterval_def, Set.mem_Icc]

/-- The naive Minkowski-difference ITE prediction set
$C_{\mathrm{ITE}}^{\mathrm{naive}} = \{c_1 - c_0 : c_1 \in C_1,\, c_0 \in C_0\}$
(`Naive_definition`, `sections/appendix_C_simulations.tex:8-9`). -/
def naiveITEInterval (C₀ C₁ : Set ℝ) : Set ℝ :=
  {y : ℝ | ∃ c₁ ∈ C₁, ∃ c₀ ∈ C₀, y = c₁ - c₀}

/-- Membership characterization of `naiveITEInterval`. -/
@[simp, grind =] theorem mem_naiveITEInterval_iff (C₀ C₁ : Set ℝ) (y : ℝ) :
    y ∈ naiveITEInterval C₀ C₁ ↔ ∃ c₁ ∈ C₁, ∃ c₀ ∈ C₀, y = c₁ - c₀ := by rfl

/-- At `ρ = -1` with nonnegative half-widths and $\hat\tau = \hat\mu_1 - \hat\mu_0$, $CW(-1)$
equals the naive Minkowski interval
$C_1 - C_0 = [(\hat\mu_1 - l_1) - (\hat\mu_0 + u_0), (\hat\mu_1 + u_1) - (\hat\mu_0 - l₀)]$. -/
theorem cwInterval_neg_one_eq {μHat₀ μHat₁ l₀ u₀ l₁ u₁ : ℝ} (hl₀ : 0 ≤ l₀) (hu₀ : 0 ≤ u₀)
    (hl₁ : 0 ≤ l₁) (hu₁ : 0 ≤ u₁) :
    cwInterval (-1) (μHat₁ - μHat₀) l₀ u₀ l₁ u₁ =
      Set.Icc ((μHat₁ - l₁) - (μHat₀ + u₀)) ((μHat₁ + u₁) - (μHat₀ - l₀)) := by
  rw [cwInterval_def, corrAdjEuclidDist_neg_one (add_nonneg hl₁ hu₀),
    corrAdjEuclidDist_neg_one (add_nonneg hl₀ hu₁)]
  congr 1 <;> ring

/-- At `ρ = -1` with nonnegative half-widths and $\hat\tau = \hat\mu_1 - \hat\mu_0$, `cwInterval`
coincides with `naiveITEInterval` applied to $C_0 = [\hat\mu_0 - l_0, \hat\mu_0 + u_0]$ and
$C_1 = [\hat\mu_1 - l_1, \hat\mu_1 + u_1]$. -/
theorem cwInterval_neg_one_eq_naiveITEInterval {μHat₀ μHat₁ l₀ u₀ l₁ u₁ : ℝ}
    (hl₀ : 0 ≤ l₀) (hu₀ : 0 ≤ u₀) (hl₁ : 0 ≤ l₁) (hu₁ : 0 ≤ u₁) :
    cwInterval (-1) (μHat₁ - μHat₀) l₀ u₀ l₁ u₁ =
      naiveITEInterval (Set.Icc (μHat₀ - l₀) (μHat₀ + u₀))
        (Set.Icc (μHat₁ - l₁) (μHat₁ + u₁)) := by
  rw [cwInterval_neg_one_eq hl₀ hu₀ hl₁ hu₁]
  ext y
  simp only [Set.mem_Icc, mem_naiveITEInterval_iff]
  constructor
  · rintro ⟨hy1, hy2⟩
    let t := min (μHat₁ + u₁) (y + (μHat₀ + u₀))
    refine ⟨t, ⟨?_, min_le_left _ _⟩, t - y, ⟨?_, ?_⟩, by ring⟩
    · exact le_min (by linarith) (by linarith)
    · have : y + (μHat₀ - l₀) ≤ t := le_min (by linarith) (by linarith)
      linarith
    · have : t ≤ y + (μHat₀ + u₀) := min_le_right _ _
      linarith
  · rintro ⟨c₁, ⟨hc₁l, hc₁u⟩, c₀, ⟨hc₀l, hc₀u⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩

/-- Monotonicity of `cwInterval` in `ρ` for nonnegative half-widths: `ρ₂ ≤ ρ₁` implies
`cwInterval ρ₁ ... ⊆ cwInterval ρ₂ ...`. -/
theorem cwInterval_subset_cwInterval {ρ₁ ρ₂ τHat l₀ u₀ l₁ u₁ : ℝ} (hρ : ρ₂ ≤ ρ₁)
    (hl₀ : 0 ≤ l₀) (hu₀ : 0 ≤ u₀) (hl₁ : 0 ≤ l₁) (hu₁ : 0 ≤ u₁) :
    cwInterval ρ₁ τHat l₀ u₀ l₁ u₁ ⊆ cwInterval ρ₂ τHat l₀ u₀ l₁ u₁ := by
  intro y hy
  rw [mem_cwInterval_iff] at hy ⊢
  have h1 := corrAdjEuclidDist_antitone hρ hl₁ hu₀
  have h2 := corrAdjEuclidDist_antitone hρ hl₀ hu₁
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- One-sided $CW(\rho)$ upper prediction bound $\hat\tau + D_\rho(l_0, u_1)$. -/
def cwUpper (ρ τHat l₀ u₁ : ℝ) : ℝ := τHat + corrAdjEuclidDist ρ l₀ u₁

@[simp, grind =] theorem cwUpper_eq (ρ τHat l₀ u₁ : ℝ) :
    cwUpper ρ τHat l₀ u₁ = τHat + corrAdjEuclidDist ρ l₀ u₁ := by rfl

/-- The $CW^{+CI}(\rho)$ prediction interval incorporating a CATE confidence interval with
multiplier $c \in [0, 1]$:
$[\hat\tau - c r_l - D_\rho(l_1, u_0),\, \hat\tau + c r_u + D_\rho(l_0, u_1)]$. -/
def cwPlusCIInterval (ρ c τHat rL rU l₀ u₀ l₁ u₁ : ℝ) : Set ℝ :=
  Set.Icc (τHat - c * rL - corrAdjEuclidDist ρ l₁ u₀)
    (τHat + c * rU + corrAdjEuclidDist ρ l₀ u₁)

@[simp, grind =] theorem mem_cwPlusCIInterval_iff (ρ c τHat rL rU l₀ u₀ l₁ u₁ y : ℝ) :
    y ∈ cwPlusCIInterval ρ c τHat rL rU l₀ u₀ l₁ u₁ ↔
      τHat - c * rL - corrAdjEuclidDist ρ l₁ u₀ ≤ y ∧
        y ≤ τHat + c * rU + corrAdjEuclidDist ρ l₀ u₁ := by
  rw [cwPlusCIInterval, Set.mem_Icc]

/-- At `c = 0`, `cwPlusCIInterval` reduces to `cwInterval`. -/
@[simp] theorem cwPlusCIInterval_zero (ρ τHat rL rU l₀ u₀ l₁ u₁ : ℝ) :
    cwPlusCIInterval ρ 0 τHat rL rU l₀ u₀ l₁ u₁ = cwInterval ρ τHat l₀ u₀ l₁ u₁ := by
  ext y; simp [cwPlusCIInterval, cwInterval]

/-- One-sided $CW^{+CI}(\rho)$ upper bound $\hat\tau + c r_u + D_\rho(l_0, u_1)$. -/
def cwPlusCIUpper (ρ c τHat rU l₀ u₁ : ℝ) : ℝ := τHat + c * rU + corrAdjEuclidDist ρ l₀ u₁

@[simp, grind =] theorem cwPlusCIUpper_eq (ρ c τHat rU l₀ u₁ : ℝ) :
    cwPlusCIUpper ρ c τHat rU l₀ u₁ = τHat + c * rU + corrAdjEuclidDist ρ l₀ u₁ := by rfl

end DistanceAndIntervals

/-! ### 3. Auxiliary Lower Bounds and Gaussian Coverage Weights -/

section BoundsAndWeights

/-- Unrestricted auxiliary-data correlation lower bound
$\tilde\rho_L(x) = \max\{-1,\, (A - B_L) / \sqrt{\sigma_0 \sigma_1}\}$. -/
def rhoLowerUnrestricted (A B_L σ₀ σ₁ : ℝ) : ℝ := max (-1) ((A - B_L) / √(σ₀ * σ₁))

@[simp, grind =] theorem rhoLowerUnrestricted_eq (A B_L σ₀ σ₁ : ℝ) :
    rhoLowerUnrestricted A B_L σ₀ σ₁ = max (-1) ((A - B_L) / √(σ₀ * σ₁)) := by rfl

/-- Tightened auxiliary-data correlation lower bound under nonnegative conditional covariance
$\rho_L(x) = A / \sqrt{\sigma_0 \sigma_1}$. -/
def rhoLowerPosCov (A σ₀ σ₁ : ℝ) : ℝ := A / √(σ₀ * σ₁)

@[simp, grind =] theorem rhoLowerPosCov_eq (A σ₀ σ₁ : ℝ) :
    rhoLowerPosCov A σ₀ σ₁ = A / √(σ₀ * σ₁) := by rfl

/-- The coverage-variance weight from Section 4:
$w(x) = (1 - \rho^2) v_0 / (v_0 + v_1 - 2\rho \sqrt{v_0 v_1})$
for conditional variances $v_t = \mathrm{Var}(Y(t)\mid X=x)$. -/
def cwVarWeight (ρ v₀ v₁ : ℝ) : ℝ :=
  (1 - ρ ^ 2) * v₀ / (v₀ + v₁ - 2 * ρ * √(v₀ * v₁))

/-- Definitional evaluation of `cwVarWeight`. -/
@[simp, grind =] theorem cwVarWeight_eq (ρ v₀ v₁ : ℝ) :
    cwVarWeight ρ v₀ v₁ = (1 - ρ ^ 2) * v₀ / (v₀ + v₁ - 2 * ρ * √(v₀ * v₁)) := by rfl

/-- The tangent-hyperplane coverage weight at equal conditional coverages:
$w_{\tan}(x) = (\sigma_0^2 - \rho \sigma_0 \sigma_1) /
(\sigma_0^2 + \sigma_1^2 - 2\rho \sigma_0 \sigma_1)$. -/
def cwTangentWeight (ρ σ₀ σ₁ : ℝ) : ℝ :=
  (σ₀ ^ 2 - ρ * σ₀ * σ₁) / (σ₀ ^ 2 + σ₁ ^ 2 - 2 * ρ * σ₀ * σ₁)

/-- Definitional evaluation of `cwTangentWeight`. -/
@[simp, grind =] theorem cwTangentWeight_eq (ρ σ₀ σ₁ : ℝ) :
    cwTangentWeight ρ σ₀ σ₁ =
      (σ₀ ^ 2 - ρ * σ₀ * σ₁) / (σ₀ ^ 2 + σ₁ ^ 2 - 2 * ρ * σ₀ * σ₁) := by rfl

/-- For `|ρ| ≤ 1` and `v₀, v₁ ≥ 0`, `cwVarWeight ρ v₀ v₁` lies in `[0, 1]`. -/
theorem cwVarWeight_mem_Icc {ρ v₀ v₁ : ℝ} (hρ : |ρ| ≤ 1) (hv₀ : 0 ≤ v₀) (hv₁ : 0 ≤ v₁) :
    cwVarWeight ρ v₀ v₁ ∈ Set.Icc 0 1 := by
  rw [cwVarWeight_eq]
  set s₀ := √v₀
  set s₁ := √v₁
  have hs₀ : s₀ ^ 2 = v₀ := Real.sq_sqrt hv₀
  have hs₁ : s₁ ^ 2 = v₁ := Real.sq_sqrt hv₁
  have hprod : √(v₀ * v₁) = s₀ * s₁ := Real.sqrt_mul hv₀ v₁
  set denom := v₀ + v₁ - 2 * ρ * √(v₀ * v₁)
  have hdenom_eq : denom = (s₀ - ρ * s₁) ^ 2 + (1 - ρ ^ 2) * s₁ ^ 2 := by
    dsimp only [denom]; rw [hprod, ← hs₀, ← hs₁]; ring
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by
    rw [← sq_abs]; obtain ⟨h1, h2⟩ := abs_le.mp hρ; nlinarith [abs_nonneg ρ]
  have hnum_nonneg : 0 ≤ (1 - ρ ^ 2) * v₀ := mul_nonneg h1ρ hv₀
  have hdenom_nonneg : 0 ≤ denom := by
    rw [hdenom_eq]; positivity
  by_cases hd : denom = 0
  · change denom = 0 at hd
    rw [hd, div_zero]
    exact ⟨le_rfl, zero_le_one⟩
  · have hd_pos : 0 < denom := hdenom_nonneg.lt_of_ne' hd
    refine ⟨div_nonneg hnum_nonneg hd_pos.le, (div_le_one hd_pos).mpr ?_⟩
    have hdiff : denom - (1 - ρ ^ 2) * v₀ = (s₁ - ρ * s₀) ^ 2 := by
      dsimp only [denom]; rw [hprod, ← hs₀, ← hs₁]; ring
    linarith [sq_nonneg (s₁ - ρ * s₀)]

/-- When `ρ ≤ 0` and `0 ≤ σ₀, σ₁`, `cwTangentWeight ρ σ₀ σ₁` lies in `[0, 1]`. -/
theorem cwTangentWeight_mem_Icc {ρ σ₀ σ₁ : ℝ} (hρ : ρ ≤ 0) (hσ₀ : 0 ≤ σ₀) (hσ₁ : 0 ≤ σ₁) :
    cwTangentWeight ρ σ₀ σ₁ ∈ Set.Icc 0 1 := by
  rw [cwTangentWeight_eq]
  set d := σ₀ ^ 2 + σ₁ ^ 2 - 2 * ρ * σ₀ * σ₁
  have hnum1 : 0 ≤ σ₀ ^ 2 - ρ * σ₀ * σ₁ := by nlinarith [mul_nonneg hσ₀ hσ₁]
  have hnum2 : 0 ≤ σ₁ ^ 2 - ρ * σ₀ * σ₁ := by nlinarith [mul_nonneg hσ₀ hσ₁]
  have hd_eq : d = (σ₀ ^ 2 - ρ * σ₀ * σ₁) + (σ₁ ^ 2 - ρ * σ₀ * σ₁) := by ring
  by_cases hd : d = 0
  · change d = 0 at hd
    rw [hd, div_zero]
    exact ⟨le_rfl, zero_le_one⟩
  · have hd_pos : 0 < d := (hd_eq ▸ add_nonneg hnum1 hnum2).lt_of_ne' hd
    exact ⟨div_nonneg hnum1 hd_pos.le, (div_le_one hd_pos).mpr (by linarith)⟩

end BoundsAndWeights

/-! ### 4. Section 2 Domain Reasoning Benchmarks -/

section DomainBenchmarks

private lemma memLp_condDistrib_of_memLp {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β} {g : β → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hg : Measurable g)
    (hgY : MemLp (fun ω ↦ g (Y ω)) 2 P) :
    ∀ᵐ x ∂P.map X, MemLp g 2 (condDistrib Y X P x) := by
  let f : α × β → ℝ := fun p ↦ (g p.2) ^ 2
  have hf_meas : Measurable f := (hg.comp measurable_snd).pow_const 2
  have hf_int' : Integrable (fun ω ↦ f (X ω, Y ω)) P := by
    simpa [f] using hgY.integrable_sq
  have hf_int : Integrable f (P.map fun ω ↦ (X ω, Y ω)) :=
    (integrable_map_measure hf_meas.aestronglyMeasurable (hX.prodMk hY)).mpr hf_int'
  filter_upwards [hf_int.condDistrib_ae_map hX hY] with x hx
  exact (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hx

/-- **Constant-treatment-effect benchmark (`sections/2.tex:68-70`)**: if
`Y₁ =ᵐ[P] fun ω ↦ Y₀ ω + f (X ω)`, then for `P.map X`-a.e. `x` with `0 < Var[Y₀ | X = x]`,
the cross-world correlation is `ρ(x) = 1`. -/
theorem crossWorldCorr_eq_one_of_const_effect {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y₀ Y₁ : Ω → ℝ} {f : α → ℝ} (hX : Measurable X) (hY₀ : Measurable Y₀)
    (hf : Measurable f) (hY₀_lp : MemLp Y₀ 2 P)
    (hconst : Y₁ =ᵐ[P] fun ω ↦ Y₀ ω + f (X ω)) :
    ∀ᵐ x ∂P.map X,
      0 < Var[(Prod.fst : ℝ × ℝ → ℝ); condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x] →
        crossWorldCorr P X Y₀ Y₁ x = 1 := by
  let Yf : Ω → ℝ × ℝ := fun ω ↦ (Y₀ ω, Y₀ ω + f (X ω))
  have hYf_meas : Measurable Yf := hY₀.prodMk (hY₀.add (hf.comp hX))
  have hY_ae : (fun ω ↦ (Y₀ ω, Y₁ ω)) =ᵐ[P] Yf := hconst.mono fun ω hω ↦ Prod.ext rfl hω
  have hcd_eq : condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P = condDistrib Yf X P :=
    condDistrib_congr_left hY_ae
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.2, p.2 + p.1)
  have hφ_meas : Measurable φ := measurable_snd.prodMk (measurable_snd.add measurable_fst)
  let κ : Kernel α (ℝ × ℝ) := ((Kernel.deterministic f hf) ×ₖ condDistrib Y₀ X P).map φ
  have hκ_eq : P.map (fun ω ↦ (X ω, Yf ω)) = P.map X ⊗ₘ κ := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply (hX.prodMk hYf_meas) hs, Measure.compProd_apply hs]
    have h1 : ∀ a, κ a (Prod.mk a ⁻¹' s) =
        ∫⁻ y, (Prod.mk a ⁻¹' s).indicator 1 (y, y + f a) ∂condDistrib Y₀ X P a := by
      intro a
      dsimp only [κ]
      rw [Kernel.map_apply' _ hφ_meas _ (measurable_prodMk_left hs),
        Kernel.deterministic_prod_apply' hf _ _ (hφ_meas (measurable_prodMk_left hs)),
        ← lintegral_indicator_one ((hφ_meas (measurable_prodMk_left hs)).preimage
          (measurable_prodMk_left (x := f a)))]
      simp only [Set.preimage_preimage, φ]
      rfl
    simp_rw [h1]
    let g : α × ℝ → ℝ≥0∞ := fun p ↦ s.indicator 1 (p.1, (p.2, p.2 + f p.1))
    have hg_meas : Measurable g :=
      (measurable_one.indicator hs).comp
        (measurable_fst.prodMk
          (measurable_snd.prodMk (measurable_snd.add (hf.comp measurable_fst))))
    have hcomp_prod := Measure.lintegral_compProd (μ := P.map X) (κ := condDistrib Y₀ X P) hg_meas
    have hleft : (∫⁻ a, ∫⁻ y, (Prod.mk a ⁻¹' s).indicator 1 (y, y + f a) ∂condDistrib Y₀ X P a
        ∂P.map X) = ∫⁻ p : α × ℝ, g p ∂(P.map X ⊗ₘ condDistrib Y₀ X P) := by
      rw [hcomp_prod]
      refine lintegral_congr fun a ↦ lintegral_congr fun y ↦ ?_
      by_cases hmem : (a, (y, y + f a)) ∈ s <;> simp [g, hmem]
    rw [hleft, compProd_map_condDistrib hX.aemeasurable hY₀.aemeasurable,
      MeasureTheory.lintegral_map hg_meas (hX.prodMk hY₀),
      ← lintegral_indicator_one ((hX.prodMk hYf_meas) hs)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hmem : (X ω, Yf ω) ∈ s <;> simp [g, Yf, hmem]
  have hcd_κ : condDistrib Yf X P =ᵐ[P.map X] κ :=
    condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable hYf_meas.aemeasurable hκ_eq
  have hfst_lp : ∀ᵐ x ∂P.map X, MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 (condDistrib Yf X P x) :=
    memLp_condDistrib_of_memLp hX.aemeasurable hYf_meas.aemeasurable measurable_fst hY₀_lp
  filter_upwards [hcd_κ, hfst_lp] with x hx_κ hx_lp hvar
  rw [crossWorldCorr_apply, hcd_eq]
  rw [hcd_eq] at hvar
  have hx_κ' : κ x = (condDistrib Y₀ X P x).map (fun y ↦ (y, y + f x)) := by
    dsimp only [κ]
    rw [Kernel.map_apply _ hφ_meas, Kernel.prod_apply, Kernel.deterministic_apply]
    have hprod_dirac : (Measure.dirac (f x)).prod (condDistrib Y₀ X P x) =
        (condDistrib Y₀ X P x).map (fun y ↦ (f x, y)) := by
      ext u hu
      rw [Measure.prod_apply hu, lintegral_dirac' _ (measurable_measure_prodMk_left hu),
        Measure.map_apply measurable_prodMk_left hu]
    rw [hprod_dirac, Measure.map_map hφ_meas measurable_prodMk_left]
    rfl
  have hsnd_ae : (Prod.snd : ℝ × ℝ → ℝ) =ᵐ[condDistrib Yf X P x]
      fun p ↦ 1 * p.1 + f x := by
    rw [hx_κ, hx_κ']
    have hm : Measurable fun y : ℝ ↦ (y, y + f x) :=
      measurable_id.prodMk (measurable_id.add_const _)
    refine (ae_map_iff hm.aemeasurable ?_).mpr (Filter.Eventually.of_forall fun y ↦ by simp)
    exact measurableSet_eq_fun measurable_snd ((measurable_const.mul measurable_fst).add_const _)
  have hsnd_lp : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 (condDistrib Yf X P x) :=
    (hx_lp.const_mul 1 |>.add (memLp_const (f x))).ae_eq hsnd_ae.symm
  have hvar2 : 0 < Var[(Prod.snd : ℝ × ℝ → ℝ); condDistrib Yf X P x] := by
    have hveq : Var[(Prod.snd : ℝ × ℝ → ℝ); condDistrib Yf X P x] =
        Var[(Prod.fst : ℝ × ℝ → ℝ); condDistrib Yf X P x] := by
      rw [variance_congr hsnd_ae]
      simp [variance_add_const hx_lp.aestronglyMeasurable]
    rwa [hveq]
  exact (pearsonCorr_eq_one_iff hx_lp hsnd_lp hvar hvar2).mpr ⟨1, one_pos, f x, hsnd_ae⟩

/-- **Additive exogenous structural model (`sections/1_Introduction.tex:21-23`)**: if
$Y(0) = \mu_0(X) + \varepsilon_0$ and $Y(1) = \mu_1(X) + \varepsilon_1$ with exogenous noise pair
$(\varepsilon_0, \varepsilon_1)$ independent of $X$ and integrable, then
$\rho(x) = \mathrm{cor}(\varepsilon_0, \varepsilon_1)$ for `P.map X`-a.e. `x`. -/
theorem crossWorldCorr_additive_exogenous {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {ε₀ ε₁ : Ω → ℝ} {μ₀ μ₁ : α → ℝ}
    (hX : Measurable X) (hε₀ : Measurable ε₀) (hε₁ : Measurable ε₁)
    (hμ₀ : Measurable μ₀) (hμ₁ : Measurable μ₁)
    (hε₀_int : Integrable ε₀ P) (hε₁_int : Integrable ε₁ P)
    (hX_ind : IndepFun X (fun ω ↦ (ε₀ ω, ε₁ ω)) P) :
    ∀ᵐ x ∂P.map X,
      crossWorldCorr P X (fun ω ↦ μ₀ (X ω) + ε₀ ω) (fun ω ↦ μ₁ (X ω) + ε₁ ω) x =
        pearsonCorr ε₀ ε₁ P := by
  let Y₀ : Ω → ℝ := fun ω ↦ μ₀ (X ω) + ε₀ ω
  let Y₁ : Ω → ℝ := fun ω ↦ μ₁ (X ω) + ε₁ ω
  let Z : Ω → ℝ × ℝ := fun ω ↦ (ε₀ ω, ε₁ ω)
  have hZ_meas : Measurable Z := hε₀.prodMk hε₁
  let φ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun p ↦ (p.1.1 + p.2.1, p.1.2 + p.2.2)
  have hφ_meas : Measurable φ :=
    (measurable_fst.comp measurable_fst |>.add (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst |>.add (measurable_snd.comp measurable_snd))
  let κ : Kernel α (ℝ × ℝ) :=
    (Kernel.deterministic (fun x ↦ (μ₀ x, μ₁ x)) (hμ₀.prodMk hμ₁) ×ₖ
      Kernel.const α (P.map Z)).map φ
  have hY_meas : Measurable (fun ω ↦ (Y₀ ω, Y₁ ω)) :=
    ((hμ₀.comp hX).add hε₀).prodMk ((hμ₁.comp hX).add hε₁)
  have hκ_eq : P.map (fun ω ↦ (X ω, (Y₀ ω, Y₁ ω))) = P.map X ⊗ₘ κ := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply (hX.prodMk hY_meas) hs, Measure.compProd_apply hs]
    have h1 : ∀ a, κ a (Prod.mk a ⁻¹' s) =
        ∫⁻ z, (Prod.mk a ⁻¹' s).indicator 1 (μ₀ a + z.1, μ₁ a + z.2) ∂(P.map Z) := by
      intro a
      dsimp only [κ]
      have hsa : MeasurableSet (φ ⁻¹' (Prod.mk a ⁻¹' s)) := hφ_meas (measurable_prodMk_left hs)
      rw [Kernel.map_apply' _ hφ_meas _ (measurable_prodMk_left hs),
        Kernel.deterministic_prod_apply' (hμ₀.prodMk hμ₁) _ _ hsa,
        Kernel.const_apply,
        ← lintegral_indicator_one (hsa.preimage (measurable_prodMk_left (x := (μ₀ a, μ₁ a))))]
      simp only [Set.preimage_preimage, φ]
      rfl
    simp_rw [h1]
    let g : α × (ℝ × ℝ) → ℝ≥0∞ := fun p ↦ s.indicator 1 (p.1, (μ₀ p.1 + p.2.1, μ₁ p.1 + p.2.2))
    have hg_meas : Measurable g := (measurable_one.indicator hs).comp
      (measurable_fst.prodMk
        ((hμ₀.comp measurable_fst |>.add (measurable_fst.comp measurable_snd)).prodMk
          (hμ₁.comp measurable_fst |>.add (measurable_snd.comp measurable_snd))))
    have hprod_Z : P.map (fun ω ↦ (X ω, Z ω)) = (P.map X).prod (P.map Z) :=
      hX_ind.map_prod_eq_prod_map_map hX.aemeasurable hZ_meas.aemeasurable
    have hleft : (∫⁻ a, ∫⁻ z, (Prod.mk a ⁻¹' s).indicator 1 (μ₀ a + z.1, μ₁ a + z.2) ∂(P.map Z)
        ∂P.map X) = ∫⁻ p : α × (ℝ × ℝ), g p ∂((P.map X).prod (P.map Z)) := by
      rw [MeasureTheory.lintegral_prod g hg_meas.aemeasurable]
      refine lintegral_congr fun a ↦ lintegral_congr fun z ↦ ?_
      by_cases hmem : (a, (μ₀ a + z.1, μ₁ a + z.2)) ∈ s <;> simp [g, hmem]
    rw [hleft, ← hprod_Z, MeasureTheory.lintegral_map hg_meas (hX.prodMk hZ_meas),
      ← lintegral_indicator_one ((hX.prodMk hY_meas) hs)]
    refine lintegral_congr fun ω ↦ ?_
    rfl
  have hcd_κ : condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P =ᵐ[P.map X] κ :=
    condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable hY_meas.aemeasurable hκ_eq
  filter_upwards [hcd_κ] with x hx
  let ψx : Ω → ℝ × ℝ := fun ω ↦ (μ₀ x + ε₀ ω, μ₁ x + ε₁ ω)
  have hψx_meas : Measurable ψx :=
    (measurable_const.add hε₀).prodMk (measurable_const.add hε₁)
  have hx' : κ x = P.map ψx := by
    dsimp only [κ]
    rw [Kernel.map_apply _ hφ_meas, Kernel.prod_apply, Kernel.deterministic_apply,
      Kernel.const_apply]
    have hprod_dirac : (Measure.dirac (μ₀ x, μ₁ x)).prod (P.map Z) =
        (P.map Z).map (fun z ↦ ((μ₀ x, μ₁ x), z)) := by
      ext u hu
      rw [Measure.prod_apply hu, lintegral_dirac' _ (measurable_measure_prodMk_left hu),
        Measure.map_apply measurable_prodMk_left hu]
    rw [hprod_dirac, Measure.map_map hφ_meas measurable_prodMk_left,
      Measure.map_map (hφ_meas.comp measurable_prodMk_left) hZ_meas]
    rfl
  rw [crossWorldCorr_apply, hx, hx', pearsonCorr_def,
    covariance_map measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
      hψx_meas.aemeasurable,
    variance_map measurable_fst.aemeasurable hψx_meas.aemeasurable,
    variance_map measurable_snd.aemeasurable hψx_meas.aemeasurable]
  simp only [Function.comp_def, ψx, add_comm (μ₀ x), add_comm (μ₁ x)]
  rw [covariance_add_const_left hε₀_int, covariance_add_const_right hε₁_int,
    variance_add_const hε₀_int.aestronglyMeasurable,
    variance_add_const hε₁_int.aestronglyMeasurable, ← pearsonCorr_def]

/-- **Latent-structure domain benchmark (`sections/2.tex:72-86`)**: if
$Y(1) = \mu_1(X) + H + \tilde\varepsilon_1$ and $Y(0) = \mu_0(X) + H + \tilde\varepsilon_0$
where the exogenous latent factors $(H, \tilde\varepsilon_0, \tilde\varepsilon_1)$ are mutually
independent, independent of $X$, and square-integrable, then for `P.map X`-a.e. `x`,
$$\rho(x) = \frac{\mathrm{Var}(H)}
{\sqrt{\mathrm{Var}(H) + \mathrm{Var}(\tilde\varepsilon_0)}
 \sqrt{\mathrm{Var}(H) + \mathrm{Var}(\tilde\varepsilon_1)}} \ge 0.$$ -/
theorem crossWorldCorr_latent_additive {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {H ε₀ ε₁ : Ω → ℝ} {μ₀ μ₁ : α → ℝ}
    (hX : Measurable X) (hH : Measurable H) (hε₀ : Measurable ε₀) (hε₁ : Measurable ε₁)
    (hμ₀ : Measurable μ₀) (hμ₁ : Measurable μ₁)
    (hH_lp : MemLp H 2 P) (hε₀_lp : MemLp ε₀ 2 P) (hε₁_lp : MemLp ε₁ 2 P)
    (hX_ind : IndepFun X (fun ω ↦ (H ω, ε₀ ω, ε₁ ω)) P)
    (hHε₀ : IndepFun H ε₀ P) (hHε₁ : IndepFun H ε₁ P) (hε₀ε₁ : IndepFun ε₀ ε₁ P) :
    (∀ᵐ x ∂P.map X,
      crossWorldCorr P X (fun ω ↦ μ₀ (X ω) + H ω + ε₀ ω)
        (fun ω ↦ μ₁ (X ω) + H ω + ε₁ ω) x =
        Var[H; P] / (√(Var[H; P] + Var[ε₀; P]) * √(Var[H; P] + Var[ε₁; P]))) ∧
      0 ≤ Var[H; P] / (√(Var[H; P] + Var[ε₀; P]) * √(Var[H; P] + Var[ε₁; P])) := by
  have hXZ_ind : IndepFun X (fun ω ↦ (H ω + ε₀ ω, H ω + ε₁ ω)) P := by
    have hψ : Measurable (fun t : ℝ × ℝ × ℝ ↦ (t.1 + t.2.1, t.1 + t.2.2)) :=
      (measurable_fst.add (measurable_fst.comp measurable_snd)).prodMk
        (measurable_fst.add (measurable_snd.comp measurable_snd))
    exact hX_ind.comp measurable_id hψ
  have hcov : cov[fun ω ↦ H ω + ε₀ ω, fun ω ↦ H ω + ε₁ ω; P] = Var[H; P] := by
    change cov[H + ε₀, H + ε₁; P] = Var[H; P]
    rw [covariance_add_left hH_lp hε₀_lp (hH_lp.add hε₁_lp),
      covariance_add_right hH_lp hH_lp hε₁_lp,
      covariance_add_right hε₀_lp hH_lp hε₁_lp,
      covariance_self hH.aemeasurable, hHε₀.symm.covariance_eq_zero hε₀_lp hH_lp,
      hHε₁.covariance_eq_zero hH_lp hε₁_lp, hε₀ε₁.covariance_eq_zero hε₀_lp hε₁_lp]
    ring
  have hv₀ : Var[fun ω ↦ H ω + ε₀ ω; P] = Var[H; P] + Var[ε₀; P] :=
    hHε₀.variance_fun_add hH_lp hε₀_lp
  have hv₁ : Var[fun ω ↦ H ω + ε₁ ω; P] = Var[H; P] + Var[ε₁; P] :=
    hHε₁.variance_fun_add hH_lp hε₁_lp
  have hexog := crossWorldCorr_additive_exogenous
    (ε₀ := fun ω ↦ H ω + ε₀ ω) (ε₁ := fun ω ↦ H ω + ε₁ ω)
    hX (hH.add hε₀) (hH.add hε₁) hμ₀ hμ₁
    ((hH_lp.integrable one_le_two).add (hε₀_lp.integrable one_le_two))
    ((hH_lp.integrable one_le_two).add (hε₁_lp.integrable one_le_two)) hXZ_ind
  refine ⟨?_, by positivity [variance_nonneg H P]⟩
  filter_upwards [hexog] with x hx
  have hcongr : crossWorldCorr P X (fun ω ↦ μ₀ (X ω) + H ω + ε₀ ω)
      (fun ω ↦ μ₁ (X ω) + H ω + ε₁ ω) x =
      crossWorldCorr P X (fun ω ↦ μ₀ (X ω) + (H ω + ε₀ ω))
        (fun ω ↦ μ₁ (X ω) + (H ω + ε₁ ω)) x := by
    simp only [add_assoc]
  rw [hcongr, hx, pearsonCorr_def, hcov, hv₀, hv₁]

/-- **Nonadditive SCM counterexample (`sections/2.tex:46-48`)**: if $Y(1) = \varepsilon$ and
$Y(0) = \varepsilon^2$ where $\varepsilon \sim \mathcal{N}(0, 1)$ independently of $X$, then
$\rho(x) = \mathrm{cor}(Y(0), Y(1) \mid X = x) = 0$ a.e. -/
theorem crossWorldCorr_nonadditive_gaussian_sq_eq_zero {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {ε : Ω → ℝ} (hX : Measurable X) (hε : Measurable ε)
    (hε_law : HasLaw ε (gaussianReal 0 1) P) (hXε : IndepFun X ε P) :
    ∀ᵐ x ∂P.map X, crossWorldCorr P X (fun ω ↦ ε ω ^ 2) ε x = 0 := by
  let Y : Ω → ℝ × ℝ := fun ω ↦ (ε ω ^ 2, ε ω)
  have hY_meas : Measurable Y := (hε.pow_const 2).prodMk hε
  have hXY_ind : IndepFun X Y P :=
    hXε.comp measurable_id ((measurable_id.pow_const 2).prodMk measurable_id)
  have hprod : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    hXY_ind.map_prod_eq_prod_map_map hX.aemeasurable hY_meas.aemeasurable
  have hcd : condDistrib Y X P =ᵐ[P.map X] Kernel.const α (P.map Y) := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable hY_meas.aemeasurable ?_
    rw [Measure.compProd_const, hprod]
  have hcov : cov[fun ω ↦ ε ω ^ 2, ε; P] = 0 := by
    have hε_lp2 : MemLp ε 2 P :=
      hε_law.memLp (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)
    have h3 : ∫ ω, ε ω ^ 3 ∂P = 0 := by
      have hmap3 : (∫ ω, ε ω ^ 3 ∂P) = ∫ t : ℝ, t ^ 3 ∂(gaussianReal 0 1) := by
        rw [← hε_law.map_eq,
          integral_map hε.aemeasurable ((continuous_pow 3).aestronglyMeasurable)]
      rw [hmap3]
      have hodd := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
      simpa [centralMoment, integral_id_gaussianReal] using hodd
    have h1 : ∫ ω, ε ω ∂P = 0 := by
      have hmap1 : (∫ ω, ε ω ∂P) = ∫ t : ℝ, t ∂(gaussianReal 0 1) := by
        rw [← hε_law.map_eq]
        exact (integral_map hε.aemeasurable measurable_id.aestronglyMeasurable).symm
      rw [hmap1, integral_id_gaussianReal]
    have hε2_lp : MemLp (fun ω ↦ ε ω ^ 2) 2 P := by
      have hε_lp4 : MemLp ε 4 P := hε_law.memLp (memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top)
      exact (memLp_two_iff_integrable_sq (hε.pow_const 2).aestronglyMeasurable).mpr <| by
        have hint := hε_lp4.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
        refine hint.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs]
        calc
          |ε ω| ^ 4 = (|ε ω| ^ 2) ^ 2 := by ring
          _ = (ε ω ^ 2) ^ 2 := by rw [sq_abs]
    rw [covariance_eq_sub hε2_lp hε_lp2]
    have hmul : ∫ ω, (ε ω ^ 2) * ε ω ∂P = ∫ ω, ε ω ^ 3 ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ by ring)
    change ∫ ω, (ε ω ^ 2) * ε ω ∂P - (∫ ω, ε ω ^ 2 ∂P) * ∫ ω, ε ω ∂P = 0
    rw [hmul, h3, h1, mul_zero, sub_zero]
  filter_upwards [hcd] with x hx
  rw [crossWorldCorr_apply, hx, Kernel.const_apply, pearsonCorr_def,
    covariance_map measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
      hY_meas.aemeasurable]
  change cov[fun ω ↦ ε ω ^ 2, ε; P] / _ = 0
  rw [hcov, zero_div]

/-- **Fisher sharp null implies Neyman null (`sections/2.tex:23-24`)**: if the individual
treatment effect vanishes almost surely (`individualEffect Y =ᵐ[P] 0`), then the average treatment
effect is zero (`avgTreatmentEffect Y P = 0`). -/
theorem avgTreatmentEffect_eq_zero_of_sharp_null {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Bool → Ω → ℝ} (hsharp : individualEffect Y =ᵐ[P] 0) :
    avgTreatmentEffect Y P = 0 := by
  change ∫ ω, individualEffect Y ω ∂P = 0
  rw [integral_congr_ae hsharp]
  simp

/-- **Neyman null does not imply Fisher sharp null (`sections/2.tex:23-24`)**: there exists a
probability space and potential-outcome pair with `avgTreatmentEffect Y P = 0` whose individual
treatment effect is nonzero everywhere. -/
theorem exists_avgTreatmentEffect_eq_zero_and_not_sharp_null :
    ∃ (Y : Bool → Bool → ℝ),
      avgTreatmentEffect Y fairBoolMeasure = 0 ∧
      ¬ (individualEffect Y =ᵐ[fairBoolMeasure] 0) := by
  refine ⟨fun t b ↦ if t then rademacherBool b else -rademacherBool b, ?_, ?_⟩
  · rw [avgTreatmentEffect_def, integral_fairBoolMeasure]
    simp [rademacherBool_false, rademacherBool_true]
  · intro h
    have h0 : fairBoolMeasure {b | individualEffect
        (fun t b ↦ if t then rademacherBool b else -rademacherBool b) b ≠ 0} = 0 :=
      ae_iff.mp h
    have huniv : {b : Bool | individualEffect
        (fun t b ↦ if t then rademacherBool b else -rademacherBool b) b ≠ 0} = Set.univ := by
      ext b; cases b <;> simp [rademacherBool_false, rademacherBool_true]
    rw [huniv, measure_univ] at h0
    exact one_ne_zero h0

end DomainBenchmarks

/-! ### 5. Conditional Disintegration and Coverage Monotonicity -/

section CoverageDisintegration

/-- For any Markov kernel `κ : Kernel α β` and measurable set `S : Set (α × β)`, the section
probability `x ↦ (κ x).real (Prod.mk x ⁻¹' S)` is integrable under any finite measure `μ`. -/
theorem integrable_kernel_measureReal {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsFiniteMeasure μ]
    (κ : Kernel α β) [IsMarkovKernel κ] {S : Set (α × β)} (hS : MeasurableSet S) :
    Integrable (fun x ↦ (κ x).real (Prod.mk x ⁻¹' S)) μ := by
  have hm : Measurable (fun x ↦ κ x (Prod.mk x ⁻¹' S)) :=
    Kernel.measurable_kernel_prodMk_left hS
  refine Integrable.of_bound hm.ennreal_toReal.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

/-- Disintegration of real event probabilities via `ProbabilityTheory.condDistrib`:
`P.real {ω | (X ω, Y ω) ∈ S} = ∫ x, (condDistrib Y X P x).real (Prod.mk x ⁻¹' S) ∂(P.map X)`. -/
theorem measureReal_eq_integral_condDistrib {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {S : Set (α × β)} (hS : MeasurableSet S) :
    P.real {ω | (X ω, Y ω) ∈ S} =
      ∫ x, (condDistrib Y X P x).real (Prod.mk x ⁻¹' S) ∂(P.map X) := by
  have hpre : {ω | (X ω, Y ω) ∈ S} = (fun ω ↦ (X ω, Y ω)) ⁻¹' S := rfl
  have hmap : P ((fun ω ↦ (X ω, Y ω)) ⁻¹' S) = (P.map fun ω ↦ (X ω, Y ω)) S :=
    (P.map_apply_of_aemeasurable (hX.prodMk hY) hS).symm
  rw [measureReal_def, hpre, hmap, ← compProd_map_condDistrib hX hY,
    Measure.compProd_apply hS]
  have hm : Measurable (fun x ↦ condDistrib Y X P x (Prod.mk x ⁻¹' S)) :=
    Kernel.measurable_kernel_prodMk_left hS
  have hlt : ∀ᵐ x ∂P.map X, condDistrib Y X P x (Prod.mk x ⁻¹' S) < ∞ :=
    Filter.Eventually.of_forall fun x ↦ measure_lt_top _ _
  rw [← integral_toReal hm.aemeasurable hlt]
  rfl

/-- **Conditional coverage implies marginal coverage (`sections/3.tex:18`)**: if a measurable
covariate-indexed prediction region `C : α → Set ℝ` achieves conditional ITE coverage at least
`q` for `P.map X`-a.e. `x`, then `C` achieves marginal ITE coverage at least `q`. -/
theorem marginal_coverage_of_cond_coverage {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y₀ Y₁ : Ω → ℝ} {S : Set (α × (ℝ × ℝ))} {q : ℝ}
    (hX : AEMeasurable X P) (hY₀ : AEMeasurable Y₀ P) (hY₁ : AEMeasurable Y₁ P)
    (hS : MeasurableSet S)
    (hcond : ∀ᵐ x ∂P.map X,
      q ≤ (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real (Prod.mk x ⁻¹' S)) :
    q ≤ P.real {ω | (X ω, (Y₀ ω, Y₁ ω)) ∈ S} := by
  have : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX .univ, Set.preimage_univ, measure_univ]⟩
  rw [measureReal_eq_integral_condDistrib hX (hY₀.prodMk hY₁) hS]
  calc
    q = ∫ _ : α, q ∂(P.map X) := by simp
    _ ≤ ∫ x, (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x).real (Prod.mk x ⁻¹' S) ∂(P.map X) :=
      integral_mono_ae (integrable_const q)
        (integrable_kernel_measureReal (condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P) hS) hcond

end CoverageDisintegration

end Papers.arxiv_2507_12581
