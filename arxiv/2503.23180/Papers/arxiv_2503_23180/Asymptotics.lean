module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maroussia Slavtchova-Bojkova, Penka
   Mayster, "Transformation of the discrete stable process via branching reproduction
   environment", arXiv:2503.23180, https://arxiv.org/abs/2503.23180. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23180.GeneratingFunction
public import Papers.arxiv_2503_23180.SevastyanovRepresentation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Asymptotic Behavior of the Normalized Branching-Immigration Process

This module formalizes under standard Lean axioms the extinction probabilities, normalization
scales, small-argument Laplace asymptotics, and five-regime limit theorem (Theorem 2) of
Maroussia Slavtchova-Bojkova and Penka Mayster, *"Transformation of the discrete stable process via
branching reproduction environment"*, `arXiv:2503.23180v1`:

1. **Extinction probabilities at $s = 0$**: non-extinction probability
   $1 - F(t, 0) = (1 + t / A)^{-1/\beta}$ (`one_sub_mbpPGF_zero_right`) and transformed
   extinction probability $\Phi(t, 0) = (1 + t / A)^{-\theta A}$ in the self-similar regime
   $\beta = \gamma$ (`transformedPGF_zero_right_self`; `transformedPGF_zero_right_of_ne` is in
   `GeneratingFunction`).
2. **Normalization scales and normalized process $Z(t) = Y(t) z(t)$**: scale factor
   $z(t) = (A / t)^{1/\alpha}$ (`normScale`) satisfying $t / A = z(t)^{-\alpha}$ and
   $\lim_{t \to \infty} z(t) = 0$ (`tendsto_normScale_atTop`), the normalized process
   `normalizedBranchingImmProcess`, its measurability (`measurable_normalizedBranchingImmProcess`),
   Laplace transform identity $\mathbb{E}[\exp(-\lambda Z(t))] = \Phi(t, e^{-\lambda z(t)})$
   (`integral_exp_neg_mul_normalizedBranchingImmProcess`), and small-argument equivalences
   $1 - e^{-\lambda z(t)} \sim \lambda z(t)$,
   $(1 - e^{-\lambda z(t)})^\gamma \sim \lambda^\gamma z(t)^\gamma$, and
   $(1 - e^{-\lambda z(t)})^\beta \sim \lambda^\beta z(t)^\beta$ as $t \to \infty$.
3. **Theorem 2 — Five asymptotic regimes**: generating-function limits
   $\lim_{t \to \infty} \Phi(t, e^{-\lambda z(t)}) = \Psi(\lambda)$ and sample-space Laplace
   transform limits $\lim_{t \to \infty} \mathbb{E}[\exp(-\lambda Z(t))] = \Psi(\lambda)$ across
   all five parameter and normalization regimes (`tendsto_laplace_regime1`–`5`,
   `tendsto_integral_normalizedBranchingImmProcess_regime1`–`5`, and `theorem2_asymptotics`).

## Main declarations

- `Papers.«arxiv-2503.23180».one_sub_mbpPGF_zero_right`,
  `Papers.«arxiv-2503.23180».transformedPGF_zero_right_self`
- `Papers.«arxiv-2503.23180».normScale`, `Papers.«arxiv-2503.23180».normScale_pos`,
  `Papers.«arxiv-2503.23180».normScale_rpow`,
  `Papers.«arxiv-2503.23180».t_div_branchingScale_eq_normScale_rpow_neg`,
  `Papers.«arxiv-2503.23180».tendsto_normScale_atTop`
- `Papers.«arxiv-2503.23180».normalizedBranchingImmProcess`,
  `Papers.«arxiv-2503.23180».measurable_normalizedBranchingImmProcess`,
  `Papers.«arxiv-2503.23180».integral_exp_neg_mul_normalizedBranchingImmProcess`
- `Papers.«arxiv-2503.23180».isEquivalent_one_sub_exp_neg_mul_normScale`,
  `Papers.«arxiv-2503.23180».isEquivalent_one_sub_exp_neg_mul_normScale_rpow`,
  `Papers.«arxiv-2503.23180».isEquivalent_one_sub_exp_neg_mul_normScale_rpow_gamma`,
  `Papers.«arxiv-2503.23180».isEquivalent_one_sub_exp_neg_mul_normScale_rpow_beta`
- `Papers.«arxiv-2503.23180».tendsto_laplace_regime1`–`5`,
  `Papers.«arxiv-2503.23180».tendsto_integral_normalizedBranchingImmProcess_regime1`–`5`,
  `Papers.«arxiv-2503.23180».theorem2_asymptotics`

## Source correspondence

- `main.tex`, Section 3 (lines 207–268, Theorem 2).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2503_23180

/-! ### 1. Extinction probabilities at $s = 0$ -/

section ExtinctionProbabilities

/-- Non-extinction probability of the single-ancestor MBP at time $t \ge 0$:
$1 - F(t, 0) = \left(\frac{1}{1 + t / A}\right)^{1 / \beta}$. -/
theorem one_sub_mbpPGF_zero_right {β K t : ℝ} (hβ : 0 < β) (hK : 0 < K) (ht : 0 ≤ t) :
    1 - mbpPGF β K t 0 = (1 / (1 + t / branchingScale β K)) ^ (1 / β) := by
  have hden : 0 < 1 + t / branchingScale β K := by have := branchingScale_pos hβ hK; positivity
  rw [mbpPGF_zero_right, sub_sub_cancel, one_div, Real.inv_rpow hden.le,
    ← Real.rpow_neg hden.le, neg_div]

/-- Extinction probability of the branching-immigration process at $s = 0$ in the self-similar
regime $\beta = \gamma$: $\Phi(t, 0) = \left(\frac{1}{1 + t / A}\right)^{\theta A}$. -/
theorem transformedPGF_zero_right_self {θ β K t : ℝ} (hβ : 0 < β) (hK : 0 < K) (ht : 0 ≤ t) :
    transformedPGF θ β β K t 0 = (1 / (1 + t / branchingScale β K)) ^ (θ * branchingScale β K) :=
  transformedPGF_zero_right_of_eq hβ hK ht rfl

end ExtinctionProbabilities

/-! ### 2. Normalization scales, normalized process, and small-argument asymptotics -/

section Normalization

/-- Normalization scale $z(t) = (A / t)^{1 / \alpha}$ associated with exponent $\alpha$,
branching index $\beta$, branching rate $K$, and time $t$. -/
@[nolint defsWithUnderscore]
def normScale (α β K t : ℝ) : ℝ := (branchingScale β K / t) ^ (1 / α)

/-- Definitional unfolding of `normScale`. -/
theorem normScale_def (α β K t : ℝ) :
    normScale α β K t = (branchingScale β K / t) ^ (1 / α) := (rfl)

/-- Positivity of `normScale α β K t` for $\beta > 0$, $K > 0$, and $t > 0$. -/
theorem normScale_pos {α β K t : ℝ} (hβ : 0 < β) (hK : 0 < K) (ht : 0 < t) :
    0 < normScale α β K t := Real.rpow_pos_of_pos (div_pos (branchingScale_pos hβ hK) ht) _

/-- Power cancellation $z(t)^\alpha = A / t$ for $\alpha \ne 0$, $\beta > 0$, $K > 0$, and
$t > 0$. -/
theorem normScale_rpow {α β K t : ℝ} (hα : α ≠ 0) (hβ : 0 < β) (hK : 0 < K) (ht : 0 < t) :
    (normScale α β K t) ^ α = branchingScale β K / t := by
  have hbase : 0 < branchingScale β K / t := div_pos (branchingScale_pos hβ hK) ht
  rw [normScale_def, ← Real.rpow_mul hbase.le, one_div_mul_cancel hα, Real.rpow_one]

/-- Reciprocal scaling identity $t / A = z(t)^{-\alpha}$ for $\alpha \ne 0$, $\beta > 0$, $K > 0$,
and $t > 0$. -/
theorem t_div_branchingScale_eq_normScale_rpow_neg {α β K t : ℝ} (hα : α ≠ 0) (hβ : 0 < β)
    (hK : 0 < K) (ht : 0 < t) : t / branchingScale β K = (normScale α β K t) ^ (-α) := by
  rw [Real.rpow_neg (normScale_pos hβ hK ht).le, normScale_rpow hα hβ hK ht, inv_div]

/-- Decay of the normalization scale $\lim_{t \to \infty} z(t) = 0$ for $\alpha > 0$. -/
theorem tendsto_normScale_atTop {α : ℝ} (hα : 0 < α) (β K : ℝ) :
    Tendsto (normScale α β K) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun t : ℝ ↦ branchingScale β K / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hcont : Continuous fun x : ℝ ↦ x ^ (1 / α) := Real.continuous_rpow_const (by positivity)
  have hlim : Tendsto (fun t : ℝ ↦ (branchingScale β K / t) ^ (1 / α)) atTop
      (𝓝 ((0 : ℝ) ^ (1 / α))) := hcont.continuousAt.tendsto.comp hdiv
  rw [Real.zero_rpow (one_div_ne_zero hα.ne')] at hlim; exact hlim

/-- The normalized branching-immigration process $Z(t) = Y(t) z(t)$ on `ModelSpace`. -/
@[nolint defsWithUnderscore]
def normalizedBranchingImmProcess (α β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K)
    (t : ℝ≥0) (ω : ModelSpace) : ℝ :=
  (branchingImmProcess β K hβ0 hβ1 hK t ω : ℝ) * normScale α β K (t : ℝ)

/-- Definitional unfolding of `normalizedBranchingImmProcess`. -/
theorem normalizedBranchingImmProcess_def (α β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K)
    (t : ℝ≥0) (ω : ModelSpace) :
    normalizedBranchingImmProcess α β K hβ0 hβ1 hK t ω =
      (branchingImmProcess β K hβ0 hβ1 hK t ω : ℝ) * normScale α β K (t : ℝ) := (rfl)

/-- Measurability of the normalized process $Z(t)$ at every time $t \in \mathbb{R}_{\ge 0}$. -/
@[fun_prop]
theorem measurable_normalizedBranchingImmProcess (α β K : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hK : 0 < K) (t : ℝ≥0) : Measurable (normalizedBranchingImmProcess α β K hβ0 hβ1 hK t) :=
  Measurable.mul_const
    (Measurable.comp measurable_from_top (measurable_branchingImmProcess β K hβ0 hβ1 hK t)) _

/-- Laplace transform identity for the normalized process $Z(t) = Y(t) z(t)$: for $\lambda \ge 0$
and $t \in \mathbb{R}_{\ge 0}$,
$\mathbb{E}[\exp(-\lambda Z(t))] = \Phi(t, \exp(-\lambda z(t)))$. -/
theorem integral_exp_neg_mul_normalizedBranchingImmProcess {θ γ β K α : ℝ} (hθ : 0 < θ)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (t : ℝ≥0)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (∫ ω, Real.exp (-lam * normalizedBranchingImmProcess α β K hβ0 hβ1 hK t ω)
      ∂modelMeasure θ γ hθ hγ0 hγ1) =
      transformedPGF θ γ β K (t : ℝ) (Real.exp (-lam * normScale α β K (t : ℝ))) := by
  have hz : 0 ≤ normScale α β K (t : ℝ) :=
    Real.rpow_nonneg (div_nonneg (branchingScale_pos hβ0 hK).le t.coe_nonneg) _
  have h := integral_exp_neg_mul_branchingImmProcess hθ hγ0 hγ1 hβ0 hβ1 hK t (mul_nonneg hlam hz)
  rw [← neg_mul] at h; rw [← h]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only; rw [normalizedBranchingImmProcess_def]; congr 1; ring

private theorem exp_neg_mul_normScale_lt_one {α β K lam t : ℝ} (hβ : 0 < β) (hK : 0 < K)
    (hlam : 0 < lam) (ht : 0 < t) : Real.exp (-lam * normScale α β K t) < 1 :=
  Real.exp_lt_one_iff.mpr (by have := normScale_pos (α := α) hβ hK ht; nlinarith)

private theorem one_sub_exp_neg_mul_normScale_pos {α β K lam t : ℝ} (hβ : 0 < β) (hK : 0 < K)
    (hlam : 0 < lam) (ht : 0 < t) : 0 < 1 - Real.exp (-lam * normScale α β K t) :=
  sub_pos.mpr (exp_neg_mul_normScale_lt_one (α := α) hβ hK hlam ht)

private theorem tendsto_normScale_rpow_of_pos {α β K q : ℝ} (hα : 0 < α) (hq : 0 < q) :
    Tendsto (fun t : ℝ ↦ (normScale α β K t) ^ q) atTop (𝓝 0) := by
  have hcont : Continuous fun x : ℝ ↦ x ^ q := Real.continuous_rpow_const hq.le
  simpa [Function.comp_def, Real.zero_rpow hq.ne'] using
    hcont.continuousAt.tendsto.comp (tendsto_normScale_atTop hα β K)

private theorem tendsto_one_sub_exp_neg_div_nhdsNE_zero :
    Tendsto (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-1) 0 := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_exp (-(0 : ℝ))).comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg
  have hslope : Tendsto (fun u : ℝ ↦ u⁻¹ • (Real.exp (-u) - Real.exp (-0))) (𝓝[≠] 0) (𝓝 (-1)) := by
    simpa [zero_add] using hd.tendsto_slope_zero
  have hneg : Tendsto (fun u : ℝ ↦ -(u⁻¹ • (Real.exp (-u) - Real.exp (-0)))) (𝓝[≠] 0) (𝓝 1) := by
    simpa using hslope.neg
  refine hneg.congr fun u ↦ ?_
  rw [smul_eq_mul, neg_zero, Real.exp_zero, div_eq_inv_mul]; ring

private theorem tendsto_one_sub_exp_neg_mul_normScale_div {α β K lam : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hK : 0 < K) (hlam : 0 < lam) :
    Tendsto (fun t : ℝ ↦ (1 - Real.exp (-lam * normScale α β K t)) / (lam * normScale α β K t))
      atTop (𝓝 1) := by
  have hu : Tendsto (fun t : ℝ ↦ lam * normScale α β K t) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_normScale_atTop hα β K).const_mul lam,
      by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
         exact (mul_pos hlam (normScale_pos hβ hK ht)).ne'⟩
  refine (tendsto_one_sub_exp_neg_div_nhdsNE_zero.comp hu).congr fun t ↦ ?_
  simp [neg_mul]

private theorem tendsto_one_sub_exp_div_rpow {α β K lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hK : 0 < K) (hlam : 0 < lam) (p : ℝ) :
    Tendsto (fun t : ℝ ↦
        ((1 - Real.exp (-lam * normScale α β K t)) / (lam * normScale α β K t)) ^ p)
      atTop (𝓝 1) := by
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ p) 1 :=
    Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)
  simpa [Function.comp_def, Real.one_rpow] using
    hcont.tendsto.comp (tendsto_one_sub_exp_neg_mul_normScale_div hα hβ hK hlam)

/-- Small-argument asymptotic equivalence $1 - e^{-\lambda z(t)} \sim \lambda z(t)$ as
$t \to \infty$ for $\alpha > 0$, $\beta > 0$, $K > 0$, and $\lambda > 0$. -/
theorem isEquivalent_one_sub_exp_neg_mul_normScale {α β K lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hK : 0 < K) (hlam : 0 < lam) :
    (fun t : ℝ ↦ 1 - Real.exp (-lam * normScale α β K t)) ~[atTop]
      (fun t : ℝ ↦ lam * normScale α β K t) :=
  isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (mul_pos hlam (normScale_pos hβ hK ht)).ne') |>.mpr
    (tendsto_one_sub_exp_neg_mul_normScale_div hα hβ hK hlam)

/-- Power-law small-argument asymptotic equivalence
$(1 - e^{-\lambda z(t)})^p \sim \lambda^p z(t)^p$ as $t \to \infty$ for any real exponent
$p \in \mathbb{R}$ when $\alpha > 0$, $\beta > 0$, $K > 0$, and $\lambda > 0$. -/
theorem isEquivalent_one_sub_exp_neg_mul_normScale_rpow {α β K lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hK : 0 < K) (hlam : 0 < lam) (p : ℝ) :
    (fun t : ℝ ↦ (1 - Real.exp (-lam * normScale α β K t)) ^ p) ~[atTop]
      (fun t : ℝ ↦ lam ^ p * (normScale α β K t) ^ p) := by
  rw [isEquivalent_iff_tendsto_one]
  · refine (tendsto_one_sub_exp_div_rpow hα hβ hK hlam p).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hz : 0 < normScale α β K t := normScale_pos hβ hK ht
    have h1s := one_sub_exp_neg_mul_normScale_pos (α := α) hβ hK hlam ht
    simp only [Pi.div_apply]
    rw [Real.div_rpow h1s.le (mul_pos hlam hz).le, Real.mul_rpow hlam.le hz.le]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (mul_pos (Real.rpow_pos_of_pos hlam p)
      (Real.rpow_pos_of_pos (normScale_pos hβ hK ht) p)).ne'

/-- Immigration-exponent small-argument equivalence
$(1 - e^{-\lambda z(t)})^\gamma \sim \lambda^\gamma z(t)^\gamma$ as $t \to \infty$. -/
theorem isEquivalent_one_sub_exp_neg_mul_normScale_rpow_gamma {α γ β K lam : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hK : 0 < K) (hlam : 0 < lam) :
    (fun t : ℝ ↦ (1 - Real.exp (-lam * normScale α β K t)) ^ γ) ~[atTop]
      (fun t : ℝ ↦ lam ^ γ * (normScale α β K t) ^ γ) :=
  isEquivalent_one_sub_exp_neg_mul_normScale_rpow hα hβ hK hlam γ

/-- Branching-exponent small-argument equivalence
$(1 - e^{-\lambda z(t)})^\beta \sim \lambda^\beta z(t)^\beta$ as $t \to \infty$. -/
theorem isEquivalent_one_sub_exp_neg_mul_normScale_rpow_beta {α β K lam : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hK : 0 < K) (hlam : 0 < lam) :
    (fun t : ℝ ↦ (1 - Real.exp (-lam * normScale α β K t)) ^ β) ~[atTop]
      (fun t : ℝ ↦ lam ^ β * (normScale α β K t) ^ β) :=
  isEquivalent_one_sub_exp_neg_mul_normScale_rpow hα hβ hK hlam β

end Normalization

/-! ### 3. Theorem 2 — Five asymptotic regimes -/

section Theorem2

private theorem tendsto_t_div_A_mul_one_sub_exp_rpow {α β K lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hK : 0 < K) (hlam : 0 < lam) :
    Tendsto (fun t : ℝ ↦ t * (1 - Real.exp (-lam * normScale α β K t)) ^ α / branchingScale β K)
      atTop (𝓝 (lam ^ α)) := by
  have heq : (fun t : ℝ ↦
      t * (1 - Real.exp (-lam * normScale α β K t)) ^ α / branchingScale β K) =ᶠ[atTop]
      (fun t : ℝ ↦
        ((1 - Real.exp (-lam * normScale α β K t)) / (lam * normScale α β K t)) ^ α * lam ^ α) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hz : 0 < normScale α β K t := normScale_pos hβ hK ht
    have h1s := one_sub_exp_neg_mul_normScale_pos (α := α) hβ hK hlam ht
    rw [mul_div_right_comm, t_div_branchingScale_eq_normScale_rpow_neg hα.ne' hβ hK ht,
      Real.rpow_neg hz.le, Real.div_rpow h1s.le (mul_pos hlam hz).le, Real.mul_rpow hlam.le hz.le]
    have hlamα : lam ^ α ≠ 0 := (Real.rpow_pos_of_pos hlam α).ne'
    have hzα : (normScale α β K t) ^ α ≠ 0 := (Real.rpow_pos_of_pos hz α).ne'
    field_simp [hlamα, hzα]
  refine Tendsto.congr' heq.symm ?_
  simpa using (tendsto_one_sub_exp_div_rpow hα hβ hK hlam α).mul_const (lam ^ α)

private theorem tendsto_branchingAux_normScale_beta {β K lam : ℝ} (hβ : 0 < β) (hK : 0 < K)
    (hlam : 0 < lam) :
    Tendsto (fun t : ℝ ↦ branchingAux β K t (Real.exp (-lam * normScale β β K t)))
      atTop (𝓝 (1 + lam ^ β)) := by
  simp_rw [branchingAux_def]
  exact tendsto_const_nhds.add (tendsto_t_div_A_mul_one_sub_exp_rpow hβ hβ hK hlam)

private theorem tendsto_sample_of_tendsto_pgf {θ γ β K α L : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) {lam : ℝ} (hlam : 0 < lam)
    (h : Tendsto (fun t : ℝ ↦ transformedPGF θ γ β K t (Real.exp (-lam * normScale α β K t)))
      atTop (𝓝 L)) :
    Tendsto (fun t : ℝ≥0 ↦
        ∫ ω, Real.exp (-lam * normalizedBranchingImmProcess α β K hβ0 hβ1 hK t ω)
          ∂modelMeasure θ γ hθ hγ0 hγ1) atTop (𝓝 L) := by
  simp_rw [integral_exp_neg_mul_normalizedBranchingImmProcess hθ hγ0 hγ1 hβ0 hβ1 hK _ hlam.le]
  exact h.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)

/-- **Theorem 2, Regime (1)** (generating-function form): for $0 < \gamma = \beta$,
$z(t) = (A / t)^{1 / \beta}$, and $\lambda > 0$,
$\lim_{t \to \infty} \Phi(t, e^{-\lambda z(t)}) =
\left(\frac{1}{1 + \lambda^\beta}\right)^{\theta A}$. -/
theorem tendsto_laplace_regime1 {θ β K lam : ℝ} (hβ : 0 < β) (hK : 0 < K) (hlam : 0 < lam) :
    Tendsto (fun t : ℝ ↦ transformedPGF θ β β K t (Real.exp (-lam * normScale β β K t)))
      atTop (𝓝 ((1 / (1 + lam ^ β)) ^ (θ * branchingScale β K))) := by
  have heq : (fun t : ℝ ↦ transformedPGF θ β β K t (Real.exp (-lam * normScale β β K t))) =ᶠ[atTop]
      (fun t : ℝ ↦
        (1 / branchingAux β K t (Real.exp (-lam * normScale β β K t))) ^
          (θ * branchingScale β K)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [transformedPGF_self_eq hβ hK ht.le (exp_neg_mul_normScale_lt_one (α := β) hβ hK hlam ht).le,
      branchingAux_def]
  refine Tendsto.congr' heq.symm ?_
  have hinv : Tendsto (fun t : ℝ ↦ 1 / branchingAux β K t (Real.exp (-lam * normScale β β K t)))
      atTop (𝓝 (1 / (1 + lam ^ β))) :=
    tendsto_const_nhds.div (tendsto_branchingAux_normScale_beta hβ hK hlam) (by positivity)
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (θ * branchingScale β K)) (1 / (1 + lam ^ β)) :=
    Real.continuousAt_rpow_const _ _ (Or.inl (by positivity))
  exact hcont.tendsto.comp hinv

/-- **Theorem 2, Regime (1)** (sample-space Laplace transform): for $0 < \gamma = \beta \le 1$,
$Z(t) = Y(t) (A / t)^{1 / \beta}$, and $\lambda > 0$,
$\lim_{t \to \infty} \mathbb{E}[\exp(-\lambda Z(t))] =
\left(\frac{1}{1 + \lambda^\beta}\right)^{\theta A}$. -/
theorem tendsto_integral_normalizedBranchingImmProcess_regime1 {θ β K lam : ℝ} (hθ : 0 < θ)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (hlam : 0 < lam) :
    Tendsto (fun t : ℝ≥0 ↦
        ∫ ω, Real.exp (-lam * normalizedBranchingImmProcess β β K hβ0 hβ1 hK t ω)
          ∂modelMeasure θ β hθ hβ0 hβ1)
      atTop (𝓝 ((1 / (1 + lam ^ β)) ^ (θ * branchingScale β K))) :=
  tendsto_sample_of_tendsto_pgf hθ hβ0 hβ1 hβ0 hβ1 hK hlam (tendsto_laplace_regime1 hβ0 hK hlam)

private theorem eventuallyEq_transformedPGF_normScale_of_ne {θ γ β K α lam : ℝ} (hγ : 0 < γ)
    (hβ : 0 < β) (hβγ : β ≠ γ) (hK : 0 < K) (hlam : 0 < lam) :
    (fun t : ℝ ↦ transformedPGF θ γ β K t (Real.exp (-lam * normScale α β K t))) =ᶠ[atTop]
      (fun t : ℝ ↦
        Real.exp ((-θ * branchingScale β K *
          (1 - Real.exp (-lam * normScale α β K t)) ^ (γ - β)) *
          ((branchingAux β K t (Real.exp (-lam * normScale α β K t)) ^
            (1 - rateRatio γ β) - 1) / (1 - rateRatio γ β)))) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hs := exp_neg_mul_normScale_lt_one (α := α) hβ hK hlam ht
  rw [transformedPGF_eq_of_ne hγ hβ hβγ hK ht.le hs, Real.rpow_sub (sub_pos.mpr hs)]
  congr 1; ring

private theorem eventuallyEq_t_div_A_mul_one_sub_exp_rpow_beta_of_gamma {γ β K lam : ℝ}
    (hγ : 0 < γ) (hβ : 0 < β) (hK : 0 < K) (hlam : 0 < lam) :
    (fun t : ℝ ↦ t * (1 - Real.exp (-lam * normScale γ β K t)) ^ β / branchingScale β K) =ᶠ[atTop]
      (fun t : ℝ ↦
        (((1 - Real.exp (-lam * normScale γ β K t)) / (lam * normScale γ β K t)) ^ β * lam ^ β) *
          (normScale γ β K t) ^ (β - γ)) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hz : 0 < normScale γ β K t := normScale_pos hβ hK ht
  have h1s := one_sub_exp_neg_mul_normScale_pos (α := γ) hβ hK hlam ht
  rw [mul_div_right_comm, t_div_branchingScale_eq_normScale_rpow_neg hγ.ne' hβ hK ht,
    Real.div_rpow h1s.le (mul_pos hlam hz).le, Real.mul_rpow hlam.le hz.le]
  have hlamβ : lam ^ β ≠ 0 := (Real.rpow_pos_of_pos hlam β).ne'
  have hzβ : (normScale γ β K t) ^ β ≠ 0 := (Real.rpow_pos_of_pos hz β).ne'
  have hz_split : (normScale γ β K t) ^ (-γ) * (normScale γ β K t) ^ β =
      (normScale γ β K t) ^ (β - γ) := by rw [← Real.rpow_add hz]; congr 1; ring
  calc
    (normScale γ β K t) ^ (-γ) * (1 - Real.exp (-lam * normScale γ β K t)) ^ β =
        ((1 - Real.exp (-lam * normScale γ β K t)) ^ β / (lam ^ β * (normScale γ β K t) ^ β)) *
          lam ^ β * ((normScale γ β K t) ^ (-γ) * (normScale γ β K t) ^ β) := by
      field_simp [hlamβ, hzβ]
    _ = ((1 - Real.exp (-lam * normScale γ β K t)) ^ β / (lam ^ β * (normScale γ β K t) ^ β)) *
          lam ^ β * (normScale γ β K t) ^ (β - γ) := by rw [hz_split]

private theorem tendsto_t_div_A_mul_one_sub_exp_rpow_beta_of_gamma_scale {γ β K lam : ℝ}
    (hγ : 0 < γ) (hγβ : γ < β) (hK : 0 < K) (hlam : 0 < lam) :
    Tendsto (fun t : ℝ ↦ t * (1 - Real.exp (-lam * normScale γ β K t)) ^ β / branchingScale β K)
      atTop (𝓝[≠] 0) := by
  have hβ : 0 < β := hγ.trans hγβ
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · refine Tendsto.congr'
      (eventuallyEq_t_div_A_mul_one_sub_exp_rpow_beta_of_gamma hγ hβ hK hlam).symm ?_
    have h1 : Tendsto (fun t : ℝ ↦
        ((1 - Real.exp (-lam * normScale γ β K t)) / (lam * normScale γ β K t)) ^ β * lam ^ β)
        atTop (𝓝 (lam ^ β)) := by
      simpa using (tendsto_one_sub_exp_div_rpow hγ hβ hK hlam β).mul_const (lam ^ β)
    simpa using h1.mul (tendsto_normScale_rpow_of_pos hγ (sub_pos.mpr hγβ))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h1s := one_sub_exp_neg_mul_normScale_pos (α := γ) hβ hK hlam ht
    exact (div_pos (mul_pos ht (Real.rpow_pos_of_pos h1s β)) (branchingScale_pos hβ hK)).ne'

private theorem tendsto_one_add_rpow_sub_one_div_nhdsNE_zero (a : ℝ) :
    Tendsto (fun x : ℝ ↦ ((1 + x) ^ a - 1) / x) (𝓝[≠] 0) (𝓝 a) := by
  have hd : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := a) (Or.inl (by norm_num))
  have hslope : Tendsto (fun x : ℝ ↦ x⁻¹ • ((1 + x) ^ a - (1 + (0 : ℝ)) ^ a)) (𝓝[≠] 0) (𝓝 a) := by
    simpa [zero_add] using hd.tendsto_slope_zero
  refine hslope.congr fun x ↦ ?_
  rw [smul_eq_mul, add_zero, Real.one_rpow, div_eq_inv_mul]

/-- **Theorem 2, Regime (2)** (generating-function form): for $0 < \gamma < \beta$,
$z(t) = (A / t)^{1 / \gamma}$, and $\lambda > 0$,
$\lim_{t \to \infty} \Phi(t, e^{-\lambda z(t)}) = \exp(-\theta A \lambda^\gamma)$. -/
theorem tendsto_laplace_regime2 {θ γ β K lam : ℝ} (hγ : 0 < γ) (hγβ : γ < β) (hK : 0 < K)
    (hlam : 0 < lam) :
    Tendsto (fun t : ℝ ↦ transformedPGF θ γ β K t (Real.exp (-lam * normScale γ β K t)))
      atTop (𝓝 (Real.exp (-θ * branchingScale β K * lam ^ γ))) := by
  have hβ : 0 < β := hγ.trans hγβ
  have h1δ : 1 - rateRatio γ β ≠ 0 := one_sub_rateRatio_ne_zero hβ hγβ.ne'
  have heq : (fun t : ℝ ↦ transformedPGF θ γ β K t (Real.exp (-lam * normScale γ β K t))) =ᶠ[atTop]
      (fun t : ℝ ↦
        Real.exp ((-θ * branchingScale β K *
          (t * (1 - Real.exp (-lam * normScale γ β K t)) ^ γ / branchingScale β K)) *
          ((((1 + t * (1 - Real.exp (-lam * normScale γ β K t)) ^ β /
            branchingScale β K) ^ (1 - rateRatio γ β) - 1) /
            (t * (1 - Real.exp (-lam * normScale γ β K t)) ^ β / branchingScale β K)) /
            (1 - rateRatio γ β)))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hs := exp_neg_mul_normScale_lt_one (α := γ) hβ hK hlam ht
    have h1sβ : (1 - Real.exp (-lam * normScale γ β K t)) ^ β ≠ 0 :=
      (Real.rpow_pos_of_pos (sub_pos.mpr hs) β).ne'
    have hA : branchingScale β K ≠ 0 := branchingScale_ne_zero hβ hK
    rw [transformedPGF_eq_of_ne hγ hβ hγβ.ne' hK ht.le hs, branchingAux_def]
    congr 1; field_simp [hA, h1sβ, ht.ne', h1δ]
  refine Tendsto.congr' heq.symm ?_
  have h1 : Tendsto (fun t : ℝ ↦
      -θ * branchingScale β K *
        (t * (1 - Real.exp (-lam * normScale γ β K t)) ^ γ / branchingScale β K))
      atTop (𝓝 (-θ * branchingScale β K * lam ^ γ)) :=
    (tendsto_t_div_A_mul_one_sub_exp_rpow hγ hβ hK hlam).const_mul (-θ * branchingScale β K)
  have h2 : Tendsto (fun t : ℝ ↦
      (((1 + t * (1 - Real.exp (-lam * normScale γ β K t)) ^ β /
        branchingScale β K) ^ (1 - rateRatio γ β) - 1) /
        (t * (1 - Real.exp (-lam * normScale γ β K t)) ^ β / branchingScale β K)) /
        (1 - rateRatio γ β)) atTop (𝓝 1) := by
    have hq := (tendsto_one_add_rpow_sub_one_div_nhdsNE_zero (1 - rateRatio γ β)).comp
      (tendsto_t_div_A_mul_one_sub_exp_rpow_beta_of_gamma_scale hγ hγβ hK hlam)
    simpa [Function.comp_def, div_self h1δ] using hq.div_const (1 - rateRatio γ β)
  have hexp : Tendsto (fun t : ℝ ↦
      (-θ * branchingScale β K *
        (t * (1 - Real.exp (-lam * normScale γ β K t)) ^ γ / branchingScale β K)) *
        ((((1 + t * (1 - Real.exp (-lam * normScale γ β K t)) ^ β /
          branchingScale β K) ^ (1 - rateRatio γ β) - 1) /
          (t * (1 - Real.exp (-lam * normScale γ β K t)) ^ β / branchingScale β K)) /
          (1 - rateRatio γ β))) atTop (𝓝 (-θ * branchingScale β K * lam ^ γ)) := by
    simpa using h1.mul h2
  exact Real.continuous_exp.continuousAt.tendsto.comp hexp

/-- **Theorem 2, Regime (2)** (sample-space Laplace transform): for $0 < \gamma < \beta \le 1$,
$Z(t) = Y(t) (A / t)^{1 / \gamma}$, and $\lambda > 0$,
$\lim_{t \to \infty} \mathbb{E}[\exp(-\lambda Z(t))] = \exp(-\theta A \lambda^\gamma)$. -/
theorem tendsto_integral_normalizedBranchingImmProcess_regime2 {θ γ β K lam : ℝ} (hθ : 0 < θ)
    (hγ0 : 0 < γ) (hγβ : γ < β) (hβ1 : β ≤ 1) (hK : 0 < K) (hlam : 0 < lam) :
    Tendsto (fun t : ℝ≥0 ↦
        ∫ ω, Real.exp (-lam * normalizedBranchingImmProcess γ β K (hγ0.trans hγβ) hβ1 hK t ω)
          ∂modelMeasure θ γ hθ hγ0 (hγβ.le.trans hβ1))
      atTop (𝓝 (Real.exp (-θ * branchingScale β K * lam ^ γ))) :=
  tendsto_sample_of_tendsto_pgf hθ hγ0 (hγβ.le.trans hβ1) (hγ0.trans hγβ) hβ1 hK hlam
    (tendsto_laplace_regime2 hγ0 hγβ hK hlam)

private theorem tendsto_one_sub_exp_neg_mul_normScale_rpow_of_neg {α β K lam p : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hK : 0 < K) (hlam : 0 < lam) (hp : p < 0) :
    Tendsto (fun t : ℝ ↦ (1 - Real.exp (-lam * normScale α β K t)) ^ p) atTop atTop := by
  rw [(isEquivalent_one_sub_exp_neg_mul_normScale_rpow hα hβ hK hlam p).tendsto_atTop_iff]
  have hpos_rpow : Tendsto (fun t : ℝ ↦ (normScale α β K t) ^ (-p)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_normScale_rpow_of_pos hα (neg_pos.mpr hp),
      by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
         exact Real.rpow_pos_of_pos (normScale_pos hβ hK ht) (-p)⟩
  have hinv : Tendsto (fun t : ℝ ↦ (normScale α β K t) ^ p) atTop atTop := by
    have heq : (fun t : ℝ ↦ (normScale α β K t) ^ p) =ᶠ[atTop]
        (fun t : ℝ ↦ ((normScale α β K t) ^ (-p))⁻¹) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [← Real.rpow_neg (normScale_pos hβ hK ht).le, neg_neg]
    exact Tendsto.congr' heq.symm (tendsto_inv_nhdsGT_zero.comp hpos_rpow)
  exact Tendsto.const_mul_atTop (Real.rpow_pos_of_pos hlam p) hinv

/-- **Theorem 2, Regime (3)** (generating-function form): for $0 < \gamma < \beta$,
$z(t) = (A / t)^{1 / \beta}$, and $\lambda > 0$,
$\lim_{t \to \infty} \Phi(t, e^{-\lambda z(t)}) = 0$. -/
theorem tendsto_laplace_regime3 {θ γ β K lam : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) (hγβ : γ < β)
    (hK : 0 < K) (hlam : 0 < lam) :
    Tendsto (fun t : ℝ ↦ transformedPGF θ γ β K t (Real.exp (-lam * normScale β β K t)))
      atTop (𝓝 0) := by
  have hβ : 0 < β := hγ.trans hγβ
  have hδ1 : 0 < 1 - rateRatio γ β := sub_pos.mpr ((rateRatio_lt_one_iff hβ).mpr hγβ)
  refine Tendsto.congr'
    (eventuallyEq_transformedPGF_normScale_of_ne (α := β) hγ hβ hγβ.ne' hK hlam).symm ?_
  let c : ℝ :=
    θ * branchingScale β K * (((1 + lam ^ β) ^ (1 - rateRatio γ β) - 1) / (1 - rateRatio γ β))
  have hc : 0 < c := by
    have h1lt : 1 < (1 + lam ^ β) ^ (1 - rateRatio γ β) :=
      Real.one_lt_rpow (by linarith [Real.rpow_pos_of_pos hlam β]) hδ1
    exact mul_pos (mul_pos hθ (branchingScale_pos hβ hK)) (div_pos (sub_pos.mpr h1lt) hδ1)
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (1 - rateRatio γ β)) (1 + lam ^ β) :=
    Real.continuousAt_rpow_const _ _ (Or.inl (by positivity))
  have hcoeff : Tendsto (fun t : ℝ ↦
      θ * branchingScale β K *
        ((branchingAux β K t (Real.exp (-lam * normScale β β K t)) ^ (1 - rateRatio γ β) - 1) /
          (1 - rateRatio γ β))) atTop (𝓝 c) :=
    (((hcont.tendsto.comp (tendsto_branchingAux_normScale_beta hβ hK hlam)).sub_const 1).div_const
      (1 - rateRatio γ β)).const_mul (θ * branchingScale β K)
  have hblow : Tendsto (fun t : ℝ ↦
      (θ * branchingScale β K *
        ((branchingAux β K t (Real.exp (-lam * normScale β β K t)) ^ (1 - rateRatio γ β) - 1) /
          (1 - rateRatio γ β))) *
        (1 - Real.exp (-lam * normScale β β K t)) ^ (γ - β)) atTop atTop :=
    hcoeff.pos_mul_atTop hc
      (tendsto_one_sub_exp_neg_mul_normScale_rpow_of_neg hβ hβ hK hlam (sub_neg.mpr hγβ))
  have heq_neg : (fun t : ℝ ↦
      Real.exp ((-θ * branchingScale β K *
        (1 - Real.exp (-lam * normScale β β K t)) ^ (γ - β)) *
        ((branchingAux β K t (Real.exp (-lam * normScale β β K t)) ^ (1 - rateRatio γ β) - 1) /
          (1 - rateRatio γ β)))) =
      (fun t : ℝ ↦
        Real.exp (-((θ * branchingScale β K *
          ((branchingAux β K t (Real.exp (-lam * normScale β β K t)) ^ (1 - rateRatio γ β) - 1) /
            (1 - rateRatio γ β))) *
          (1 - Real.exp (-lam * normScale β β K t)) ^ (γ - β)))) := funext fun t ↦ by
    congr 1; ring
  rw [heq_neg]; exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hblow)

/-- **Theorem 2, Regime (3)** (sample-space Laplace transform): for $0 < \gamma < \beta \le 1$,
$Z(t) = Y(t) (A / t)^{1 / \beta}$, and $\lambda > 0$,
$\lim_{t \to \infty} \mathbb{E}[\exp(-\lambda Z(t))] = 0$. -/
theorem tendsto_integral_normalizedBranchingImmProcess_regime3 {θ γ β K lam : ℝ} (hθ : 0 < θ)
    (hγ0 : 0 < γ) (hγβ : γ < β) (hβ1 : β ≤ 1) (hK : 0 < K) (hlam : 0 < lam) :
    Tendsto (fun t : ℝ≥0 ↦
        ∫ ω, Real.exp (-lam * normalizedBranchingImmProcess β β K (hγ0.trans hγβ) hβ1 hK t ω)
          ∂modelMeasure θ γ hθ hγ0 (hγβ.le.trans hβ1)) atTop (𝓝 0) :=
  tendsto_sample_of_tendsto_pgf hθ hγ0 (hγβ.le.trans hβ1) (hγ0.trans hγβ) hβ1 hK hlam
    (tendsto_laplace_regime3 hθ hγ0 hγβ hK hlam)

private theorem tendsto_exp_scale_mul_rpow_sub_mul {θ γ β K α L : ℝ} {g : ℝ → ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hβγ : β < γ) (hK : 0 < K) {lam : ℝ} (hlam : 0 < lam)
    (hg : Tendsto g atTop (𝓝 L)) :
    Tendsto (fun t : ℝ ↦
        Real.exp ((-θ * branchingScale β K / (1 - rateRatio γ β)) *
          ((1 - Real.exp (-lam * normScale α β K t)) ^ (γ - β) * g t))) atTop (𝓝 1) := by
  have heq := isEquivalent_one_sub_exp_neg_mul_normScale_rpow hα hβ hK hlam (γ - β)
  have h0 : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-lam * normScale α β K t)) ^ (γ - β))
      atTop (𝓝 0) :=
    heq.tendsto_nhds_iff.mpr (by
      simpa using (tendsto_normScale_rpow_of_pos hα (sub_pos.mpr hβγ)).const_mul (lam ^ (γ - β)))
  have hexp : Tendsto (fun t : ℝ ↦
      (-θ * branchingScale β K / (1 - rateRatio γ β)) *
        ((1 - Real.exp (-lam * normScale α β K t)) ^ (γ - β) * g t)) atTop (𝓝 0) := by
    simpa using (h0.mul hg).const_mul (-θ * branchingScale β K / (1 - rateRatio γ β))
  have hcomp : Tendsto (fun t : ℝ ↦
      Real.exp ((-θ * branchingScale β K / (1 - rateRatio γ β)) *
        ((1 - Real.exp (-lam * normScale α β K t)) ^ (γ - β) * g t)))
      atTop (𝓝 (Real.exp 0)) := Real.continuous_exp.continuousAt.tendsto.comp hexp
  rwa [Real.exp_zero] at hcomp

/-- **Theorem 2, Regime (4)** (generating-function form): for $0 < \beta < \gamma$,
$z(t) = (A / t)^{1 / \beta}$, and $\lambda > 0$,
$\lim_{t \to \infty} \Phi(t, e^{-\lambda z(t)}) = 1$. -/
theorem tendsto_laplace_regime4 {θ γ β K lam : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hK : 0 < K)
    (hlam : 0 < lam) :
    Tendsto (fun t : ℝ ↦ transformedPGF θ γ β K t (Real.exp (-lam * normScale β β K t)))
      atTop (𝓝 1) := by
  have hγ : 0 < γ := hβ.trans hβγ
  refine Tendsto.congr'
    (eventuallyEq_transformedPGF_normScale_of_ne (α := β) hγ hβ hβγ.ne hK hlam).symm ?_
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (1 - rateRatio γ β)) (1 + lam ^ β) :=
    Real.continuousAt_rpow_const _ _ (Or.inl (by positivity))
  have hB : Tendsto (fun t : ℝ ↦
      branchingAux β K t (Real.exp (-lam * normScale β β K t)) ^ (1 - rateRatio γ β) - 1)
      atTop (𝓝 ((1 + lam ^ β) ^ (1 - rateRatio γ β) - 1)) :=
    (hcont.tendsto.comp (tendsto_branchingAux_normScale_beta hβ hK hlam)).sub_const 1
  have heq_mul : (fun t : ℝ ↦
      Real.exp ((-θ * branchingScale β K *
        (1 - Real.exp (-lam * normScale β β K t)) ^ (γ - β)) *
        ((branchingAux β K t (Real.exp (-lam * normScale β β K t)) ^ (1 - rateRatio γ β) - 1) /
          (1 - rateRatio γ β)))) =
      (fun t : ℝ ↦
        Real.exp ((-θ * branchingScale β K / (1 - rateRatio γ β)) *
          ((1 - Real.exp (-lam * normScale β β K t)) ^ (γ - β) *
            (branchingAux β K t (Real.exp (-lam * normScale β β K t)) ^
              (1 - rateRatio γ β) - 1)))) := funext fun t ↦ by congr 1; ring
  rw [heq_mul]; exact tendsto_exp_scale_mul_rpow_sub_mul hβ hβ hβγ hK hlam hB

/-- **Theorem 2, Regime (4)** (sample-space Laplace transform): for $0 < \beta < \gamma \le 1$,
$Z(t) = Y(t) (A / t)^{1 / \beta}$, and $\lambda > 0$,
$\lim_{t \to \infty} \mathbb{E}[\exp(-\lambda Z(t))] = 1$. -/
theorem tendsto_integral_normalizedBranchingImmProcess_regime4 {θ γ β K lam : ℝ} (hθ : 0 < θ)
    (hβ0 : 0 < β) (hβγ : β < γ) (hγ1 : γ ≤ 1) (hK : 0 < K) (hlam : 0 < lam) :
    Tendsto (fun t : ℝ≥0 ↦
        ∫ ω, Real.exp (-lam * normalizedBranchingImmProcess β β K hβ0 (hβγ.le.trans hγ1) hK t ω)
          ∂modelMeasure θ γ hθ (hβ0.trans hβγ) hγ1) atTop (𝓝 1) :=
  tendsto_sample_of_tendsto_pgf hθ (hβ0.trans hβγ) hγ1 hβ0 (hβγ.le.trans hγ1) hK hlam
    (tendsto_laplace_regime4 hβ0 hβγ hK hlam)

/-- **Theorem 2, Regime (5)** (generating-function form): for $0 < \beta < \gamma$,
$z(t) = (A / t)^{1 / \gamma}$, and $\lambda > 0$,
$\lim_{t \to \infty} \Phi(t, e^{-\lambda z(t)}) = 1$. -/
theorem tendsto_laplace_regime5 {θ γ β K lam : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hK : 0 < K)
    (hlam : 0 < lam) :
    Tendsto (fun t : ℝ ↦ transformedPGF θ γ β K t (Real.exp (-lam * normScale γ β K t)))
      atTop (𝓝 1) := by
  have hγ : 0 < γ := hβ.trans hβγ
  have hδ1 : 1 < rateRatio γ β := (one_lt_rateRatio_iff hβ).mpr hβγ
  have heq : (fun t : ℝ ↦ transformedPGF θ γ β K t (Real.exp (-lam * normScale γ β K t))) =ᶠ[atTop]
      (fun t : ℝ ↦
        Real.exp ((-θ * branchingScale β K / (1 - rateRatio γ β)) *
          ((1 - Real.exp (-lam * normScale γ β K t)) ^ (γ - β) *
            ((branchingAux β K t (Real.exp (-lam * normScale γ β K t)) ^
              (rateRatio γ β - 1))⁻¹ - 1)))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hs := exp_neg_mul_normScale_lt_one (α := γ) hβ hK hlam ht
    have hB := branchingAux_pos hβ hK ht.le hs.le
    rw [transformedPGF_eq_of_ne hγ hβ hβγ.ne hK ht.le hs, Real.rpow_sub (sub_pos.mpr hs),
      show 1 - rateRatio γ β = -(rateRatio γ β - 1) by ring, Real.rpow_neg hB.le]
    congr 1; ring
  refine Tendsto.congr' heq.symm ?_
  have hB_atTop : Tendsto (fun t : ℝ ↦ branchingAux β K t (Real.exp (-lam * normScale γ β K t)))
      atTop atTop := by
    have heq_B : (fun t : ℝ ↦ branchingAux β K t (Real.exp (-lam * normScale γ β K t))) =ᶠ[atTop]
        (fun t : ℝ ↦
          1 + (((1 - Real.exp (-lam * normScale γ β K t)) / (lam * normScale γ β K t)) ^ β *
            lam ^ β) * (normScale γ β K t) ^ (β - γ)) := by
      filter_upwards [eventuallyEq_t_div_A_mul_one_sub_exp_rpow_beta_of_gamma hγ hβ hK hlam] with
        t ht_eq
      rw [branchingAux_def, ht_eq]
    refine Tendsto.congr' heq_B.symm ?_
    have h1 : Tendsto (fun t : ℝ ↦
        ((1 - Real.exp (-lam * normScale γ β K t)) / (lam * normScale γ β K t)) ^ β * lam ^ β)
        atTop (𝓝 (lam ^ β)) := by
      simpa using (tendsto_one_sub_exp_div_rpow hγ hβ hK hlam β).mul_const (lam ^ β)
    have hpos_rpow : Tendsto (fun t : ℝ ↦ (normScale γ β K t) ^ (γ - β)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_normScale_rpow_of_pos hγ (sub_pos.mpr hβγ),
        by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
           exact Real.rpow_pos_of_pos (normScale_pos hβ hK ht) (γ - β)⟩
    have hneg_rpow : Tendsto (fun t : ℝ ↦ (normScale γ β K t) ^ (β - γ)) atTop atTop := by
      have heq_z : (fun t : ℝ ↦ (normScale γ β K t) ^ (β - γ)) =ᶠ[atTop]
          (fun t : ℝ ↦ ((normScale γ β K t) ^ (γ - β))⁻¹) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [← Real.rpow_neg (normScale_pos hβ hK ht).le]; congr 1; ring
      exact Tendsto.congr' heq_z.symm (tendsto_inv_nhdsGT_zero.comp hpos_rpow)
    exact tendsto_const_nhds.add_atTop (h1.pos_mul_atTop (Real.rpow_pos_of_pos hlam β) hneg_rpow)
  have hB_pow : Tendsto (fun t : ℝ ↦
      branchingAux β K t (Real.exp (-lam * normScale γ β K t)) ^ (rateRatio γ β - 1))
      atTop atTop := (tendsto_rpow_atTop (sub_pos.mpr hδ1)).comp hB_atTop
  have hB_inv : Tendsto (fun t : ℝ ↦
      (branchingAux β K t (Real.exp (-lam * normScale γ β K t)) ^
        (rateRatio γ β - 1))⁻¹ - 1) atTop (𝓝 (-1)) := by
    simpa using (tendsto_inv_atTop_zero.comp hB_pow).sub_const 1
  exact tendsto_exp_scale_mul_rpow_sub_mul hγ hβ hβγ hK hlam hB_inv

/-- **Theorem 2, Regime (5)** (sample-space Laplace transform): for $0 < \beta < \gamma \le 1$,
$Z(t) = Y(t) (A / t)^{1 / \gamma}$, and $\lambda > 0$,
$\lim_{t \to \infty} \mathbb{E}[\exp(-\lambda Z(t))] = 1$. -/
theorem tendsto_integral_normalizedBranchingImmProcess_regime5 {θ γ β K lam : ℝ} (hθ : 0 < θ)
    (hβ0 : 0 < β) (hβγ : β < γ) (hγ1 : γ ≤ 1) (hK : 0 < K) (hlam : 0 < lam) :
    Tendsto (fun t : ℝ≥0 ↦
        ∫ ω, Real.exp (-lam * normalizedBranchingImmProcess γ β K hβ0 (hβγ.le.trans hγ1) hK t ω)
          ∂modelMeasure θ γ hθ (hβ0.trans hβγ) hγ1) atTop (𝓝 1) :=
  tendsto_sample_of_tendsto_pgf hθ (hβ0.trans hβγ) hγ1 hβ0 (hβγ.le.trans hγ1) hK hlam
    (tendsto_laplace_regime5 hβ0 hβγ hK hlam)

/-- **Theorem 2** (Slavtchova-Bojkova & Mayster, Section 3): complete five-regime asymptotic
characterization of the normalized branching-immigration process $Z(t) = Y(t) z(t)$ for
$\theta > 0$, $0 < \gamma \le 1$, $0 < \beta \le 1$, $K > 0$, and $\lambda > 0$. -/
theorem theorem2_asymptotics {θ γ β K lam : ℝ} (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hK : 0 < K) (hlam : 0 < lam) :
    (γ = β →
      Tendsto (fun t : ℝ ↦ transformedPGF θ β β K t (Real.exp (-lam * normScale β β K t)))
        atTop (𝓝 ((1 / (1 + lam ^ β)) ^ (θ * branchingScale β K))) ∧
      Tendsto (fun t : ℝ≥0 ↦
          ∫ ω, Real.exp (-lam * normalizedBranchingImmProcess β β K hβ0 hβ1 hK t ω)
            ∂modelMeasure θ β hθ hβ0 hβ1)
        atTop (𝓝 ((1 / (1 + lam ^ β)) ^ (θ * branchingScale β K)))) ∧
    (γ < β →
      Tendsto (fun t : ℝ ↦ transformedPGF θ γ β K t (Real.exp (-lam * normScale γ β K t)))
        atTop (𝓝 (Real.exp (-θ * branchingScale β K * lam ^ γ))) ∧
      Tendsto (fun t : ℝ≥0 ↦
          ∫ ω, Real.exp (-lam * normalizedBranchingImmProcess γ β K hβ0 hβ1 hK t ω)
            ∂modelMeasure θ γ hθ hγ0 hγ1)
        atTop (𝓝 (Real.exp (-θ * branchingScale β K * lam ^ γ)))) ∧
    (γ < β →
      Tendsto (fun t : ℝ ↦ transformedPGF θ γ β K t (Real.exp (-lam * normScale β β K t)))
        atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ≥0 ↦
          ∫ ω, Real.exp (-lam * normalizedBranchingImmProcess β β K hβ0 hβ1 hK t ω)
            ∂modelMeasure θ γ hθ hγ0 hγ1) atTop (𝓝 0)) ∧
    (β < γ →
      Tendsto (fun t : ℝ ↦ transformedPGF θ γ β K t (Real.exp (-lam * normScale β β K t)))
        atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ≥0 ↦
          ∫ ω, Real.exp (-lam * normalizedBranchingImmProcess β β K hβ0 hβ1 hK t ω)
            ∂modelMeasure θ γ hθ hγ0 hγ1) atTop (𝓝 1)) ∧
    (β < γ →
      Tendsto (fun t : ℝ ↦ transformedPGF θ γ β K t (Real.exp (-lam * normScale γ β K t)))
        atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ≥0 ↦
          ∫ ω, Real.exp (-lam * normalizedBranchingImmProcess γ β K hβ0 hβ1 hK t ω)
            ∂modelMeasure θ γ hθ hγ0 hγ1) atTop (𝓝 1)) :=
  ⟨fun _ ↦ ⟨tendsto_laplace_regime1 hβ0 hK hlam,
      tendsto_integral_normalizedBranchingImmProcess_regime1 hθ hβ0 hβ1 hK hlam⟩,
   fun hγβ ↦ ⟨tendsto_laplace_regime2 hγ0 hγβ hK hlam,
      tendsto_integral_normalizedBranchingImmProcess_regime2 hθ hγ0 hγβ hβ1 hK hlam⟩,
   fun hγβ ↦ ⟨tendsto_laplace_regime3 hθ hγ0 hγβ hK hlam,
      tendsto_integral_normalizedBranchingImmProcess_regime3 hθ hγ0 hγβ hβ1 hK hlam⟩,
   fun hβγ ↦ ⟨tendsto_laplace_regime4 hβ0 hβγ hK hlam,
      tendsto_integral_normalizedBranchingImmProcess_regime4 hθ hβ0 hβγ hγ1 hK hlam⟩,
   fun hβγ ↦ ⟨tendsto_laplace_regime5 hβ0 hβγ hK hlam,
      tendsto_integral_normalizedBranchingImmProcess_regime5 hθ hβ0 hβγ hγ1 hK hlam⟩⟩

end Theorem2

end Papers.arxiv_2503_23180

end

end
