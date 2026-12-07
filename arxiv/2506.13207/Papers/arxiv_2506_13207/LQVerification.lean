module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyu Li, Chen Fei, Weiyin Fei, "Research on
   Optimal Control Problem Based on Reinforcement Learning under Knightian Uncertainty",
   arXiv:2506.13207v2, https://arxiv.org/abs/2506.13207v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13207.LQClosedLoop

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Verification Theorems for Exploratory and Non-Exploratory LQ Control under Knightian Uncertainty

This module proves the infinite-horizon verification theorems for both the entropy-regularized
exploratory linear-quadratic (LQ) problem and the
non-exploratory LQ problem under Knightian volatility
uncertainty in `arXiv:2506.13207v2`, under standard Lean axioms:

1. **Discounted quadratic Itô verification bridges**:
   `discQuadGen`, `integrable_discQuadGen_timeMeasure`, `integral_discQuadGen_timeMeasure`,
   `integral_running_le_quadValue_of_generator_le`, `quadValue_le_integral_running_of_le_generator`,
   and `integral_running_sub_quadValue_eq`.
2. **Exploratory LQ verification (`Proposition 1`)**:
   `exploratoryLQObjective_le_quadValue`, `exploratoryLQObjective_optimal_eq_quadValue`,
   `proposition1_exploratory_lq_verification`, and `proposition1_exploratory_lq_of_pos_def`.
3. **Non-exploratory LQ verification (`Section V-A`)**:
   `nonExploratoryLQObjective_le_quadValue`, `nonExploratoryLQObjective_optimal_eq_quadValue`,
   `nonExploratory_lq_verification`, and `nonExploratory_lq_of_pos_def`.

## Source correspondence

Formalizes Section IV (Proposition 1 and its proof) and Section V-A
(non-exploratory LQ verification) of `document.tex`
(`arXiv:2506.13207v2`).

## Formalization Notes

* In the proof of Proposition 1 (`document.tex`, lines 627–650), the paper temporarily reverses an
  inequality sign when writing `-ρ v(X_t^θ)` via `d⟨B⟩_t ≤ σHigh ^ 2 dt` because `v'' = k₂ < 0`.
  Evaluating the upper bound directly at the worst-case constant volatility scenario
  `constVolatility σHigh` along a diverging `liminf` sequence `T_n → ∞` gives a direct, sign-clean
  proof without assuming uniform-in-scenario tail decay.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2506_13207

/-! ### 1. Discounted quadratic Itô verification bridges -/

section QuadraticVerificationBridges

private lemma sigmaFinite_nnvolume_lqv : SigmaFinite nnvolume :=
  ⟨⟨⟨fun n : ℕ ↦ Set.Iic (n : ℝ≥0), fun _ ↦ trivial, fun n ↦ by
    have heq : Set.Iic (n : ℝ≥0) = Set.Icc 0 (n : ℝ≥0) := by ext s; simp
    rw [heq]; exact isCompact_Icc.measure_lt_top,
    by ext s; simp [exists_nat_ge]⟩⟩⟩

private lemma ae_pos_fst_nnvolume_prod :
    ∀ᵐ p : ℝ≥0 × SingleWienerSpace ∂(nnvolume.prod stdWienerInfinitePi), (0 : ℝ≥0) < p.1 := by
  have hs : ∀ᵐ s : ℝ≥0 ∂nnvolume, (0 : ℝ≥0) < s := by
    rw [ae_iff]
    have hsub : {s : ℝ≥0 | ¬ (0 : ℝ≥0) < s} = {0} := by ext s; simp
    rw [hsub, nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply,
      Set.image_singleton, NNReal.coe_zero, Real.volume_singleton]
  exact Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hs

private lemma tendsto_exp_neg_mul_integral_linear_zero {ρ : ℝ} (hρ : 0 < ρ)
    {X : ℝ≥0 → SingleWienerSpace → ℝ}
    (hm : ∀ t : ℝ≥0, MemLp (X t) 2 stdWienerInfinitePi)
    {T : ℕ → ℝ≥0} (hT : Tendsto T atTop atTop)
    (hlim : Tendsto (fun n : ℕ ↦ Real.exp (-ρ * (T n : ℝ)) *
      ∫ ω, (X (T n) ω) ^ 2 ∂stdWienerInfinitePi) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ Real.exp (-ρ * (T n : ℝ)) *
      ∫ ω, X (T n) ω ∂stdWienerInfinitePi) atTop (𝓝 0) := by
  have hcoe : Tendsto (fun n : ℕ ↦ (T n : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr hT
  have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (-ρ * (T n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hρ) hcoe)
  have hprod_lim : Tendsto (fun n : ℕ ↦
      Real.sqrt (Real.exp (-ρ * (T n : ℝ))) *
        Real.sqrt (Real.exp (-ρ * (T n : ℝ)) * ∫ ω, (X (T n) ω) ^ 2 ∂stdWienerInfinitePi))
      atTop (𝓝 0) := by
    simpa [Real.sqrt_zero, mul_zero] using
      (Real.continuous_sqrt.tendsto 0 |>.comp hexp_lim).mul
        (Real.continuous_sqrt.tendsto 0 |>.comp hlim)
  refine squeeze_zero_norm' (Filter.Eventually.of_forall fun n ↦ ?_) hprod_lim
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  have hcs := abs_integral_le_sqrt_integral_sq (hm (T n))
  have hsplit : Real.exp (-ρ * (T n : ℝ)) =
      Real.sqrt (Real.exp (-ρ * (T n : ℝ))) * Real.sqrt (Real.exp (-ρ * (T n : ℝ))) :=
    (Real.mul_self_sqrt (Real.exp_pos _).le).symm
  calc Real.exp (-ρ * (T n : ℝ)) * |∫ ω, X (T n) ω ∂stdWienerInfinitePi|
      ≤ Real.exp (-ρ * (T n : ℝ)) *
          Real.sqrt (∫ ω, (X (T n) ω) ^ 2 ∂stdWienerInfinitePi) := by
        exact mul_le_mul_of_nonneg_left hcs (Real.exp_pos _).le
    _ = (Real.sqrt (Real.exp (-ρ * (T n : ℝ))) * Real.sqrt (Real.exp (-ρ * (T n : ℝ)))) *
          Real.sqrt (∫ ω, (X (T n) ω) ^ 2 ∂stdWienerInfinitePi) := by
        rw [← hsplit]
    _ = Real.sqrt (Real.exp (-ρ * (T n : ℝ))) *
          Real.sqrt (Real.exp (-ρ * (T n : ℝ)) * ∫ ω, (X (T n) ω) ^ 2 ∂stdWienerInfinitePi) := by
        rw [mul_assoc, ← Real.sqrt_mul (Real.exp_pos _).le]

private lemma tendsto_exp_neg_mul_integral_quadValue_zero {ρ : ℝ} (hρ : 0 < ρ)
    (k₂ k₁ k₀ : ℝ) {X : ℝ≥0 → SingleWienerSpace → ℝ}
    (hm : ∀ t : ℝ≥0, MemLp (X t) 2 stdWienerInfinitePi)
    {T : ℕ → ℝ≥0} (hT : Tendsto T atTop atTop)
    (hlim : Tendsto (fun n : ℕ ↦ Real.exp (-ρ * (T n : ℝ)) *
      ∫ ω, (X (T n) ω) ^ 2 ∂stdWienerInfinitePi) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, Real.exp (-ρ * (T n : ℝ)) * quadValue k₂ k₁ k₀ (X (T n) ω) ∂stdWienerInfinitePi)
      atTop (𝓝 0) := by
  have hcoe : Tendsto (fun n : ℕ ↦ (T n : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr hT
  have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (-ρ * (T n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hρ) hcoe)
  have hlin_lim := tendsto_exp_neg_mul_integral_linear_zero hρ hm hT hlim
  have heq (n : ℕ) :
      ∫ ω, Real.exp (-ρ * (T n : ℝ)) * quadValue k₂ k₁ k₀ (X (T n) ω) ∂stdWienerInfinitePi =
        ((1 / 2 : ℝ) * k₂) *
            (Real.exp (-ρ * (T n : ℝ)) * ∫ ω, (X (T n) ω) ^ 2 ∂stdWienerInfinitePi) +
          k₁ * (Real.exp (-ρ * (T n : ℝ)) * ∫ ω, X (T n) ω ∂stdWienerInfinitePi) +
          Real.exp (-ρ * (T n : ℝ)) * k₀ := by
    let f2 : SingleWienerSpace → ℝ := fun ω ↦ ((1 / 2 : ℝ) * k₂) *
      (Real.exp (-ρ * (T n : ℝ)) * (X (T n) ω) ^ 2)
    let f1 : SingleWienerSpace → ℝ := fun ω ↦ k₁ * (Real.exp (-ρ * (T n : ℝ)) * X (T n) ω)
    let f0 : SingleWienerSpace → ℝ := fun _ ↦ Real.exp (-ρ * (T n : ℝ)) * k₀
    have h2 : Integrable f2 stdWienerInfinitePi :=
      (((hm (T n)).integrable_sq.const_mul _).const_mul _)
    have h1 : Integrable f1 stdWienerInfinitePi :=
      ((((hm (T n)).integrable one_le_two).const_mul _).const_mul _)
    have h0 : Integrable f0 stdWienerInfinitePi := integrable_const _
    have heq' : ∫ ω, Real.exp (-ρ * (T n : ℝ)) * quadValue k₂ k₁ k₀ (X (T n) ω)
        ∂stdWienerInfinitePi = ∫ ω, (f2 ω + f1 ω + f0 ω) ∂stdWienerInfinitePi := by
      congr 1 with ω; dsimp only [f2, f1, f0]; rw [quadValue_def]; ring
    have hsum1 : ∫ ω, (f2 ω + f1 ω + f0 ω) ∂stdWienerInfinitePi =
        (∫ ω, (f2 ω + f1 ω) ∂stdWienerInfinitePi) + ∫ ω, f0 ω ∂stdWienerInfinitePi :=
      integral_add (h2.add h1) h0
    have hsum2 : ∫ ω, (f2 ω + f1 ω) ∂stdWienerInfinitePi =
        (∫ ω, f2 ω ∂stdWienerInfinitePi) + ∫ ω, f1 ω ∂stdWienerInfinitePi :=
      integral_add h2 h1
    rw [heq', hsum1, hsum2]
    simp only [f2, f1, f0, integral_const_mul, integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, smul_eq_mul, one_mul]
  simp_rw [heq]
  simpa using ((hlim.const_mul ((1 / 2 : ℝ) * k₂)).add (hlin_lim.const_mul k₁)).add
    (hexp_lim.mul_const k₀)

private lemma tendsto_integral_timeMeasure_prod {R : ℝ≥0 × SingleWienerSpace → ℝ}
    (hR : Integrable R (nnvolume.prod stdWienerInfinitePi))
    {T : ℕ → ℝ≥0} (hT : Tendsto T atTop atTop) :
    Tendsto (fun n : ℕ ↦ ∫ p, R p ∂((timeMeasure (T n)).prod stdWienerInfinitePi))
      atTop (𝓝 (∫ p, R p ∂(nnvolume.prod stdWienerInfinitePi))) := by
  have := sigmaFinite_nnvolume_lqv
  let μ := nnvolume.prod stdWienerInfinitePi
  have hprod_eq (n : ℕ) : (timeMeasure (T n)).prod stdWienerInfinitePi =
      μ.restrict (Set.Ioc 0 (T n) ×ˢ Set.univ) := by
    rw [← Measure.restrict_prod_eq_prod_univ, timeMeasure_eq_nnvolume_restrict]
  have hint_eq (n : ℕ) : ∫ p, R p ∂((timeMeasure (T n)).prod stdWienerInfinitePi) =
      ∫ p, (Set.Ioc (0 : ℝ≥0) (T n) ×ˢ Set.univ).indicator R p ∂μ := by
    rw [hprod_eq n, integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
  simp_rw [hint_eq]
  refine tendsto_integral_of_dominated_convergence (fun p ↦ ‖R p‖)
    (fun n ↦ hR.aestronglyMeasurable.indicator (measurableSet_Ioc.prod MeasurableSet.univ))
    hR.norm (fun n ↦ Filter.Eventually.of_forall fun p ↦ norm_indicator_le_norm_self R p) ?_
  filter_upwards [ae_pos_fst_nnvolume_prod] with p hp
  have hev : ∀ᶠ n in atTop, p ∈ Set.Ioc (0 : ℝ≥0) (T n) ×ˢ Set.univ := by
    filter_upwards [hT.eventually (eventually_ge_atTop p.1)] with n hn
    exact ⟨⟨hp, hn⟩, trivial⟩
  refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
  exact (Set.indicator_of_mem hn R).symm

/-- Discounted quadratic Itô generator integrand for `quadValue k₂ k₁ k₀` along a controlled
process `X` with coefficients `(bCtrl, σCtrl)` under volatility scenario `ϑ`. -/
def discQuadGen (ρ k₂ k₁ k₀ : ℝ) (bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ)
    (ϑ : VolatilityProcess) (X : ℝ≥0 → SingleWienerSpace → ℝ)
    (s : ℝ≥0) (ω : SingleWienerSpace) : ℝ :=
  Real.exp (-ρ * (s : ℝ)) *
    (-ρ * quadValue k₂ k₁ k₀ (X s ω) + (k₂ * X s ω + k₁) * bCtrl s (X s ω) ω +
      (1 / 2 : ℝ) * k₂ * (σCtrl s (X s ω) ω * ϑ s ω) ^ 2)

/-- Definitional unfolding of `discQuadGen`. -/
theorem discQuadGen_def (ρ k₂ k₁ k₀ : ℝ) (bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ)
    (ϑ : VolatilityProcess) (X : ℝ≥0 → SingleWienerSpace → ℝ)
    (s : ℝ≥0) (ω : SingleWienerSpace) :
    discQuadGen ρ k₂ k₁ k₀ bCtrl σCtrl ϑ X s ω =
      Real.exp (-ρ * (s : ℝ)) *
        (-ρ * quadValue k₂ k₁ k₀ (X s ω) + (k₂ * X s ω + k₁) * bCtrl s (X s ω) ω +
          (1 / 2 : ℝ) * k₂ * (σCtrl s (X s ω) ω * ϑ s ω) ^ 2) := by rfl

/-- Product-space integrability of `discQuadGen` on `(timeMeasure T).prod stdWienerInfinitePi` when
`0 ≤ ρ` for any strong $G$-SDE solution `X`. -/
theorem integrable_discQuadGen_timeMeasure {ρ : ℝ} (hρ : 0 ≤ ρ) (k₂ k₁ k₀ : ℝ)
    {ϑ : VolatilityProcess} {x : ℝ} {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    {X : ℝ≥0 → SingleWienerSpace → ℝ} (hX : IsStrongGSDESolution ϑ x bCtrl σCtrl X)
    (T : ℝ≥0) :
    Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ discQuadGen ρ k₂ k₁ k₀ bCtrl σCtrl ϑ X p.1 p.2)
      ((timeMeasure T).prod stdWienerInfinitePi) := by
  let μ := (timeMeasure T).prod stdWienerInfinitePi
  let hm := hX.isMultiItoProcess
  have hX_tm := hX.brownianIntegrable.memLp_timeMeasure T
  have hb_tm := hm.brownianIntegrable_drift.memLp_timeMeasure T
  have hσ_tm := (hm.brownianIntegrable_diff ()).memLp_timeMeasure T
  have hX2 : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ (X p.1 p.2) ^ 2) μ :=
    hX_tm.integrable_sq
  have hXb : Integrable
      (fun p : ℝ≥0 × SingleWienerSpace ↦ X p.1 p.2 * bCtrl p.1 (X p.1 p.2) p.2) μ :=
    hX_tm.integrable_mul hb_tm
  have hσσ : Integrable
      (fun p : ℝ≥0 × SingleWienerSpace ↦ (σCtrl p.1 (X p.1 p.2) p.2 * ϑ p.1 p.2) ^ 2) μ :=
    hσ_tm.integrable_sq
  have hX1 : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ X p.1 p.2) μ :=
    hX_tm.integrable one_le_two
  have hb1 : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦ bCtrl p.1 (X p.1 p.2) p.2) μ :=
    hb_tm.integrable one_le_two
  have h0 : Integrable (fun _ : ℝ≥0 × SingleWienerSpace ↦ -ρ * k₀) μ := integrable_const _
  have hbase : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
      -ρ * quadValue k₂ k₁ k₀ (X p.1 p.2) +
        (k₂ * X p.1 p.2 + k₁) * bCtrl p.1 (X p.1 p.2) p.2 +
        (1 / 2 : ℝ) * k₂ * (σCtrl p.1 (X p.1 p.2) p.2 * ϑ p.1 p.2) ^ 2) μ := by
    have hrew : (fun p : ℝ≥0 × SingleWienerSpace ↦
        -ρ * quadValue k₂ k₁ k₀ (X p.1 p.2) +
          (k₂ * X p.1 p.2 + k₁) * bCtrl p.1 (X p.1 p.2) p.2 +
          (1 / 2 : ℝ) * k₂ * (σCtrl p.1 (X p.1 p.2) p.2 * ϑ p.1 p.2) ^ 2) =
        fun p ↦ (-ρ * ((1 / 2 : ℝ) * k₂)) * (X p.1 p.2) ^ 2 + (-ρ * k₁) * X p.1 p.2 + (-ρ * k₀) +
          k₂ * (X p.1 p.2 * bCtrl p.1 (X p.1 p.2) p.2) + k₁ * bCtrl p.1 (X p.1 p.2) p.2 +
          ((1 / 2 : ℝ) * k₂) * (σCtrl p.1 (X p.1 p.2) p.2 * ϑ p.1 p.2) ^ 2 := by
      ext p; rw [quadValue_def]; ring
    rw [hrew]
    exact (((((hX2.const_mul _).add (hX1.const_mul _)).add h0).add (hXb.const_mul _)).add
      (hb1.const_mul _)).add (hσσ.const_mul _)
  have hexp_meas : AEStronglyMeasurable
      (fun p : ℝ≥0 × SingleWienerSpace ↦ Real.exp (-ρ * (p.1 : ℝ))) μ :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst)))
      |>.aestronglyMeasurable
  have hexp_bd : ∀ᵐ p : ℝ≥0 × SingleWienerSpace ∂μ, ‖Real.exp (-ρ * (p.1 : ℝ))‖ ≤ 1 := by
    refine Filter.Eventually.of_forall fun p ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ) p.1.2
  simpa only [discQuadGen_def] using hbase.bdd_mul hexp_meas hexp_bd

/-- Exact finite-horizon product integral formula for `discQuadGen` on
`(timeMeasure T).prod stdWienerInfinitePi`. -/
theorem integral_discQuadGen_timeMeasure {ρ : ℝ} (hρ : 0 ≤ ρ) (k₂ k₁ k₀ : ℝ)
    {ϑ : VolatilityProcess} {x : ℝ} {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    {X : ℝ≥0 → SingleWienerSpace → ℝ} (hX : IsStrongGSDESolution ϑ x bCtrl σCtrl X)
    (T : ℝ≥0) :
    ∫ p : ℝ≥0 × SingleWienerSpace, discQuadGen ρ k₂ k₁ k₀ bCtrl σCtrl ϑ X p.1 p.2
        ∂((timeMeasure T).prod stdWienerInfinitePi) =
      (∫ ω, Real.exp (-ρ * (T : ℝ)) * quadValue k₂ k₁ k₀ (X T ω) ∂stdWienerInfinitePi) -
        quadValue k₂ k₁ k₀ x := by
  have hG := integrable_discQuadGen_timeMeasure hρ k₂ k₁ k₀ hX T
  have hid := hX.integral_exp_neg_mul_quad_eq ρ k₂ k₁ k₀ T
  rw [integral_prod _ hG, timeMeasure_eq_nnvolume_restrict]
  have heq : ∫ s in Set.Ioc 0 T,
      (∫ ω, discQuadGen ρ k₂ k₁ k₀ bCtrl σCtrl ϑ X s ω ∂stdWienerInfinitePi) ∂nnvolume =
      ∫ s in Set.Ioc 0 T, Real.exp (-ρ * (s : ℝ)) *
        (∫ ω, (-ρ * quadValue k₂ k₁ k₀ (X s ω) + (k₂ * X s ω + k₁) * bCtrl s (X s ω) ω +
          (1 / 2 : ℝ) * k₂ * (σCtrl s (X s ω) ω * ϑ s ω) ^ 2) ∂stdWienerInfinitePi)
        ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    simp_rw [discQuadGen_def, integral_const_mul]
  rw [heq]
  have hid' : ∫ ω, Real.exp (-ρ * (T : ℝ)) * quadValue k₂ k₁ k₀ (X T ω) ∂stdWienerInfinitePi =
      quadValue k₂ k₁ k₀ x + ∫ s in Set.Ioc 0 T, Real.exp (-ρ * (s : ℝ)) *
        (∫ ω, (-ρ * quadValue k₂ k₁ k₀ (X s ω) + (k₂ * X s ω + k₁) * bCtrl s (X s ω) ω +
          (1 / 2 : ℝ) * k₂ * (σCtrl s (X s ω) ω * ϑ s ω) ^ 2) ∂stdWienerInfinitePi)
        ∂nnvolume := by
    simpa only [quadValue_def] using hid
  linarith

private lemma integral_discQuadGen_add_running_timeMeasure {ρ : ℝ} (hρ : 0 ≤ ρ)
    (k₂ k₁ k₀ : ℝ) {ϑ : VolatilityProcess} {x : ℝ}
    {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ} {X : ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : IsStrongGSDESolution ϑ x bCtrl σCtrl X) {R : ℝ≥0 × SingleWienerSpace → ℝ}
    (hR : Integrable R (nnvolume.prod stdWienerInfinitePi)) (T : ℝ≥0) :
    ∫ p, (discQuadGen ρ k₂ k₁ k₀ bCtrl σCtrl ϑ X p.1 p.2 + R p)
        ∂((timeMeasure T).prod stdWienerInfinitePi) =
      ((∫ ω, Real.exp (-ρ * (T : ℝ)) * quadValue k₂ k₁ k₀ (X T ω) ∂stdWienerInfinitePi) -
          quadValue k₂ k₁ k₀ x) +
        ∫ p, R p ∂((timeMeasure T).prod stdWienerInfinitePi) := by
  let μT := (timeMeasure T).prod stdWienerInfinitePi
  have hprod_eq : μT = (nnvolume.prod stdWienerInfinitePi).restrict
      (Set.Ioc 0 T ×ˢ Set.univ) := by
    dsimp only [μT]
    rw [← Measure.restrict_prod_eq_prod_univ, timeMeasure_eq_nnvolume_restrict]
  have hGT := integrable_discQuadGen_timeMeasure hρ k₂ k₁ k₀ hX T
  have hRT : Integrable R μT := hprod_eq ▸ hR.integrableOn
  rw [integral_add hGT hRT, integral_discQuadGen_timeMeasure hρ k₂ k₁ k₀ hX T]

/-- Infinite-horizon verification upper bound: if `discQuadGen + R ≤ 0` almost surely and the
discounted second moment decays along a diverging sequence `T n → ∞`, then
`∫ ω, ∫ s, R (s, ω) ∂P ≤ quadValue k₂ k₁ k₀ x`. -/
theorem integral_running_le_quadValue_of_generator_le {ρ : ℝ} (hρ : 0 < ρ) (k₂ k₁ k₀ : ℝ)
    {ϑ : VolatilityProcess} {x : ℝ} {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    {X : ℝ≥0 → SingleWienerSpace → ℝ} (hX : IsStrongGSDESolution ϑ x bCtrl σCtrl X)
    {R : ℝ≥0 × SingleWienerSpace → ℝ}
    (hR : Integrable R (nnvolume.prod stdWienerInfinitePi))
    {T : ℕ → ℝ≥0} (hT : Tendsto T atTop atTop)
    (hlim : Tendsto (fun n : ℕ ↦ Real.exp (-ρ * (T n : ℝ)) *
      ∫ ω, (X (T n) ω) ^ 2 ∂stdWienerInfinitePi) atTop (𝓝 0))
    (hle : ∀ᵐ p : ℝ≥0 × SingleWienerSpace ∂(nnvolume.prod stdWienerInfinitePi),
      discQuadGen ρ k₂ k₁ k₀ bCtrl σCtrl ϑ X p.1 p.2 + R p ≤ 0) :
    ∫ ω, (∫ s : ℝ≥0, R (s, ω) ∂nnvolume) ∂stdWienerInfinitePi ≤ quadValue k₂ k₁ k₀ x := by
  have := sigmaFinite_nnvolume_lqv
  have hR_lim := tendsto_integral_timeMeasure_prod hR hT
  have hQ_lim := tendsto_exp_neg_mul_integral_quadValue_zero hρ k₂ k₁ k₀ hX.memLp hT hlim
  have hstep (n : ℕ) :
      ∫ p, R p ∂((timeMeasure (T n)).prod stdWienerInfinitePi) ≤
        quadValue k₂ k₁ k₀ x -
          ∫ ω, Real.exp (-ρ * (T n : ℝ)) * quadValue k₂ k₁ k₀ (X (T n) ω)
            ∂stdWienerInfinitePi := by
    have hprod_eq : (timeMeasure (T n)).prod stdWienerInfinitePi =
        (nnvolume.prod stdWienerInfinitePi).restrict (Set.Ioc 0 (T n) ×ˢ Set.univ) := by
      rw [← Measure.restrict_prod_eq_prod_univ, timeMeasure_eq_nnvolume_restrict]
    have hint_le : ∫ p, (discQuadGen ρ k₂ k₁ k₀ bCtrl σCtrl ϑ X p.1 p.2 + R p)
        ∂((timeMeasure (T n)).prod stdWienerInfinitePi) ≤ 0 :=
      integral_nonpos_of_ae (hprod_eq ▸ ae_restrict_of_ae hle)
    rw [integral_discQuadGen_add_running_timeMeasure hρ.le k₂ k₁ k₀ hX hR (T n)] at hint_le
    linarith
  have hrhs_lim : Tendsto (fun n : ℕ ↦ quadValue k₂ k₁ k₀ x -
      ∫ ω, Real.exp (-ρ * (T n : ℝ)) * quadValue k₂ k₁ k₀ (X (T n) ω) ∂stdWienerInfinitePi)
      atTop (𝓝 (quadValue k₂ k₁ k₀ x)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hQ_lim
  rw [← integral_prod_symm _ hR]
  exact le_of_tendsto_of_tendsto hR_lim hrhs_lim (Filter.Eventually.of_forall hstep)

/-- Infinite-horizon verification lower bound: if `0 ≤ discQuadGen + R` almost surely and the
discounted second moment decays along a diverging sequence `T n → ∞`, then
`quadValue k₂ k₁ k₀ x ≤ ∫ ω, ∫ s, R (s, ω) ∂P`. -/
theorem quadValue_le_integral_running_of_le_generator {ρ : ℝ} (hρ : 0 < ρ) (k₂ k₁ k₀ : ℝ)
    {ϑ : VolatilityProcess} {x : ℝ} {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    {X : ℝ≥0 → SingleWienerSpace → ℝ} (hX : IsStrongGSDESolution ϑ x bCtrl σCtrl X)
    {R : ℝ≥0 × SingleWienerSpace → ℝ}
    (hR : Integrable R (nnvolume.prod stdWienerInfinitePi))
    {T : ℕ → ℝ≥0} (hT : Tendsto T atTop atTop)
    (hlim : Tendsto (fun n : ℕ ↦ Real.exp (-ρ * (T n : ℝ)) *
      ∫ ω, (X (T n) ω) ^ 2 ∂stdWienerInfinitePi) atTop (𝓝 0))
    (hle : ∀ᵐ p : ℝ≥0 × SingleWienerSpace ∂(nnvolume.prod stdWienerInfinitePi),
      0 ≤ discQuadGen ρ k₂ k₁ k₀ bCtrl σCtrl ϑ X p.1 p.2 + R p) :
    quadValue k₂ k₁ k₀ x ≤ ∫ ω, (∫ s : ℝ≥0, R (s, ω) ∂nnvolume) ∂stdWienerInfinitePi := by
  have := sigmaFinite_nnvolume_lqv
  have hR_lim := tendsto_integral_timeMeasure_prod hR hT
  have hQ_lim := tendsto_exp_neg_mul_integral_quadValue_zero hρ k₂ k₁ k₀ hX.memLp hT hlim
  have hstep (n : ℕ) :
      quadValue k₂ k₁ k₀ x -
          ∫ ω, Real.exp (-ρ * (T n : ℝ)) * quadValue k₂ k₁ k₀ (X (T n) ω)
            ∂stdWienerInfinitePi ≤
        ∫ p, R p ∂((timeMeasure (T n)).prod stdWienerInfinitePi) := by
    have hprod_eq : (timeMeasure (T n)).prod stdWienerInfinitePi =
        (nnvolume.prod stdWienerInfinitePi).restrict (Set.Ioc 0 (T n) ×ˢ Set.univ) := by
      rw [← Measure.restrict_prod_eq_prod_univ, timeMeasure_eq_nnvolume_restrict]
    have hint_ge : 0 ≤ ∫ p, (discQuadGen ρ k₂ k₁ k₀ bCtrl σCtrl ϑ X p.1 p.2 + R p)
        ∂((timeMeasure (T n)).prod stdWienerInfinitePi) :=
      integral_nonneg_of_ae (hprod_eq ▸ ae_restrict_of_ae hle)
    rw [integral_discQuadGen_add_running_timeMeasure hρ.le k₂ k₁ k₀ hX hR (T n)] at hint_ge
    linarith
  have hlhs_lim : Tendsto (fun n : ℕ ↦ quadValue k₂ k₁ k₀ x -
      ∫ ω, Real.exp (-ρ * (T n : ℝ)) * quadValue k₂ k₁ k₀ (X (T n) ω) ∂stdWienerInfinitePi)
      atTop (𝓝 (quadValue k₂ k₁ k₀ x)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hQ_lim
  rw [← integral_prod_symm _ hR]
  exact le_of_tendsto_of_tendsto hlhs_lim hR_lim (Filter.Eventually.of_forall hstep)

/-- Exact infinite-horizon discounted quadratic Itô expectation identity when both `discQuadGen` and
the running integrand `R` are jointly integrable on `nnvolume.prod stdWienerInfinitePi`. -/
theorem integral_running_sub_quadValue_eq {ρ : ℝ} (hρ : 0 < ρ) (k₂ k₁ k₀ : ℝ)
    {ϑ : VolatilityProcess} {x : ℝ} {bCtrl σCtrl : ℝ≥0 → ℝ → SingleWienerSpace → ℝ}
    {X : ℝ≥0 → SingleWienerSpace → ℝ} (hX : IsStrongGSDESolution ϑ x bCtrl σCtrl X)
    {R : ℝ≥0 × SingleWienerSpace → ℝ}
    (hG : Integrable (fun p : ℝ≥0 × SingleWienerSpace ↦
      discQuadGen ρ k₂ k₁ k₀ bCtrl σCtrl ϑ X p.1 p.2) (nnvolume.prod stdWienerInfinitePi))
    (hR : Integrable R (nnvolume.prod stdWienerInfinitePi))
    {T : ℕ → ℝ≥0} (hT : Tendsto T atTop atTop)
    (hlim : Tendsto (fun n : ℕ ↦ Real.exp (-ρ * (T n : ℝ)) *
      ∫ ω, (X (T n) ω) ^ 2 ∂stdWienerInfinitePi) atTop (𝓝 0)) :
    ∫ ω, (∫ s : ℝ≥0, R (s, ω) ∂nnvolume) ∂stdWienerInfinitePi - quadValue k₂ k₁ k₀ x =
      ∫ p : ℝ≥0 × SingleWienerSpace,
        (discQuadGen ρ k₂ k₁ k₀ bCtrl σCtrl ϑ X p.1 p.2 + R p)
        ∂(nnvolume.prod stdWienerInfinitePi) := by
  have := sigmaFinite_nnvolume_lqv
  have hGR_lim := tendsto_integral_timeMeasure_prod (hG.add hR) hT
  have hQ_lim := tendsto_exp_neg_mul_integral_quadValue_zero hρ k₂ k₁ k₀ hX.memLp hT hlim
  have hstep (n : ℕ) :
      ∫ p, (discQuadGen ρ k₂ k₁ k₀ bCtrl σCtrl ϑ X p.1 p.2 + R p)
          ∂((timeMeasure (T n)).prod stdWienerInfinitePi) =
        ((∫ ω, Real.exp (-ρ * (T n : ℝ)) * quadValue k₂ k₁ k₀ (X (T n) ω)
          ∂stdWienerInfinitePi) - quadValue k₂ k₁ k₀ x) +
          ∫ p, R p ∂((timeMeasure (T n)).prod stdWienerInfinitePi) :=
    integral_discQuadGen_add_running_timeMeasure hρ.le k₂ k₁ k₀ hX hR (T n)
  have hrhs_lim : Tendsto (fun n : ℕ ↦
      ((∫ ω, Real.exp (-ρ * (T n : ℝ)) * quadValue k₂ k₁ k₀ (X (T n) ω) ∂stdWienerInfinitePi) -
        quadValue k₂ k₁ k₀ x) +
        ∫ p, R p ∂((timeMeasure (T n)).prod stdWienerInfinitePi))
      atTop (𝓝 (-quadValue k₂ k₁ k₀ x + ∫ p, R p ∂(nnvolume.prod stdWienerInfinitePi))) := by
    simpa only [zero_sub] using (hQ_lim.sub tendsto_const_nhds).add
      (tendsto_integral_timeMeasure_prod hR hT)
  have heq_lim := tendsto_nhds_unique (hGR_lim.congr hstep) hrhs_lim
  dsimp only [Pi.add_def] at heq_lim
  rw [← integral_prod_symm _ hR]
  linarith

end QuadraticVerificationBridges

/-! ### 2. Exploratory LQ verification (`Proposition 1`) -/

section ExploratoryLQVerification

/-- Upper-bound half of Proposition 1: for any `IsExploratoryLQHJBRoot` (`k₂ < 0`) and any
admissible exploratory open-loop control `θ ∈ 𝒜(x)`,
`exploratoryLQObjective ... θ ≤ quadValue k₂ k₁ k₀ x`. -/
theorem exploratoryLQObjective_le_quadValue
    {σLow σHigh ρ K lam : ℝ} (hσ : σLow ≤ σHigh) (hρ : 0 < ρ) (hK : 0 < K) (hlam : 0 < lam)
    {A F C D M I P Q k₂ k₁ k₀ x : ℝ}
    (hroot : IsExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ lam k₂ k₁ k₀)
    {θ : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ → ℝ}
    (hθ : IsAdmissibleExploratoryLQControl A F C D M I K P Q σLow σHigh ρ lam x θ) :
    exploratoryLQObjective A F C D M I K P Q σLow σHigh ρ lam x θ ≤ quadValue k₂ k₁ k₀ x := by
  let ϑ₀ : VolatilityProcess := constVolatility σHigh
  have hϑ₀ : IsAdmissibleVolatility σLow σHigh ϑ₀ := isAdmissibleVolatility_const ⟨hσ, le_rfl⟩
  let v := quadValue k₂ k₁ k₀
  obtain ⟨hk₂, -, -, -⟩ := isExploratoryLQHJBRoot_iff.mp hroot
  have hjb_le := (forall_isGreatest_exploratory_hjb_quadValue_iff A F C D M I hK P Q σLow σHigh ρ
    hlam hk₂ k₁ k₀).mpr hroot
  let X := exploratoryState A F C D x θ
  have hX₀ := hθ.isStrongGSDESolution hϑ₀
  have htrans := (isAdmissibleExploratoryLQControl_iff.mp hθ).2.2.2.1
  obtain ⟨T, hT, hlim⟩ := htrans.exists_seq_tendsto_zero hϑ₀
  have hsi_run := hθ.isScenarioIntegrable_runningReturn
  let R : ℝ≥0 × SingleWienerSpace → ℝ := fun p ↦ Real.exp (-ρ * (p.1 : ℝ)) *
    lqRunningReturn M I K P Q lam (X ϑ₀ p.1 p.2) (θ ϑ₀ p.1 p.2)
  have hgen_le : ∀ᵐ p : ℝ≥0 × SingleWienerSpace ∂(nnvolume.prod stdWienerInfinitePi),
      discQuadGen ρ k₂ k₁ k₀ (exploratoryDriftCoeff A F (θ ϑ₀))
        (exploratoryVolCoeff C D (θ ϑ₀)) ϑ₀ (X ϑ₀) p.1 p.2 + R p ≤ 0 := by
    filter_upwards [(isAdmissibleExploratoryLQControl_iff.mp hθ).1 ϑ₀ hϑ₀ |>.2]
      with p ⟨hd, hm1, hm2, hlog⟩
    let y := X ϑ₀ p.1 p.2
    let θp := θ ϑ₀ p.1 p.2
    have hS : 0 < lqHjbEffectiveCurv K D σLow σHigh (deriv (deriv v) y) := by
      rw [deriv_deriv_quadValue]; exact lqHjbEffectiveCurv_pos_of_neg hK D σLow σHigh hk₂
    have hexp := integrableOn_exp_hjbPotential_lq A F C D M I K P Q σLow σHigh hlam
      (deriv v y) hS y
    have hmax := hjbObjectiveExploratory_le_log_gibbsPartition (by simp) σLow σHigh hlam v y
      hexp hd (integrableOn_lqReward_mul M I K P Q y hd hm1 hm2)
      (integrableOn_lqVol_sq_mul C D y hd hm1 hm2)
      (integrableOn_lqDrift_mul A F y hd hm1) (integrableOn_univ.mpr hlog)
    have hrhs : lam * Real.log (gibbsPartition Set.univ lam
        (hjbPotential σLow σHigh (lqDrift A F) (lqVol C D) (lqReward M I K P Q)
          (deriv v y) (deriv (deriv v) y) y)) = ρ * v y := by
      rw [mul_log_gibbsPartition_hjbPotential_lq A F C D M I K P Q σLow σHigh hlam _ hS y]
      exact ((hjb_equation_lq_iff A F C D M I K P Q σLow σHigh ρ hlam v y hS).mp
        (hjb_le y)).symm
    have hobj_eq : hjbObjectiveExploratory Set.univ σLow σHigh lam (lqDrift A F) (lqVol C D)
        (lqReward M I K P Q) (deriv v y) (deriv (deriv v) y) y θp =
        lqRunningReturn M I K P Q lam y θp +
          (k₂ * y + k₁) * exploratoryDriftCoeff A F (θ ϑ₀) p.1 y p.2 +
          (1 / 2 : ℝ) * k₂ * (exploratoryVolCoeff C D (θ ϑ₀) p.1 y p.2 * ϑ₀ p.1 p.2) ^ 2 := by
      rw [hjbObjectiveExploratory_def, lqRunningReturn_def,
        exploratoryDrift_lqDrift A F y hd hm1, exploratoryVol_sq (lqVol C D) y hd,
        exploratoryVar_lqVol C D y hd hm1 hm2, deriv_quadValue, deriv_deriv_quadValue,
        gLowerGen_of_neg σLow σHigh hk₂, exploratoryDriftCoeff_apply, exploratoryVolCoeff_apply,
        max_eq_right (policyVar_nonneg hd hm1 hm2)]
      have hnonneg : 0 ≤ (C * y + D * policyMean θp) ^ 2 + D ^ 2 * policyVar θp :=
        add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (policyVar_nonneg hd hm1 hm2))
      have hϑv : ϑ₀ p.1 p.2 = σHigh := constVolatility_apply σHigh p.1 p.2
      rw [hϑv, mul_pow, Real.sq_sqrt hnonneg]
      ring
    have hineq : lqRunningReturn M I K P Q lam y θp +
        (-ρ * v y + (k₂ * y + k₁) * exploratoryDriftCoeff A F (θ ϑ₀) p.1 y p.2 +
          (1 / 2 : ℝ) * k₂ * (exploratoryVolCoeff C D (θ ϑ₀) p.1 y p.2 * ϑ₀ p.1 p.2) ^ 2) ≤ 0 := by
      linarith [hmax, hrhs, hobj_eq]
    rw [discQuadGen_def]
    dsimp only [R, v, y, θp]
    have hfac : Real.exp (-ρ * (p.1 : ℝ)) *
          (-ρ * quadValue k₂ k₁ k₀ (X ϑ₀ p.1 p.2) +
            (k₂ * X ϑ₀ p.1 p.2 + k₁) * exploratoryDriftCoeff A F (θ ϑ₀) p.1 (X ϑ₀ p.1 p.2) p.2 +
            (1 / 2 : ℝ) * k₂ *
              (exploratoryVolCoeff C D (θ ϑ₀) p.1 (X ϑ₀ p.1 p.2) p.2 * ϑ₀ p.1 p.2) ^ 2) +
          Real.exp (-ρ * (p.1 : ℝ)) *
            lqRunningReturn M I K P Q lam (X ϑ₀ p.1 p.2) (θ ϑ₀ p.1 p.2) =
        Real.exp (-ρ * (p.1 : ℝ)) *
          (lqRunningReturn M I K P Q lam (X ϑ₀ p.1 p.2) (θ ϑ₀ p.1 p.2) +
            (-ρ * quadValue k₂ k₁ k₀ (X ϑ₀ p.1 p.2) +
              (k₂ * X ϑ₀ p.1 p.2 + k₁) *
                exploratoryDriftCoeff A F (θ ϑ₀) p.1 (X ϑ₀ p.1 p.2) p.2 +
              (1 / 2 : ℝ) * k₂ *
                (exploratoryVolCoeff C D (θ ϑ₀) p.1 (X ϑ₀ p.1 p.2) p.2 * ϑ₀ p.1 p.2) ^ 2)) := by
      ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hineq
  have hle_val := integral_running_le_quadValue_of_generator_le hρ k₂ k₁ k₀ hX₀
    (hsi_run.1 ϑ₀ hϑ₀) hT hlim hgen_le
  rw [exploratoryLQObjective_def]
  exact (gLowerExp_le_of_isAdmissibleVolatility hϑ₀
    (isScenarioIntegrable_iff.mp hsi_run.2).2.1).trans hle_val

/-- Optimality attainment for `optimalExploratoryControl`: under `IsExploratoryLQHJBRoot` and
closed-loop discount dominance, `exploratoryLQObjective ... θ* = quadValue k₂ k₁ k₀ x`. -/
theorem exploratoryLQObjective_optimal_eq_quadValue
    {σLow σHigh ρ K lam : ℝ} (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (hρ : 0 < ρ)
    (hK : 0 < K) (hlam : 0 < lam) {A F C D M I P Q k₂ k₁ k₀ x : ℝ}
    (hroot : IsExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ lam k₂ k₁ k₀)
    (hdom : 2 * closedLoopA1 A F C D I K σHigh k₂ +
      σHigh ^ 2 * (closedLoopB1 F C D I K σHigh k₂) ^ 2 < ρ) :
    exploratoryLQObjective A F C D M I K P Q σLow σHigh ρ lam x
        (optimalExploratoryControl A F C D I Q K σHigh lam k₂ k₁ x) =
      quadValue k₂ k₁ k₀ x := by
  let θopt := optimalExploratoryControl A F C D I Q K σHigh lam k₂ k₁ x
  let Xopt := optimalExploratoryState A F C D I Q K σHigh lam k₂ k₁ x
  obtain ⟨hk₂, -, -, -⟩ := isExploratoryLQHJBRoot_iff.mp hroot
  have hθ_adm := optimalExploratoryControl_admissible h₀ hσ hρ hK hlam hk₂.le A F C D M I P Q k₁ x
    hdom
  have hupper := exploratoryLQObjective_le_quadValue hσ hρ hK hlam hroot hθ_adm
  let bOpt : ℝ≥0 → ℝ → SingleWienerSpace → ℝ := fun _ y _ ↦
    closedLoopA1 A F C D I K σHigh k₂ * y + closedLoopA2 F D Q K σHigh k₂ k₁
  let σOpt : ℝ≥0 → ℝ → SingleWienerSpace → ℝ := fun _ y _ ↦
    Real.sqrt ((closedLoopB1 F C D I K σHigh k₂ * y + closedLoopB2 F D Q K σHigh k₂ k₁) ^ 2 +
      max 0 (closedLoopC1 lam K D σHigh k₂))
  have hC₁_nn : 0 ≤ closedLoopC1 lam K D σHigh k₂ := by
    rw [closedLoopC1_eq_sq_mul_lqOptimalPolicyVar]
    exact mul_nonneg (sq_nonneg D) (lqOptimalPolicyVar_pos hlam hK D σHigh hk₂.le).le
  have hv_pos := lqOptimalPolicyVar_pos hlam hK D σHigh hk₂.le
  let vNN : ℝ≥0 := ⟨lqOptimalPolicyVar lam K D σHigh k₂, hv_pos.le⟩
  have hcoeff (ϑ) (_ : IsAdmissibleVolatility σLow σHigh ϑ) (s : ℝ≥0) (y : ℝ)
      (_ : SingleWienerSpace) :
      2 * y * bOpt s y 0 + (σOpt s y 0) ^ 2 * σHigh ^ 2 ≤
        2 * y * (closedLoopA1 A F C D I K σHigh k₂ * y + closedLoopA2 F D Q K σHigh k₂ k₁) +
          ((closedLoopB1 F C D I K σHigh k₂ * y + closedLoopB2 F D Q K σHigh k₂ k₁) ^ 2 +
            closedLoopC1 lam K D σHigh k₂) * σHigh ^ 2 := by
    dsimp only [bOpt, σOpt]
    rw [max_eq_right hC₁_nn, Real.sq_sqrt (by positivity)]
  have hXopt_sol (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
      IsStrongGSDESolution ϑ x bOpt σOpt (Xopt ϑ) :=
    isStrongGSDESolution_optimalExploratoryState hϑ A F C D I Q K lam k₂ k₁ x
  obtain ⟨htrans_opt, -, -, -⟩ := affine_sq_dom_integrable h₀ hσ hρ hdom hXopt_sol hcoeff
  have hjb_eq := (forall_exploratory_hjb_quadValue_iff A F C D M I K P Q σLow σHigh ρ lam
    hk₂ k₁ k₀).mpr hroot
  have hpt_zero (y : ℝ) :
      -ρ * quadValue k₂ k₁ k₀ y + (k₂ * y + k₁) * bOpt 0 y 0 +
          (1 / 2 : ℝ) * k₂ * (σOpt 0 y 0 * σHigh) ^ 2 +
          lqRunningReturn M I K P Q lam y (optimalGaussianFeedbackPolicy F C D I Q K σHigh lam
            k₂ k₁ y) = 0 := by
    let v := quadValue k₂ k₁ k₀
    have hS : 0 < lqHjbEffectiveCurv K D σLow σHigh (deriv (deriv v) y) := by
      rw [deriv_deriv_quadValue]; exact lqHjbEffectiveCurv_pos_of_neg hK D σLow σHigh hk₂
    have hexp := integrableOn_exp_hjbPotential_lq A F C D M I K P Q σLow σHigh hlam
      (deriv v y) hS y
    let θy := optimalFeedbackDensity Set.univ σLow σHigh lam (lqDrift A F) (lqVol C D)
      (lqReward M I K P Q) (deriv v y) (deriv (deriv v) y) y
    have hopt_eq : θy = optimalGaussianFeedbackPolicy F C D I Q K σHigh lam k₂ k₁ y := by
      ext u
      rw [show θy u = optimalFeedbackDensity Set.univ σLow σHigh lam (lqDrift A F) (lqVol C D)
          (lqReward M I K P Q) (deriv v y) (deriv (deriv v) y) y u from rfl,
        optimalFeedbackDensity_lq_eq_gaussianPDFReal A F C D M I K P Q σLow σHigh hlam _ hS y u,
        optimalGaussianFeedbackPolicy_eq_gaussianPDFReal F C D I Q hK hlam σHigh hk₂.le k₁ y u]
      have hμ : lqFeedbackMean F C D I Q K σLow σHigh (deriv v y) (deriv (deriv v) y) y =
          lqOptimalPolicyMean F C D I Q K σHigh k₂ k₁ y :=
        lqFeedbackMean_quadValue_of_nonpos F C D I Q K σLow σHigh hk₂.le k₁ k₀ y
      have hv_eq : (⟨lqFeedbackVar lam K D σLow σHigh (deriv (deriv v) y),
            (lqFeedbackVar_pos hlam hS).le⟩ : ℝ≥0) =
          ⟨lqOptimalPolicyVar lam K D σHigh k₂,
            (lqOptimalPolicyVar_pos hlam hK D σHigh hk₂.le).le⟩ := by
        ext
        change lqFeedbackVar lam K D σLow σHigh (deriv (deriv v) y) =
          lqOptimalPolicyVar lam K D σHigh k₂
        rw [deriv_deriv_quadValue,
          lqFeedbackVar_eq_lqOptimalPolicyVar_of_nonpos lam K D σLow σHigh hk₂.le]
      rw [hμ, hv_eq]
    have hval := hjbObjectiveIntegral_optimalFeedbackDensity (by simp) σLow σHigh hlam
      (lqDrift A F) (lqVol C D) (lqReward M I K P Q) (deriv v y) (deriv (deriv v) y) y hexp
    have hd_y := isActionDensity_optimalFeedbackDensity (by simp) σLow σHigh lam
      (lqDrift A F) (lqVol C D) (lqReward M I K P Q) (deriv v y) (deriv (deriv v) y) y hexp
    have hm1_y : Integrable (fun u ↦ u * θy u) volume := by
      rw [hopt_eq, funext (optimalGaussianFeedbackPolicy_eq_gaussianPDFReal F C D I Q hK hlam
        σHigh hk₂.le k₁ y)]
      exact integrable_mul_gaussianPDFReal _ vNN
    have hm2_y : Integrable (fun u ↦ u ^ 2 * θy u) volume := by
      rw [hopt_eq, funext (optimalGaussianFeedbackPolicy_eq_gaussianPDFReal F C D I Q hK hlam
        σHigh hk₂.le k₁ y)]
      exact integrable_sq_mul_gaussianPDFReal _ vNN
    have hlog_y : IntegrableOn (fun u ↦ θy u * Real.log (θy u)) Set.univ volume := by
      rw [hopt_eq, funext (optimalGaussianFeedbackPolicy_eq_gaussianPDFReal F C D I Q hK hlam
        σHigh hk₂.le k₁ y)]
      exact integrableOn_mul_log_gaussianPDFReal _ hv_pos
    have hobj_int := hjbObjectiveExploratory_eq_hjbObjectiveIntegral σLow σHigh lam
      (deriv v y) (deriv (deriv v) y) y hd_y
      (integrableOn_lqReward_mul M I K P Q y hd_y hm1_y hm2_y)
      (integrableOn_lqVol_sq_mul C D y hd_y hm1_y hm2_y)
      (integrableOn_lqDrift_mul A F y hd_y hm1_y) hlog_y
    have hlhs : hjbObjectiveExploratory Set.univ σLow σHigh lam (lqDrift A F) (lqVol C D)
        (lqReward M I K P Q) (deriv v y) (deriv (deriv v) y) y θy = ρ * v y := by
      rw [hobj_int, hval, mul_log_gibbsPartition_hjbPotential_lq A F C D M I K P Q σLow σHigh
        hlam _ hS y, ← hjb_eq y]
    have hmean_y : policyMean θy = lqOptimalPolicyMean F C D I Q K σHigh k₂ k₁ y := by
      rw [hopt_eq, funext (optimalGaussianFeedbackPolicy_eq_gaussianPDFReal F C D I Q hK hlam
        σHigh hk₂.le k₁ y)]
      exact policyMean_gaussianPDFReal _ hv_pos
    have hvar_y : policyVar θy = lqOptimalPolicyVar lam K D σHigh k₂ := by
      rw [hopt_eq, funext (optimalGaussianFeedbackPolicy_eq_gaussianPDFReal F C D I Q hK hlam
        σHigh hk₂.le k₁ y)]
      exact policyVar_gaussianPDFReal _ hv_pos
    have hσ_sq : (σOpt 0 y 0) ^ 2 = (exploratoryVol Set.univ (lqVol C D) y θy) ^ 2 := by
      dsimp only [σOpt]
      rw [max_eq_right hC₁_nn, Real.sq_sqrt (by positivity), exploratoryVol_sq (lqVol C D) y hd_y,
        exploratoryVar_lqVol C D y hd_y hm1_y hm2_y, hmean_y, hvar_y, ← lqVol_def,
        lqVol_lqOptimalPolicyMean, closedLoopC1_eq_sq_mul_lqOptimalPolicyVar]
    have hb_eq : bOpt 0 y 0 = exploratoryDrift Set.univ (lqDrift A F) y θy := by
      dsimp only [bOpt]
      rw [exploratoryDrift_lqDrift A F y hd_y hm1_y, hmean_y, ← lqDrift_def,
        lqDrift_lqOptimalPolicyMean]
    rw [hjbObjectiveExploratory_def, ← lqRunningReturn_def, ← hb_eq, ← hσ_sq, hopt_eq,
      deriv_quadValue, deriv_deriv_quadValue, gLowerGen_of_neg σLow σHigh hk₂] at hlhs
    have hmul : (σOpt 0 y 0) ^ 2 * ((1 / 2 : ℝ) * σHigh ^ 2 * k₂) =
        (1 / 2 : ℝ) * k₂ * (σOpt 0 y 0 * σHigh) ^ 2 := by ring
    dsimp only [v] at hlhs; linarith
  have hsi_run := hθ_adm.isScenarioIntegrable_runningReturn
  have hlower : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      quadValue k₂ k₁ k₀ x ≤
        ∫ ω, (∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
          lqRunningReturn M I K P Q lam (exploratoryState A F C D x θopt ϑ s ω)
            (θopt ϑ s ω) ∂nnvolume) ∂stdWienerInfinitePi := fun ϑ hϑ ↦ by
    have hind := exploratoryState_optimal_indist A F C D I Q hK hlam hϑ hk₂.le k₁ x
    let Ropt : ℝ≥0 × SingleWienerSpace → ℝ := fun p ↦ Real.exp (-ρ * (p.1 : ℝ)) *
      lqRunningReturn M I K P Q lam (Xopt ϑ p.1 p.2) (θopt ϑ p.1 p.2)
    have hRopt_int : Integrable Ropt (nnvolume.prod stdWienerInfinitePi) := by
      refine (hsi_run.1 ϑ hϑ).congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hind] with p hp
      dsimp only [Ropt]
      rw [hp p.1]
    obtain ⟨T, hT, hlim⟩ := htrans_opt.exists_seq_tendsto_zero hϑ
    have hnonneg : ∀ᵐ p : ℝ≥0 × SingleWienerSpace ∂(nnvolume.prod stdWienerInfinitePi),
        0 ≤ discQuadGen ρ k₂ k₁ k₀ bOpt σOpt ϑ (Xopt ϑ) p.1 p.2 + Ropt p := by
      refine Filter.Eventually.of_forall fun p ↦ ?_
      have h0 := hpt_zero (Xopt ϑ p.1 p.2)
      have hsq_mem := hϑ.sq_mem_Icc h₀ p.1 p.2
      have hdiff : discQuadGen ρ k₂ k₁ k₀ bOpt σOpt ϑ (Xopt ϑ) p.1 p.2 + Ropt p =
          Real.exp (-ρ * (p.1 : ℝ)) * ((1 / 2 : ℝ) * (-k₂) * (σOpt p.1 (Xopt ϑ p.1 p.2) p.2) ^ 2 *
            (σHigh ^ 2 - (ϑ p.1 p.2) ^ 2)) := by
        rw [discQuadGen_def]
        dsimp only [Ropt]
        have hb0 : bOpt p.1 (Xopt ϑ p.1 p.2) p.2 = bOpt 0 (Xopt ϑ p.1 p.2) 0 := rfl
        have hσ0 : σOpt p.1 (Xopt ϑ p.1 p.2) p.2 = σOpt 0 (Xopt ϑ p.1 p.2) 0 := rfl
        have hθ0 : θopt ϑ p.1 p.2 =
            optimalGaussianFeedbackPolicy F C D I Q K σHigh lam k₂ k₁ (Xopt ϑ p.1 p.2) :=
          funext (optimalExploratoryControl_apply A F C D I Q K σHigh lam k₂ k₁ x ϑ p.1 p.2)
        rw [hb0, hσ0, hθ0]
        linear_combination Real.exp (-ρ * (p.1 : ℝ)) * h0
      rw [hdiff]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg
        (mul_nonneg (mul_nonneg (by positivity) (neg_pos.mpr hk₂).le) (sq_nonneg _))
        (sub_nonneg.mpr hsq_mem.2))
    have hval_opt := quadValue_le_integral_running_of_le_generator hρ k₂ k₁ k₀ (hXopt_sol ϑ hϑ)
      hRopt_int hT hlim hnonneg
    have hind_int :
        (fun ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
          lqRunningReturn M I K P Q lam (exploratoryState A F C D x θopt ϑ s ω)
            (θopt ϑ s ω) ∂nnvolume) =ᵐ[stdWienerInfinitePi]
        fun ω ↦ ∫ s : ℝ≥0, Ropt (s, ω) ∂nnvolume := by
      filter_upwards [hind] with ω hω
      congr 1 with s; dsimp only [Ropt]; rw [hω s]
    simpa only [integral_congr_ae hind_int] using hval_opt
  refine le_antisymm hupper ?_
  rw [exploratoryLQObjective_def]
  exact le_gLowerExp_of_forall_le hσ hlower

/-- Full Proposition 1 verification theorem: given a concave exploratory LQ HJB
root `(k₂, k₁, k₀)` satisfying closed-loop discount dominance, `optimalExploratoryControl` is
admissible and attains `exploratoryLQValue = quadValue k₂ k₁ k₀ x`, has the Gaussian density form
`\mathcal{N}(μ_2, σ_2^2)`, and its open-loop state is pathwise indistinguishable from the unique
strong solution `optimalExploratoryState` of the closed-loop $G$-SDE. -/
theorem proposition1_exploratory_lq_verification
    {σLow σHigh ρ K lam : ℝ} (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (hρ : 0 < ρ)
    (hK : 0 < K) (hlam : 0 < lam) {A F C D M I P Q k₂ k₁ k₀ x : ℝ}
    (hroot : IsExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ lam k₂ k₁ k₀)
    (hdom : 2 * closedLoopA1 A F C D I K σHigh k₂ +
      σHigh ^ 2 * (closedLoopB1 F C D I K σHigh k₂) ^ 2 < ρ) :
    let θopt := optimalExploratoryControl A F C D I Q K σHigh lam k₂ k₁ x
    let Xopt := optimalExploratoryState A F C D I Q K σHigh lam k₂ k₁ x
    IsAdmissibleExploratoryLQControl A F C D M I K P Q σLow σHigh ρ lam x θopt ∧
      exploratoryLQObjective A F C D M I K P Q σLow σHigh ρ lam x θopt =
        quadValue k₂ k₁ k₀ x ∧
      exploratoryLQValue A F C D M I K P Q σLow σHigh ρ lam x = quadValue k₂ k₁ k₀ x ∧
      (∀ θ, IsAdmissibleExploratoryLQControl A F C D M I K P Q σLow σHigh ρ lam x θ →
        exploratoryLQObjective A F C D M I K P Q σLow σHigh ρ lam x θ ≤
          quadValue k₂ k₁ k₀ x) ∧
      (∀ u, optimalGaussianFeedbackPolicy F C D I Q K σHigh lam k₂ k₁ x u =
        gaussianPDFReal (lqOptimalPolicyMean F C D I Q K σHigh k₂ k₁ x)
          ⟨lqOptimalPolicyVar lam K D σHigh k₂,
            (lqOptimalPolicyVar_pos hlam hK D σHigh (isExploratoryLQHJBRoot_iff.mp hroot).1.le).le⟩
          u) ∧
      (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
        exploratoryState A F C D x θopt ϑ ≡ᵐ[stdWienerInfinitePi] Xopt ϑ ∧
        IsStrongGSDESolution ϑ x
          (fun _ y _ ↦ closedLoopA1 A F C D I K σHigh k₂ * y + closedLoopA2 F D Q K σHigh k₂ k₁)
          (fun _ y _ ↦ Real.sqrt ((closedLoopB1 F C D I K σHigh k₂ * y +
            closedLoopB2 F D Q K σHigh k₂ k₁) ^ 2 + max 0 (closedLoopC1 lam K D σHigh k₂)))
          (Xopt ϑ) ∧
        ∀ Y, IsStrongGSDESolution ϑ x
          (fun _ y _ ↦ closedLoopA1 A F C D I K σHigh k₂ * y + closedLoopA2 F D Q K σHigh k₂ k₁)
          (fun _ y _ ↦ Real.sqrt ((closedLoopB1 F C D I K σHigh k₂ * y +
            closedLoopB2 F D Q K σHigh k₂ k₁) ^ 2 + max 0 (closedLoopC1 lam K D σHigh k₂))) Y →
          Y ≡ᵐ[stdWienerInfinitePi] Xopt ϑ) := by
  have hk₂ : k₂ < 0 := (isExploratoryLQHJBRoot_iff.mp hroot).1
  have hadm := optimalExploratoryControl_admissible h₀ hσ hρ hK hlam hk₂.le A F C D M I P Q k₁ x
    hdom
  have hobj := exploratoryLQObjective_optimal_eq_quadValue h₀ hσ hρ hK hlam hroot hdom (x := x)
  have hle : ∀ θ, IsAdmissibleExploratoryLQControl A F C D M I K P Q σLow σHigh ρ lam x θ →
      exploratoryLQObjective A F C D M I K P Q σLow σHigh ρ lam x θ ≤ quadValue k₂ k₁ k₀ x :=
    fun θ hθ ↦ exploratoryLQObjective_le_quadValue hσ hρ hK hlam hroot hθ
  have hsup : exploratoryLQValue A F C D M I K P Q σLow σHigh ρ lam x = quadValue k₂ k₁ k₀ x := by
    rw [exploratoryLQValue_def]
    refine le_antisymm (csSup_le ⟨_, ⟨_, hadm, rfl⟩⟩ ?_) (le_csSup ⟨quadValue k₂ k₁ k₀ x, ?_⟩
      ⟨_, hadm, hobj⟩)
    · rintro _ ⟨θ, hθ, rfl⟩; exact hle θ hθ
    · rintro _ ⟨θ, hθ, rfl⟩; exact hle θ hθ
  refine ⟨hadm, hobj, hsup, hle, fun u ↦
    optimalGaussianFeedbackPolicy_eq_gaussianPDFReal F C D I Q hK hlam σHigh hk₂.le k₁ x u,
    fun ϑ hϑ ↦ ⟨exploratoryState_optimal_indist A F C D I Q hK hlam hϑ hk₂.le k₁ x,
      isStrongGSDESolution_optimalExploratoryState hϑ A F C D I Q K lam k₂ k₁ x, fun Y hY ↦ by
        rw [optimalExploratoryState_def]
        exact indist_strongGSDESolution hϑ (isLipschitzGSDECoeff_affine_sqrt_const _ _ _ _ _
          (le_max_left 0 _)) hY⟩⟩

/-- Automatic positive-definite Proposition 1 verification: when `I ^ 2 / K < M` and
`2 * A + C ^ 2 * σHigh ^ 2 < ρ`, the unique stabilizing concave exploratory Riccati triple
`(k₂, k₁, k₀)` realizes `exploratoryLQValue` for every initial state `x : ℝ`. -/
theorem proposition1_exploratory_lq_of_pos_def
    {σLow σHigh ρ K lam : ℝ} (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (hρ : 0 < ρ)
    (hK : 0 < K) (hlam : 0 < lam) {A F C D M I P Q : ℝ}
    (hMI : I ^ 2 / K < M) (hopen : 2 * A + C ^ 2 * σHigh ^ 2 < ρ) :
    ∃! p : ℝ × ℝ × ℝ,
      IsExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ lam p.1 p.2.1 p.2.2 ∧
      2 * closedLoopA1 A F C D I K σHigh p.1 +
        σHigh ^ 2 * (closedLoopB1 F C D I K σHigh p.1) ^ 2 < ρ ∧
      ∀ x : ℝ,
        IsAdmissibleExploratoryLQControl A F C D M I K P Q σLow σHigh ρ lam x
          (optimalExploratoryControl A F C D I Q K σHigh lam p.1 p.2.1 x) ∧
        exploratoryLQObjective A F C D M I K P Q σLow σHigh ρ lam x
          (optimalExploratoryControl A F C D I Q K σHigh lam p.1 p.2.1 x) =
          quadValue p.1 p.2.1 p.2.2 x ∧
        exploratoryLQValue A F C D M I K P Q σLow σHigh ρ lam x =
          quadValue p.1 p.2.1 p.2.2 x := by
  obtain ⟨⟨k₂, k₁, k₀⟩, ⟨hroot, hdom⟩, huniq⟩ :=
    existsUnique_stabilizing_riccati_root A F C D M I hK P Q σHigh hρ lam hMI hopen
  refine ⟨(k₂, k₁, k₀), ⟨hroot, hdom, fun x ↦ ?_⟩, fun p' ⟨hr', hd', _⟩ ↦ huniq p' ⟨hr', hd'⟩⟩
  have hv := proposition1_exploratory_lq_verification h₀ hσ hρ hK hlam hroot hdom (x := x)
  exact ⟨hv.1, hv.2.1, hv.2.2.1⟩

end ExploratoryLQVerification

/-! ### 3. Non-exploratory LQ verification (`Section V-A`) -/

section NonExploratoryLQVerification

/-- Upper-bound half of the non-exploratory LQ verification theorem: for any
`IsNonExploratoryLQHJBRoot` (`k₂ < 0`) and any admissible open-loop control `u ∈ 𝒜^{ne}(x)`,
`nonExploratoryLQObjective ... u ≤ quadValue k₂ k₁ k₀ x`. -/
theorem nonExploratoryLQObjective_le_quadValue
    {σLow σHigh ρ K : ℝ} (hσ : σLow ≤ σHigh) (hρ : 0 < ρ) (hK : 0 < K)
    {A F C D M I P Q k₂ k₁ k₀ x : ℝ}
    (hroot : IsNonExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ k₂ k₁ k₀)
    {u : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ}
    (hu : IsAdmissibleNonExploratoryLQControl A F C D M I K P Q σLow σHigh ρ x u) :
    nonExploratoryLQObjective A F C D M I K P Q σLow σHigh ρ x u ≤ quadValue k₂ k₁ k₀ x := by
  let ϑ₀ : VolatilityProcess := constVolatility σHigh
  have hϑ₀ : IsAdmissibleVolatility σLow σHigh ϑ₀ := isAdmissibleVolatility_const ⟨hσ, le_rfl⟩
  let v := quadValue k₂ k₁ k₀
  obtain ⟨hk₂, -, -, -⟩ := isNonExploratoryLQHJBRoot_iff.mp hroot
  have hjb_eq := (forall_nonExploratory_hjb_quadValue_iff A F C D M I K P Q σLow σHigh ρ
    hk₂ k₁ k₀).mpr hroot
  let X := nonExploratoryState A F C D x u
  have hX₀ := hu.isStrongGSDESolution hϑ₀
  have htrans := (isAdmissibleNonExploratoryLQControl_iff.mp hu).2.1
  obtain ⟨T, hT, hlim⟩ := htrans.exists_seq_tendsto_zero hϑ₀
  have hsi_rew := hu.isScenarioIntegrable_reward
  let R : ℝ≥0 × SingleWienerSpace → ℝ := fun p ↦ Real.exp (-ρ * (p.1 : ℝ)) *
    lqReward M I K P Q (X ϑ₀ p.1 p.2) (u ϑ₀ p.1 p.2)
  have hgen_le : ∀ᵐ p : ℝ≥0 × SingleWienerSpace ∂(nnvolume.prod stdWienerInfinitePi),
      discQuadGen ρ k₂ k₁ k₀ (nonExploratoryDriftCoeff A F (u ϑ₀))
        (nonExploratoryVolCoeff C D (u ϑ₀)) ϑ₀ (X ϑ₀) p.1 p.2 + R p ≤ 0 := by
    refine Filter.Eventually.of_forall fun p ↦ ?_
    let y := X ϑ₀ p.1 p.2
    let up := u ϑ₀ p.1 p.2
    have hS : 0 < lqHjbEffectiveCurv K D σLow σHigh (deriv (deriv v) y) := by
      rw [deriv_deriv_quadValue]; exact lqHjbEffectiveCurv_pos_of_neg hK D σLow σHigh hk₂
    have hgr := (isGreatest_nonExploratory_hjb_u A F C D M I K P Q σLow σHigh
      (deriv v y) hS y).1
    have hpeak : nonExploratoryHjbObjective σLow σHigh (lqDrift A F) (lqVol C D)
        (lqReward M I K P Q) (deriv v y) (deriv (deriv v) y) y up ≤ ρ * v y := by
      rw [hjb_eq y]; exact hgr.2 ⟨up, rfl⟩
    have hobj_eq : nonExploratoryHjbObjective σLow σHigh (lqDrift A F) (lqVol C D)
        (lqReward M I K P Q) (deriv v y) (deriv (deriv v) y) y up =
        lqReward M I K P Q y up +
          (k₂ * y + k₁) * nonExploratoryDriftCoeff A F (u ϑ₀) p.1 y p.2 +
          (1 / 2 : ℝ) * k₂ * (nonExploratoryVolCoeff C D (u ϑ₀) p.1 y p.2 * ϑ₀ p.1 p.2) ^ 2 := by
      rw [nonExploratoryHjbObjective_def, deriv_quadValue, deriv_deriv_quadValue,
        gLowerGen_of_neg σLow σHigh hk₂, nonExploratoryDriftCoeff_apply,
        nonExploratoryVolCoeff_apply, lqDrift_apply, lqVol_apply]
      have hϑv : ϑ₀ p.1 p.2 = σHigh := constVolatility_apply σHigh p.1 p.2
      rw [hϑv]; ring
    have hineq : lqReward M I K P Q y up + (-ρ * v y +
        (k₂ * y + k₁) * nonExploratoryDriftCoeff A F (u ϑ₀) p.1 y p.2 +
        (1 / 2 : ℝ) * k₂ * (nonExploratoryVolCoeff C D (u ϑ₀) p.1 y p.2 * ϑ₀ p.1 p.2) ^ 2) ≤ 0 := by
      linarith [hpeak, hobj_eq]
    rw [discQuadGen_def]
    dsimp only [R, v, y, up]
    have hfac : Real.exp (-ρ * (p.1 : ℝ)) *
          (-ρ * quadValue k₂ k₁ k₀ (X ϑ₀ p.1 p.2) +
            (k₂ * X ϑ₀ p.1 p.2 + k₁) * nonExploratoryDriftCoeff A F (u ϑ₀) p.1 (X ϑ₀ p.1 p.2) p.2 +
            (1 / 2 : ℝ) * k₂ *
              (nonExploratoryVolCoeff C D (u ϑ₀) p.1 (X ϑ₀ p.1 p.2) p.2 * ϑ₀ p.1 p.2) ^ 2) +
          Real.exp (-ρ * (p.1 : ℝ)) * lqReward M I K P Q (X ϑ₀ p.1 p.2) (u ϑ₀ p.1 p.2) =
        Real.exp (-ρ * (p.1 : ℝ)) * (lqReward M I K P Q (X ϑ₀ p.1 p.2) (u ϑ₀ p.1 p.2) +
          (-ρ * quadValue k₂ k₁ k₀ (X ϑ₀ p.1 p.2) +
            (k₂ * X ϑ₀ p.1 p.2 + k₁) * nonExploratoryDriftCoeff A F (u ϑ₀) p.1 (X ϑ₀ p.1 p.2) p.2 +
            (1 / 2 : ℝ) * k₂ *
              (nonExploratoryVolCoeff C D (u ϑ₀) p.1 (X ϑ₀ p.1 p.2) p.2 * ϑ₀ p.1 p.2) ^ 2)) := by
      ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hineq
  have hle_val := integral_running_le_quadValue_of_generator_le hρ k₂ k₁ k₀ hX₀
    (hsi_rew.1 ϑ₀ hϑ₀) hT hlim hgen_le
  rw [nonExploratoryLQObjective_def]
  exact (gLowerExp_le_of_isAdmissibleVolatility hϑ₀
    (isScenarioIntegrable_iff.mp hsi_rew.2).2.1).trans hle_val

/-- Optimality attainment for `optimalNonExploratoryControl`: under `IsNonExploratoryLQHJBRoot`
and closed-loop discount dominance, `nonExploratoryLQObjective ... u* = quadValue k₂ k₁ k₀ x`. -/
theorem nonExploratoryLQObjective_optimal_eq_quadValue
    {σLow σHigh ρ K : ℝ} (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (hρ : 0 < ρ) (hK : 0 < K)
    {A F C D M I P Q k₂ k₁ k₀ x : ℝ}
    (hroot : IsNonExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ k₂ k₁ k₀)
    (hdom : 2 * closedLoopA1 A F C D I K σHigh k₂ +
      σHigh ^ 2 * (closedLoopB1 F C D I K σHigh k₂) ^ 2 < ρ) :
    nonExploratoryLQObjective A F C D M I K P Q σLow σHigh ρ x
        (optimalNonExploratoryControl A F C D I Q K σHigh k₂ k₁ x) =
      quadValue k₂ k₁ k₀ x := by
  let uopt := optimalNonExploratoryControl A F C D I Q K σHigh k₂ k₁ x
  let xopt := optimalNonExploratoryState A F C D I Q K σHigh k₂ k₁ x
  obtain ⟨hk₂, -, -, -⟩ := isNonExploratoryLQHJBRoot_iff.mp hroot
  have hu_adm := optimalNonExploratoryControl_admissible h₀ hσ hρ A F C D M I K P Q k₂ k₁ x
    hdom
  have hupper := nonExploratoryLQObjective_le_quadValue hσ hρ hK hroot hu_adm
  let bOpt : ℝ≥0 → ℝ → SingleWienerSpace → ℝ := fun _ y _ ↦
    closedLoopA1 A F C D I K σHigh k₂ * y + closedLoopA2 F D Q K σHigh k₂ k₁
  let σOpt : ℝ≥0 → ℝ → SingleWienerSpace → ℝ := fun _ y _ ↦
    closedLoopB1 F C D I K σHigh k₂ * y + closedLoopB2 F D Q K σHigh k₂ k₁
  have hxopt_sol (ϑ) (hϑ : IsAdmissibleVolatility σLow σHigh ϑ) :
      IsStrongGSDESolution ϑ x bOpt σOpt (xopt ϑ) :=
    isStrongGSDESolution_optimalNonExploratoryState hϑ A F C D I Q K k₂ k₁ x
  have hcoeff (ϑ) (_ : IsAdmissibleVolatility σLow σHigh ϑ) (s : ℝ≥0) (y : ℝ)
      (_ : SingleWienerSpace) :
      2 * y * bOpt s y 0 + (σOpt s y 0) ^ 2 * σHigh ^ 2 ≤
        2 * y * (closedLoopA1 A F C D I K σHigh k₂ * y + closedLoopA2 F D Q K σHigh k₂ k₁) +
          ((closedLoopB1 F C D I K σHigh k₂ * y + closedLoopB2 F D Q K σHigh k₂ k₁) ^ 2 + 0) *
            σHigh ^ 2 := by
    dsimp only [bOpt, σOpt]; rw [add_zero]
  obtain ⟨htrans_opt, -, -, -⟩ := affine_sq_dom_integrable h₀ hσ hρ hdom hxopt_sol hcoeff
  have hjb_eq := (forall_nonExploratory_hjb_quadValue_iff A F C D M I K P Q σLow σHigh ρ
    hk₂ k₁ k₀).mpr hroot
  have hpt_zero (y : ℝ) :
      -ρ * quadValue k₂ k₁ k₀ y + (k₂ * y + k₁) * bOpt 0 y 0 +
          (1 / 2 : ℝ) * k₂ * (σOpt 0 y 0 * σHigh) ^ 2 +
          lqReward M I K P Q y (lqOptimalPolicyMean F C D I Q K σHigh k₂ k₁ y) = 0 := by
    let v := quadValue k₂ k₁ k₀
    have hS : 0 < lqHjbEffectiveCurv K D σLow σHigh (deriv (deriv v) y) := by
      rw [deriv_deriv_quadValue]; exact lqHjbEffectiveCurv_pos_of_neg hK D σLow σHigh hk₂
    have heq_opt := ((isGreatest_nonExploratory_hjb_u A F C D M I K P Q σLow σHigh (deriv v y)
      hS y).2 (lqOptimalPolicyMean F C D I Q K σHigh k₂ k₁ y)).mpr
        (lqFeedbackMean_quadValue_of_nonpos F C D I Q K σLow σHigh hk₂.le k₁ k₀ y).symm
    rw [← hjb_eq y, nonExploratoryHjbObjective_def, deriv_quadValue, deriv_deriv_quadValue,
      gLowerGen_of_neg σLow σHigh hk₂, lqDrift_lqOptimalPolicyMean, lqVol_lqOptimalPolicyMean]
      at heq_opt
    dsimp only [bOpt, σOpt, v] at heq_opt ⊢
    have hmul : (σOpt 0 y 0) ^ 2 * ((1 / 2 : ℝ) * σHigh ^ 2 * k₂) =
        (1 / 2 : ℝ) * k₂ * (σOpt 0 y 0 * σHigh) ^ 2 := by ring
    linarith
  have hsi_rew := hu_adm.isScenarioIntegrable_reward
  have hlower : ∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
      quadValue k₂ k₁ k₀ x ≤
        ∫ ω, (∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
          lqReward M I K P Q (nonExploratoryState A F C D x uopt ϑ s ω)
            (uopt ϑ s ω) ∂nnvolume) ∂stdWienerInfinitePi := fun ϑ hϑ ↦ by
    have hind := nonExploratoryState_optimal_indist A F C D I Q K hϑ k₂ k₁ x
    let Ropt : ℝ≥0 × SingleWienerSpace → ℝ := fun p ↦ Real.exp (-ρ * (p.1 : ℝ)) *
      lqReward M I K P Q (xopt ϑ p.1 p.2) (uopt ϑ p.1 p.2)
    have hRopt_int : Integrable Ropt (nnvolume.prod stdWienerInfinitePi) := by
      refine (hsi_rew.1 ϑ hϑ).congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hind] with p hp
      dsimp only [Ropt]; rw [hp p.1]
    obtain ⟨T, hT, hlim⟩ := htrans_opt.exists_seq_tendsto_zero hϑ
    have hnonneg : ∀ᵐ p : ℝ≥0 × SingleWienerSpace ∂(nnvolume.prod stdWienerInfinitePi),
        0 ≤ discQuadGen ρ k₂ k₁ k₀ bOpt σOpt ϑ (xopt ϑ) p.1 p.2 + Ropt p := by
      refine Filter.Eventually.of_forall fun p ↦ ?_
      have h0 := hpt_zero (xopt ϑ p.1 p.2)
      have hsq_mem := hϑ.sq_mem_Icc h₀ p.1 p.2
      have hdiff : discQuadGen ρ k₂ k₁ k₀ bOpt σOpt ϑ (xopt ϑ) p.1 p.2 + Ropt p =
          Real.exp (-ρ * (p.1 : ℝ)) * ((1 / 2 : ℝ) * (-k₂) * (σOpt p.1 (xopt ϑ p.1 p.2) p.2) ^ 2 *
            (σHigh ^ 2 - (ϑ p.1 p.2) ^ 2)) := by
        rw [discQuadGen_def]
        dsimp only [Ropt]
        have hb0 : bOpt p.1 (xopt ϑ p.1 p.2) p.2 = bOpt 0 (xopt ϑ p.1 p.2) 0 := rfl
        have hσ0 : σOpt p.1 (xopt ϑ p.1 p.2) p.2 = σOpt 0 (xopt ϑ p.1 p.2) 0 := rfl
        have hu0 : uopt ϑ p.1 p.2 =
            lqOptimalPolicyMean F C D I Q K σHigh k₂ k₁ (xopt ϑ p.1 p.2) :=
          optimalNonExploratoryControl_apply A F C D I Q K σHigh k₂ k₁ x ϑ p.1 p.2
        rw [hb0, hσ0, hu0]
        linear_combination Real.exp (-ρ * (p.1 : ℝ)) * h0
      rw [hdiff]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg
        (mul_nonneg (mul_nonneg (by positivity) (neg_pos.mpr hk₂).le) (sq_nonneg _))
        (sub_nonneg.mpr hsq_mem.2))
    have hval_opt := quadValue_le_integral_running_of_le_generator hρ k₂ k₁ k₀ (hxopt_sol ϑ hϑ)
      hRopt_int hT hlim hnonneg
    have hind_int :
        (fun ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
          lqReward M I K P Q (nonExploratoryState A F C D x uopt ϑ s ω)
            (uopt ϑ s ω) ∂nnvolume) =ᵐ[stdWienerInfinitePi]
        fun ω ↦ ∫ s : ℝ≥0, Ropt (s, ω) ∂nnvolume := by
      filter_upwards [hind] with ω hω
      congr 1 with s; dsimp only [Ropt]; rw [hω s]
    simpa only [integral_congr_ae hind_int] using hval_opt
  refine le_antisymm hupper ?_
  rw [nonExploratoryLQObjective_def]
  exact le_gLowerExp_of_forall_le hσ hlower

/-- Full non-exploratory LQ verification theorem: given a concave non-exploratory
LQ HJB root `(k₂, k₁, k₀)` satisfying closed-loop discount dominance, `optimalNonExploratoryControl`
is admissible and attains `nonExploratoryLQValue = quadValue k₂ k₁ k₀ x`. -/
theorem nonExploratory_lq_verification
    {σLow σHigh ρ K : ℝ} (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (hρ : 0 < ρ) (hK : 0 < K)
    {A F C D M I P Q k₂ k₁ k₀ x : ℝ}
    (hroot : IsNonExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ k₂ k₁ k₀)
    (hdom : 2 * closedLoopA1 A F C D I K σHigh k₂ +
      σHigh ^ 2 * (closedLoopB1 F C D I K σHigh k₂) ^ 2 < ρ) :
    let uopt := optimalNonExploratoryControl A F C D I Q K σHigh k₂ k₁ x
    let xopt := optimalNonExploratoryState A F C D I Q K σHigh k₂ k₁ x
    IsAdmissibleNonExploratoryLQControl A F C D M I K P Q σLow σHigh ρ x uopt ∧
      nonExploratoryLQObjective A F C D M I K P Q σLow σHigh ρ x uopt = quadValue k₂ k₁ k₀ x ∧
      nonExploratoryLQValue A F C D M I K P Q σLow σHigh ρ x = quadValue k₂ k₁ k₀ x ∧
      (∀ u, IsAdmissibleNonExploratoryLQControl A F C D M I K P Q σLow σHigh ρ x u →
        nonExploratoryLQObjective A F C D M I K P Q σLow σHigh ρ x u ≤ quadValue k₂ k₁ k₀ x) ∧
      (∀ ϑ, IsAdmissibleVolatility σLow σHigh ϑ →
        nonExploratoryState A F C D x uopt ϑ ≡ᵐ[stdWienerInfinitePi] xopt ϑ ∧
        IsStrongGSDESolution ϑ x
          (fun _ y _ ↦ closedLoopA1 A F C D I K σHigh k₂ * y + closedLoopA2 F D Q K σHigh k₂ k₁)
          (fun _ y _ ↦ closedLoopB1 F C D I K σHigh k₂ * y + closedLoopB2 F D Q K σHigh k₂ k₁)
          (xopt ϑ)) := by
  have hadm := optimalNonExploratoryControl_admissible h₀ hσ hρ A F C D M I K P Q k₂ k₁ x
    hdom
  have hobj := nonExploratoryLQObjective_optimal_eq_quadValue h₀ hσ hρ hK hroot hdom (x := x)
  have hle : ∀ u, IsAdmissibleNonExploratoryLQControl A F C D M I K P Q σLow σHigh ρ x u →
      nonExploratoryLQObjective A F C D M I K P Q σLow σHigh ρ x u ≤ quadValue k₂ k₁ k₀ x :=
    fun u hu ↦ nonExploratoryLQObjective_le_quadValue hσ hρ hK hroot hu
  have hsup : nonExploratoryLQValue A F C D M I K P Q σLow σHigh ρ x = quadValue k₂ k₁ k₀ x := by
    rw [nonExploratoryLQValue_def]
    refine le_antisymm (csSup_le ⟨_, ⟨_, hadm, rfl⟩⟩ ?_) (le_csSup ⟨quadValue k₂ k₁ k₀ x, ?_⟩
      ⟨_, hadm, hobj⟩)
    · rintro _ ⟨u, hu, rfl⟩; exact hle u hu
    · rintro _ ⟨u, hu, rfl⟩; exact hle u hu
  exact ⟨hadm, hobj, hsup, hle, fun ϑ hϑ ↦
    ⟨nonExploratoryState_optimal_indist A F C D I Q K hϑ k₂ k₁ x,
      isStrongGSDESolution_optimalNonExploratoryState hϑ A F C D I Q K k₂ k₁ x⟩⟩

/-- Automatic positive-definite non-exploratory LQ verification: when `I ^ 2 / K < M` and
`2 * A + C ^ 2 * σHigh ^ 2 < ρ`, the unique stabilizing concave Riccati triple `(k₂, k₁, k₀)`
realizes `nonExploratoryLQValue` for every initial state `x : ℝ`. -/
theorem nonExploratory_lq_of_pos_def
    {σLow σHigh ρ K : ℝ} (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (hρ : 0 < ρ) (hK : 0 < K)
    {A F C D M I P Q : ℝ} (hMI : I ^ 2 / K < M) (hopen : 2 * A + C ^ 2 * σHigh ^ 2 < ρ) :
    ∃! p : ℝ × ℝ × ℝ,
      IsNonExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ p.1 p.2.1 p.2.2 ∧
      2 * closedLoopA1 A F C D I K σHigh p.1 +
        σHigh ^ 2 * (closedLoopB1 F C D I K σHigh p.1) ^ 2 < ρ ∧
      ∀ x : ℝ,
        IsAdmissibleNonExploratoryLQControl A F C D M I K P Q σLow σHigh ρ x
          (optimalNonExploratoryControl A F C D I Q K σHigh p.1 p.2.1 x) ∧
        nonExploratoryLQObjective A F C D M I K P Q σLow σHigh ρ x
          (optimalNonExploratoryControl A F C D I Q K σHigh p.1 p.2.1 x) =
          quadValue p.1 p.2.1 p.2.2 x ∧
        nonExploratoryLQValue A F C D M I K P Q σLow σHigh ρ x =
          quadValue p.1 p.2.1 p.2.2 x := by
  obtain ⟨⟨k₂, k₁, k₀_expl⟩, ⟨hroot_e, hdom⟩, huniq⟩ :=
    existsUnique_stabilizing_riccati_root A F C D M I hK P Q σHigh hρ 1 hMI hopen
  let L := Real.log (2 * Real.pi * Real.exp 1 * 1 / lqConcaveCurv K D σHigh k₂) - 1
  let k₀ := k₀_expl - (1 / (2 * ρ)) * L
  have hshift : k₀_expl = k₀ + (1 / (2 * ρ)) * L := by ring
  have hroot : IsNonExploratoryLQHJBRoot A F C D M I K P Q σHigh ρ k₂ k₁ k₀ :=
    (isExploratoryLQHJBRoot_iff_isNonExploratoryLQHJBRoot A F C D M I K P Q σHigh hρ 1 k₂ k₁
      k₀).mp (hshift ▸ hroot_e)
  refine ⟨(k₂, k₁, k₀), ⟨hroot, hdom, fun x ↦ ?_⟩, ?_⟩
  · have hv := nonExploratory_lq_verification h₀ hσ hρ hK hroot hdom (x := x)
    exact ⟨hv.1, hv.2.1, hv.2.2.1⟩
  · rintro ⟨k₂', k₁', k₀'⟩ ⟨hr', hd', _⟩
    have hr_e' := (isExploratoryLQHJBRoot_iff_isNonExploratoryLQHJBRoot A F C D M I K P Q σHigh
      hρ 1 k₂' k₁' k₀').mpr hr'
    have heq := huniq (k₂', k₁', k₀' + (1 / (2 * ρ)) *
      (Real.log (2 * Real.pi * Real.exp 1 * 1 / lqConcaveCurv K D σHigh k₂') - 1)) ⟨hr_e', hd'⟩
    obtain ⟨hk2', hk1'⟩ := Prod.mk.inj heq
    obtain ⟨hk1'', hk0''⟩ := Prod.mk.inj hk1'
    subst hk2' hk1''
    have hk0_eq : k₀' = k₀ := by dsimp only [k₀, L] at hk0'' ⊢; linarith
    subst hk0_eq; rfl

end NonExploratoryLQVerification

end Papers.arxiv_2506_13207

end
end
