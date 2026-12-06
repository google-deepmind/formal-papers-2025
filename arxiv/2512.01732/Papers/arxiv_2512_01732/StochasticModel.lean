module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Huang, Jinming Xu, Jiming Chen, Karl
   Henrik Johansson, "Beyond Scaffold: A Unified Spatio-Temporal Gradient Tracking Method",
   arXiv:2512.01732 (v1), https://arxiv.org/abs/2512.01732v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2512_01732.Algorithm

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration

/-!
# Stochastic Network Mixing, Gradient Noise Model, and Adaptedness

Formalization of the dynamic graph mixing-in-expectation assumption (`HasGraphMixing`), the
unbiased bounded-variance cross-node uncorrelated stochastic gradient assumption
(`IsStochasticGrad`), adaptedness and `L²` closure of `ST-GT` iterates (`X`, `Y`, `G`, `upsilon`,
`driftSum`, `noiseSum`), and conditional orthogonality / variance bounds for Yan Huang, Jinming Xu,
Jiming Chen, and Karl Henrik Johansson, *Beyond Scaffold: A Unified Spatio-Temporal Gradient
Tracking Method* (`arXiv:2512.01732v1`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix NNReal ENNReal

namespace Papers.arxiv_2512_01732

open Matrix (IsBalancedConsensus agentMean completeConsensus)
open Optimization (consensusVec)

/-! ### 1. Graph Mixing and Stochastic Gradient Assumptions -/

section StochasticModel

/-- Mixing-in-expectation graph assumption over filtration `ℱ` and pre-mixing `preMix`. -/
def HasGraphMixing {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (ρ : ℝ) (ℱ : Filtration ℕ mΩ) (preMix : ℕ → MeasurableSpace Ω)
    (τ : ℕ) (W : ℕ → Ω → Matrix ι ι ℝ) : Prop :=
  0 ≤ ρ ∧ ρ < 1 ∧ (∀ r, ℱ (r * τ + (τ - 1)) ≤ preMix r ∧ preMix r ≤ ℱ ((r + 1) * τ)) ∧
  (∀ r, Measurable[ℱ ((r + 1) * τ)] (W r)) ∧
  (∀ r, Indep (MeasurableSpace.comap (W r) inferInstance) (preMix r) μ) ∧
  (∀ r ω, IsBalancedConsensus (W r ω)) ∧
  (∀ r, Integrable (fun ω ↦ Matrix.spectralNorm (W r ω - completeConsensus ι) ^ 2) μ) ∧
  (∀ r, ∫ ω, Matrix.spectralNorm (W r ω - completeConsensus ι) ^ 2 ∂μ ≤ ρ)

/-- Definitional formula for `HasGraphMixing`. -/
theorem hasGraphMixing_def {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (ρ : ℝ) (ℱ : Filtration ℕ mΩ) (preMix : ℕ → MeasurableSpace Ω)
    (τ : ℕ) (W : ℕ → Ω → Matrix ι ι ℝ) :
    HasGraphMixing μ ρ ℱ preMix τ W =
      (0 ≤ ρ ∧ ρ < 1 ∧ (∀ r, ℱ (r * τ + (τ - 1)) ≤ preMix r ∧ preMix r ≤ ℱ ((r + 1) * τ)) ∧
      (∀ r, Measurable[ℱ ((r + 1) * τ)] (W r)) ∧
      (∀ r, Indep (MeasurableSpace.comap (W r) inferInstance) (preMix r) μ) ∧
      (∀ r ω, IsBalancedConsensus (W r ω)) ∧
      (∀ r, Integrable (fun ω ↦ Matrix.spectralNorm (W r ω - completeConsensus ι) ^ 2) μ) ∧
      (∀ r, ∫ ω, Matrix.spectralNorm (W r ω - completeConsensus ι) ^ 2 ∂μ ≤ ρ)) := by rfl

/-- Characterization of `HasGraphMixing`. -/
@[simp, grind =] theorem hasGraphMixing_iff {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ρ : ℝ} {ℱ : Filtration ℕ mΩ}
    {preMix : ℕ → MeasurableSpace Ω} {τ : ℕ} {W : ℕ → Ω → Matrix ι ι ℝ} :
    HasGraphMixing μ ρ ℱ preMix τ W ↔
      0 ≤ ρ ∧ ρ < 1 ∧ (∀ r, ℱ (r * τ + (τ - 1)) ≤ preMix r ∧ preMix r ≤ ℱ ((r + 1) * τ)) ∧
      (∀ r, Measurable[ℱ ((r + 1) * τ)] (W r)) ∧
      (∀ r, Indep (MeasurableSpace.comap (W r) inferInstance) (preMix r) μ) ∧
      (∀ r ω, IsBalancedConsensus (W r ω)) ∧
      (∀ r, Integrable (fun ω ↦ Matrix.spectralNorm (W r ω - completeConsensus ι) ^ 2) μ) ∧
      (∀ r, ∫ ω, Matrix.spectralNorm (W r ω - completeConsensus ι) ^ 2 ∂μ ≤ ρ) := by rfl

section HasGraphMixingAPI

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} {ρ : ℝ} {ℱ : Filtration ℕ mΩ} {preMix : ℕ → MeasurableSpace Ω}
  {τ : ℕ} {W : ℕ → Ω → Matrix ι ι ℝ}

/-- Nonnegativity of `ρ` under `HasGraphMixing`. -/
theorem HasGraphMixing.rho_nonneg (h : HasGraphMixing μ ρ ℱ preMix τ W) : 0 ≤ ρ := h.1

/-- Strict upper bound `ρ < 1` under `HasGraphMixing`. -/
theorem HasGraphMixing.rho_lt_one (h : HasGraphMixing μ ρ ℱ preMix τ W) : ρ < 1 := h.2.1

/-- Filtration containment `ℱ (r * τ + (τ - 1)) ≤ preMix r ≤ ℱ ((r + 1) * τ)`. -/
theorem HasGraphMixing.filtration_le (h : HasGraphMixing μ ρ ℱ preMix τ W) (r : ℕ) :
    ℱ (r * τ + (τ - 1)) ≤ preMix r ∧ preMix r ≤ ℱ ((r + 1) * τ) := h.2.2.1 r

/-- Measurability of `W r` with respect to `ℱ ((r + 1) * τ)`. -/
theorem HasGraphMixing.measurable_W (h : HasGraphMixing μ ρ ℱ preMix τ W) (r : ℕ) :
    Measurable[ℱ ((r + 1) * τ)] (W r) := h.2.2.2.1 r

/-- Independence between `W r` and `preMix r`. -/
theorem HasGraphMixing.indep (h : HasGraphMixing μ ρ ℱ preMix τ W) (r : ℕ) :
    Indep (MeasurableSpace.comap (W r) inferInstance) (preMix r) μ := h.2.2.2.2.1 r

/-- Pointwise doubly stochastic property of `W r ω`. -/
theorem HasGraphMixing.doublyStochastic (h : HasGraphMixing μ ρ ℱ preMix τ W) (r : ℕ) (ω : Ω) :
    IsBalancedConsensus (W r ω) := h.2.2.2.2.2.1 r ω

/-- Integrability of `Matrix.spectralNorm (W r ω - completeConsensus ι) ^ 2`. -/
theorem HasGraphMixing.integrable_sub_avgMatrix_sq (h : HasGraphMixing μ ρ ℱ preMix τ W)
    (r : ℕ) : Integrable (fun ω ↦ Matrix.spectralNorm (W r ω - completeConsensus ι) ^ 2) μ :=
  h.2.2.2.2.2.2.1 r

/-- Expected squared mixing bound `∫ ‖W r ω - J‖₂² ≤ ρ`. -/
theorem HasGraphMixing.integral_sub_avgMatrix_sq_le (h : HasGraphMixing μ ρ ℱ preMix τ W)
    (r : ℕ) : ∫ ω, Matrix.spectralNorm (W r ω - completeConsensus ι) ^ 2 ∂μ ≤ ρ :=
  h.2.2.2.2.2.2.2 r

end HasGraphMixingAPI

/-- Unbiased, bounded-variance, cross-node uncorrelated stochastic gradient assumption. -/
def IsStochasticGrad {ι E Ω : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (preMix : ℕ → MeasurableSpace Ω) (τ : ℕ) (gradF : ι → E → E) (σ : ℝ)
    (X G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E) : Prop :=
  0 ≤ σ ∧ (∀ k, StronglyMeasurable[ℱ (k + 1)] (G k)) ∧
  (∀ r t, t < τ → StronglyMeasurable[preMix r] (G (r * τ + t))) ∧
  (∀ k, MemLp (fun ω ↦ G k ω - stackedGrad gradF (X k ω)) 2 μ) ∧
  (∀ k, μ[fun ω ↦ G k ω - stackedGrad gradF (X k ω) | ℱ k] =ᵐ[μ] 0) ∧
  (∀ k (i : ι), ∫ ω, ‖G k ω i - gradF i (X k ω i)‖ ^ 2 ∂μ ≤ σ ^ 2) ∧
  (∀ k (i j : ι), i ≠ j →
    ∫ ω, ⟪G k ω i - gradF i (X k ω i), G k ω j - gradF j (X k ω j)⟫_ℝ ∂μ = 0)

/-- Definitional formula for `IsStochasticGrad`. -/
theorem isStochasticGrad_def {ι E Ω : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (preMix : ℕ → MeasurableSpace Ω) (τ : ℕ) (gradF : ι → E → E)
    (σ : ℝ) (X G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E) :
    IsStochasticGrad μ ℱ preMix τ gradF σ X G =
      (0 ≤ σ ∧ (∀ k, StronglyMeasurable[ℱ (k + 1)] (G k)) ∧
      (∀ r t, t < τ → StronglyMeasurable[preMix r] (G (r * τ + t))) ∧
      (∀ k, MemLp (fun ω ↦ G k ω - stackedGrad gradF (X k ω)) 2 μ) ∧
      (∀ k, μ[fun ω ↦ G k ω - stackedGrad gradF (X k ω) | ℱ k] =ᵐ[μ] 0) ∧
      (∀ k (i : ι), ∫ ω, ‖G k ω i - gradF i (X k ω i)‖ ^ 2 ∂μ ≤ σ ^ 2) ∧
      (∀ k (i j : ι), i ≠ j →
        ∫ ω, ⟪G k ω i - gradF i (X k ω i), G k ω j - gradF j (X k ω j)⟫_ℝ ∂μ = 0)) := by rfl

/-- Characterization of `IsStochasticGrad`. -/
@[simp, grind =] theorem isStochasticGrad_iff {ι E Ω : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {preMix : ℕ → MeasurableSpace Ω} {τ : ℕ} {gradF : ι → E → E} {σ : ℝ}
    {X G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} :
    IsStochasticGrad μ ℱ preMix τ gradF σ X G ↔
      0 ≤ σ ∧ (∀ k, StronglyMeasurable[ℱ (k + 1)] (G k)) ∧
      (∀ r t, t < τ → StronglyMeasurable[preMix r] (G (r * τ + t))) ∧
      (∀ k, MemLp (fun ω ↦ G k ω - stackedGrad gradF (X k ω)) 2 μ) ∧
      (∀ k, μ[fun ω ↦ G k ω - stackedGrad gradF (X k ω) | ℱ k] =ᵐ[μ] 0) ∧
      (∀ k (i : ι), ∫ ω, ‖G k ω i - gradF i (X k ω i)‖ ^ 2 ∂μ ≤ σ ^ 2) ∧
      (∀ k (i j : ι), i ≠ j →
        ∫ ω, ⟪G k ω i - gradF i (X k ω i), G k ω j - gradF j (X k ω j)⟫_ℝ ∂μ = 0) := by rfl

section IsStochasticGradAPI

variable {ι E Ω : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {preMix : ℕ → MeasurableSpace Ω}
  {τ : ℕ} {gradF : ι → E → E} {σ : ℝ} {X G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E}

/-- Nonnegativity of `σ` under `IsStochasticGrad`. -/
theorem IsStochasticGrad.sigma_nonneg (h : IsStochasticGrad μ ℱ preMix τ gradF σ X G) : 0 ≤ σ :=
  h.1

/-- Adaptedness of `G k` to `ℱ (k + 1)`. -/
theorem IsStochasticGrad.stronglyMeasurable_G (h : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (G k) := h.2.1 k

/-- Pre-mixing adaptedness of `G (r * τ + t)` for `t < τ`. -/
theorem IsStochasticGrad.stronglyMeasurable_G_preMix
    (h : IsStochasticGrad μ ℱ preMix τ gradF σ X G) (r t : ℕ) (ht : t < τ) :
    StronglyMeasurable[preMix r] (G (r * τ + t)) := h.2.2.1 r t ht

/-- Square-integrability of gradient noise `G k - stackedGrad gradF (X k)`. -/
theorem IsStochasticGrad.memLp_noise (h : IsStochasticGrad μ ℱ preMix τ gradF σ X G) (k : ℕ) :
    MemLp (fun ω ↦ G k ω - stackedGrad gradF (X k ω)) 2 μ := h.2.2.2.1 k

/-- Unbiasedness of gradient noise conditioned on `ℱ k`. -/
theorem IsStochasticGrad.condExp_noise_eq_zero (h : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (k : ℕ) : μ[fun ω ↦ G k ω - stackedGrad gradF (X k ω) | ℱ k] =ᵐ[μ] 0 := h.2.2.2.2.1 k

/-- Per-node variance bound `∫ ‖G k ω i - gradF i (X k ω i)‖² ≤ σ²`. -/
theorem IsStochasticGrad.integral_noise_sq_le (h : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (k : ℕ) (i : ι) : ∫ ω, ‖G k ω i - gradF i (X k ω i)‖ ^ 2 ∂μ ≤ σ ^ 2 :=
  h.2.2.2.2.2.1 k i

/-- Cross-node noise uncorrelatedness at iteration `k`. -/
theorem IsStochasticGrad.integral_inner_noise_eq_zero
    (h : IsStochasticGrad μ ℱ preMix τ gradF σ X G) (k : ℕ) {i j : ι} (hij : i ≠ j) :
    ∫ ω, ⟪G k ω i - gradF i (X k ω i), G k ω j - gradF j (X k ω j)⟫_ℝ ∂μ = 0 :=
  h.2.2.2.2.2.2 k i j hij

end IsStochasticGradAPI

end StochasticModel

/-! ### 2. Measurability, Spectral Integrability, and `L²` Closure -/

section BasicHelpers

variable {ι E Ω : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma continuous_kronIdMap_uncurry :
    Continuous (fun p : Matrix ι ι ℝ × (PiLp 2 fun _ : ι ↦ E) ↦ Matrix.kronIdMap p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ E)).comp ?_
  refine continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦ ?_
  have hM : Continuous (fun M : Matrix ι ι ℝ ↦ M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact (hM.comp continuous_fst).smul
    ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd))

private lemma stronglyMeasurable_kronIdMap {m : MeasurableSpace Ω}
    {M : Ω → Matrix ι ι ℝ} {V : Ω → PiLp 2 fun _ : ι ↦ E}
    (hM : Measurable[m] M) (hV : StronglyMeasurable[m] V) :
    StronglyMeasurable[m] (fun ω ↦ Matrix.kronIdMap (M ω) (V ω)) := by
  have hM' : Measurable[m] (fun ω i j ↦ M ω i j) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ Matrix.measurable_apply.comp hM
  exact continuous_kronIdMap_uncurry.comp_stronglyMeasurable (hM'.stronglyMeasurable.prodMk hV)

private lemma real_sq_le_two_sq_add_two {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y + 1) :
    x ^ 2 ≤ 2 * y ^ 2 + 2 := by
  have h1 : x ^ 2 ≤ (y + 1) ^ 2 := pow_le_pow_left₀ hx hxy 2
  nlinarith [sq_nonneg (y - 1)]

private lemma succ_eq_succ_mul_of_mod_eq_zero {k τ : ℕ} (hτ : 1 ≤ τ) (hmod : (k + 1) % τ = 0) :
    k + 1 = (k / τ + 1) * τ ∧ k = k / τ * τ + (τ - 1) := by
  have hmul : (k + 1) / τ * τ = k + 1 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
  have hk_lt : k < k / τ * τ + τ := by
    have h1 := Nat.div_add_mod k τ; have h2 := Nat.mod_lt k hτ; rw [Nat.mul_comm] at h1; omega
  have hk_ge : k / τ * τ ≤ k := Nat.div_mul_le_self k τ
  have hlt : k / τ < (k + 1) / τ :=
    Nat.lt_of_mul_lt_mul_right (by omega : k / τ * τ < (k + 1) / τ * τ)
  have hle : (k + 1) / τ ≤ k / τ + 1 := Nat.le_of_mul_le_mul_right
    (by rw [Nat.succ_mul]; omega : (k + 1) / τ * τ ≤ (k / τ + 1) * τ) hτ
  have hdiv : (k + 1) / τ = k / τ + 1 := by omega
  have hk1 : k + 1 = (k / τ + 1) * τ := by rw [← hdiv, hmul]
  refine ⟨hk1, ?_⟩
  rw [Nat.succ_mul] at hk1; omega

private lemma mod_succ_lt_of_mod_ne_zero {k τ : ℕ} (hτ : 1 ≤ τ) (hmod : (k + 1) % τ ≠ 0) :
    k % τ + 1 < τ := by
  have hlt : k % τ < τ := Nat.mod_lt k hτ
  have hne : k % τ + 1 ≠ τ := fun h ↦ hmod (by
    rw [← Nat.div_add_mod k τ, add_assoc, h, Nat.mul_add_mod_self_left, Nat.mod_self])
  omega

end BasicHelpers

section MatrixIntegrability

variable {ι E Ω : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

private lemma HasGraphMixing.integrable_spectralNorm_add_const_sq [IsProbabilityMeasure μ]
    {ρ : ℝ} {ℱ : Filtration ℕ mΩ} {preMix : ℕ → MeasurableSpace Ω} {τ : ℕ}
    {W : ℕ → Ω → Matrix ι ι ℝ} (hmix : HasGraphMixing μ ρ ℱ preMix τ W) (r : ℕ)
    (C : Matrix ι ι ℝ) (hC : Matrix.spectralNorm (C + completeConsensus ι) ≤ 1) :
    Integrable (fun ω ↦ Matrix.spectralNorm (W r ω + C) ^ 2) μ := by
  have hW_meas : Measurable (W r) := (hmix.measurable_W r).mono (ℱ.le ((r + 1) * τ)) le_rfl
  have hWc : Measurable (fun ω ↦ W r ω + C) :=
    (continuous_id.add continuous_const).measurable.comp hW_meas
  have hsm := ((measurable_spectralNorm.comp hWc).pow_const 2).stronglyMeasurable
  refine (((hmix.integrable_sub_avgMatrix_sq r).const_mul 2).add (integrable_const 2)).mono'
    hsm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have hle : Matrix.spectralNorm (W r ω + C) ≤
      Matrix.spectralNorm (W r ω - completeConsensus ι) + 1 := by
    rw [show W r ω + C = (W r ω - completeConsensus ι) + (C + completeConsensus ι) by abel]
    exact (Matrix.spectralNorm_add_le _ _).trans (add_le_add le_rfl hC)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact real_sq_le_two_sq_add_two (Matrix.spectralNorm_nonneg _) hle

/-- Integrability of `Matrix.spectralNorm (W r ω - 1) ^ 2` under `HasGraphMixing`. -/
theorem HasGraphMixing.integrable_spectralNorm_sub_one_sq [IsProbabilityMeasure μ] {ρ : ℝ}
    {ℱ : Filtration ℕ mΩ} {preMix : ℕ → MeasurableSpace Ω} {τ : ℕ}
    {W : ℕ → Ω → Matrix ι ι ℝ} (hmix : HasGraphMixing μ ρ ℱ preMix τ W) (r : ℕ) :
    Integrable (fun ω ↦ Matrix.spectralNorm (W r ω - 1) ^ 2) μ := by
  have hC : Matrix.spectralNorm ((-1 : Matrix ι ι ℝ) + completeConsensus ι) ≤ 1 := by
    rw [show (-1 : Matrix ι ι ℝ) + completeConsensus ι = -(Matrix.consensusProjMatrix ι) by
      rw [Matrix.consensusProjMatrix_eq_one_sub_completeConsensus]; abel, Matrix.spectralNorm_neg]
    exact spectralNorm_consensusProjMatrix_le_one
  simpa [sub_eq_add_neg] using hmix.integrable_spectralNorm_add_const_sq r (-1) hC

/-- Expected bound `∫ ‖W r ω - 1‖₂² ≤ 2 * (1 + ρ)` under `HasGraphMixing`. -/
theorem HasGraphMixing.integral_spectralNorm_sub_one_sq_le [IsProbabilityMeasure μ] {ρ : ℝ}
    {ℱ : Filtration ℕ mΩ} {preMix : ℕ → MeasurableSpace Ω} {τ : ℕ}
    {W : ℕ → Ω → Matrix ι ι ℝ} (hmix : HasGraphMixing μ ρ ℱ preMix τ W) (r : ℕ) :
    ∫ ω, Matrix.spectralNorm (W r ω - 1) ^ 2 ∂μ ≤ 2 * (1 + ρ) := by
  have hpt : ∀ ω, Matrix.spectralNorm (W r ω - 1) ^ 2 ≤
      2 * Matrix.spectralNorm (W r ω - completeConsensus ι) ^ 2 + 2 := fun ω ↦ by
    have htri : Matrix.spectralNorm (W r ω - 1) ≤
        Matrix.spectralNorm (W r ω - completeConsensus ι) + 1 := by
      rw [show W r ω - 1 = (W r ω - completeConsensus ι) - Matrix.consensusProjMatrix ι by
        rw [Matrix.consensusProjMatrix_eq_one_sub_completeConsensus]; abel]
      exact (Matrix.spectralNorm_sub_le _ _).trans
        (add_le_add le_rfl spectralNorm_consensusProjMatrix_le_one)
    exact real_sq_le_two_sq_add_two (Matrix.spectralNorm_nonneg _) htri
  have hint := ((hmix.integrable_sub_avgMatrix_sq r).const_mul 2).add (integrable_const (2 : ℝ))
  calc ∫ ω, Matrix.spectralNorm (W r ω - 1) ^ 2 ∂μ
      ≤ ∫ ω, (2 * Matrix.spectralNorm (W r ω - completeConsensus ι) ^ 2 + 2) ∂μ :=
        integral_mono (hmix.integrable_spectralNorm_sub_one_sq r) hint hpt
    _ = 2 * ∫ ω, Matrix.spectralNorm (W r ω - completeConsensus ι) ^ 2 ∂μ + 2 := by
        rw [integral_add ((hmix.integrable_sub_avgMatrix_sq r).const_mul 2) (integrable_const _),
          integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ ≤ 2 * ρ + 2 := by linarith [hmix.integral_sub_avgMatrix_sq_le r]
    _ = 2 * (1 + ρ) := by ring

/-- Integrability of `Matrix.spectralNorm (W r ω) ^ 2` under `HasGraphMixing`. -/
theorem HasGraphMixing.integrable_spectralNorm_sq [IsProbabilityMeasure μ] {ρ : ℝ}
    {ℱ : Filtration ℕ mΩ} {preMix : ℕ → MeasurableSpace Ω} {τ : ℕ}
    {W : ℕ → Ω → Matrix ι ι ℝ} (hmix : HasGraphMixing μ ρ ℱ preMix τ W) (r : ℕ) :
    Integrable (fun ω ↦ Matrix.spectralNorm (W r ω) ^ 2) μ := by
  have hC : Matrix.spectralNorm ((0 : Matrix ι ι ℝ) + completeConsensus ι) ≤ 1 := by
    rw [zero_add]; exact spectralNorm_completeConsensus_le_one
  simpa using hmix.integrable_spectralNorm_add_const_sq r 0 hC

/-- `L²` contraction bound for `Matrix.kronIdMap (M ω) (V ω)` when `M` is `W r`-measurable and `V`
is `preMix r`-measurable. -/
theorem integral_norm_kronIdMap_sq_le_of_indep
    {ρ : ℝ} {ℱ : Filtration ℕ mΩ} {preMix : ℕ → MeasurableSpace Ω} {τ : ℕ}
    {W : ℕ → Ω → Matrix ι ι ℝ} (hmix : HasGraphMixing μ ρ ℱ preMix τ W) (r : ℕ)
    {M : Ω → Matrix ι ι ℝ} (hM_meas : Measurable[MeasurableSpace.comap (W r) inferInstance] M)
    (hM_int : Integrable (fun ω ↦ Matrix.spectralNorm (M ω) ^ 2) μ)
    {V : Ω → PiLp 2 fun _ : ι ↦ E} (hV_meas : StronglyMeasurable[preMix r] V)
    (hV_L2 : MemLp V 2 μ) :
    Integrable (fun ω ↦ ‖Matrix.kronIdMap (M ω) (V ω)‖ ^ 2) μ ∧
      MemLp (fun ω ↦ Matrix.kronIdMap (M ω) (V ω)) 2 μ ∧
      ∫ ω, ‖Matrix.kronIdMap (M ω) (V ω)‖ ^ 2 ∂μ ≤
        (∫ ω, Matrix.spectralNorm (M ω) ^ 2 ∂μ) * ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
  have hm_W : MeasurableSpace.comap (W r) inferInstance ≤ mΩ :=
    (measurable_iff_comap_le.mp (hmix.measurable_W r)).trans (ℱ.le ((r + 1) * τ))
  have hm_pre : preMix r ≤ mΩ := (hmix.filtration_le r).2.trans (ℱ.le ((r + 1) * τ))
  have hMV_sm := stronglyMeasurable_kronIdMap (hM_meas.mono hm_W le_rfl) (hV_meas.mono hm_pre)
  let f₁ : Ω → ℝ := fun ω ↦ Matrix.spectralNorm (M ω) ^ 2
  let f₂ : Ω → ℝ := fun ω ↦ ‖V ω‖ ^ 2
  have hf₁_meas : Measurable[MeasurableSpace.comap (W r) inferInstance] f₁ :=
    (measurable_spectralNorm.pow_const 2).comp hM_meas
  have hf₂_meas : Measurable[preMix r] f₂ :=
    ((continuous_norm.pow 2).comp_stronglyMeasurable hV_meas).measurable
  have hind : f₁ ⟂ᵢ[μ] f₂ := (IndepFun_iff_Indep f₁ f₂ μ).mpr
    (indep_of_indep_of_le (hmix.indep r) (measurable_iff_comap_le.mp hf₁_meas)
      (measurable_iff_comap_le.mp hf₂_meas))
  have hprod_int := hind.integrable_mul hM_int (hV_L2.integrable_norm_pow two_ne_zero)
  have hnorm_sm := (continuous_norm.pow 2).comp_stronglyMeasurable hMV_sm
  have hnorm_int : Integrable (fun ω ↦ ‖Matrix.kronIdMap (M ω) (V ω)‖ ^ 2) μ :=
    hprod_int.mono' hnorm_sm.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_kronIdMap_sq_le_spectralNorm_sq (M ω) (V ω))
  refine ⟨hnorm_int,
    (memLp_two_iff_integrable_sq_norm hMV_sm.aestronglyMeasurable).mpr hnorm_int, ?_⟩
  calc ∫ ω, ‖Matrix.kronIdMap (M ω) (V ω)‖ ^ 2 ∂μ
      ≤ ∫ ω, f₁ ω * f₂ ω ∂μ := integral_mono hnorm_int hprod_int fun ω ↦
          norm_kronIdMap_sq_le_spectralNorm_sq (M ω) (V ω)
    _ = (∫ ω, f₁ ω ∂μ) * ∫ ω, f₂ ω ∂μ := hind.integral_fun_mul_eq_mul_integral
          (hf₁_meas.mono hm_W le_rfl).aestronglyMeasurable
          (hf₂_meas.mono hm_pre le_rfl).aestronglyMeasurable

/-- Expected contraction `∫ ‖(W r - J) ⊗ I (V)‖² ≤ ρ * ∫ ‖V‖²` for `preMix r`-measurable
`V ∈ L²`. -/
theorem integral_norm_kronIdMap_sub_avgMatrix_sq_le
    {ρ : ℝ} {ℱ : Filtration ℕ mΩ} {preMix : ℕ → MeasurableSpace Ω} {τ : ℕ}
    {W : ℕ → Ω → Matrix ι ι ℝ} (hmix : HasGraphMixing μ ρ ℱ preMix τ W) (r : ℕ)
    {V : Ω → PiLp 2 fun _ : ι ↦ E} (hV_meas : StronglyMeasurable[preMix r] V)
    (hV_L2 : MemLp V 2 μ) :
    ∫ ω, ‖Matrix.kronIdMap (W r ω - completeConsensus ι) (V ω)‖ ^ 2 ∂μ ≤ ρ * ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
  have hM_meas : Measurable[MeasurableSpace.comap (W r) inferInstance]
      (fun ω ↦ W r ω - completeConsensus ι) :=
    (continuous_id.sub continuous_const).measurable.comp (comap_measurable (W r))
  have hbound := (integral_norm_kronIdMap_sq_le_of_indep hmix r hM_meas
    (hmix.integrable_sub_avgMatrix_sq r) hV_meas hV_L2).2.2
  have hV_nn : 0 ≤ ∫ ω, ‖V ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  exact hbound.trans (mul_le_mul_of_nonneg_right (hmix.integral_sub_avgMatrix_sq_le r) hV_nn)

/-- Expected bound `∫ ‖(W r - 1) ⊗ I (V)‖² ≤ 2 * (1 + ρ) * ∫ ‖V‖²` for `preMix r`-measurable
`V ∈ L²`. -/
theorem integral_norm_kronIdMap_sub_one_sq_le [IsProbabilityMeasure μ]
    {ρ : ℝ} {ℱ : Filtration ℕ mΩ} {preMix : ℕ → MeasurableSpace Ω} {τ : ℕ}
    {W : ℕ → Ω → Matrix ι ι ℝ} (hmix : HasGraphMixing μ ρ ℱ preMix τ W) (r : ℕ)
    {V : Ω → PiLp 2 fun _ : ι ↦ E} (hV_meas : StronglyMeasurable[preMix r] V)
    (hV_L2 : MemLp V 2 μ) :
    ∫ ω, ‖Matrix.kronIdMap (W r ω - 1) (V ω)‖ ^ 2 ∂μ ≤
      2 * (1 + ρ) * ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
  have hM_meas : Measurable[MeasurableSpace.comap (W r) inferInstance]
      (fun ω ↦ W r ω - 1) :=
    (continuous_id.sub continuous_const).measurable.comp (comap_measurable (W r))
  have hbound := (integral_norm_kronIdMap_sq_le_of_indep hmix r hM_meas
    (hmix.integrable_spectralNorm_sub_one_sq r) hV_meas hV_L2).2.2
  have hV_nn : 0 ≤ ∫ ω, ‖V ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  exact hbound.trans
    (mul_le_mul_of_nonneg_right (hmix.integral_spectralNorm_sub_one_sq_le r) hV_nn)

end MatrixIntegrability

section MeasClosure

variable {ι E Ω : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ρ σ γ : ℝ} {τ : ℕ}
  (hτ : 1 ≤ τ) {ℱ : Filtration ℕ mΩ} {preMix : ℕ → MeasurableSpace Ω}
  {W : ℕ → Ω → Matrix ι ι ℝ} {gradF : ι → E → E} {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E}
  (hX₀ : StronglyMeasurable[ℱ 0] (X 0)) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
  (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
  (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω))
include hτ hX₀ hmix hgrad hstgt

private lemma stronglyMeasurable_X_Y_aux :
    ∀ k, StronglyMeasurable[ℱ k] (X k) ∧ StronglyMeasurable[ℱ (k + 1)] (Y k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      exact ⟨hX₀, (funext fun ω ↦ (hstgt ω).init_eq : Y 0 = G 0) ▸
        hgrad.stronglyMeasurable_G 0⟩
    | succ k =>
      have ihk := ih k (Nat.lt_succ_self k)
      by_cases hmod : (k + 1) % τ = 0
      · let r := k / τ
        have ⟨hk1_eq, hk_eq⟩ := succ_eq_succ_mul_of_mod_eq_zero hτ hmod
        have hlt_rτ : r * τ ≤ k := Nat.div_mul_le_self k τ
        have hXrτ := (ih (r * τ) (Nat.lt_succ_of_le hlt_rτ)).1.mono
          (ℱ.mono (le_trans hlt_rτ (Nat.le_succ k)))
        have hZ : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦
            (γ * (τ : ℝ))⁻¹ • (X (r * τ) ω - X k ω + γ • Y k ω)) :=
          ((hXrτ.sub (ihk.1.mono (ℱ.mono (Nat.le_succ k)))).add (ihk.2.const_smul γ)).const_smul
            (γ * (τ : ℝ))⁻¹
        have hW : Measurable[ℱ (k + 1)] (W r) := by rw [hk1_eq]; exact hmix.measurable_W r
        have hsub : r * τ + τ - 1 = k := by dsimp only [r]; omega
        have hGsum0 : StronglyMeasurable[ℱ (k + 2)]
            (fun ω ↦ ∑ t ∈ Finset.range τ, G (r * τ + t) ω) := by
          rw [show (fun ω ↦ ∑ t ∈ Finset.range τ, G (r * τ + t) ω) =
            ∑ t ∈ Finset.range τ, G (r * τ + t) by funext ω; simp]
          exact Finset.stronglyMeasurable_sum (Finset.range τ) fun t ht ↦
            (hgrad.stronglyMeasurable_G (r * τ + t)).mono
              (ℱ.mono (by have := Finset.mem_range.mp ht; omega))
        have hGsum : StronglyMeasurable[ℱ (k + 2)]
            (fun ω ↦ (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, G (r * τ + t) ω) :=
          hGsum0.const_smul (τ : ℝ)⁻¹
        refine ⟨?_, ?_⟩
        · rw [show X (k + 1) = fun ω ↦ Matrix.kronIdMap (W r ω) (X (r * τ) ω - ((τ : ℝ) * γ) •
              ((γ * (τ : ℝ))⁻¹ • (X (r * τ) ω - X k ω + γ • Y k ω))) from funext fun ω ↦ by
                have hs := ((hstgt ω).round_step r).1; rw [← hk1_eq, hsub] at hs; exact hs]
          exact stronglyMeasurable_kronIdMap hW (hXrτ.sub (hZ.const_smul ((τ : ℝ) * γ)))
        · rw [show Y (k + 1) = fun ω ↦ Matrix.kronIdMap (W r ω)
              ((γ * (τ : ℝ))⁻¹ • (X (r * τ) ω - X k ω + γ • Y k ω)) + G (k + 1) ω -
              (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, G (r * τ + t) ω from funext fun ω ↦ by
                have hs := ((hstgt ω).round_step r).2; rw [← hk1_eq, hsub] at hs; exact hs]
          exact (((stronglyMeasurable_kronIdMap hW hZ).mono
            (ℱ.mono (Nat.le_succ _))).add (hgrad.stronglyMeasurable_G (k + 1))).sub hGsum
      · let r := k / τ; let t := k % τ
        have hrem : k = r * τ + t := by dsimp only [r, t]; rw [mul_comm, Nat.div_add_mod k τ]
        have hstep := fun ω ↦ (hstgt ω).local_step (r := r) (t := t)
          (mod_succ_lt_of_mod_ne_zero hτ hmod)
        refine ⟨?_, ?_⟩
        · rw [show X (k + 1) = fun ω ↦ X k ω - γ • Y k ω from
            funext fun ω ↦ by simpa [← hrem] using (hstep ω).1]
          exact (ihk.1.mono (ℱ.mono (Nat.le_succ k))).sub (ihk.2.const_smul γ)
        · rw [show Y (k + 1) = fun ω ↦ Y k ω + G (k + 1) ω - G k ω from
            funext fun ω ↦ by simpa [← hrem] using (hstep ω).2]
          exact ((ihk.2.mono (ℱ.mono (Nat.le_succ _))).add
            (hgrad.stronglyMeasurable_G (k + 1))).sub
            ((hgrad.stronglyMeasurable_G k).mono (ℱ.mono (Nat.le_succ _)))

/-- Adaptedness of `X k` to `ℱ k`. -/
theorem stronglyMeasurable_X (k : ℕ) : StronglyMeasurable[ℱ k] (X k) :=
  (stronglyMeasurable_X_Y_aux hτ hX₀ hmix hgrad hstgt k).1

/-- Adaptedness of `Y k` to `ℱ (k + 1)`. -/
theorem stronglyMeasurable_Y (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (Y k) :=
  (stronglyMeasurable_X_Y_aux hτ hX₀ hmix hgrad hstgt k).2

/-- `X (r * τ + t)` is strongly measurable with respect to `preMix r` for every `t < τ`. -/
theorem stronglyMeasurable_X_preMix (r t : ℕ) (ht : t < τ) :
    StronglyMeasurable[preMix r] (X (r * τ + t)) :=
  (stronglyMeasurable_X hτ hX₀ hmix hgrad hstgt (r * τ + t)).mono
    ((ℱ.mono (by omega)).trans (hmix.filtration_le r).1)

/-- `Y (r * τ) - G (r * τ)` is strongly measurable with respect to `ℱ (r * τ)`. -/
theorem stronglyMeasurable_Y_sub_G (r : ℕ) :
    StronglyMeasurable[ℱ (r * τ)] (fun ω ↦ Y (r * τ) ω - G (r * τ) ω) := by
  cases r with
  | zero =>
    rw [show (fun ω ↦ Y (0 * τ) ω - G (0 * τ) ω) = 0 from
      funext fun ω ↦ by simp [(hstgt ω).init_eq]]
    exact stronglyMeasurable_zero
  | succ r =>
    have hX := stronglyMeasurable_X hτ hX₀ hmix hgrad hstgt
    have hY := stronglyMeasurable_Y hτ hX₀ hmix hgrad hstgt
    rw [show (fun ω ↦ Y ((r + 1) * τ) ω - G ((r + 1) * τ) ω) = fun ω ↦ Matrix.kronIdMap (W r ω)
        ((γ * (τ : ℝ))⁻¹ • (X (r * τ) ω - X (r * τ + τ - 1) ω + γ • Y (r * τ + τ - 1) ω)) -
        (τ : ℝ)⁻¹ • ∑ t ∈ Finset.range τ, G (r * τ + t) ω from funext fun ω ↦ by
          have hs : Y ((r + 1) * τ) ω = _ := ((hstgt ω).round_step r).2; rw [hs]; abel]
    have hZ : StronglyMeasurable[ℱ ((r + 1) * τ)] (fun ω ↦ (γ * (τ : ℝ))⁻¹ •
        (X (r * τ) ω - X (r * τ + τ - 1) ω + γ • Y (r * τ + τ - 1) ω)) :=
      (((hX (r * τ)).mono (ℱ.mono (by rw [Nat.succ_mul]; omega))).sub
        ((hX _).mono (ℱ.mono (by rw [Nat.succ_mul]; omega)))).add
        (((hY _).mono (ℱ.mono (by rw [Nat.succ_mul]; omega))).const_smul γ) |>.const_smul
          (γ * (τ : ℝ))⁻¹
    have hGsum0 : StronglyMeasurable[ℱ ((r + 1) * τ)]
        (fun ω ↦ ∑ t ∈ Finset.range τ, G (r * τ + t) ω) := by
      rw [show (fun ω ↦ ∑ t ∈ Finset.range τ, G (r * τ + t) ω) =
        ∑ t ∈ Finset.range τ, G (r * τ + t) by funext ω; simp]
      exact Finset.stronglyMeasurable_sum (Finset.range τ) fun t ht ↦
        (hgrad.stronglyMeasurable_G (r * τ + t)).mono
          (ℱ.mono (by have := Finset.mem_range.mp ht; rw [Nat.succ_mul]; omega))
    exact (stronglyMeasurable_kronIdMap (hmix.measurable_W r) hZ).sub (hGsum0.const_smul (τ : ℝ)⁻¹)

/-- `Y (r * τ + t)` is strongly measurable with respect to `preMix r` for every `t < τ`. -/
theorem stronglyMeasurable_Y_preMix (r t : ℕ) (ht : t < τ) :
    StronglyMeasurable[preMix r] (Y (r * τ + t)) := by
  have hsub := (stronglyMeasurable_Y_sub_G hτ hX₀ hmix hgrad hstgt r).mono
    ((ℱ.mono (by omega)).trans (hmix.filtration_le r).1)
  rw [show Y (r * τ + t) = fun ω ↦ (Y (r * τ) ω - G (r * τ) ω) + G (r * τ + t) ω from
    funext fun ω ↦ by rw [Y_local_eq (hstgt ω) r t ht]; abel]
  exact hsub.add (hgrad.stronglyMeasurable_G_preMix r t ht)

end MeasClosure

section DerivedMeasurability

variable {ι E Ω : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {L ρ σ γ : ℝ} {τ : ℕ} (hτ : 1 ≤ τ) {f : ι → E → ℝ} {gradF : ι → E → E}
  (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i))
  {ℱ : Filtration ℕ mΩ} {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
  {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀ : StronglyMeasurable[ℱ 0] (X 0))
  (hmix : HasGraphMixing μ ρ ℱ preMix τ W) (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
  (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω))
include hτ hsmooth hX₀ hmix hgrad hstgt

/-- `upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)` is `ℱ (r * τ)`-strongly
measurable. -/
theorem stronglyMeasurable_upsilon (r : ℕ) :
    StronglyMeasurable[ℱ (r * τ)]
      (fun ω ↦ upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)) := by
  have hsub := stronglyMeasurable_Y_sub_G hτ hX₀ hmix hgrad hstgt r
  have hXr := stronglyMeasurable_X hτ hX₀ hmix hgrad hstgt (r * τ)
  have hst := ((continuous_stackedGrad hsmooth).comp
    ((continuous_consensusVec ι).comp continuous_agentMean)).comp_stronglyMeasurable hXr
  have hproj : StronglyMeasurable[ℱ (r * τ)]
      (fun ω ↦ Matrix.kronIdMap (Matrix.consensusProjMatrix ι)
        (stackedGrad gradF (consensusVec ι (agentMean (X (r * τ) ω))))) := by
    simpa [Matrix.kronIdCLM_apply] using
      (Matrix.kronIdCLM (E := E) (Matrix.consensusProjMatrix ι)).continuous.comp_stronglyMeasurable
        hst
  rw [show (fun ω ↦ upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)) = fun ω ↦
      (Y (r * τ) ω - G (r * τ) ω) + Matrix.kronIdMap (Matrix.consensusProjMatrix ι)
        (stackedGrad gradF (consensusVec ι (agentMean (X (r * τ) ω)))) from
      funext fun ω ↦ upsilon_eq_sub_add_kronIdMap gradF _ _ _]
  exact hsub.add hproj

/-- `driftSum gradF X r τ` is strongly measurable with respect to `preMix r`. -/
theorem stronglyMeasurable_driftSum (r : ℕ) :
    StronglyMeasurable[preMix r] (fun ω ↦ driftSum gradF (fun k ↦ X k ω) r τ) := by
  rw [show (fun ω ↦ driftSum gradF (fun k ↦ X k ω) r τ) = ∑ t ∈ Finset.range τ, fun ω ↦
    stackedGrad gradF (X (r * τ + t) ω) -
      stackedGrad gradF (consensusVec ι (agentMean (X (r * τ) ω)))
    by ext1 ω; simp [driftSum_def]]
  refine Finset.stronglyMeasurable_sum (Finset.range τ) fun t ht ↦ ?_
  have hXt := stronglyMeasurable_X_preMix hτ hX₀ hmix hgrad hstgt r t (Finset.mem_range.mp ht)
  have hX0 : StronglyMeasurable[preMix r] (X (r * τ)) := by
    simpa only [add_zero] using stronglyMeasurable_X_preMix hτ hX₀ hmix hgrad hstgt r 0 hτ
  exact ((continuous_stackedGrad hsmooth).comp_stronglyMeasurable hXt).sub
    (((continuous_stackedGrad hsmooth).comp
      ((continuous_consensusVec ι).comp continuous_agentMean)).comp_stronglyMeasurable hX0)

/-- `noiseSum gradF X G r τ` is strongly measurable with respect to `preMix r`. -/
theorem stronglyMeasurable_noiseSum (r : ℕ) :
    StronglyMeasurable[preMix r]
      (fun ω ↦ noiseSum gradF (fun k ↦ X k ω) (fun k ↦ G k ω) r τ) := by
  rw [show (fun ω ↦ noiseSum gradF (fun k ↦ X k ω) (fun k ↦ G k ω) r τ) =
    ∑ t ∈ Finset.range τ, fun ω ↦ G (r * τ + t) ω - stackedGrad gradF (X (r * τ + t) ω) by
      ext1 ω; simp [noiseSum_def]]
  refine Finset.stronglyMeasurable_sum (Finset.range τ) fun t ht ↦ ?_
  have hlt := Finset.mem_range.mp ht
  exact (hgrad.stronglyMeasurable_G_preMix r t hlt).sub
    ((continuous_stackedGrad hsmooth).comp_stronglyMeasurable
      (stronglyMeasurable_X_preMix hτ hX₀ hmix hgrad hstgt r t hlt))

end DerivedMeasurability

end Papers.arxiv_2512_01732
