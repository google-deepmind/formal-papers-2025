module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Fouque, Tomoyuki Ichiba, Ka Lok
   Lam, "Feynman Formula for Discrete-time Quantum Walks", arXiv:2510.12038 (v2),
   https://arxiv.org/abs/2510.12038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12038.TimeDependentWalks

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Renewal.Exponential.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Hyperbolic Scaling Limit for Time-Dependent Quantum Walks

This file formalizes the continuous-time hyperbolic scaling limit of Section 5.3.1 of
`arXiv:2510.12038v2` for discrete-time quantum walks driven by time-dependent rotation coins
`exp(i ε λ(ε j) σ₁)` with continuous non-negative rate `λ : ℝ≥0 → ℝ`. Because
`ψ_n = W_n ⋯ W_1 ψ_0` reverses the time order of the step coins, the limiting Feynman expectation
`timeInhomScalingSol` is driven by an inhomogeneous càdlàg Poisson process `N` with the
time-reversed intensity `s ↦ λ(t - s)` on `[0, t]`.

## Main declarations

* `Papers.«arxiv-2510.12038».timeInhomScalingSol`,
  `Papers.«arxiv-2510.12038».integrable_timeInhomScalingIntegrand`,
  `Papers.«arxiv-2510.12038».timeInhomScalingSol_eq_of_isInhomCadlagPoissonProcess`:
  continuous-time Feynman expectation `exp(∫_0^t λ(s) ds) 𝔼[i^{N_t} f(Z_t, Y_t)]`, Bochner
  integrability, and path-law invariance across `IsInhomCadlagPoissonProcess` realizations.
* `Papers.«arxiv-2510.12038».timeInhomRotQuantumWalk`,
  `Papers.«arxiv-2510.12038».tendsto_timeInhom_scaling_limit`,
  `Papers.«arxiv-2510.12038».tendsto_timeInhomRot_scaling_limit`: hyperbolic scaling limit as
  `ε → 0⁺` for any continuous non-negative `λ : ℝ≥0 → ℝ` and `ℓ²`-sampled `C₀(ℝ, ℂ)` initial
  profile `f`, proved via canonical Poisson time-change coupling, plateau-height avoidance, and
  dominated convergence.
* `Papers.«arxiv-2510.12038».timeInhomRampRate`,
  `Papers.«arxiv-2510.12038».tentChiralityProfile`,
  `Papers.«arxiv-2510.12038».timeInhomScaling_forward_ne`: explicit strictly positive continuous
  rate `λ` and compactly supported `C₀(ℝ, ℂ)` profile at `(t, y, z) = (2, 0, 1)` showing that the
  forward-intensity process `N ~ λ(s)` disagrees with the reversed-intensity limit `N ~ λ(t - s)`.

## Source correspondence

Formalizes the scaling-limit corollary in Section 5.3.1 of `arXiv:2510.12038v2`:
* Section 5.3.1, Corollary (`Section5.tex` lines 236–245): `timeInhomScalingSol`,
  `tendsto_timeInhom_scaling_limit`, `tendsto_timeInhomRot_scaling_limit`.

## Formalization notes

1. In `Section5.tex` line 239, `[y/z]` is a typographical slip for `[y/\epsilon]` (matching
   Theorem 4.2, `Section4.tex` line 45), and `(\epsilon \lambda(\epsilon j))_{j \in \Z}` restricts
   to step indices `j : ℕ`.
2. In `Section5.tex` lines 237–238, `f(\cdot, \pm 1) \in C_0(\R)` alone does not ensure
   `\psi_0^\epsilon \in \ell^2(\Z \times \{\pm 1\})` (`slowDecayC0` in
   `Papers.«arxiv-2510.12038».ScalingLimit`), so `tendsto_timeInhom_scaling_limit` takes
   `∀ ε, 0 < ε → Memℓp (rescaledInitFun f ε) 2` explicitly.
3. In `Section5.tex` line 241, the limiting Poisson process `(N_t)` is stated with forward
   intensity `\lambda(t)`, whereas step-index reversal in `\psi_n = W_n ⋯ W_1 \psi_0` yields
   reversed intensity `s ↦ \lambda(t - s)` on `[0, t]` (`timeInhomScaling_forward_ne`).
-/

public section

namespace Papers.arxiv_2510_12038

open scoped NNReal ENNReal Nat Topology ZeroAtInfty
open Filter MeasureTheory ProbabilityTheory Set
open TauCeti.Probability

/-! ### Continuous-time inhomogeneous Feynman expectation and law invariance -/

/-- Continuous-time Feynman expectation
`ψ(t, y, z) = exp(∫_0^t λ(s) ds) 𝔼[i^{N_t} f(Z_t, Y_t)]` for rate `lam : ℝ≥0 → ℝ` and initial
profile `f : ℤˣ → C₀(ℝ, ℂ)`. -/
noncomputable def timeInhomScalingSol {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℝ≥0 → Ω → ℕ) (lam : ℝ≥0 → ℝ) (f : ℤˣ → C₀(ℝ, ℂ)) (t : ℝ≥0) (y : ℝ) (z : ℤˣ) : ℂ :=
  Complex.exp ((∫ s in (0 : ℝ)..(t : ℝ), lam s.toNNReal : ℝ) : ℂ) *
    ∫ ω, Complex.I ^ (N t ω) * f (maDirContinuous N z t ω) (telegraphPos N y z t ω) ∂P

theorem timeInhomScalingSol_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℝ≥0 → Ω → ℕ) (lam : ℝ≥0 → ℝ) (f : ℤˣ → C₀(ℝ, ℂ)) (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    timeInhomScalingSol P N lam f t y z =
      Complex.exp ((∫ s in (0 : ℝ)..(t : ℝ), lam s.toNNReal : ℝ) : ℂ) *
        ∫ ω, Complex.I ^ (N t ω) * f (maDirContinuous N z t ω) (telegraphPos N y z t ω) ∂P := by
  rfl

/-- Initial value `ψ(0, y, z) = f z y` for any probability space with `N 0 = 0`. -/
@[simp]
theorem timeInhomScalingSol_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℝ≥0 → Ω → ℕ} (h0 : ∀ ω, N 0 ω = 0)
    (lam : ℝ≥0 → ℝ) (f : ℤˣ → C₀(ℝ, ℂ)) (y : ℝ) (z : ℤˣ) :
    timeInhomScalingSol P N lam f 0 y z = f z y := by
  simp [timeInhomScalingSol_def, h0, maDirContinuous_def]

private noncomputable def c0SupBound (f : ℤˣ → C₀(ℝ, ℂ)) : ℝ := max ‖f 1‖ ‖f (-1)‖

private lemma norm_c0_apply_le (f : ℤˣ → C₀(ℝ, ℂ)) (w : ℤˣ) (u : ℝ) :
    ‖f w u‖ ≤ c0SupBound f := by
  rcases unitsInt_cases w with rfl | rfl
  · exact (ZeroAtInftyContinuousMap.norm_coe_le_norm (f 1) u).trans (le_max_left _ _)
  · exact (ZeroAtInftyContinuousMap.norm_coe_le_norm (f (-1)) u).trans (le_max_right _ _)

private lemma continuous_feynmanEval (f : ℤˣ → C₀(ℝ, ℂ)) (z : ℤˣ) :
    Continuous (fun p : ℕ × ℝ ↦ Complex.I ^ p.1 * f ((-1 : ℤˣ) ^ p.1 * z) p.2) := by
  rw [continuous_prod_of_discrete_left]; intro k; dsimp only; fun_prop

private lemma measurable_telegraphProcess_inhom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {μ : ℝ≥0 → ℝ} (hN : IsInhomCadlagPoissonProcess P N μ) (t : ℝ≥0) :
    Measurable (telegraphProcess N t) := by
  have heq : telegraphProcess N t = pathTelegraph t ∘ (fun ω s ↦ N s ω) := funext fun ω ↦ by
    rw [Function.comp_apply, telegraphProcess_def,
      pathTelegraph_eq_integral (hN.monotone ω) (hN.isCadlag ω) t]
  rw [heq]; exact (measurable_pathTelegraph t).comp (measurable_pi_iff.mpr hN.measurable_eval)

/-- Bochner integrability of the continuous-time Feynman integrand under any
`IsInhomCadlagPoissonProcess`. -/
theorem integrable_timeInhomScalingIntegrand {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {μ : ℝ≥0 → ℝ} (hN : IsInhomCadlagPoissonProcess P N μ)
    (f : ℤˣ → C₀(ℝ, ℂ)) (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    Integrable
      (fun ω ↦ Complex.I ^ (N t ω) * f (maDirContinuous N z t ω) (telegraphPos N y z t ω)) P := by
  have _ := hN.isProbabilityMeasure
  have hm : Measurable (fun ω ↦
      Complex.I ^ (N t ω) * f (maDirContinuous N z t ω) (telegraphPos N y z t ω)) := by
    have hpos_m : Measurable (telegraphPos N y z t) := by
      rw [show telegraphPos N y z t = fun ω ↦ y - ((z : ℤ) : ℝ) * telegraphProcess N t ω from
        funext (telegraphPos_def N y z t)]
      exact measurable_const.sub (measurable_const.mul (measurable_telegraphProcess_inhom hN t))
    have hpair : Measurable (fun ω ↦ (N t ω, telegraphPos N y z t ω)) :=
      (hN.measurable_eval t).prodMk hpos_m
    simpa only [Function.comp_def, maDirContinuous_def] using
      (continuous_feynmanEval f z).measurable.comp hpair
  refine Integrable.of_bound hm.aestronglyMeasurable (c0SupBound f)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  exact norm_c0_apply_le f _ _

/-- Path-law invariance: `timeInhomScalingSol` is identical across all
`IsInhomCadlagPoissonProcess` realizations sharing the same intensity `μ`. -/
theorem timeInhomScalingSol_eq_of_isInhomCadlagPoissonProcess {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {N₁ : ℝ≥0 → Ω₁ → ℕ} {N₂ : ℝ≥0 → Ω₂ → ℕ} {μ : ℝ≥0 → ℝ}
    (h₁ : IsInhomCadlagPoissonProcess P₁ N₁ μ) (h₂ : IsInhomCadlagPoissonProcess P₂ N₂ μ)
    (lam : ℝ≥0 → ℝ) (f : ℤˣ → C₀(ℝ, ℂ)) (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    timeInhomScalingSol P₁ N₁ lam f t y z = timeInhomScalingSol P₂ N₂ lam f t y z := by
  have _ := h₁.isProbabilityMeasure; have _ := h₂.isProbabilityMeasure
  simp only [timeInhomScalingSol_def]; congr 1
  let Φ : (ℝ≥0 → ℕ) → ℂ := fun p ↦
    Complex.I ^ (p t) * f ((-1 : ℤˣ) ^ (p t) * z) (y - ((z : ℤ) : ℝ) * pathTelegraph t p)
  have hΦ : Measurable Φ := by
    have hpair : Measurable (fun p : ℝ≥0 → ℕ ↦ (p t, y - ((z : ℤ) : ℝ) * pathTelegraph t p)) :=
      (measurable_pi_apply t).prodMk
        (measurable_const.sub (measurable_const.mul (measurable_pathTelegraph t)))
    exact (continuous_feynmanEval f z).measurable.comp hpair
  have hid := (h₁.identDistrib_path h₂).comp hΦ
  have heq₁ : (Φ ∘ fun ω s ↦ N₁ s ω) =
      fun ω ↦ Complex.I ^ (N₁ t ω) * f (maDirContinuous N₁ z t ω) (telegraphPos N₁ y z t ω) :=
    funext fun ω ↦ by
      simp [Φ, maDirContinuous_def, telegraphPos_def, telegraphProcess_def,
        pathTelegraph_eq_integral (h₁.monotone ω) (h₁.isCadlag ω) t]
  have heq₂ : (Φ ∘ fun ω s ↦ N₂ s ω) =
      fun ω ↦ Complex.I ^ (N₂ t ω) * f (maDirContinuous N₂ z t ω) (telegraphPos N₂ y z t ω) :=
    funext fun ω ↦ by
      simp [Φ, maDirContinuous_def, telegraphPos_def, telegraphProcess_def,
        pathTelegraph_eq_integral (h₂.monotone ω) (h₂.isCadlag ω) t]
  simpa only [heq₁, heq₂] using hid.integral_eq

/-! ### Time-dependent pure rotation walk and Riemann-sum / plateau lemmas -/

/-- The `n`-step discrete-time quantum walk with time-dependent pure rotation coins
`exp(i θ_m σ₁)`. -/
noncomputable def timeInhomRotQuantumWalk (θ : ℕ → ℝ) (ψ₀ : StateSpace) (n : ℕ) : StateSpace :=
  timeInhomQuantumWalk (fun m _ ↦ rotationCoinUnitary (θ m)) ψ₀ n

theorem timeInhomRotQuantumWalk_def (θ : ℕ → ℝ) (ψ₀ : StateSpace) (n : ℕ) :
    timeInhomRotQuantumWalk θ ψ₀ n =
      timeInhomQuantumWalk (fun m _ ↦ rotationCoinUnitary (θ m)) ψ₀ n := by rfl

@[simp]
theorem timeInhomRotQuantumWalk_zero (θ : ℕ → ℝ) (ψ₀ : StateSpace) :
    timeInhomRotQuantumWalk θ ψ₀ 0 = ψ₀ := by
  rw [timeInhomRotQuantumWalk_def, timeInhomQuantumWalk_zero]

@[simp]
theorem timeInhomRotQuantumWalk_succ (θ : ℕ → ℝ) (ψ₀ : StateSpace) (n : ℕ) :
    timeInhomRotQuantumWalk θ ψ₀ (n + 1) =
      rotWalkOp (θ n) (timeInhomRotQuantumWalk θ ψ₀ n) := by
  rw [timeInhomRotQuantumWalk_def, timeInhomQuantumWalk_succ, rotWalkOp_def, homWalkOp_def]; rfl

@[simp]
theorem norm_timeInhomRotQuantumWalk (θ : ℕ → ℝ) (ψ₀ : StateSpace) (n : ℕ) :
    ‖timeInhomRotQuantumWalk θ ψ₀ n‖ = ‖ψ₀‖ :=
  norm_timeInhomQuantumWalk (fun m _ ↦ rotationCoinUnitary (θ m)) ψ₀ n

/-- `timeInhomRotQuantumWalk` agrees with `timeInhomGeneralQuantumWalk` at `(φ, β, α) = (0, 1, 1)`.
-/
theorem timeInhomRotQuantumWalk_eq_timeInhomGeneralQuantumWalk (θ : ℕ → ℝ) (ψ₀ : StateSpace)
    (n : ℕ) :
    timeInhomRotQuantumWalk θ ψ₀ n =
      timeInhomGeneralQuantumWalk (fun _ ↦ 0) (fun _ ↦ (norm_one : ‖(1 : ℂ)‖ = 1))
        (fun _ ↦ (norm_one : ‖(1 : ℂ)‖ = 1)) θ ψ₀ n := by
  have hcoin : timeInhomGeneralCoin (fun _ ↦ 0) (fun _ ↦ (norm_one : ‖(1 : ℂ)‖ = 1))
      (fun _ ↦ (norm_one : ‖(1 : ℂ)‖ = 1)) θ = fun m _ ↦ rotationCoinUnitary (θ m) := by
    ext m x z w; simp [timeInhomGeneralCoin_coe]
  rw [timeInhomGeneralQuantumWalk_def, hcoin, timeInhomRotQuantumWalk_def]

private lemma tendsto_floor_div_mul (b : ℝ) (hb : 0 ≤ b) :
    Tendsto (fun ε : ℝ ↦ (⌊b / ε⌋₊ : ℝ) * ε) (𝓝[>] 0) (𝓝 b) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε_pos, hε_lt⟩
  have hle : (⌊b / ε⌋₊ : ℝ) * ε ≤ b :=
    (le_div_iff₀ hε_pos).mp (Nat.floor_le (div_nonneg hb hε_pos.le))
  have hlt : b - ε < (⌊b / ε⌋₊ : ℝ) * ε := by
    have hm := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (b / ε)) hε_pos
    rw [add_mul, div_mul_cancel₀ _ hε_pos.ne', one_mul] at hm; linarith
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]; linarith

private lemma tendsto_riemannSum_continuous {g : ℝ → ℝ} (hg : Continuous g) {b : ℝ} (hb : 0 ≤ b)
    {m_seq : ℝ → ℕ} (hm_le : ∀ᶠ ε in 𝓝[>] 0, (m_seq ε : ℝ) * ε ≤ b + 1)
    (hm_lim : Tendsto (fun ε : ℝ ↦ (m_seq ε : ℝ) * ε) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun ε : ℝ ↦ ∑ j ∈ Finset.range (m_seq ε), ε * g ((j : ℝ) * ε))
      (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..b, g u)) := by
  have hraw := tendsto_stepSum_continuous_telegraph hg 0 (-1) b.toNNReal
    (n_path := fun _ : ℝ≥0 ↦ (0 : ℕ)) (IsCadlag.const (c := ((0 : ℕ) : ℝ)))
    (δ_seq := fun ε : ℝ ↦ ε) (m_seq := m_seq) (x_seq := fun ε j ↦ (j : ℝ) * ε)
    (l := 𝓝[>] 0) self_mem_nhdsWithin (tendsto_id.mono_left nhdsWithin_le_nhds)
    (by simpa only [Real.coe_toNNReal _ hb] using hm_le)
    (by simpa only [Real.coe_toNNReal _ hb] using hm_lim)
    ⟨0, le_rfl, by
      filter_upwards [self_mem_nhdsWithin] with ε _ j _
      simp⟩
  have htgt : (∫ s in (0 : ℝ)..(b.toNNReal : ℝ),
      g (0 - ((-1 : ℤˣ) : ℝ) * ∫ u in (0 : ℝ)..(s.toNNReal : ℝ), (-1 : ℝ) ^ (0 : ℕ))) =
      ∫ u in (0 : ℝ)..b, g u := by
    rw [Real.coe_toNNReal _ hb]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le hb] at hs
    simp [Real.coe_toNNReal _ hs.1.le]
  simpa only [htgt] using hraw

private lemma countable_plateau_set {Λ : ℝ≥0 → ℝ≥0} (hΛ : Continuous Λ) (t : ℝ≥0) :
    ({y : ℝ≥0 | 0 < volume {s ∈ Set.Ioc (0 : ℝ) (t : ℝ) | Λ s.toNNReal = y}}).Countable := by
  let E : ℝ≥0 → Set ℝ := fun y ↦ {s ∈ Set.Ioc (0 : ℝ) (t : ℝ) | Λ s.toNNReal = y}
  have hE_meas : ∀ y, MeasurableSet (E y) := fun y ↦
    measurableSet_Ioc.inter ((hΛ.comp continuous_real_toNNReal).measurable
      (measurableSet_singleton y))
  have hsub : {y : ℝ≥0 | 0 < volume (E y)} ⊆
      ⋃ k : ℕ, {y : ℝ≥0 | (1 : ℝ≥0∞) / ((k : ℝ≥0∞) + 1) ≤ volume (E y)} := fun y hy ↦ by
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (ne_of_gt hy)
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    have hinv : (1 : ℝ≥0∞) / ((k : ℝ≥0∞) + 1) ≤ (k : ℝ≥0∞)⁻¹ := by
      rw [one_div]; exact ENNReal.inv_le_inv.mpr (by simp)
    exact hinv.trans hk.le
  refine (Set.countable_iUnion fun k : ℕ ↦ Set.Finite.countable ?_).mono hsub
  by_contra hinf
  obtain ⟨F, hF_sub, hF_card⟩ :=
    Set.Infinite.exists_subset_card_eq hinf (Nat.ceil ((t : ℝ) * ((k : ℝ) + 1)) + 1)
  have hdisj : (F : Set ℝ≥0).PairwiseDisjoint E := fun y₁ _ y₂ _ hne ↦
    Set.disjoint_left.mpr fun s hs₁ hs₂ ↦ hne (hs₁.2.symm.trans hs₂.2)
  have hbi_sub : (⋃ y ∈ F, E y) ⊆ Set.Ioc (0 : ℝ) (t : ℝ) :=
    Set.iUnion₂_subset fun _ _ _ hs ↦ hs.1
  have hsum_le : ∑ y ∈ F, volume (E y) ≤ ENNReal.ofReal (t : ℝ) := by
    rw [← measure_biUnion_finset hdisj fun y _ ↦ hE_meas y]
    exact (measure_mono hbi_sub).trans (by rw [Real.volume_Ioc, sub_zero])
  have hsum_ge : (F.card : ℝ≥0∞) * ((1 : ℝ≥0∞) / ((k : ℝ≥0∞) + 1)) ≤ ∑ y ∈ F, volume (E y) := by
    calc (F.card : ℝ≥0∞) * ((1 : ℝ≥0∞) / ((k : ℝ≥0∞) + 1))
        = ∑ _ ∈ F, (1 : ℝ≥0∞) / ((k : ℝ≥0∞) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ F, volume (E y) := Finset.sum_le_sum fun y hy ↦ hF_sub hy
  have hle_real : ((F.card : ℝ) / ((k : ℝ) + 1)) ≤ (t : ℝ) := by
    have h1 := hsum_ge.trans hsum_le
    rw [show (F.card : ℝ≥0∞) * ((1 : ℝ≥0∞) / ((k : ℝ≥0∞) + 1)) =
      ENNReal.ofReal ((F.card : ℝ) / ((k : ℝ) + 1)) by
        rw [one_div, ENNReal.ofReal_div_of_pos (by positivity),
          ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one,
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_one, div_eq_mul_inv]]
      at h1
    exact (ENNReal.ofReal_le_ofReal_iff t.coe_nonneg).mp h1
  have hgt_real : (t : ℝ) < (F.card : ℝ) / ((k : ℝ) + 1) := by
    rw [lt_div_iff₀ (by positivity), hF_card]
    have hc : (t : ℝ) * ((k : ℝ) + 1) ≤ (Nat.ceil ((t : ℝ) * ((k : ℝ) + 1)) : ℝ) :=
      Nat.le_ceil _
    push_cast; linarith
  exact not_le_of_gt hgt_real hle_real

private lemma ae_avoids_countable_canInterarrival {S : Set ℝ≥0} (hS : S.Countable) :
    ∀ᵐ ω ∂canPoissonMeasure 1, ∀ m : ℕ, arrival canInterarrival (m + 1) ω ∉ S := by
  have hlam : (0 : ℝ≥0) < 1 := zero_lt_one
  have hno_hit : ∀ m : ℕ, ∀ c : ℝ≥0,
      canPoissonMeasure 1 {ω | arrival canInterarrival (m + 1) ω = c} = 0 := fun m c ↦ by
    have hlaw := hasLaw_arrival_gammaMeasure (iIndepFun_canInterarrival hlam)
      (hasLaw_canInterarrival hlam) (Nat.succ_ne_zero m)
    have heq_set : {ω | arrival canInterarrival (m + 1) ω = c} =
        (fun ω ↦ (arrival canInterarrival (m + 1) ω : ℝ)) ⁻¹' {(c : ℝ)} := by
      ext ω; simp [← NNReal.coe_inj]
    rw [heq_set,
      ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton _),
      hlaw.map_eq, gammaMeasure_eq_withDensity_ofReal,
      withDensity_apply _ (measurableSet_singleton _), Measure.restrict_singleton,
      Real.volume_singleton, zero_smul, lintegral_zero_measure]
  refine ae_all_iff.mpr fun m ↦ ae_iff.mpr ?_
  have hsub : {ω | ¬ arrival canInterarrival (m + 1) ω ∉ S} =
      ⋃ c ∈ S, {ω | arrival canInterarrival (m + 1) ω = c} := by
    ext ω; simp
  rw [hsub]
  exact (measure_biUnion_null_iff hS).mpr fun c _ ↦ hno_hit m c

private lemma eventually_canPoissonCount_eq_of_ne_arrival {ω : ℕ → ℝ≥0}
    (hω : Tendsto (fun n ↦ arrival canInterarrival n ω) atTop atTop)
    {c : ℝ≥0} (hne : ∀ m : ℕ, arrival canInterarrival (m + 1) ω ≠ c)
    {g : ℝ → ℝ≥0} (hg : Tendsto g (𝓝[>] 0) (𝓝 c)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, canPoissonCount (g ε) ω = canPoissonCount c ω := by
  let k : ℕ := canPoissonCount c ω
  have hk_iff : arrival canInterarrival k ω ≤ c ∧ c < arrival canInterarrival (k + 1) ω := by
    have hc : renewalCountNat canInterarrival c ω = k := by rw [← canPoissonCount_def]
    exact (renewalCountNat_eq_iff hω).mp hc
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ c) with rfl | hc_pos
  · filter_upwards [hg.eventually (gt_mem_nhds hk_iff.2)] with ε hε_lt
    change canPoissonCount (g ε) ω = k
    rw [canPoissonCount_def]
    exact (renewalCountNat_eq_iff hω).mpr ⟨hk_iff.1.trans (zero_le : (0 : ℝ≥0) ≤ g ε), hε_lt⟩
  · have hk_lt : arrival canInterarrival k ω < c := by
      rcases k with _ | m
      · simpa using hc_pos
      · exact lt_of_le_of_ne hk_iff.1 (hne m)
    filter_upwards [hg.eventually (Ioo_mem_nhds hk_lt hk_iff.2)] with ε ⟨h1, h2⟩
    change canPoissonCount (g ε) ω = k
    rw [canPoissonCount_def]
    exact (renewalCountNat_eq_iff hω).mpr ⟨h1.le, h2⟩

/-! ### Section 5.3.1 Corollary: Hyperbolic scaling limit for time-dependent rotation walks -/

/-- Hyperbolic quantum scaling limit (Section 5.3.1): for any continuous non-negative rate
`lam : ℝ≥0 → ℝ`, initial profile `f : ℤˣ → C₀(ℝ, ℂ)` with `ℓ²` lattice samplings `hf`, and
time-reversed inhomogeneous càdlàg Poisson process `hN : IsInhomCadlagPoissonProcess P N
(fun s ↦ lam (t - s))`, the rescaled time-dependent rotation walk converges pointwise to
`timeInhomScalingSol P N lam f t y z` as `ε → 0⁺`. -/
theorem tendsto_timeInhom_scaling_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0 → ℝ} (hlam_cont : Continuous lam)
    (hlam_nn : ∀ u, 0 ≤ lam u) (t : ℝ≥0)
    (hN : IsInhomCadlagPoissonProcess P N (fun s ↦ lam (t - s)))
    (f : ℤˣ → C₀(ℝ, ℂ)) (hf : ∀ ε, 0 < ε → Memℓp (rescaledInitFun f ε) 2)
    (y : ℝ) (z : ℤˣ) :
    Tendsto (fun ε : ℝ ↦ if hε : 0 < ε then
        timeInhomGeneralQuantumWalk (fun _ ↦ 0) (fun _ ↦ (norm_one : ‖(1 : ℂ)‖ = 1))
          (fun _ ↦ (norm_one : ‖(1 : ℂ)‖ = 1))
          (fun j ↦ ε * lam (Real.toNNReal ((j : ℝ) * ε)))
          (rescaledInitState f ε (hf ε hε)) ⌊(t : ℝ) / ε⌋₊ (⌊y / ε⌋, z) else 0)
      (𝓝[>] 0) (𝓝 (timeInhomScalingSol P N lam f t y z)) := by
  have _ := hN.isProbabilityMeasure
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
  · rw [timeInhomScalingSol_zero P hN.zero_at_zero]
    have hy_lim : Tendsto (fun ε : ℝ ↦ ε * (⌊y / ε⌋ : ℝ)) (𝓝[>] 0) (𝓝 y) := by
      refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε_pos, hε_lt⟩
      have hm1 := mul_le_mul_of_nonneg_left (Int.floor_le (y / ε)) hε_pos.le
      have hm2 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (y / ε)) hε_pos
      rw [mul_div_cancel₀ _ hε_pos.ne'] at hm1 hm2
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
    refine ((map_continuous (f z)).tendsto y |>.comp hy_lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    replace hε : 0 < ε := hε
    simp [hε, rescaledInitState_apply]
  have hμ_cont : Continuous (fun s : ℝ≥0 ↦ lam (t - s)) :=
    hlam_cont.comp (continuous_const.sub continuous_id)
  have hμ_nn : ∀ s, 0 ≤ lam (t - s) := fun s ↦ hlam_nn (t - s)
  let μ : ℝ≥0 → ℝ := fun s ↦ lam (t - s)
  have hcan1 := isCadlagPoissonProcess_canPoissonCount (zero_lt_one : (0 : ℝ≥0) < 1)
  have _ := isProbabilityMeasure_canPoissonMeasure (zero_lt_one : (0 : ℝ≥0) < 1)
  have hcan_inhom := isInhomCadlagPoissonProcess_inhomCanCount hμ_cont hμ_nn
  rw [timeInhomScalingSol_eq_of_isInhomCadlagPoissonProcess hN hcan_inhom]
  let θ_eps : ℝ → ℕ → ℝ≥0 := fun ε m ↦ Real.toNNReal (ε * lam (Real.toNNReal ((m : ℝ) * ε)))
  let a_eps : ℝ → ℕ → ℝ≥0 := fun ε k ↦
    ∑ r ∈ Finset.range k, (if r < ⌊(t : ℝ) / ε⌋₊ then θ_eps ε (⌊(t : ℝ) / ε⌋₊ - 1 - r) else 1)
  have ha_mono (ε : ℝ) : Monotone (a_eps ε) := monotone_nat_of_le_succ fun k ↦ by
    dsimp only [a_eps]; rw [Finset.sum_range_succ]; exact le_self_add
  let discInc : ℝ → ℕ → (ℕ → ℝ≥0) → ℕ := fun ε j ω ↦
    canPoissonCount (a_eps ε (j + 1)) ω - canPoissonCount (a_eps ε j) ω
  have hdisc_sum (ε : ℝ) (k : ℕ) (ω : ℕ → ℝ≥0) :
      ∑ j ∈ Finset.range k, discInc ε j ω = canPoissonCount (a_eps ε k) ω := by
    induction k with
    | zero => simp [a_eps, hcan1.zero_at_zero ω]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      exact Nat.add_sub_of_le (hcan1.monotone ω (ha_mono ε (Nat.le_succ k)))
  have hθ_coe {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
      (θ_eps ε m : ℝ) = ε * lam (Real.toNNReal ((m : ℝ) * ε)) :=
    Real.coe_toNNReal _ (mul_nonneg hε.le (hlam_nn _))
  have ha_sum_eq (ε : ℝ) {k : ℕ} (hk : k ≤ ⌊(t : ℝ) / ε⌋₊) :
      a_eps ε k + ∑ j ∈ Finset.range (⌊(t : ℝ) / ε⌋₊ - k), θ_eps ε j =
        ∑ j ∈ Finset.range ⌊(t : ℝ) / ε⌋₊, θ_eps ε j := by
    let n := ⌊(t : ℝ) / ε⌋₊
    have h1 : a_eps ε k = ∑ r ∈ Finset.range k, θ_eps ε (n - 1 - r) :=
      Finset.sum_congr rfl fun r hr ↦ by
        split_ifs with h
        · rfl
        · exact absurd ((Finset.mem_range.mp hr).trans_le hk) h
    have h2 : ∑ j ∈ Finset.range (n - k), θ_eps ε j =
        ∑ r ∈ Finset.range (n - k), θ_eps ε (n - 1 - (k + r)) := by
      rw [← Finset.sum_range_reflect (fun j ↦ θ_eps ε j) (n - k)]
      exact Finset.sum_congr rfl fun r hr ↦ by
        have hr' := Finset.mem_range.mp hr
        rw [show n - k - 1 - r = n - 1 - (k + r) by omega]
    have hpart := Finset.sum_range_add (fun r ↦ θ_eps ε (n - 1 - r)) k (n - k)
    rw [Nat.add_sub_of_le hk, Finset.sum_range_reflect (fun j ↦ θ_eps ε j) n] at hpart
    rw [h1, h2, ← hpart]
  let F_int : ℝ → (ℕ → ℝ≥0) → ℂ := fun ε ω ↦ if 0 < ε then
    Complex.I ^ (maState (discInc ε) ⌊(t : ℝ) / ε⌋₊ ω).val *
      f (maDir (discInc ε) z ⌊(t : ℝ) / ε⌋₊ ω)
        (ε * (maPos (discInc ε) ⌊y / ε⌋ z ⌊(t : ℝ) / ε⌋₊ ω : ℝ)) else 0
  have hF_rep : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (if hε : 0 < ε then
          timeInhomGeneralQuantumWalk (fun _ ↦ 0) (fun _ ↦ (norm_one : ‖(1 : ℂ)‖ = 1))
            (fun _ ↦ (norm_one : ‖(1 : ℂ)‖ = 1))
            (fun j ↦ ε * lam (Real.toNNReal ((j : ℝ) * ε)))
            (rescaledInitState f ε (hf ε hε)) ⌊(t : ℝ) / ε⌋₊ (⌊y / ε⌋, z) else 0) =
        Complex.exp ((∑ j ∈ Finset.range ⌊(t : ℝ) / ε⌋₊, (θ_eps ε j : ℝ) : ℝ) : ℂ) *
          ∫ ω, F_int ε ω ∂canPoissonMeasure 1 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    replace hε : 0 < ε := hε
    simp only [hε, ↓reduceDIte]
    let n := ⌊(t : ℝ) / ε⌋₊
    have hind : iIndepFun (fun j : Fin n ↦ discInc ε j.1) (canPoissonMeasure 1) :=
      (hcan1.hasIndepIncrements.nat (ha_mono ε)).precomp Fin.val_injective
    have hlaw : ∀ j : Fin n, HasLaw (discInc ε j.1)
        (poissonMeasure (θ_eps ε (n - 1 - j.1))) (canPoissonMeasure 1) := fun j ↦ by
      have hrate : (1 : ℝ≥0) * (a_eps ε (j.1 + 1) - a_eps ε j.1) = θ_eps ε (n - 1 - j.1) := by
        rw [one_mul]; dsimp only [a_eps]; rw [Finset.sum_range_succ, add_tsub_cancel_left]
        dsimp only [n]
        split_ifs with h
        · rfl
        · exact absurd j.2 h
      simpa only [hrate] using hcan1.hasLaw_sub (ha_mono ε (Nat.le_succ j.1))
    have hθ_fn :
        (fun m : ℕ ↦ (θ_eps ε m : ℝ)) = fun m : ℕ ↦ ε * lam (Real.toNNReal ((m : ℝ) * ε)) :=
      funext (hθ_coe hε)
    rw [← hθ_fn, feynman_formula_timeInhom_generalCoin (fun _ ↦ 0)
      (fun _ ↦ (norm_one : ‖(1 : ℂ)‖ = 1)) (fun _ ↦ (norm_one : ‖(1 : ℂ)‖ = 1))
      (θ_eps ε) n (discInc ε) hind hlaw (rescaledInitState f ε (hf ε hε)) ⌊y / ε⌋ z]
    congr 1
    · congr 1; dsimp only [n]; simp [Complex.ofReal_sum]
    · refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      simp [F_int, hε, n, rescaledInitState_apply]
  refine Tendsto.congr' (EventuallyEq.symm hF_rep) ?_
  rw [timeInhomScalingSol_def]
  have hfl_t := tendsto_floor_div_mul (t : ℝ) t.coe_nonneg
  have hg_cont : Continuous (fun u : ℝ ↦ lam u.toNNReal) := hlam_cont.comp continuous_real_toNNReal
  have hpref_lim : Tendsto (fun ε : ℝ ↦ ∑ j ∈ Finset.range ⌊(t : ℝ) / ε⌋₊, (θ_eps ε j : ℝ))
      (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..(t : ℝ), lam s.toNNReal)) := by
    refine (tendsto_riemannSum_continuous hg_cont t.coe_nonneg ?_ hfl_t).congr' ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      replace hε : 0 < ε := hε
      have hle : (⌊(t : ℝ) / ε⌋₊ : ℝ) * ε ≤ (t : ℝ) :=
        (le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg t.coe_nonneg hε.le))
      change (⌊(t : ℝ) / ε⌋₊ : ℝ) * ε ≤ (t : ℝ) + 1
      linarith
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Finset.sum_congr rfl fun j _ ↦ (hθ_coe hε j).symm
  refine Tendsto.mul ((Complex.continuous_exp.tendsto _).comp
    ((Complex.continuous_ofReal.tendsto _).comp hpref_lim)) ?_
  let Λ : ℝ≥0 → ℝ≥0 := inhomIntensity μ 0
  have ha_lim : ∀ s ∈ Set.Icc (0 : ℝ) (t : ℝ),
      Tendsto (fun ε : ℝ ↦ a_eps ε ⌊s / ε⌋₊) (𝓝[>] 0) (𝓝 (Λ s.toNNReal)) := fun s hs ↦ by
    have hfl_s := tendsto_floor_div_mul s hs.1
    have hfl_ts : Tendsto (fun ε : ℝ ↦ ((⌊(t : ℝ) / ε⌋₊ - ⌊s / ε⌋₊ : ℕ) : ℝ) * ε)
        (𝓝[>] 0) (𝓝 ((t : ℝ) - s)) := by
      refine (hfl_t.sub hfl_s).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      replace hε : 0 < ε := hε
      have hle_n : ⌊s / ε⌋₊ ≤ ⌊(t : ℝ) / ε⌋₊ :=
        Nat.floor_mono (div_le_div_of_nonneg_right hs.2 hε.le)
      rw [Nat.cast_sub hle_n, sub_mul]
    have hsub_le : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        ((⌊(t : ℝ) / ε⌋₊ - ⌊s / ε⌋₊ : ℕ) : ℝ) * ε ≤ ((t : ℝ) - s) + 1 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε_pos, hε_lt⟩
      have hle_t : (⌊(t : ℝ) / ε⌋₊ : ℝ) * ε ≤ (t : ℝ) :=
        (le_div_iff₀ hε_pos).mp (Nat.floor_le (div_nonneg t.coe_nonneg hε_pos.le))
      have hlt_s : s - ε < (⌊s / ε⌋₊ : ℝ) * ε := by
        have hm := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (s / ε)) hε_pos
        rw [add_mul, div_mul_cancel₀ _ hε_pos.ne', one_mul] at hm; linarith
      have hle_n : ⌊s / ε⌋₊ ≤ ⌊(t : ℝ) / ε⌋₊ :=
        Nat.floor_mono (div_le_div_of_nonneg_right hs.2 hε_pos.le)
      rw [Nat.cast_sub hle_n, sub_mul]
      linarith
    have hrem_lim : Tendsto
        (fun ε : ℝ ↦ ∑ j ∈ Finset.range (⌊(t : ℝ) / ε⌋₊ - ⌊s / ε⌋₊), (θ_eps ε j : ℝ))
        (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..((t : ℝ) - s), lam u.toNNReal)) := by
      refine (tendsto_riemannSum_continuous hg_cont (sub_nonneg.mpr hs.2) hsub_le hfl_ts).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Finset.sum_congr rfl fun j _ ↦ (hθ_coe hε j).symm
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 ((t : ℝ) - s))
      (hg_cont.intervalIntegrable (μ := volume) ((t : ℝ) - s) (t : ℝ))
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ lam u.toNNReal) (t : ℝ) (a := (0 : ℝ)) (b := s)
    simp only [sub_zero] at hcomp
    have hμ_eq : ∫ u in (0 : ℝ)..(s.toNNReal : ℝ), μ u.toNNReal =
        ∫ u in ((t : ℝ) - s)..(t : ℝ), lam u.toNNReal := by
      rw [Real.coe_toNNReal _ hs.1, ← hcomp]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
      rw [uIoc_of_le hs.1] at hu
      have hut : 0 ≤ (t : ℝ) - u := by linarith [hu.2, hs.2]
      have hsub_nn : t - u.toNNReal = ((t : ℝ) - u).toNNReal := NNReal.coe_injective <| by
        rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans hs.2)),
          Real.coe_toNNReal _ hu.1.le, Real.coe_toNNReal _ hut]
      dsimp only [μ]; rw [hsub_nn]
    have hreal_lim : Tendsto (fun ε : ℝ ↦ (a_eps ε ⌊s / ε⌋₊ : ℝ)) (𝓝[>] 0)
        (𝓝 (∫ u in (0 : ℝ)..(s.toNNReal : ℝ), μ u.toNNReal)) := by
      have hdiff_eq :
          (fun ε : ℝ ↦ (∑ j ∈ Finset.range ⌊(t : ℝ) / ε⌋₊, (θ_eps ε j : ℝ)) -
            ∑ j ∈ Finset.range (⌊(t : ℝ) / ε⌋₊ - ⌊s / ε⌋₊), (θ_eps ε j : ℝ)) =ᶠ[𝓝[>] 0]
          fun ε : ℝ ↦ (a_eps ε ⌊s / ε⌋₊ : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        replace hε : 0 < ε := hε
        have hle_n : ⌊s / ε⌋₊ ≤ ⌊(t : ℝ) / ε⌋₊ :=
          Nat.floor_mono (div_le_div_of_nonneg_right hs.2 hε.le)
        have heq := congr_arg NNReal.toReal (ha_sum_eq ε hle_n)
        push_cast at heq
        linarith
      simpa only [← hadj, add_sub_cancel_left, hμ_eq] using (hpref_lim.sub hrem_lim).congr' hdiff_eq
    have hnn_lim := (continuous_real_toNNReal.tendsto _).comp hreal_lim
    rw [show Λ s.toNNReal = Real.toNNReal (∫ u in (0 : ℝ)..(s.toNNReal : ℝ), μ u.toNNReal) by
      rw [show Λ = inhomIntensity μ 0 from rfl, inhomIntensity_def, NNReal.coe_zero]]
    simpa only [Function.comp_def, Real.toNNReal_coe] using hnn_lim
  have hΛ_cont : Continuous Λ := by
    have hprim : Continuous (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, μ u.toNNReal) :=
      intervalIntegral.continuous_primitive
        (fun a b ↦ (hμ_cont.comp continuous_real_toNNReal).intervalIntegrable a b) 0
    have heq_Λ : Λ = fun s : ℝ≥0 ↦ Real.toNNReal (∫ u in (0 : ℝ)..(s : ℝ), μ u.toNNReal) :=
      funext fun s ↦ inhomIntensity_def μ 0 s
    rw [heq_Λ]
    exact continuous_real_toNNReal.comp (hprim.comp NNReal.continuous_coe)
  let P_set : Set ℝ≥0 :=
    {c : ℝ≥0 | 0 < volume {s ∈ Set.Ioc (0 : ℝ) (t : ℝ) | Λ s.toNNReal = c}}
  have hP_count : P_set.Countable := countable_plateau_set hΛ_cont t
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ c0SupBound f) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    replace hε : 0 < ε := hε
    have hm_disc : ∀ j, Measurable (discInc ε j) :=
      fun j ↦ (hcan1.measurable_eval _).sub (hcan1.measurable_eval _)
    have hm_sum : Measurable (fun ω ↦ ∑ j ∈ Finset.range ⌊(t : ℝ) / ε⌋₊, discInc ε j ω) :=
      Finset.measurable_sum _ fun j _ ↦ hm_disc j
    have hm_pos : Measurable (fun ω ↦
        ε * ((⌊y / ε⌋ - (z : ℤ) * maAdditive (discInc ε) ⌊(t : ℝ) / ε⌋₊ ω : ℤ) : ℝ)) := by
      simp only [maAdditive_def]
      refine measurable_const.mul
        ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp (measurable_const.sub
          (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_))))
      simp only [maState_def]
      exact (Measurable.of_discrete (f := fun k : ℕ ↦ (-1 : ℤ) ^ ((k : ZMod 4).val))).comp
        (Finset.measurable_sum _ fun i _ ↦ hm_disc i)
    have heq_F : F_int ε = fun ω ↦
        (fun p : ℕ × ℝ ↦ Complex.I ^ p.1 * f ((-1 : ℤˣ) ^ p.1 * z) p.2)
          (∑ j ∈ Finset.range ⌊(t : ℝ) / ε⌋₊, discInc ε j ω,
            ε * ((⌊y / ε⌋ - (z : ℤ) * maAdditive (discInc ε) ⌊(t : ℝ) / ε⌋₊ ω : ℤ) : ℝ)) := by
      ext ω
      simp only [F_int, hε, ↓reduceIte, complex_I_pow_maState, maPos_eq_sub_mul_maAdditive,
        maDir_eq_neg_one_pow_sum]
    rw [heq_F]
    exact ((continuous_feynmanEval f z).measurable.comp (hm_sum.prodMk hm_pos)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    replace hε : 0 < ε := hε
    refine Eventually.of_forall fun ω ↦ ?_
    simp only [F_int, hε, ↓reduceIte, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    exact norm_c0_apply_le f _ _
  · have ht_ev : ∀ᵐ ω ∂canPoissonMeasure 1, ∀ᶠ ε : ℝ in 𝓝[>] 0,
        canPoissonCount (a_eps ε ⌊(t : ℝ) / ε⌋₊) ω = inhomCanCount μ t ω := by
      have ha_t := ha_lim (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩
      rw [Real.toNNReal_coe] at ha_t
      simpa only [inhomCanCount_def] using
        ae_eventually_canPoissonCount_tendsto (zero_lt_one : (0 : ℝ≥0) < 1) ha_t
    filter_upwards [ae_tendsto_arrival_canInterarrival (zero_lt_one : (0 : ℝ≥0) < 1),
      ae_avoids_countable_canInterarrival hP_count, ht_ev] with ω hω_arr hω_plat hω_t
    have htele_lim : Tendsto
        (fun ε : ℝ ↦ ε * (maAdditive (discInc ε) ⌊(t : ℝ) / ε⌋₊ ω : ℝ))
        (𝓝[>] 0) (𝓝 (telegraphProcess (inhomCanCount μ) t ω)) := by
      let h_fun : ℝ → ℝ → ℝ := fun ε s ↦
        ∑ j ∈ Finset.range ⌊(t : ℝ) / ε⌋₊,
          (Set.Ico ((j : ℝ) * ε) (((j + 1 : ℕ) : ℝ) * ε)).indicator
            (fun _ ↦ (-1 : ℝ) ^ (canPoissonCount (a_eps ε j) ω)) s
      have h_int_eq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
          ε * (maAdditive (discInc ε) ⌊(t : ℝ) / ε⌋₊ ω : ℝ) =
            ∫ s in Set.Ico (0 : ℝ) (t : ℝ), h_fun ε s := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        replace hε : 0 < ε := hε
        let n := ⌊(t : ℝ) / ε⌋₊
        have hma_eq : ε * (maAdditive (discInc ε) n ω : ℝ) =
            ∑ j ∈ Finset.range n, ε * (-1 : ℝ) ^ (canPoissonCount (a_eps ε j) ω) := by
          rw [maAdditive_def, Int.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hm : (-1 : ℤ) ^ (maState (discInc ε) j ω).val =
              (-1 : ℤ) ^ (∑ i ∈ Finset.range j, discInc ε i ω) := by
            have h := congr_arg Units.val
              (neg_one_unitsInt_pow_zmod4 (∑ i ∈ Finset.range j, discInc ε i ω))
            simpa only [maState_def, neg_one_pow_unitsInt] using h
          rw [hm, hdisc_sum ε j ω]; push_cast; rfl
        rw [hma_eq]
        have hint_j : ∀ j ∈ Finset.range n,
            IntegrableOn (fun s ↦ (Set.Ico ((j : ℝ) * ε) (((j + 1 : ℕ) : ℝ) * ε)).indicator
              (fun _ ↦ (-1 : ℝ) ^ (canPoissonCount (a_eps ε j) ω)) s)
              (Set.Ico (0 : ℝ) (t : ℝ)) volume := fun j _ ↦
          IntegrableOn.of_bound
            ((measure_mono Set.Ico_subset_Icc_self).trans_lt measure_Icc_lt_top)
            (Measurable.indicator measurable_const measurableSet_Ico).aestronglyMeasurable 1
            (Eventually.of_forall fun s ↦ by
              rw [Set.indicator_apply]; split_ifs <;> simp)
        rw [integral_finsetSum _ hint_j]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j + 1 ≤ n := Finset.mem_range.mp hj
        have hn_le : (n : ℝ) * ε ≤ (t : ℝ) :=
          (le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg t.coe_nonneg hε.le))
        have hsub : Set.Ico ((j : ℝ) * ε) (((j + 1 : ℕ) : ℝ) * ε) ⊆ Set.Ico (0 : ℝ) (t : ℝ) :=
          fun s hs ↦ ⟨(by positivity : (0 : ℝ) ≤ (j : ℝ) * ε).trans hs.1,
            hs.2.trans_le ((mul_le_mul_of_nonneg_right (by exact_mod_cast hjn) hε.le).trans hn_le)⟩
        rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr hsub,
          setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le (by push_cast; linarith),
          show ((j + 1 : ℕ) : ℝ) * ε - (j : ℝ) * ε = ε by push_cast; ring]
      refine Tendsto.congr' (EventuallyEq.symm h_int_eq) ?_
      have htele_Ico : telegraphProcess (inhomCanCount μ) t ω =
          ∫ s in Set.Ico (0 : ℝ) (t : ℝ), (-1 : ℝ) ^ (inhomCanCount μ s.toNNReal ω) := by
        rw [telegraphProcess_def, intervalIntegral.integral_of_le t.coe_nonneg,
          Measure.restrict_congr_set Ico_ae_eq_Ioc]
      rw [htele_Ico]
      have _ : Fact (volume (Set.Ico (0 : ℝ) (t : ℝ)) < ⊤) :=
        ⟨(measure_mono Set.Ico_subset_Icc_self).trans_lt measure_Icc_lt_top⟩
      refine tendsto_integral_filter_of_dominated_convergence
        (μ := volume.restrict (Set.Ico (0 : ℝ) (t : ℝ)))
        (fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
      · filter_upwards [self_mem_nhdsWithin] with ε _
        refine (Finset.measurable_sum _ fun j _ ↦
          Measurable.indicator measurable_const measurableSet_Ico).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        replace hε : 0 < ε := hε
        refine Eventually.of_forall fun s ↦ ?_
        dsimp only [h_fun]
        by_cases hs0 : 0 ≤ s ∧ s < (⌊(t : ℝ) / ε⌋₊ : ℝ) * ε
        · have hj_lt : ⌊s / ε⌋₊ < ⌊(t : ℝ) / ε⌋₊ :=
            (Nat.floor_lt (div_nonneg hs0.1 hε.le)).mpr ((div_lt_iff₀ hε).mpr hs0.2)
          have hsum_single :
              ∑ j ∈ Finset.range ⌊(t : ℝ) / ε⌋₊,
                (Set.Ico ((j : ℝ) * ε) (((j + 1 : ℕ) : ℝ) * ε)).indicator
                  (fun _ ↦ (-1 : ℝ) ^ (canPoissonCount (a_eps ε j) ω)) s =
              (-1 : ℝ) ^ (canPoissonCount (a_eps ε ⌊s / ε⌋₊) ω) := by
            rw [Finset.sum_eq_single ⌊s / ε⌋₊]
            · have hs_in :
                  s ∈ Set.Ico ((⌊s / ε⌋₊ : ℝ) * ε) (((⌊s / ε⌋₊ + 1 : ℕ) : ℝ) * ε) := by
                refine ⟨(le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg hs0.1 hε.le)), ?_⟩
                have hm := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (s / ε)) hε
                rw [div_mul_cancel₀ _ hε.ne'] at hm
                push_cast; exact hm
              exact Set.indicator_of_mem hs_in _
            · intro j _ hne
              rw [Set.indicator_of_notMem]
              intro ⟨h1, h2⟩
              apply hne
              exact ((Nat.floor_eq_iff (div_nonneg hs0.1 hε.le)).mpr
                ⟨(le_div_iff₀ hε).mpr h1,
                  (div_lt_iff₀ hε).mpr (by push_cast at h2; exact h2)⟩).symm
            · intro hmem; exact absurd (Finset.mem_range.mpr hj_lt) hmem
          rw [hsum_single]; simp
        · have hzero :
              ∑ j ∈ Finset.range ⌊(t : ℝ) / ε⌋₊,
                (Set.Ico ((j : ℝ) * ε) (((j + 1 : ℕ) : ℝ) * ε)).indicator
                  (fun _ ↦ (-1 : ℝ) ^ (canPoissonCount (a_eps ε j) ω)) s = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rw [Set.indicator_of_notMem]
              intro ⟨h1, h2⟩
              apply hs0
              have hjn : j + 1 ≤ ⌊(t : ℝ) / ε⌋₊ := Finset.mem_range.mp hj
              exact ⟨(by positivity : (0 : ℝ) ≤ (j : ℝ) * ε).trans h1,
                h2.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hjn) hε.le)⟩
          rw [hzero]; simp
      · have hbad_null : volume (⋃ m : ℕ,
            {s ∈ Set.Ioc (0 : ℝ) (t : ℝ) | Λ s.toNNReal = arrival canInterarrival (m + 1) ω}) =
            0 :=
          measure_iUnion_null fun m ↦ le_bot_iff.mp (not_lt.mp fun hlt ↦ hω_plat m hlt)
        have hbad_ae : ∀ᵐ s ∂(volume.restrict (Set.Ico (0 : ℝ) (t : ℝ))),
            s ∈ Set.Ioo (0 : ℝ) (t : ℝ) ∧
              ∀ m : ℕ, arrival canInterarrival (m + 1) ω ≠ Λ s.toNNReal := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm, ae_restrict_iff' measurableSet_Ioo]
          have hae_not : ∀ᵐ s ∂volume, s ∉ ⋃ m : ℕ,
              {s ∈ Set.Ioc (0 : ℝ) (t : ℝ) | Λ s.toNNReal = arrival canInterarrival (m + 1) ω} :=
            ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_not.mp hx) hbad_null)
          filter_upwards [hae_not] with s hs hs_oo
          refine ⟨hs_oo, fun m heq ↦
            hs (Set.mem_iUnion.mpr ⟨m, ⟨hs_oo.1, hs_oo.2.le⟩, heq.symm⟩)⟩
        filter_upwards [hbad_ae] with s ⟨hs_oo, hs_ne⟩
        have hev_lt : ∀ᶠ ε : ℝ in 𝓝[>] 0, s < (⌊(t : ℝ) / ε⌋₊ : ℝ) * ε :=
          hfl_t.eventually (lt_mem_nhds hs_oo.2)
        have hev_cnt := eventually_canPoissonCount_eq_of_ne_arrival hω_arr hs_ne
          (ha_lim s ⟨hs_oo.1.le, hs_oo.2.le⟩)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin, hev_lt, hev_cnt] with ε hε hslt hcnt
        replace hε : 0 < ε := hε
        have hj_lt : ⌊s / ε⌋₊ < ⌊(t : ℝ) / ε⌋₊ :=
          (Nat.floor_lt (div_nonneg hs_oo.1.le hε.le)).mpr ((div_lt_iff₀ hε).mpr hslt)
        have hs_in : s ∈ Set.Ico ((⌊s / ε⌋₊ : ℝ) * ε) (((⌊s / ε⌋₊ + 1 : ℕ) : ℝ) * ε) := by
          refine ⟨(le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg hs_oo.1.le hε.le)), ?_⟩
          have hm := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (s / ε)) hε
          rw [div_mul_cancel₀ _ hε.ne'] at hm
          push_cast; exact hm
        dsimp only [h_fun]
        rw [Finset.sum_eq_single ⌊s / ε⌋₊]
        · rw [Set.indicator_of_mem hs_in, inhomCanCount_def, hcnt]
        · intro j _ hne
          rw [Set.indicator_of_notMem]
          intro ⟨h1, h2⟩
          apply hne
          exact ((Nat.floor_eq_iff (div_nonneg hs_oo.1.le hε.le)).mpr
            ⟨(le_div_iff₀ hε).mpr h1,
              (div_lt_iff₀ hε).mpr (by push_cast at h2; exact h2)⟩).symm
        · intro hmem; exact absurd (Finset.mem_range.mpr hj_lt) hmem
    have hy_lim : Tendsto (fun ε : ℝ ↦ ε * (⌊y / ε⌋ : ℝ)) (𝓝[>] 0) (𝓝 y) := by
      refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε_pos, hε_lt⟩
      have hm1 := mul_le_mul_of_nonneg_left (Int.floor_le (y / ε)) hε_pos.le
      have hm2 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (y / ε)) hε_pos
      rw [mul_div_cancel₀ _ hε_pos.ne'] at hm1 hm2
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
    have hpos_lim : Tendsto (fun ε : ℝ ↦
        ε * (maPos (discInc ε) ⌊y / ε⌋ z ⌊(t : ℝ) / ε⌋₊ ω : ℝ))
        (𝓝[>] 0) (𝓝 (telegraphPos (inhomCanCount μ) y z t ω)) := by
      have hsub := hy_lim.sub (htele_lim.const_mul ((z : ℤ) : ℝ))
      rw [telegraphPos_def]
      refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      rw [maPos_eq_sub_mul_maAdditive]; push_cast; ring
    have hcont := ((map_continuous (f (maDirContinuous (inhomCanCount μ) z t ω))).tendsto _).comp
      hpos_lim
    have hmul := tendsto_const_nhds (x := Complex.I ^ (inhomCanCount μ t ω)).mul hcont
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hω_t] with ε hε heq_cnt
    replace hε : 0 < ε := hε
    simp only [Function.comp_def, F_int, hε, ↓reduceIte, complex_I_pow_maState,
      maDir_eq_neg_one_pow_sum, hdisc_sum ε ⌊(t : ℝ) / ε⌋₊ ω, heq_cnt, maDirContinuous_def]

/-- Equivalent form of `tendsto_timeInhom_scaling_limit` stated directly for
`timeInhomRotQuantumWalk`. -/
theorem tendsto_timeInhomRot_scaling_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0 → ℝ} (hlam_cont : Continuous lam)
    (hlam_nn : ∀ u, 0 ≤ lam u) (t : ℝ≥0)
    (hN : IsInhomCadlagPoissonProcess P N (fun s ↦ lam (t - s)))
    (f : ℤˣ → C₀(ℝ, ℂ)) (hf : ∀ ε, 0 < ε → Memℓp (rescaledInitFun f ε) 2)
    (y : ℝ) (z : ℤˣ) :
    Tendsto (fun ε : ℝ ↦ if hε : 0 < ε then
        timeInhomRotQuantumWalk (fun j ↦ ε * lam (Real.toNNReal ((j : ℝ) * ε)))
          (rescaledInitState f ε (hf ε hε)) ⌊(t : ℝ) / ε⌋₊ (⌊y / ε⌋, z) else 0)
      (𝓝[>] 0) (𝓝 (timeInhomScalingSol P N lam f t y z)) := by
  refine (tendsto_timeInhom_scaling_limit hlam_cont hlam_nn t hN f hf y z).congr fun ε ↦ ?_
  by_cases hε : 0 < ε
  · simp [hε, timeInhomRotQuantumWalk_eq_timeInhomGeneralQuantumWalk]
  · simp [hε]

/-! ### Forward-time vs reversed-time intensity counterexample (`t = 2`, `y = 0`, `z = 1`) -/

/-- Explicit strictly positive continuous piecewise-linear rate function equal to `1 / 1000` on
`[0, 1]`, a linear ramp on `[1, 3 / 2]`, and `1 / 20` on `[3 / 2, ∞)`. -/
noncomputable def timeInhomRampRate (u : ℝ≥0) : ℝ :=
  min (1 / 20 : ℝ) (max (1 / 1000 : ℝ) (1 / 1000 + 49 / 500 * ((u : ℝ) - 1)))

theorem continuous_timeInhomRampRate : Continuous timeInhomRampRate := by
  unfold timeInhomRampRate; fun_prop

theorem pos_timeInhomRampRate (u : ℝ≥0) : 0 < timeInhomRampRate u :=
  lt_min (by norm_num) (lt_max_of_lt_left (by norm_num))

theorem timeInhomRampRate_le (u : ℝ≥0) : timeInhomRampRate u ≤ 1 / 20 :=
  min_le_left _ _

theorem timeInhomRampRate_of_le_one {u : ℝ≥0} (hu : u ≤ 1) :
    timeInhomRampRate u = 1 / 1000 := by
  have hlin : (1 / 1000 : ℝ) + 49 / 500 * ((u : ℝ) - 1) ≤ 1 / 1000 := by
    have hu' : (u : ℝ) ≤ 1 := hu
    linarith
  rw [timeInhomRampRate, max_eq_left hlin, min_eq_right (by norm_num)]

theorem timeInhomRampRate_of_ge_three_halves {u : ℝ≥0} (hu : (3 / 2 : ℝ≥0) ≤ u) :
    timeInhomRampRate u = 1 / 20 := by
  have hlin : (1 / 20 : ℝ) ≤ 1 / 1000 + 49 / 500 * ((u : ℝ) - 1) := by
    have hu' : (3 / 2 : ℝ) ≤ (u : ℝ) := hu
    linarith
  rw [timeInhomRampRate, max_eq_right (le_trans (by norm_num) hlin), min_eq_left hlin]

/-- Explicit compactly supported `C₀(ℝ, ℂ)` initial profile with `f 1 = 0` and tent function
`u ↦ max 0 (min u (2 - u))` on chirality `-1`. -/
noncomputable def tentChiralityProfile : ℤˣ → C₀(ℝ, ℂ) := fun z ↦
  if z = 1 then 0 else
    { toFun := fun u : ℝ ↦ ((max (0 : ℝ) (min u (2 - u)) : ℝ) : ℂ)
      continuous_toFun := by fun_prop
      zero_at_infty' := by
        refine tendsto_const_nhds.congr' ?_
        rw [Filter.EventuallyEq, Filter.Eventually, Filter.mem_cocompact]
        refine ⟨Set.Icc (0 : ℝ) 2, isCompact_Icc, fun u hu ↦ ?_⟩
        simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hu
        have hmin : min u (2 - u) ≤ 0 := by
          rcases hu with hu0 | hu2
          · exact (min_le_left _ _).trans hu0.le
          · exact (min_le_right _ _).trans (by linarith)
        change (0 : ℂ) = ((max (0 : ℝ) (min u (2 - u)) : ℝ) : ℂ)
        rw [max_eq_left hmin]; simp }

@[simp]
theorem tentChiralityProfile_one : tentChiralityProfile 1 = 0 := by
  simp [tentChiralityProfile]

@[simp]
theorem tentChiralityProfile_neg_one (u : ℝ) :
    tentChiralityProfile (-1) u = ((max (0 : ℝ) (min u (2 - u)) : ℝ) : ℂ) := by
  simp [tentChiralityProfile, show (-1 : ℤˣ) ≠ 1 by decide]

theorem norm_tentChiralityProfile_le (w : ℤˣ) (u : ℝ) :
    ‖tentChiralityProfile w u‖ ≤ 1 := by
  rcases unitsInt_cases w with rfl | rfl
  · simp
  · rw [tentChiralityProfile_neg_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (le_max_left _ _)]
    have hle1 : min u (2 - u) ≤ 1 := by
      linarith [min_le_left u (2 - u), min_le_right u (2 - u)]
    exact max_le (by norm_num) hle1

theorem memℓp_rescaledInitFun_tentChiralityProfile {ε : ℝ} (hε : 0 < ε) :
    Memℓp (rescaledInitFun tentChiralityProfile ε) 2 := by
  refine memℓp_rescaledInitFun_of_le_one_add_abs (C := 3) (by norm_num) (fun w u ↦ ?_) hε
  by_cases hu : u ∈ Set.Icc (0 : ℝ) 2
  · have hden : 1 + |u| ≤ 3 := by rw [abs_of_nonneg hu.1]; linarith [hu.2]
    have h1 : (1 : ℝ) ≤ 3 / (1 + |u|) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    exact (norm_tentChiralityProfile_le w u).trans h1
  · simp only [Set.mem_Icc, not_and_or, not_le] at hu
    have hw0 : tentChiralityProfile w u = 0 := by
      rcases unitsInt_cases w with rfl | rfl
      · simp
      · have hmin : min u (2 - u) ≤ 0 := by
          rcases hu with hu0 | hu2
          · exact (min_le_left _ _).trans hu0.le
          · exact (min_le_right _ _).trans (by linarith)
        simp [max_eq_left hmin]
    rw [hw0, norm_zero]
    positivity

private lemma timeInhomRampRate_total_intensity_le :
    (inhomIntensity (fun s ↦ timeInhomRampRate (2 - s)) 0 2 : ℝ) ≤ 51 / 1000 := by
  have hg_cont : Continuous (fun u : ℝ ↦ timeInhomRampRate u.toNNReal) :=
    continuous_timeInhomRampRate.comp continuous_real_toNNReal
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ timeInhomRampRate u.toNNReal) (2 : ℝ) (a := (0 : ℝ)) (b := (2 : ℝ))
  simp only [sub_self, sub_zero] at hcomp
  have hint_eq : ∫ u in (0 : ℝ)..(2 : ℝ), timeInhomRampRate (2 - u.toNNReal) =
      ∫ u in (0 : ℝ)..(2 : ℝ), timeInhomRampRate u.toNNReal := by
    rw [← hcomp]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
    rw [uIoc_of_le (by norm_num)] at hu
    have hsub : (2 : ℝ≥0) - u.toNNReal = ((2 : ℝ) - u).toNNReal := NNReal.coe_injective <| by
      rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr hu.2), Real.coe_toNNReal _ hu.1.le,
        Real.coe_toNNReal _ (by linarith [hu.2])]
      norm_num
    rw [hsub]
  have hint1 : ∫ u in (0 : ℝ)..(1 : ℝ), timeInhomRampRate u.toNNReal = 1 / 1000 := by
    have hcon : ∫ u in (0 : ℝ)..(1 : ℝ), timeInhomRampRate u.toNNReal =
        ∫ _ in (0 : ℝ)..(1 : ℝ), (1 / 1000 : ℝ) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ by
        rw [uIoc_of_le zero_le_one] at hu
        exact timeInhomRampRate_of_le_one (Real.toNNReal_le_iff_le_coe.mpr hu.2))
    rw [hcon, intervalIntegral.integral_const]; norm_num
  have hint2 : ∫ u in (1 : ℝ)..(2 : ℝ), timeInhomRampRate u.toNNReal ≤ 1 / 20 := by
    have hle := intervalIntegral.integral_mono_on (by norm_num)
      (hg_cont.intervalIntegrable 1 2) (intervalIntegrable_const (μ := volume))
      fun u _ ↦ timeInhomRampRate_le u.toNNReal
    rw [intervalIntegral.integral_const] at hle; norm_num at hle; exact hle
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) 0 1)
    (hg_cont.intervalIntegrable (μ := volume) 1 2)
  have hnn : 0 ≤ ∫ u in (0 : ℝ)..(2 : ℝ), timeInhomRampRate (2 - u.toNNReal) :=
    intervalIntegral.integral_nonneg (by norm_num)
      fun u _ ↦ (pos_timeInhomRampRate _).le
  rw [inhomIntensity_def, NNReal.coe_zero, show ((2 : ℝ≥0) : ℝ) = 2 by rfl,
    Real.coe_toNNReal _ hnn, hint_eq, ← hadj, hint1]
  linarith

/-- For any realizations of the reversed-intensity process `λ(2 - s)` and the forward-intensity
process `λ(s)` with `λ = timeInhomRampRate` and `f = tentChiralityProfile`, the two
continuous-time Feynman expectations disagree at `(t, y, z) = (2, 0, 1)`. -/
theorem timeInhomScaling_forward_ne_of_isInhomCadlagPoissonProcess
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P_rev : Measure Ω₁} {P_fwd : Measure Ω₂}
    {N_rev : ℝ≥0 → Ω₁ → ℕ} {N_fwd : ℝ≥0 → Ω₂ → ℕ}
    (h_rev : IsInhomCadlagPoissonProcess P_rev N_rev (fun s ↦ timeInhomRampRate (2 - s)))
    (h_fwd : IsInhomCadlagPoissonProcess P_fwd N_fwd timeInhomRampRate) :
    timeInhomScalingSol P_rev N_rev timeInhomRampRate tentChiralityProfile 2 0 1 ≠
      timeInhomScalingSol P_fwd N_fwd timeInhomRampRate tentChiralityProfile 2 0 1 := by
  have _ := h_rev.isProbabilityMeasure
  have _ := h_fwd.isProbabilityMeasure
  let lam := timeInhomRampRate
  let f := tentChiralityProfile
  let G_rev : Ω₁ → ℂ := fun ω ↦
    Complex.I ^ (N_rev 2 ω) * f (maDirContinuous N_rev 1 2 ω) (telegraphPos N_rev 0 1 2 ω)
  let G_fwd : Ω₂ → ℂ := fun ω ↦
    Complex.I ^ (N_fwd 2 ω) * f (maDirContinuous N_fwd 1 2 ω) (telegraphPos N_fwd 0 1 2 ω)
  have hG_fwd_zero : ∀ ω, N_fwd 1 ω = 0 → G_fwd ω = 0 := fun ω h1 ↦ by
    have hmono01 : ∀ s ∈ Set.Ioc (0 : ℝ) 1, N_fwd s.toNNReal ω = 0 := fun s hs ↦
      Nat.eq_zero_of_le_zero (h1 ▸ h_fwd.monotone ω (Real.toNNReal_le_iff_le_coe.mpr hs.2))
    have hint1 : ∫ s in (0 : ℝ)..(1 : ℝ), (-1 : ℝ) ^ (N_fwd s.toNNReal ω) = 1 := by
      have hc : ∫ s in (0 : ℝ)..(1 : ℝ), (-1 : ℝ) ^ (N_fwd s.toNNReal ω) =
          ∫ _ in (0 : ℝ)..(1 : ℝ), (1 : ℝ) :=
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
          rw [uIoc_of_le zero_le_one] at hs; simp [hmono01 s hs])
      rw [hc, intervalIntegral.integral_const]; norm_num
    have hint2 : -1 ≤ ∫ s in (1 : ℝ)..(2 : ℝ), (-1 : ℝ) ^ (N_fwd s.toNNReal ω) := by
      have hbd : |∫ s in (1 : ℝ)..(2 : ℝ), (-1 : ℝ) ^ (N_fwd s.toNNReal ω)| ≤ 1 := by
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
          fun _ _ ↦ by simp).trans ?_
        norm_num
      linarith [(abs_le.mp hbd).1]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_neg_one_pow (h_fwd.isCadlag ω) 0 1)
      (intervalIntegrable_neg_one_pow (h_fwd.isCadlag ω) 1 2)
    have htele_nn : 0 ≤ telegraphProcess N_fwd 2 ω := by
      rw [telegraphProcess_def, show ((2 : ℝ≥0) : ℝ) = 2 by rfl, ← hadj, hint1]; linarith
    have hpos_np : telegraphPos N_fwd 0 1 2 ω ≤ 0 := by
      rw [telegraphPos_def]; simp only [Units.val_one, Int.cast_one, one_mul, zero_sub]; linarith
    have hf0 : f (maDirContinuous N_fwd 1 2 ω) (telegraphPos N_fwd 0 1 2 ω) = 0 := by
      rcases unitsInt_cases (maDirContinuous N_fwd 1 2 ω) with hw | hw <;> rw [hw]
      · simp [f]
      · have hmin : min (telegraphPos N_fwd 0 1 2 ω) (2 - telegraphPos N_fwd 0 1 2 ω) ≤ 0 :=
          (min_le_left _ _).trans hpos_np
        simp [f, max_eq_left hmin]
    dsimp only [G_fwd]; rw [hf0, mul_zero]
  have hfwd_bound : ‖∫ ω, G_fwd ω ∂P_fwd‖ ≤ 1 / 1000 := by
    let S_nz : Set Ω₂ := {ω | N_fwd 1 ω ≠ 0}
    have hS_meas : MeasurableSet S_nz :=
      ((h_fwd.measurable_eval 1) (measurableSet_singleton 0)).compl
    have hpt : ∀ ω, ‖G_fwd ω‖ ≤ S_nz.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
      by_cases h1 : N_fwd 1 ω = 0
      · simp [S_nz, h1, hG_fwd_zero ω h1]
      · have hmem : ω ∈ S_nz := h1
        rw [Set.indicator_of_mem hmem]
        simp only [G_fwd, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
        exact norm_tentChiralityProfile_le _ _
    have hint_G := integrable_timeInhomScalingIntegrand h_fwd f 2 0 1
    have hint_ind : Integrable (S_nz.indicator (fun _ ↦ (1 : ℝ))) P_fwd :=
      (integrable_const (1 : ℝ)).indicator hS_meas
    have hmono := integral_mono hint_G.norm hint_ind hpt
    have hind_eq : ∫ ω, S_nz.indicator (fun _ ↦ (1 : ℝ)) ω ∂P_fwd = P_fwd.real S_nz := by
      rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one]
    have hS0 : P_fwd.real {ω | N_fwd 1 ω = 0} = Real.exp (-(1 / 1000 : ℝ)) := by
      have hlam1 : inhomIntensity lam 0 1 = (1 / 1000 : ℝ≥0) := NNReal.coe_injective <| by
        have hcon : ∫ u in (0 : ℝ)..(1 : ℝ), lam u.toNNReal =
            ∫ _ in (0 : ℝ)..(1 : ℝ), (1 / 1000 : ℝ) :=
          intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ by
            rw [uIoc_of_le zero_le_one] at hu
            exact timeInhomRampRate_of_le_one (Real.toNNReal_le_iff_le_coe.mpr hu.2))
        rw [inhomIntensity_def, NNReal.coe_zero, NNReal.coe_one, hcon,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
          Real.coe_toNNReal _ (by norm_num)]
        norm_num
      have hlaw1 : HasLaw (N_fwd 1) (poissonMeasure (inhomIntensity lam 0 1)) P_fwd :=
        (h_fwd.hasLaw_sub (zero_le : (0 : ℝ≥0) ≤ 1)).congr
          (Eventually.of_forall fun ω ↦ by simp [h_fwd.zero_at_zero ω])
      have hpre : P_fwd.real {ω | N_fwd 1 ω = 0} =
          (poissonMeasure (inhomIntensity lam 0 1)).real {0} := by
        simpa [Set.mem_ofPred_eq] using
          hlaw1.measureReal_eq (p := fun k : ℕ ↦ k = 0) MeasurableSet.of_discrete
      rw [hpre, poissonMeasure_real_singleton, hlam1]
      simp
    have hcompl : P_fwd.real S_nz = 1 - P_fwd.real {ω | N_fwd 1 ω = 0} := by
      have hcompl_set : S_nz = {ω | N_fwd 1 ω = 0}ᶜ := by ext ω; simp [S_nz]
      have hmeas0 : MeasurableSet {ω | N_fwd 1 ω = 0} :=
        (h_fwd.measurable_eval 1) (measurableSet_singleton 0)
      rw [hcompl_set, measureReal_compl hmeas0, probReal_univ]
    have hexp_ge : 1 - 1 / 1000 ≤ Real.exp (-(1 / 1000 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 1000 : ℝ))]
    calc ‖∫ ω, G_fwd ω ∂P_fwd‖
        ≤ ∫ ω, ‖G_fwd ω‖ ∂P_fwd := norm_integral_le_integral_norm _
      _ ≤ P_fwd.real S_nz := hmono.trans_eq hind_eq
      _ ≤ 1 / 1000 := by rw [hcompl, hS0]; linarith
  let μ : ℝ≥0 → ℝ := fun s ↦ lam (2 - s)
  let M : ℝ≥0 := inhomIntensity μ 0 2
  have hM_le : (M : ℝ) ≤ 51 / 1000 := timeInhomRampRate_total_intensity_le
  let E : Set Ω₁ := {ω | N_rev (1 / 4) ω = 0 ∧
    N_rev (1 / 2) ω - N_rev (1 / 4) ω = 1 ∧ N_rev 2 ω - N_rev (1 / 2) ω = 0}
  let B : Set Ω₁ := {ω | 2 ≤ N_rev 2 ω}
  have hE_meas : MeasurableSet E :=
    ((h_rev.measurable_eval (1 / 4)) (measurableSet_singleton 0)).inter
      ((((h_rev.measurable_eval (1 / 2)).sub (h_rev.measurable_eval (1 / 4)))
        (measurableSet_singleton 1)).inter
        (((h_rev.measurable_eval 2).sub (h_rev.measurable_eval (1 / 2)))
          (measurableSet_singleton 0)))
  have hB_meas : MeasurableSet B := (h_rev.measurable_eval 2) measurableSet_Ici
  have hE_im : ∀ ω ∈ E, (1 / 2 : ℝ) ≤ (G_rev ω).im := fun ω ⟨h1, h2, h3⟩ ↦ by
    have h12 : N_rev (1 / 2) ω = 1 := by
      have hle : N_rev (1 / 4) ω ≤ N_rev (1 / 2) ω := h_rev.monotone ω
        (show (1 / 4 : ℝ≥0) ≤ 1 / 2 by rw [← NNReal.coe_le_coe]; norm_num)
      omega
    have h2' : N_rev 2 ω = 1 := by
      have hle : N_rev (1 / 2) ω ≤ N_rev 2 ω := h_rev.monotone ω
        (show (1 / 2 : ℝ≥0) ≤ 2 by rw [← NNReal.coe_le_coe]; norm_num)
      omega
    have hi1 : ∫ s in (0 : ℝ)..(1 / 4 : ℝ), (-1 : ℝ) ^ (N_rev s.toNNReal ω) = 1 / 4 := by
      have hc : ∫ s in (0 : ℝ)..(1 / 4 : ℝ), (-1 : ℝ) ^ (N_rev s.toNNReal ω) =
          ∫ _ in (0 : ℝ)..(1 / 4 : ℝ), (1 : ℝ) :=
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
          rw [uIoc_of_le (by norm_num)] at hs
          have h0 : N_rev s.toNNReal ω = 0 := Nat.eq_zero_of_le_zero
            (h1 ▸ h_rev.monotone ω (Real.toNNReal_le_iff_le_coe.mpr (by norm_num; exact hs.2)))
          simp [h0])
      rw [hc, intervalIntegral.integral_const]; norm_num
    have hi2 : ∫ s in (1 / 4 : ℝ)..(1 / 2 : ℝ), (-1 : ℝ) ^ (N_rev s.toNNReal ω) ∈
        Set.Icc (-1 / 4 : ℝ) (1 / 4) := by
      have hbd : |∫ s in (1 / 4 : ℝ)..(1 / 2 : ℝ), (-1 : ℝ) ^ (N_rev s.toNNReal ω)| ≤ 1 / 4 := by
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
          fun _ _ ↦ by simp).trans ?_
        norm_num
      have hbd' := abs_le.mp hbd
      exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
    have hi3 : ∫ s in (1 / 2 : ℝ)..(2 : ℝ), (-1 : ℝ) ^ (N_rev s.toNNReal ω) = -3 / 2 := by
      have hc : ∫ s in (1 / 2 : ℝ)..(2 : ℝ), (-1 : ℝ) ^ (N_rev s.toNNReal ω) =
          ∫ _ in (1 / 2 : ℝ)..(2 : ℝ), (-1 : ℝ) :=
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
          rw [uIoc_of_le (by norm_num)] at hs
          have h_eq : N_rev s.toNNReal ω = 1 := le_antisymm
            (h2' ▸ h_rev.monotone ω (Real.toNNReal_le_iff_le_coe.mpr (by norm_num; exact hs.2)))
            (h12 ▸ h_rev.monotone ω (by
              rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [hs.1])]
              norm_num; exact hs.1.le))
          simp [h_eq])
      rw [hc, intervalIntegral.integral_const]; norm_num
    have h12' := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_neg_one_pow (h_rev.isCadlag ω) 0 (1 / 4))
      (intervalIntegrable_neg_one_pow (h_rev.isCadlag ω) (1 / 4) (1 / 2))
    have h123 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_neg_one_pow (h_rev.isCadlag ω) 0 (1 / 2))
      (intervalIntegrable_neg_one_pow (h_rev.isCadlag ω) (1 / 2) 2)
    have htele_bd : telegraphProcess N_rev 2 ω ∈ Set.Icc (-3 / 2 : ℝ) (-1) := by
      rw [telegraphProcess_def, show ((2 : ℝ≥0) : ℝ) = 2 by rfl, ← h123, ← h12', hi1, hi3]
      exact ⟨by linarith [hi2.1], by linarith [hi2.2]⟩
    have hpos_bd : telegraphPos N_rev 0 1 2 ω ∈ Set.Icc (1 : ℝ) (3 / 2) := by
      rw [telegraphPos_def]; simp only [Units.val_one, Int.cast_one, one_mul, zero_sub]
      exact ⟨by linarith [htele_bd.2], by linarith [htele_bd.1]⟩
    have hdir : maDirContinuous N_rev 1 2 ω = -1 := by
      simp [maDirContinuous_def, h2']
    have hG_eq : G_rev ω = Complex.I *
        ((max (0 : ℝ) (min (telegraphPos N_rev 0 1 2 ω) (2 - telegraphPos N_rev 0 1 2 ω)) :
          ℝ) : ℂ) := by
      dsimp only [G_rev]; rw [h2', pow_one, hdir]; simp [f]
    simp only [hG_eq, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, zero_add]
    exact le_max_of_le_right (le_min (by linarith [hpos_bd.1]) (by linarith [hpos_bd.2]))
  have hnotB_im : ∀ ω ∉ B, 0 ≤ (G_rev ω).im := fun ω hωB ↦ by
    have hlt2 : N_rev 2 ω < 2 := not_le.mp hωB
    rcases (by omega : N_rev 2 ω = 0 ∨ N_rev 2 ω = 1) with h0 | h1
    · have hdir : maDirContinuous N_rev 1 2 ω = 1 := by simp [maDirContinuous_def, h0]
      simp [G_rev, hdir, f]
    · have hdir : maDirContinuous N_rev 1 2 ω = -1 := by simp [maDirContinuous_def, h1]
      have hG_eq : G_rev ω = Complex.I *
          ((max (0 : ℝ) (min (telegraphPos N_rev 0 1 2 ω) (2 - telegraphPos N_rev 0 1 2 ω)) :
            ℝ) : ℂ) := by
        dsimp only [G_rev]; rw [h1, pow_one, hdir]; simp [f]
      simp only [hG_eq, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, one_mul, zero_add]
      exact le_max_left _ _
  have hB_im : ∀ ω, -1 ≤ (G_rev ω).im := fun ω ↦ by
    have hnorm : ‖G_rev ω‖ ≤ 1 := by
      simp only [G_rev, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
      exact norm_tentChiralityProfile_le _ _
    have him : |(G_rev ω).im| ≤ ‖G_rev ω‖ := Complex.abs_im_le_norm _
    linarith [(abs_le.mp (him.trans hnorm)).1]
  have hpt_rev : ∀ ω, E.indicator (fun _ ↦ (1 / 2 : ℝ)) ω - B.indicator (fun _ ↦ (1 : ℝ)) ω ≤
      (G_rev ω).im := fun ω ↦ by
    by_cases hE : ω ∈ E <;> by_cases hB : ω ∈ B
    · exfalso
      rcases hE with ⟨h1, h2, h3⟩
      have hle1 := h_rev.monotone ω
        (show (1 / 4 : ℝ≥0) ≤ 1 / 2 by rw [← NNReal.coe_le_coe]; norm_num)
      have hle2 := h_rev.monotone ω
        (show (1 / 2 : ℝ≥0) ≤ 2 by rw [← NNReal.coe_le_coe]; norm_num)
      have hge2 : 2 ≤ N_rev 2 ω := hB
      omega
    · simp only [Set.indicator_of_mem hE, Set.indicator_of_notMem hB, sub_zero]
      exact hE_im ω hE
    · simp only [Set.indicator_of_notMem hE, Set.indicator_of_mem hB, zero_sub]
      exact hB_im ω
    · simp only [Set.indicator_of_notMem hE, Set.indicator_of_notMem hB, sub_zero]
      exact hnotB_im ω hB
  have hE_prob : (1 - 51 / 1000 : ℝ) * (1 / 80) ≤ P_rev.real E := by
    let τ : ℕ → ℝ≥0 := fun k ↦ match k with
      | 0 => 0
      | 1 => 1 / 4
      | 2 => 1 / 2
      | _ => 2
    have hτ_mono : Monotone τ := fun i j hij ↦ by
      rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;>
        (try omega) <;> dsimp only [τ] <;> rw [← NNReal.coe_le_coe] <;> norm_num
    let Y : Fin 3 → Ω₁ → ℕ := fun i ω ↦ N_rev (τ (i.1 + 1)) ω - N_rev (τ i.1) ω
    have hindY : iIndepFun Y P_rev :=
      (h_rev.hasIndepIncrements.nat hτ_mono).precomp Fin.val_injective
    let m : Fin 3 → ℝ≥0 := fun i ↦ inhomIntensity μ (τ i.1) (τ (i.1 + 1))
    have hlawY : ∀ i : Fin 3, HasLaw (Y i) (poissonMeasure (m i)) P_rev := fun i ↦
      h_rev.hasLaw_sub (hτ_mono (Nat.le_succ i.1))
    have hlaw_pi := hindY.hasLaw_pi hlawY
    let k₀ : Fin 3 → ℕ := ![0, 1, 0]
    have hE_eq : E = (fun ω (i : Fin 3) ↦ Y i ω) ⁻¹' {k₀} := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
        Fin.forall_fin_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        IsEmpty.forall_iff, and_true, Y, τ, k₀, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      simp [h_rev.zero_at_zero ω]
    have hprob_eq : P_rev.real E = ∏ i : Fin 3, (poissonMeasure (m i)).real {k₀ i} := by
      have hmY : Measurable (fun ω (i : Fin 3) ↦ Y i ω) :=
        measurable_pi_iff.mpr fun i ↦ (h_rev.measurable_eval _).sub (h_rev.measurable_eval _)
      rw [hE_eq, ← map_measureReal_apply hmY (measurableSet_singleton k₀), hlaw_pi.map_eq,
        measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
      exact Finset.prod_congr rfl fun i _ ↦ rfl
    have hm1_eq : (m 1 : ℝ) = 1 / 80 := by
      have hμ_con : ∫ u in (1 / 4 : ℝ)..(1 / 2 : ℝ), μ u.toNNReal =
          ∫ _ in (1 / 4 : ℝ)..(1 / 2 : ℝ), (1 / 20 : ℝ) :=
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ by
          rw [uIoc_of_le (by norm_num)] at hu
          have hsub : (3 / 2 : ℝ≥0) ≤ 2 - u.toNNReal := by
            rw [← NNReal.coe_le_coe, NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr
              (by norm_num; linarith [hu.2])), Real.coe_toNNReal _ (by linarith [hu.1])]
            norm_num; linarith [hu.2]
          exact timeInhomRampRate_of_ge_three_halves hsub)
      have hnn1 : 0 ≤ ∫ u in (1 / 4 : ℝ)..(1 / 2 : ℝ), μ u.toNNReal :=
        intervalIntegral.integral_nonneg (by norm_num)
          fun u _ ↦ (pos_timeInhomRampRate _).le
      change (inhomIntensity μ (1 / 4) (1 / 2) : ℝ) = 1 / 80
      rw [inhomIntensity_def,
        show ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 by norm_num,
        show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num, Real.coe_toNNReal _ hnn1, hμ_con,
        intervalIntegral.integral_const]
      norm_num
    have hm_sum : (m 0 : ℝ) + (m 1 : ℝ) + (m 2 : ℝ) = (M : ℝ) := by
      have hμ_cont : Continuous (fun u : ℝ ↦ μ u.toNNReal) :=
        (continuous_timeInhomRampRate.comp (continuous_const.sub continuous_id)).comp
          continuous_real_toNNReal
      have hadj1 := intervalIntegral.integral_add_adjacent_intervals
        (hμ_cont.intervalIntegrable (μ := volume) 0 (1 / 4))
        (hμ_cont.intervalIntegrable (μ := volume) (1 / 4) (1 / 2))
      have hadj2 := intervalIntegral.integral_add_adjacent_intervals
        (hμ_cont.intervalIntegrable (μ := volume) 0 (1 / 2))
        (hμ_cont.intervalIntegrable (μ := volume) (1 / 2) 2)
      have hnn0 : 0 ≤ ∫ u in (0 : ℝ)..(1 / 4 : ℝ), μ u.toNNReal :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ (pos_timeInhomRampRate _).le
      have hnn1 : 0 ≤ ∫ u in (1 / 4 : ℝ)..(1 / 2 : ℝ), μ u.toNNReal :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ (pos_timeInhomRampRate _).le
      have hnn2 : 0 ≤ ∫ u in (1 / 2 : ℝ)..(2 : ℝ), μ u.toNNReal :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ (pos_timeInhomRampRate _).le
      have hnnM : 0 ≤ ∫ u in (0 : ℝ)..(2 : ℝ), μ u.toNNReal :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ (pos_timeInhomRampRate _).le
      change (inhomIntensity μ 0 (1 / 4) : ℝ) + (inhomIntensity μ (1 / 4) (1 / 2) : ℝ) +
          (inhomIntensity μ (1 / 2) 2 : ℝ) = (inhomIntensity μ 0 2 : ℝ)
      simp only [inhomIntensity_def, NNReal.coe_zero]
      rw [show ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 by norm_num,
        show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num,
        show ((2 : ℝ≥0) : ℝ) = 2 by rfl,
        Real.coe_toNNReal _ hnn0, Real.coe_toNNReal _ hnn1, Real.coe_toNNReal _ hnn2,
        Real.coe_toNNReal _ hnnM]
      linarith
    have hE_eq_exp : P_rev.real E = Real.exp (-(M : ℝ)) * (1 / 80) := by
      rw [hprob_eq, Fin.prod_univ_three]
      simp only [Fin.isValue, k₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        poissonMeasure_real_singleton, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
        div_one, pow_one, Nat.factorial_one]
      rw [hm1_eq]
      calc Real.exp (-(m 0 : ℝ)) * (Real.exp (-(1 / 80 : ℝ)) * (1 / 80)) *
              Real.exp (-(m 2 : ℝ))
          = (Real.exp (-(m 0 : ℝ)) * Real.exp (-(1 / 80 : ℝ)) * Real.exp (-(m 2 : ℝ))) *
              (1 / 80) := by ring
        _ = Real.exp (-((m 0 : ℝ) + (m 1 : ℝ) + (m 2 : ℝ))) * (1 / 80) := by
            rw [← Real.exp_add, ← Real.exp_add, hm1_eq]; ring_nf
        _ = Real.exp (-(M : ℝ)) * (1 / 80) := by rw [hm_sum]
    have hexp_ge : 1 - 51 / 1000 ≤ Real.exp (-(M : ℝ)) := by
      linarith [Real.add_one_le_exp (-(M : ℝ))]
    rw [hE_eq_exp]
    nlinarith
  have hB_prob : P_rev.real B ≤ (51 / 1000 : ℝ) ^ 2 := by
    have hlaw2 : HasLaw (N_rev 2) (poissonMeasure M) P_rev :=
      (h_rev.hasLaw_sub (zero_le : (0 : ℝ≥0) ≤ 2)).congr
        (Eventually.of_forall fun ω ↦ by simp [h_rev.zero_at_zero ω])
    have hp0 : P_rev.real {ω | N_rev 2 ω = 0} = Real.exp (-(M : ℝ)) := by
      have h := hlaw2.measureReal_eq (p := fun k : ℕ ↦ k = 0) MeasurableSet.of_discrete
      rw [h, show {k : ℕ | k = 0} = {0} from rfl, poissonMeasure_real_singleton]
      simp
    have hp1 : P_rev.real {ω | N_rev 2 ω = 1} = Real.exp (-(M : ℝ)) * (M : ℝ) := by
      have h := hlaw2.measureReal_eq (p := fun k : ℕ ↦ k = 1) MeasurableSet.of_discrete
      rw [h, show {k : ℕ | k = 1} = {1} from rfl, poissonMeasure_real_singleton]
      simp
    have hB_compl : Bᶜ = {ω | N_rev 2 ω = 0} ∪ {ω | N_rev 2 ω = 1} := by
      ext ω; simp [B]; omega
    have hdisj : Disjoint {ω | N_rev 2 ω = 0} {ω | N_rev 2 ω = 1} :=
      Set.disjoint_left.mpr fun ω h0 h1 ↦ by simp_all
    have hBc_prob : P_rev.real Bᶜ =
        P_rev.real {ω | N_rev 2 ω = 0} + P_rev.real {ω | N_rev 2 ω = 1} := by
      rw [hB_compl]
      exact measureReal_union hdisj ((h_rev.measurable_eval 2) (measurableSet_singleton 1))
    have hB_eq : P_rev.real B = 1 - Real.exp (-(M : ℝ)) * (1 + (M : ℝ)) := by
      have hsub := measureReal_compl hB_meas (μ := P_rev)
      rw [probReal_univ] at hsub
      have hc : P_rev.real B = 1 - P_rev.real Bᶜ := by linarith
      rw [hc, hBc_prob, hp0, hp1]; ring
    have hexp_ge : 1 - (M : ℝ) ≤ Real.exp (-(M : ℝ)) := by
      linarith [Real.add_one_le_exp (-(M : ℝ))]
    have hmul_ge : 1 - (M : ℝ) ^ 2 ≤ Real.exp (-(M : ℝ)) * (1 + (M : ℝ)) := by
      have h1 : (1 - (M : ℝ)) * (1 + (M : ℝ)) ≤ Real.exp (-(M : ℝ)) * (1 + (M : ℝ)) :=
        mul_le_mul_of_nonneg_right hexp_ge (by positivity)
      linarith
    have hsq_le : (M : ℝ) ^ 2 ≤ (51 / 1000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ M.coe_nonneg hM_le 2
    rw [hB_eq]; linarith
  have hint_im : (∫ ω, G_rev ω ∂P_rev).im = ∫ ω, (G_rev ω).im ∂P_rev :=
    (Complex.imCLM.integral_comp_comm (integrable_timeInhomScalingIntegrand h_rev f 2 0 1)).symm
  have hint_E_B :
      (1 / 2 : ℝ) * P_rev.real E - P_rev.real B ≤ (∫ ω, G_rev ω ∂P_rev).im := by
    have hint_E : Integrable (E.indicator (fun _ ↦ (1 / 2 : ℝ))) P_rev :=
      (integrable_const (1 / 2 : ℝ)).indicator hE_meas
    have hint_B : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) P_rev :=
      (integrable_const (1 : ℝ)).indicator hB_meas
    have hint_G_im : Integrable (fun ω ↦ (G_rev ω).im) P_rev :=
      Complex.imCLM.integrable_comp (integrable_timeInhomScalingIntegrand h_rev f 2 0 1)
    have hmono := integral_mono (hint_E.sub hint_B) hint_G_im hpt_rev
    have hlhs : ∫ ω, (E.indicator (fun _ ↦ (1 / 2 : ℝ)) ω -
          B.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P_rev =
        (1 / 2 : ℝ) * P_rev.real E - P_rev.real B := by
      rw [integral_sub hint_E hint_B, integral_indicator hE_meas, integral_indicator hB_meas,
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
    rw [hint_im]; exact hlhs ▸ hmono
  have hrev_gt : (1 / 1000 : ℝ) < (∫ ω, G_rev ω ∂P_rev).im := by linarith
  have hfwd_le : (∫ ω, G_fwd ω ∂P_fwd).im ≤ 1 / 1000 :=
    (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hfwd_bound)
  have hint_ne : ∫ ω, G_rev ω ∂P_rev ≠ ∫ ω, G_fwd ω ∂P_fwd := fun heq ↦ by
    have him := congr_arg Complex.im heq
    linarith
  intro hsol
  simp only [timeInhomScalingSol_def] at hsol
  exact hint_ne (mul_left_cancel₀ (Complex.exp_ne_zero _) hsol)

/-- Concrete non-vacuity counterexample showing that the continuous-time Feynman formula with
forward intensity `λ(s)` disagrees with the reversed-intensity scaling limit `λ(t - s)` at
`(t, y, z) = (2, 0, 1)`. -/
theorem timeInhomScaling_forward_ne :
    ∃ (lam : ℝ≥0 → ℝ) (f : ℤˣ → C₀(ℝ, ℂ))
      (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (P_rev : Measure Ω₁) (N_rev : ℝ≥0 → Ω₁ → ℕ)
      (Ω₂ : Type) (_ : MeasurableSpace Ω₂) (P_fwd : Measure Ω₂) (N_fwd : ℝ≥0 → Ω₂ → ℕ),
      Continuous lam ∧ (∀ u, 0 < lam u) ∧ (∀ ε, 0 < ε → Memℓp (rescaledInitFun f ε) 2) ∧
      IsInhomCadlagPoissonProcess P_rev N_rev (fun s ↦ lam (2 - s)) ∧
      IsInhomCadlagPoissonProcess P_fwd N_fwd lam ∧
      timeInhomScalingSol P_rev N_rev lam f 2 0 1 ≠
        timeInhomScalingSol P_fwd N_fwd lam f 2 0 1 := by
  have hrev_cont : Continuous (fun s : ℝ≥0 ↦ timeInhomRampRate (2 - s)) :=
    continuous_timeInhomRampRate.comp (continuous_const.sub continuous_id)
  have hrev_nn : ∀ s, 0 ≤ timeInhomRampRate (2 - s) := fun s ↦ (pos_timeInhomRampRate _).le
  have hfwd_nn : ∀ s, 0 ≤ timeInhomRampRate s := fun s ↦ (pos_timeInhomRampRate _).le
  obtain ⟨Ω₁, _, P_rev, _, N_rev, h_rev⟩ :=
    exists_inhom_cadlag_poisson_process hrev_cont hrev_nn
  obtain ⟨Ω₂, _, P_fwd, _, N_fwd, h_fwd⟩ :=
    exists_inhom_cadlag_poisson_process continuous_timeInhomRampRate hfwd_nn
  exact ⟨timeInhomRampRate, tentChiralityProfile, Ω₁, inferInstance, P_rev, N_rev,
    Ω₂, inferInstance, P_fwd, N_fwd, continuous_timeInhomRampRate, pos_timeInhomRampRate,
    fun _ hε ↦ memℓp_rescaledInitFun_tentChiralityProfile hε, h_rev, h_fwd,
    timeInhomScaling_forward_ne_of_isInhomCadlagPoissonProcess h_rev h_fwd⟩

end Papers.arxiv_2510_12038
