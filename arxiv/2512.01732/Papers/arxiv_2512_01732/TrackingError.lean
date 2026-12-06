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

public import Papers.arxiv_2512_01732.SupportingLemmas

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Round-to-Round Gradient-Tracking Error Contraction

Formalization of the one-round mean iterate displacement bound
(`integral_norm_agentMean_round_sub_sq_le`) and the round-to-round gradient-tracking residual
contraction inequalities (`lem_tracking_err_tight`, `lem_tracking_err`) for Spatio-Temporal
Gradient Tracking (`ST-GT`) in Yan Huang, Jinming Xu, Jiming Chen, and Karl Henrik Johansson,
*Beyond Scaffold: A Unified Spatio-Temporal Gradient Tracking Method* (`arXiv:2512.01732v1`). None
of these results assumes strong convexity, enabling direct reuse in both the strongly convex and
nonconvex convergence analyses. All declarations are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix NNReal ENNReal

namespace Papers.arxiv_2512_01732

open Matrix (IsBalancedConsensus agentMean completeConsensus)
open Optimization (consensusVec)

section TrackingError

private lemma norm_add_sq_le_young {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) {β : ℝ} (hβ : 0 < β) :
    ‖u + v‖ ^ 2 ≤ (1 + β) * ‖u‖ ^ 2 + (1 + β⁻¹) * ‖v‖ ^ 2 := by
  have hβ0 : β ≠ 0 := hβ.ne'
  have hnonneg : 0 ≤ β⁻¹ * ‖β • u - v‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hβ.le) (sq_nonneg _)
  have hexp : β⁻¹ * ‖β • u - v‖ ^ 2 = β * ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + β⁻¹ * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hβ.le, real_inner_smul_left]
    field_simp [hβ0]
  linarith [norm_add_sq_real u v]

private lemma integral_norm_sub_smul_sq_of_inner_zero {Ω H : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U V : Ω → H} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ)
    (horth : ∫ ω, ⟪U ω, V ω⟫_ℝ ∂μ = 0) (c : ℝ) :
    ∫ ω, ‖U ω - c • V ω‖ ^ 2 ∂μ =
      ∫ ω, ‖U ω‖ ^ 2 ∂μ + c ^ 2 * ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
  have hU_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2) μ := hU.integrable_norm_pow two_ne_zero
  have hV_int : Integrable (fun ω ↦ ‖V ω‖ ^ 2) μ := hV.integrable_norm_pow two_ne_zero
  have hUV_int : Integrable (fun ω ↦ ⟪U ω, V ω⟫_ℝ) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hU hV)
  have hsub_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2 - 2 * c * ⟪U ω, V ω⟫_ℝ) μ :=
    hU_int.sub (hUV_int.const_mul (2 * c))
  have hpt : (fun ω ↦ ‖U ω - c • V ω‖ ^ 2) =
      fun ω ↦ (‖U ω‖ ^ 2 - 2 * c * ⟪U ω, V ω⟫_ℝ) + c ^ 2 * ‖V ω‖ ^ 2 := by
    ext ω
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hpt, integral_add hsub_int (hV_int.const_mul (c ^ 2)),
    integral_sub hU_int (hUV_int.const_mul (2 * c)), integral_const_mul, integral_const_mul,
    horth, mul_zero, sub_zero]

private lemma integral_norm_add_sq_of_inner_zero {Ω H : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U V : Ω → H} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ)
    (horth : ∫ ω, ⟪U ω, V ω⟫_ℝ ∂μ = 0) :
    ∫ ω, ‖U ω + V ω‖ ^ 2 ∂μ = ∫ ω, ‖U ω‖ ^ 2 ∂μ + ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
  simpa [sub_neg_eq_add] using integral_norm_sub_smul_sq_of_inner_zero hU hV horth (-1)

private lemma integral_norm_add_sq_le_young {Ω H : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U V : Ω → H} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) {β : ℝ} (hβ : 0 < β) :
    ∫ ω, ‖U ω + V ω‖ ^ 2 ∂μ ≤
      (1 + β) * ∫ ω, ‖U ω‖ ^ 2 ∂μ + (1 + β⁻¹) * ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
  have hU_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2) μ := hU.integrable_norm_pow two_ne_zero
  have hV_int : Integrable (fun ω ↦ ‖V ω‖ ^ 2) μ := hV.integrable_norm_pow two_ne_zero
  have hUV_int : Integrable (fun ω ↦ ‖U ω + V ω‖ ^ 2) μ :=
    (hU.add hV).integrable_norm_pow two_ne_zero
  calc ∫ ω, ‖U ω + V ω‖ ^ 2 ∂μ
      ≤ ∫ ω, ((1 + β) * ‖U ω‖ ^ 2 + (1 + β⁻¹) * ‖V ω‖ ^ 2) ∂μ :=
        integral_mono hUV_int ((hU_int.const_mul _).add (hV_int.const_mul _))
          fun ω ↦ norm_add_sq_le_young (U ω) (V ω) hβ
    _ = (1 + β) * ∫ ω, ‖U ω‖ ^ 2 ∂μ + (1 + β⁻¹) * ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
        rw [integral_add (hU_int.const_mul _) (hV_int.const_mul _),
          integral_const_mul, integral_const_mul]

private lemma exists_tracking_young_weight {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∃ δ : ℝ, 0 < δ ∧
      (1 + δ) * ρ ≤ (1 + ρ) / 2 ∧
      (1 + δ) * (2 * (1 + ρ)) ≤ 16 / 3 ∧
      1 + δ⁻¹ ≤ 2 / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  by_cases hρ_third : ρ ≤ 1 / 3
  · refine ⟨1, zero_lt_one, by linarith, by linarith, ?_⟩
    rw [inv_one, le_div_iff₀ h1ρ]
    linarith
  · push Not at hρ_third
    have hρ_pos : 0 < ρ := by linarith
    refine ⟨(1 - ρ) / (2 * ρ), by positivity, ?_, ?_, ?_⟩
    · have hid : (1 + (1 - ρ) / (2 * ρ)) * ρ = (1 + ρ) / 2 := by field_simp [hρ_pos.ne']; ring
      linarith
    · have hid : (1 + (1 - ρ) / (2 * ρ)) * (2 * (1 + ρ)) = (1 + ρ) ^ 2 / ρ := by
        field_simp [hρ_pos.ne']; ring
      rw [hid, div_le_iff₀ hρ_pos]
      nlinarith
    · have hid : 1 + ((1 - ρ) / (2 * ρ))⁻¹ = (1 + ρ) / (1 - ρ) := by
        field_simp [hρ_pos.ne', h1ρ.ne']; ring
      rw [hid, div_le_div_iff_of_pos_right h1ρ]
      linarith

variable {ι E Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- Expected squared-norm bound on the one-round mean iterate displacement
`agentMean (X ((r + 1) * τ)) - agentMean (X (r * τ))` in terms of the global gradient norm,
averaged stochastic gradient variance, and round drift sum. -/
theorem integral_norm_agentMean_round_sub_sq_le {L ρ σ γ : ℝ} {τ : ℕ} (hτ : 1 ≤ τ)
    {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i))
    {ℱ : Filtration ℕ mΩ} {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω))
    (r : ℕ) :
    ∫ ω, ‖agentMean (X ((r + 1) * τ) ω) - agentMean (X (r * τ) ω)‖ ^ 2 ∂μ ≤
      2 * γ ^ 2 * (τ : ℝ) ^ 2 * ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ +
      2 * γ ^ 2 * ((τ : ℝ) * σ ^ 2 / (Fintype.card ι : ℝ)) +
      2 * γ ^ 2 * (Fintype.card ι : ℝ)⁻¹ *
        ∫ ω, ‖driftSum gradF (fun k ↦ X k ω) r τ‖ ^ 2 ∂μ := by
  rcases eq_or_ne γ 0 with rfl | hγ_ne
  · have hzero :
        (fun ω ↦ ‖agentMean (X ((r + 1) * τ) ω) - agentMean (X (r * τ) ω)‖ ^ 2) = 0 := by
      ext1 ω
      have hsX := ((hstgt ω).round_step r).1
      simp only [zero_mul, mul_zero, inv_zero, zero_smul, sub_zero] at hsX
      rw [Pi.zero_apply, hsX,
        agentMean_kronIdMap_of_isBalancedConsensus (hmix.doublyStochastic r ω),
        sub_self, norm_zero, sq, mul_zero]
    rw [hzero]
    simp
  · have hn_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    let N₀ : Ω → PiLp 2 fun _ : ι ↦ E :=
      fun ω ↦ noiseSum gradF (fun k ↦ X k ω) (fun k ↦ G k ω) r τ
    let D₀ : Ω → PiLp 2 fun _ : ι ↦ E := fun ω ↦ driftSum gradF (fun k ↦ X k ω) r τ
    let u : Ω → E := fun ω ↦ (τ : ℝ) • globalGrad gradF (agentMean (X (r * τ) ω))
    let n : Ω → E := fun ω ↦ agentMean (N₀ ω)
    let v : Ω → E := fun ω ↦ agentMean (D₀ ω)
    have hdiff : ∀ ω, agentMean (X ((r + 1) * τ) ω) - agentMean (X (r * τ) ω) =
        -(γ • ((u ω + n ω) + v ω)) := fun ω ↦ by
      rw [agentMean_X_round hτ hγ_ne (fun r' ↦ hmix.doublyStochastic r' ω) (hstgt ω) r,
        ← agentMean_sum, sum_G_round_eq gradF (fun k ↦ X k ω) (fun k ↦ G k ω) r τ,
        agentMean_add, agentMean_add, agentMean_smul, agentMean_stackedGrad_consensusVec]
      dsimp only [u, n, v, N₀, D₀]
      abel
    have hpt_sq : (fun ω ↦ ‖agentMean (X ((r + 1) * τ) ω) - agentMean (X (r * τ) ω)‖ ^ 2) =
        fun ω ↦ γ ^ 2 * ‖(u ω + n ω) + v ω‖ ^ 2 := by
      ext1 ω
      rw [hdiff ω, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hX_meas := stronglyMeasurable_X hτ hX₀_meas hmix hgrad hstgt
    have hu_sm : StronglyMeasurable[ℱ (r * τ)] u :=
      (((continuous_globalGrad hsmooth).comp continuous_agentMean).comp_stronglyMeasurable
        (hX_meas (r * τ))).const_smul (τ : ℝ)
    have hu_L2 : MemLp u 2 μ :=
      (memLp_two_globalGrad_agentMean hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt
        (r * τ)).const_smul (τ : ℝ)
    have hn_L2 : MemLp n 2 μ := by
      convert (agentMeanCLM (ι := ι) (E := E)).comp_memLp' (memLp_two_noiseSum hgrad r) using 1
      ext ω; simp [n, N₀]
    have hD₀_L2 := memLp_two_driftSum hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt r
    have hv_L2 : MemLp v 2 μ := by
      convert (agentMeanCLM (ι := ι) (E := E)).comp_memLp' hD₀_L2 using 1
      ext ω; simp [v, D₀]
    have horth : ∫ ω, ⟪u ω, n ω⟫_ℝ ∂μ = 0 :=
      integral_inner_agentMean_noiseSum_eq_zero hgrad r hu_sm hu_L2
    have hun_eq : ∫ ω, ‖u ω + n ω‖ ^ 2 ∂μ = ∫ ω, ‖u ω‖ ^ 2 ∂μ + ∫ ω, ‖n ω‖ ^ 2 ∂μ :=
      integral_norm_add_sq_of_inner_zero hu_L2 hn_L2 horth
    have hun_L2 : MemLp (fun ω ↦ u ω + n ω) 2 μ := hu_L2.add hn_L2
    have hy := integral_norm_add_sq_le_young hun_L2 hv_L2 zero_lt_one
    rw [inv_one, show (1 : ℝ) + 1 = 2 by norm_num, hun_eq] at hy
    have hu_eq : ∫ ω, ‖u ω‖ ^ 2 ∂μ =
        (τ : ℝ) ^ 2 * ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ := by
      simp only [u, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]
    have hn_le : ∫ ω, ‖n ω‖ ^ 2 ∂μ ≤ (τ : ℝ) * σ ^ 2 / (Fintype.card ι : ℝ) :=
      integral_norm_agentMean_noiseSum_sq_le hτ hsmooth hX₀_meas hmix hgrad hstgt r
    have hv_le : ∫ ω, ‖v ω‖ ^ 2 ∂μ ≤ (Fintype.card ι : ℝ)⁻¹ * ∫ ω, ‖D₀ ω‖ ^ 2 ∂μ := by
      calc ∫ ω, ‖v ω‖ ^ 2 ∂μ
          ≤ ∫ ω, (Fintype.card ι : ℝ)⁻¹ * ‖D₀ ω‖ ^ 2 ∂μ :=
            integral_mono (hv_L2.integrable_norm_pow two_ne_zero)
              ((hD₀_L2.integrable_norm_pow two_ne_zero).const_mul _) fun ω ↦ by
                have hm := mul_le_mul_of_nonneg_left (norm_agentMean_sq_le (D₀ ω))
                  (inv_nonneg.mpr hn_pos.le)
                rwa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hm
        _ = (Fintype.card ι : ℝ)⁻¹ * ∫ ω, ‖D₀ ω‖ ^ 2 ∂μ := integral_const_mul _ _
    have hsum_le : ∫ ω, ‖(u ω + n ω) + v ω‖ ^ 2 ∂μ ≤
        2 * (τ : ℝ) ^ 2 * ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ +
        2 * ((τ : ℝ) * σ ^ 2 / (Fintype.card ι : ℝ)) +
        2 * (Fintype.card ι : ℝ)⁻¹ * ∫ ω, ‖D₀ ω‖ ^ 2 ∂μ := by
      linarith
    rw [hpt_sq, integral_const_mul]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg γ)
    linarith

/-- Tight round-to-round gradient-tracking residual contraction for `ST-GT` under
`γ ≤ (1 - ρ) / (12 * τ * L)` without assuming strong convexity. -/
theorem lem_tracking_err_tight {L ρ σ γ : ℝ} {τ : ℕ} (hτ : 1 ≤ τ) (hL : 0 < L)
    (hγ₀ : 0 ≤ γ) (hγ : γ ≤ (1 - ρ) / (12 * (τ : ℝ) * L))
    {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i))
    {ℱ : Filtration ℕ mΩ} {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω))
    (r : ℕ) :
    ∫ ω, ‖upsilon gradF (X ((r + 1) * τ) ω) (Y ((r + 1) * τ) ω) (G ((r + 1) * τ) ω)‖ ^ 2 ∂μ ≤
      (3 + ρ) / 4 * ∫ ω, ‖upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)‖ ^ 2 ∂μ +
      12 * (1 + ρ) * L ^ 2 / (1 - ρ) *
        ∫ ω, ‖X (r * τ) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ +
      8 * (1 + ρ) / (1 - ρ) * (Fintype.card ι : ℝ) *
        ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ +
      (27 / 4 : ℝ) * (Fintype.card ι : ℝ) * (σ ^ 2 / (τ : ℝ)) := by
  have hρ_nn := hmix.rho_nonneg
  have hρ_lt1 := hmix.rho_lt_one
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
  have hτ_pos : 0 < (τ : ℝ) := by positivity
  have hτ_ne : (τ : ℝ) ≠ 0 := hτ_pos.ne'
  have hn_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := hn_pos.ne'
  let Δ₀ : Ω → PiLp 2 fun _ : ι ↦ E :=
    fun ω ↦ X (r * τ) ω - consensusVec ι (agentMean (X (r * τ) ω))
  let Υ₀ : Ω → PiLp 2 fun _ : ι ↦ E :=
    fun ω ↦ upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)
  let EX : ℝ := ∫ ω, ‖Δ₀ ω‖ ^ 2 ∂μ
  let EY : ℝ := ∫ ω, ‖Υ₀ ω‖ ^ 2 ∂μ
  let EG : ℝ := ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ
  have hEX_nn : 0 ≤ EX := integral_nonneg fun _ ↦ sq_nonneg _
  have hEY_nn : 0 ≤ EY := integral_nonneg fun _ ↦ sq_nonneg _
  have hEG_nn : 0 ≤ EG := integral_nonneg fun _ ↦ sq_nonneg _
  have hX_meas := stronglyMeasurable_X hτ hX₀_meas hmix hgrad hstgt
  have hX_L2 := memLp_two_X hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt
  rcases eq_or_lt_of_le hγ₀ with rfl | hγ_pos
  · let U₀ : Ω → PiLp 2 fun _ : ι ↦ E := fun ω ↦
      (stackedGrad gradF (X (r * τ) ω) -
        stackedGrad gradF (consensusVec ι (agentMean (X (r * τ) ω)))) +
      consensusVec ι (globalGrad gradF (agentMean (X (r * τ) ω)))
    let N₀ : Ω → PiLp 2 fun _ : ι ↦ E :=
      fun ω ↦ noiseSum gradF (fun k ↦ X k ω) (fun k ↦ G k ω) r τ
    have hΥ_zero : (fun ω ↦ upsilon gradF (X ((r + 1) * τ) ω) (Y ((r + 1) * τ) ω)
        (G ((r + 1) * τ) ω)) = fun ω ↦ -(U₀ ω - (-(τ : ℝ)⁻¹) • N₀ ω) := by
      ext1 ω
      have hsX := ((hstgt ω).round_step r).1
      have hsY := ((hstgt ω).round_step r).2
      simp only [zero_mul, mul_zero, inv_zero, zero_smul, sub_zero, map_zero, zero_add] at hsX hsY
      have hmean_eq : agentMean (X ((r + 1) * τ) ω) = agentMean (X (r * τ) ω) := by
        rw [hsX, agentMean_kronIdMap_of_isBalancedConsensus (hmix.doublyStochastic r ω)]
      have hXloc : ∀ t ∈ Finset.range τ, X (r * τ + t) ω = X (r * τ) ω := fun t ht ↦ by
        simpa [zero_smul] using X_local_eq (hstgt ω) r t (Finset.mem_range.mp ht)
      have hdrift_eq : driftSum gradF (fun k ↦ X k ω) r τ =
          (τ : ℝ) • (stackedGrad gradF (X (r * τ) ω) -
            stackedGrad gradF (consensusVec ι (agentMean (X (r * τ) ω)))) := by
        rw [driftSum_def, Finset.sum_congr rfl fun t ht ↦ by rw [hXloc t ht],
          Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul ℝ]
      rw [upsilon_def, hmean_eq, hsY, sum_G_round_eq gradF (fun k ↦ X k ω) (fun k ↦ G k ω) r τ,
        hdrift_eq]
      dsimp only [U₀, N₀]
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hτ_ne, one_smul, neg_smul, sub_neg_eq_add]
      abel
    have hU₀_sm : StronglyMeasurable[ℱ (r * τ)] U₀ := by
      have h1 := (continuous_stackedGrad hsmooth).comp_stronglyMeasurable (hX_meas (r * τ))
      have h2 := ((continuous_stackedGrad hsmooth).comp
        ((continuous_consensusVec ι).comp continuous_agentMean)).comp_stronglyMeasurable
        (hX_meas (r * τ))
      have h3 := ((continuous_consensusVec ι).comp
        ((continuous_globalGrad hsmooth).comp continuous_agentMean)).comp_stronglyMeasurable
        (hX_meas (r * τ))
      exact (h1.sub h2).add h3
    have hsg_L2 : ∀ {V : Ω → PiLp 2 fun _ : ι ↦ E}, StronglyMeasurable V → MemLp V 2 μ →
        MemLp (fun ω ↦ stackedGrad gradF (V ω)) 2 μ := fun {V} hsm hL2 ↦ by
      refine (((hL2.norm.const_mul L).add (memLp_const ‖stackedGrad gradF 0‖))).mono
        ((continuous_stackedGrad hsmooth).comp_stronglyMeasurable hsm).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      have hrhs : 0 ≤ L * ‖V ω‖ + ‖stackedGrad gradF 0‖ :=
        add_nonneg (mul_nonneg hL.le (norm_nonneg _)) (norm_nonneg _)
      simpa [Real.norm_of_nonneg hrhs] using norm_stackedGrad_le hsmooth (V ω)
    have hconst_L2 : MemLp (fun ω ↦ consensusVec ι (agentMean (X (r * τ) ω))) 2 μ := by
      convert ((consensusVecCLM ι).comp (agentMeanCLM (E := E))).comp_memLp' (hX_L2 (r * τ)) using 1
      ext ω; simp
    have hgconst_L2 : MemLp
        (fun ω ↦ consensusVec ι (globalGrad gradF (agentMean (X (r * τ) ω)))) 2 μ := by
      convert (consensusVecCLM ι).comp_memLp'
        (memLp_two_globalGrad_agentMean hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt (r * τ)) using 1
      ext ω; simp
    have hdiff_L2 : MemLp (fun ω ↦ stackedGrad gradF (X (r * τ) ω) -
        stackedGrad gradF (consensusVec ι (agentMean (X (r * τ) ω)))) 2 μ :=
      (hsg_L2 ((hX_meas (r * τ)).mono (ℱ.le _)) (hX_L2 (r * τ))).sub
        (hsg_L2 (((continuous_consensusVec ι).comp continuous_agentMean).comp_stronglyMeasurable
          ((hX_meas (r * τ)).mono (ℱ.le _))) hconst_L2)
    have hU₀_L2 : MemLp U₀ 2 μ := hdiff_L2.add hgconst_L2
    have hN₀_L2 : MemLp N₀ 2 μ := memLp_two_noiseSum hgrad r
    have horth := integral_inner_noiseSum_eq_zero hgrad r hU₀_sm hU₀_L2
    have hsplit : ∫ ω, ‖upsilon gradF (X ((r + 1) * τ) ω) (Y ((r + 1) * τ) ω)
        (G ((r + 1) * τ) ω)‖ ^ 2 ∂μ =
        ∫ ω, ‖U₀ ω‖ ^ 2 ∂μ + (-(τ : ℝ)⁻¹) ^ 2 * ∫ ω, ‖N₀ ω‖ ^ 2 ∂μ := by
      simp_rw [congrFun hΥ_zero, norm_neg]
      exact integral_norm_sub_smul_sq_of_inner_zero hU₀_L2 hN₀_L2 horth (-(τ : ℝ)⁻¹)
    have hU₀_le : ∫ ω, ‖U₀ ω‖ ^ 2 ∂μ ≤ 2 * L ^ 2 * EX + 2 * (Fintype.card ι : ℝ) * EG := by
      have hy := integral_norm_add_sq_le_young hdiff_L2 hgconst_L2 zero_lt_one
      rw [inv_one, show (1 : ℝ) + 1 = 2 by norm_num] at hy
      have hlip_int : ∫ ω, ‖stackedGrad gradF (X (r * τ) ω) -
          stackedGrad gradF (consensusVec ι (agentMean (X (r * τ) ω)))‖ ^ 2 ∂μ ≤ L ^ 2 * EX := by
        calc ∫ ω, ‖stackedGrad gradF (X (r * τ) ω) -
              stackedGrad gradF (consensusVec ι (agentMean (X (r * τ) ω)))‖ ^ 2 ∂μ
            ≤ ∫ ω, L ^ 2 * ‖Δ₀ ω‖ ^ 2 ∂μ :=
              integral_mono (hdiff_L2.integrable_norm_pow two_ne_zero)
                ((memLp_two_consensusErr hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt
                  (r * τ)).integrable_norm_pow two_ne_zero |>.const_mul (L ^ 2))
                fun ω ↦ by
                  simpa only [Δ₀, mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
                    (norm_stackedGrad_sub_le hsmooth _ _) 2
          _ = L ^ 2 * EX := integral_const_mul _ _
      have hg_eq : ∫ ω, ‖consensusVec ι (globalGrad gradF (agentMean (X (r * τ) ω)))‖ ^ 2 ∂μ =
          (Fintype.card ι : ℝ) * EG := by
        simp only [Optimization.norm_consensusVec_sq, integral_const_mul, EG]
      linarith
    have hN₀_le : (-(τ : ℝ)⁻¹) ^ 2 * ∫ ω, ‖N₀ ω‖ ^ 2 ∂μ ≤
        (Fintype.card ι : ℝ) * (σ ^ 2 / (τ : ℝ)) := by
      have hn := integral_norm_noiseSum_sq_le hτ hsmooth hX₀_meas hmix hgrad hstgt r
      have hm := mul_le_mul_of_nonneg_left hn (sq_nonneg (-(τ : ℝ)⁻¹))
      have hid : (-(τ : ℝ)⁻¹) ^ 2 * ((Fintype.card ι : ℝ) * (τ : ℝ) * σ ^ 2) =
          (Fintype.card ι : ℝ) * (σ ^ 2 / (τ : ℝ)) := by field_simp [hτ_ne]
      linarith
    have hrat_ge1 : 1 ≤ (1 + ρ) / (1 - ρ) := by
      rw [one_le_div h1ρ_pos]; linarith
    have hcX : 2 * L ^ 2 * EX ≤ 12 * (1 + ρ) * L ^ 2 / (1 - ρ) * EX := by
      have : 2 * L ^ 2 ≤ 12 * (1 + ρ) * L ^ 2 / (1 - ρ) := by
        rw [show 12 * (1 + ρ) * L ^ 2 / (1 - ρ) = 12 * ((1 + ρ) / (1 - ρ)) * L ^ 2 by ring]
        nlinarith
      exact mul_le_mul_of_nonneg_right this hEX_nn
    have hcG : 2 * (Fintype.card ι : ℝ) * EG ≤
        8 * (1 + ρ) / (1 - ρ) * (Fintype.card ι : ℝ) * EG := by
      have : (2 : ℝ) ≤ 8 * (1 + ρ) / (1 - ρ) := by
        rw [show 8 * (1 + ρ) / (1 - ρ) = 8 * ((1 + ρ) / (1 - ρ)) by ring]; linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right this hn_pos.le) hEG_nn
    have hcY : 0 ≤ (3 + ρ) / 4 * EY := by positivity
    have hcN : (Fintype.card ι : ℝ) * (σ ^ 2 / (τ : ℝ)) ≤
        (27 / 4 : ℝ) * (Fintype.card ι : ℝ) * (σ ^ 2 / (τ : ℝ)) := by
      have : 0 ≤ (Fintype.card ι : ℝ) * (σ ^ 2 / (τ : ℝ)) := by positivity
      linarith
    rw [hsplit]
    linarith
  · have hγ8 : γ ≤ 1 / (8 * (τ : ℝ) * L) := by
      refine hγ.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
      nlinarith [mul_pos hτ_pos hL]
    have hγτL : γ * (τ : ℝ) * L ≤ (1 - ρ) / 12 := by
      have h12 := (le_div_iff₀ (by positivity : 0 < 12 * (τ : ℝ) * L)).mp hγ
      linarith
    have hγτL_sq : γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 ≤ (1 - ρ) ^ 2 / 144 := by
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ γ * (τ : ℝ) * L) hγτL 2
      linarith
    let D₀ : Ω → PiLp 2 fun _ : ι ↦ E := fun ω ↦ driftSum gradF (fun k ↦ X k ω) r τ
    let N₀ : Ω → PiLp 2 fun _ : ι ↦ E :=
      fun ω ↦ noiseSum gradF (fun k ↦ X k ω) (fun k ↦ G k ω) r τ
    let A_Y : Ω → PiLp 2 fun _ : ι ↦ E :=
      fun ω ↦ Matrix.kronIdMap (W r ω - completeConsensus ι) (Υ₀ ω)
    let A_N : Ω → PiLp 2 fun _ : ι ↦ E :=
      fun ω ↦ Matrix.kronIdMap (W r ω - 1) ((τ : ℝ)⁻¹ • N₀ ω)
    let U₁ : Ω → PiLp 2 fun _ : ι ↦ E := fun ω ↦ A_Y ω + A_N ω
    let A_D : Ω → PiLp 2 fun _ : ι ↦ E :=
      fun ω ↦ Matrix.kronIdMap (W r ω - 1) ((τ : ℝ)⁻¹ • D₀ ω)
    let C_mean : Ω → PiLp 2 fun _ : ι ↦ E := fun ω ↦
      Matrix.kronIdMap (Matrix.consensusProjMatrix ι)
        (stackedGrad gradF (consensusVec ι (agentMean (X ((r + 1) * τ) ω))) -
          stackedGrad gradF (consensusVec ι (agentMean (X (r * τ) ω))))
    let U₂ : Ω → PiLp 2 fun _ : ι ↦ E := fun ω ↦ A_D ω + C_mean ω
    have hΥ_eq : (fun ω ↦ upsilon gradF (X ((r + 1) * τ) ω) (Y ((r + 1) * τ) ω)
        (G ((r + 1) * τ) ω)) = fun ω ↦ U₁ ω + U₂ ω := by
      ext1 ω
      rw [upsilon_round_eq hτ hγ_pos.ne' (fun r' ↦ hmix.doublyStochastic r' ω) gradF (hstgt ω) r,
        smul_add, map_add]
      dsimp only [U₁, U₂, A_Y, A_N, A_D, C_mean, Υ₀, D₀, N₀]
      abel
    have hM₁_meas : Measurable[MeasurableSpace.comap (W r) inferInstance]
        (fun ω ↦ W r ω - completeConsensus ι) :=
      (continuous_id.sub continuous_const).measurable.comp (comap_measurable (W r))
    have hM₂_meas : Measurable[MeasurableSpace.comap (W r) inferInstance]
        (fun ω ↦ W r ω - 1) :=
      (continuous_id.sub continuous_const).measurable.comp (comap_measurable (W r))
    have hM₁_int := hmix.integrable_sub_avgMatrix_sq r
    have hM₂_int := hmix.integrable_spectralNorm_sub_one_sq r
    have hΥ₀_sm : StronglyMeasurable[ℱ (r * τ)] Υ₀ :=
      stronglyMeasurable_upsilon hτ hsmooth hX₀_meas hmix hgrad hstgt r
    have hΥ₀_pre : StronglyMeasurable[preMix r] Υ₀ :=
      hΥ₀_sm.mono ((ℱ.mono (Nat.le_add_right _ _)).trans (hmix.filtration_le r).1)
    have hΥ₀_L2 : MemLp Υ₀ 2 μ :=
      memLp_two_upsilon hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt (r * τ)
    have hN₀_pre : StronglyMeasurable[preMix r] N₀ :=
      stronglyMeasurable_noiseSum hτ hsmooth hX₀_meas hmix hgrad hstgt r
    have hN₀_L2 : MemLp N₀ 2 μ := memLp_two_noiseSum hgrad r
    have hD₀_pre : StronglyMeasurable[preMix r] D₀ :=
      stronglyMeasurable_driftSum hτ hsmooth hX₀_meas hmix hgrad hstgt r
    have hD₀_L2 : MemLp D₀ 2 μ :=
      memLp_two_driftSum hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt r
    have hAY_L2 : MemLp A_Y 2 μ :=
      (integral_norm_kronIdMap_sq_le_of_indep hmix r hM₁_meas hM₁_int hΥ₀_pre hΥ₀_L2).2.1
    have hAN_L2 : MemLp A_N 2 μ := by
      simpa only [A_N, Pi.smul_apply] using
        (integral_norm_kronIdMap_sq_le_of_indep hmix r hM₂_meas hM₂_int
          (hN₀_pre.const_smul (τ : ℝ)⁻¹) (hN₀_L2.const_smul (τ : ℝ)⁻¹)).2.1
    have hU₁_L2 : MemLp U₁ 2 μ := hAY_L2.add hAN_L2
    have hAD_L2 : MemLp A_D 2 μ := by
      simpa only [A_D, Pi.smul_apply] using
        (integral_norm_kronIdMap_sq_le_of_indep hmix r hM₂_meas hM₂_int
          (hD₀_pre.const_smul (τ : ℝ)⁻¹) (hD₀_L2.const_smul (τ : ℝ)⁻¹)).2.1
    have hsg_const_L2 : ∀ k, MemLp
        (fun ω ↦ stackedGrad gradF (consensusVec ι (agentMean (X k ω)))) 2 μ := fun k ↦ by
      have hc_L2 : MemLp (fun ω ↦ consensusVec ι (agentMean (X k ω))) 2 μ := by
        convert ((consensusVecCLM ι).comp (agentMeanCLM (E := E))).comp_memLp' (hX_L2 k) using 1
        ext ω; simp
      have hsm := ((continuous_consensusVec ι).comp continuous_agentMean).comp_stronglyMeasurable
        ((hX_meas k).mono (ℱ.le k))
      refine (((hc_L2.norm.const_mul L).add (memLp_const ‖stackedGrad gradF 0‖))).mono
        ((continuous_stackedGrad hsmooth).comp_stronglyMeasurable hsm).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      have hrhs : 0 ≤ L * ‖consensusVec ι (agentMean (X k ω))‖ + ‖stackedGrad gradF 0‖ :=
        add_nonneg (mul_nonneg hL.le (norm_nonneg _)) (norm_nonneg _)
      change ‖stackedGrad gradF (consensusVec ι (agentMean (X k ω)))‖ ≤
        ‖L * ‖consensusVec ι (agentMean (X k ω))‖ + ‖stackedGrad gradF 0‖‖
      rw [Real.norm_of_nonneg hrhs]
      exact norm_stackedGrad_le hsmooth _
    have hC_L2 : MemLp C_mean 2 μ := by
      convert (Matrix.kronIdCLM (E := E) (Matrix.consensusProjMatrix ι)).comp_memLp'
        ((hsg_const_L2 ((r + 1) * τ)).sub (hsg_const_L2 (r * τ))) using 1
      ext ω; simp [C_mean, Matrix.kronIdCLM_apply]
    have hU₂_L2 : MemLp U₂ 2 μ := hAD_L2.add hC_L2
    have horth_U₁ : ∫ ω, ⟪A_Y ω, A_N ω⟫_ℝ ∂μ = 0 := by
      have hpt : (fun ω ↦ ⟪A_Y ω, A_N ω⟫_ℝ) = fun ω ↦ (τ : ℝ)⁻¹ *
          ⟪Matrix.kronIdMap (W r ω - completeConsensus ι) (Υ₀ ω),
            Matrix.kronIdMap (W r ω - 1) (N₀ ω)⟫_ℝ := by
        ext1 ω; dsimp only [A_Y, A_N]; rw [map_smul, real_inner_smul_right]
      rw [hpt, integral_const_mul, integral_inner_kronIdMap_kronIdMap_eq_zero_of_indep
        hτ hsmooth hX₀_meas hmix hgrad hstgt r hM₁_meas hM₂_meas hM₁_int hM₂_int hΥ₀_sm hΥ₀_L2,
        mul_zero]
    have hAY_le : ∫ ω, ‖A_Y ω‖ ^ 2 ∂μ ≤ ρ * EY :=
      integral_norm_kronIdMap_sub_avgMatrix_sq_le hmix r hΥ₀_pre hΥ₀_L2
    have hAN_le : ∫ ω, ‖A_N ω‖ ^ 2 ∂μ ≤
        2 * (1 + ρ) * ((Fintype.card ι : ℝ) * (σ ^ 2 / (τ : ℝ))) := by
      have h1 := integral_norm_kronIdMap_sub_one_sq_le hmix r
        (hN₀_pre.const_smul (τ : ℝ)⁻¹) (hN₀_L2.const_smul (τ : ℝ)⁻¹)
      have h2 : ∫ ω, ‖(τ : ℝ)⁻¹ • N₀ ω‖ ^ 2 ∂μ ≤
          (Fintype.card ι : ℝ) * (σ ^ 2 / (τ : ℝ)) := by
        simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]
        have hn := integral_norm_noiseSum_sq_le hτ hsmooth hX₀_meas hmix hgrad hstgt r
        have hm := mul_le_mul_of_nonneg_left hn (sq_nonneg (τ : ℝ)⁻¹)
        have hid : (τ : ℝ)⁻¹ ^ 2 * ((Fintype.card ι : ℝ) * (τ : ℝ) * σ ^ 2) =
            (Fintype.card ι : ℝ) * (σ ^ 2 / (τ : ℝ)) := by field_simp [hτ_ne]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hU₁_le : ∫ ω, ‖U₁ ω‖ ^ 2 ∂μ ≤
        ρ * EY + 2 * (1 + ρ) * ((Fintype.card ι : ℝ) * (σ ^ 2 / (τ : ℝ))) := by
      rw [integral_norm_add_sq_of_inner_zero hAY_L2 hAN_L2 horth_U₁]
      linarith
    obtain ⟨δ, hδ_pos, hδ1, hδ2, hδ3⟩ := exists_tracking_young_weight hρ_nn hρ_lt1
    have hsplit_main : ∫ ω, ‖upsilon gradF (X ((r + 1) * τ) ω) (Y ((r + 1) * τ) ω)
        (G ((r + 1) * τ) ω)‖ ^ 2 ∂μ ≤
        (1 + ρ) / 2 * EY + (16 / 3 : ℝ) * (Fintype.card ι : ℝ) * (σ ^ 2 / (τ : ℝ)) +
        2 / (1 - ρ) * ∫ ω, ‖U₂ ω‖ ^ 2 ∂μ := by
      simp_rw [congrFun hΥ_eq]
      have hy := integral_norm_add_sq_le_young hU₁_L2 hU₂_L2 hδ_pos
      have hm1 := mul_le_mul_of_nonneg_left hU₁_le (by positivity : 0 ≤ 1 + δ)
      have hcY1 := mul_le_mul_of_nonneg_right hδ1 hEY_nn
      have hcN1 := mul_le_mul_of_nonneg_right hδ2
        (by positivity : 0 ≤ (Fintype.card ι : ℝ) * (σ ^ 2 / (τ : ℝ)))
      have hm2 := mul_le_mul_of_nonneg_right hδ3
        (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖U₂ ω‖)
      linarith
    let ED : ℝ := ∫ ω, ‖D₀ ω‖ ^ 2 ∂μ
    have hED_nn : 0 ≤ ED := integral_nonneg fun _ ↦ sq_nonneg _
    have hAD_le : ∫ ω, ‖A_D ω‖ ^ 2 ∂μ ≤ 2 * (1 + ρ) * ((τ : ℝ)⁻¹ ^ 2 * ED) := by
      have h1 := integral_norm_kronIdMap_sub_one_sq_le hmix r
        (hD₀_pre.const_smul (τ : ℝ)⁻¹) (hD₀_L2.const_smul (τ : ℝ)⁻¹)
      simpa only [A_D, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        integral_const_mul, ED] using h1
    have hmean_diff_L2 : MemLp
        (fun ω ↦ agentMean (X ((r + 1) * τ) ω) - agentMean (X (r * τ) ω)) 2 μ :=
      (memLp_two_agentMean_X hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt ((r + 1) * τ)).sub
        (memLp_two_agentMean_X hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt (r * τ))
    have hC_le : ∫ ω, ‖C_mean ω‖ ^ 2 ∂μ ≤
        (Fintype.card ι : ℝ) * L ^ 2 *
          ∫ ω, ‖agentMean (X ((r + 1) * τ) ω) - agentMean (X (r * τ) ω)‖ ^ 2 ∂μ := by
      calc ∫ ω, ‖C_mean ω‖ ^ 2 ∂μ
          ≤ ∫ ω, ((Fintype.card ι : ℝ) * L ^ 2) *
              ‖agentMean (X ((r + 1) * τ) ω) - agentMean (X (r * τ) ω)‖ ^ 2 ∂μ :=
            integral_mono (hC_L2.integrable_norm_pow two_ne_zero)
              ((hmean_diff_L2.integrable_norm_pow two_ne_zero).const_mul _) fun ω ↦ by
                dsimp only [C_mean]
                rw [Matrix.kronIdMap_consensusProjMatrix_eq, ← Optimization.consensusVec_def]
                refine (norm_sub_consensusVec_sq_le _).trans ?_
                have hlip := pow_le_pow_left₀ (norm_nonneg _) (norm_stackedGrad_sub_le hsmooth
                  (consensusVec ι (agentMean (X ((r + 1) * τ) ω)))
                  (consensusVec ι (agentMean (X (r * τ) ω)))) 2
                rw [← Optimization.consensusVec_sub, mul_pow,
                  Optimization.norm_consensusVec_sq] at hlip
                linarith
        _ = (Fintype.card ι : ℝ) * L ^ 2 *
              ∫ ω, ‖agentMean (X ((r + 1) * τ) ω) - agentMean (X (r * τ) ω)‖ ^ 2 ∂μ := by
            rw [integral_const_mul, mul_assoc]
    have hmean_round := integral_norm_agentMean_round_sub_sq_le hτ hsmooth hX₀_meas hX₀_L2
      hmix hgrad hstgt r
    have hC_le' : ∫ ω, ‖C_mean ω‖ ^ 2 ∂μ ≤
        2 * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2) * ((Fintype.card ι : ℝ) * EG) +
        2 * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2) * (σ ^ 2 / (τ : ℝ)) +
        2 * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2) * ((τ : ℝ)⁻¹ ^ 2 * ED) := by
      have hm := mul_le_mul_of_nonneg_left hmean_round
        (by positivity : 0 ≤ (Fintype.card ι : ℝ) * L ^ 2)
      exact hC_le.trans (hm.trans_eq (by field_simp [hn_ne, hτ_ne]; rfl))
    have hU₂_young : ∫ ω, ‖U₂ ω‖ ^ 2 ∂μ ≤
        (4 / 3 : ℝ) * ∫ ω, ‖A_D ω‖ ^ 2 ∂μ + 4 * ∫ ω, ‖C_mean ω‖ ^ 2 ∂μ := by
      have hy := integral_norm_add_sq_le_young hAD_L2 hC_L2 (by positivity : (0 : ℝ) < 1 / 3)
      norm_num at hy; exact hy
    have h1ρ_sq : (1 - ρ) ^ 2 ≤ 1 := by nlinarith only [hρ_nn, hρ_lt1]
    have hU₂_le : ∫ ω, ‖U₂ ω‖ ^ 2 ∂μ ≤
        (49 / 18 : ℝ) * (1 + ρ) * ((τ : ℝ)⁻¹ ^ 2 * ED) +
        8 * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2) * ((Fintype.card ι : ℝ) * EG) +
        8 * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2) * (σ ^ 2 / (τ : ℝ)) := by
      have hcED : (8 / 3 : ℝ) * (1 + ρ) + 8 * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2) ≤
          (49 / 18 : ℝ) * (1 + ρ) := by linarith only [hγτL_sq, h1ρ_sq, hρ_nn]
      have hmED := mul_le_mul_of_nonneg_right hcED (by positivity : 0 ≤ (τ : ℝ)⁻¹ ^ 2 * ED)
      linarith
    have hCD := client_divergence_tight hτ hL hγ₀ hγ8 hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt r
    have hED_scaled : (τ : ℝ)⁻¹ ^ 2 * ED ≤ 2 * L ^ 2 * EX +
        (5 / 2 : ℝ) * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2) * EY +
        (5 / 2 : ℝ) * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2) * ((Fintype.card ι : ℝ) * EG) +
        (3 / 4 : ℝ) * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2) *
          ((Fintype.card ι : ℝ) * (σ ^ 2 / (τ : ℝ))) := by
      have hdr := integral_norm_driftSum_sq_le hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt r
      have hCD_mul := mul_le_mul_of_nonneg_left hCD hn_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul] at hCD_mul
      exact (mul_le_mul_of_nonneg_left
        (hdr.trans (mul_le_mul_of_nonneg_left hCD_mul (by positivity)))
        (sq_nonneg (τ : ℝ)⁻¹)).trans_eq
        (by field_simp [hn_ne, hτ_ne]; dsimp only [EX, EY, EG, Δ₀, Υ₀]; ring)
    let K : ℝ := 2 / (1 - ρ) * ((49 / 18 : ℝ) * (1 + ρ))
    have hK_nn : 0 ≤ K := by positivity
    have h1ρ_inv : (1 - ρ)⁻¹ * (1 - ρ) = 1 := inv_mul_cancel₀ h1ρ_pos.ne'
    have h1_le_card : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
    have hcard_sig : σ ^ 2 / (τ : ℝ) ≤ (Fintype.card ι : ℝ) * (σ ^ 2 / (τ : ℝ)) := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right h1_le_card (by positivity : 0 ≤ σ ^ 2 / (τ : ℝ))
    have hcX : K * (2 * L ^ 2) ≤ 12 * (1 + ρ) * L ^ 2 / (1 - ρ) := by
      have hid : K * (2 * L ^ 2) = (98 / 9 : ℝ) * ((1 + ρ) * L ^ 2 / (1 - ρ)) := by
        dsimp only [K]; ring
      have hid2 : 12 * (1 + ρ) * L ^ 2 / (1 - ρ) = 12 * ((1 + ρ) * L ^ 2 / (1 - ρ)) := by ring
      have hnn : 0 ≤ (1 + ρ) * L ^ 2 / (1 - ρ) := by positivity
      linarith only [hid, hid2, hnn]
    have hcY : (1 + ρ) / 2 + K * ((5 / 2 : ℝ) * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2)) ≤
        (3 + ρ) / 4 := by
      have h1 : K * ((5 / 2 : ℝ) * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2)) ≤
          K * ((5 / 2 : ℝ) * ((1 - ρ) ^ 2 / 144)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hγτL_sq (by positivity)) hK_nn
      have hid : K * ((5 / 2 : ℝ) * ((1 - ρ) ^ 2 / 144)) =
          (245 / 2592 : ℝ) * (1 + ρ) * (1 - ρ) := by
        dsimp only [K]; simp only [div_eq_mul_inv]
        linear_combination (245 / 2592 : ℝ) * (1 + ρ) * (1 - ρ) * h1ρ_inv
      nlinarith only [h1, hid, hρ_nn, hρ_lt1]
    have hcG : K * ((5 / 2 : ℝ) * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2)) +
        2 / (1 - ρ) * (8 * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2)) ≤ 8 * (1 + ρ) / (1 - ρ) := by
      have h1 : (K * (5 / 2 : ℝ) + 16 / (1 - ρ)) * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2) ≤
          (K * (5 / 2 : ℝ) + 16 / (1 - ρ)) * ((1 - ρ) ^ 2 / 144) :=
        mul_le_mul_of_nonneg_left hγτL_sq (by positivity)
      have hid : (K * (5 / 2 : ℝ) + 16 / (1 - ρ)) * ((1 - ρ) ^ 2 / 144) =
          ((245 / 2592 : ℝ) * (1 + ρ) + 1 / 9) * (1 - ρ) := by
        dsimp only [K]; simp only [div_eq_mul_inv]
        linear_combination ((245 / 2592 : ℝ) * (1 + ρ) + 1 / 9) * (1 - ρ) * h1ρ_inv
      have hrat_ge1 : 1 ≤ (1 + ρ) / (1 - ρ) := (one_le_div h1ρ_pos).mpr (by linarith only [hρ_nn])
      have hub : ((245 / 2592 : ℝ) * (1 + ρ) + 1 / 9) * (1 - ρ) ≤ 1 := by
        nlinarith only [hρ_nn, hρ_lt1]
      have h8 : (1 : ℝ) ≤ 8 * (1 + ρ) / (1 - ρ) := by
        rw [show 8 * (1 + ρ) / (1 - ρ) = 8 * ((1 + ρ) / (1 - ρ)) by ring]
        linarith only [hrat_ge1]
      have hlhs : K * ((5 / 2 : ℝ) * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2)) +
          2 / (1 - ρ) * (8 * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2)) =
          (K * (5 / 2 : ℝ) + 16 / (1 - ρ)) * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2) := by ring
      linarith only [hlhs, h1, hid, hub, h8]
    have hcN : (16 / 3 : ℝ) + K * ((3 / 4 : ℝ) * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2)) +
        2 / (1 - ρ) * (8 * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2)) ≤ 27 / 4 := by
      have h1 : (K * (3 / 4 : ℝ) + 16 / (1 - ρ)) * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2) ≤
          (K * (3 / 4 : ℝ) + 16 / (1 - ρ)) * ((1 - ρ) ^ 2 / 144) :=
        mul_le_mul_of_nonneg_left hγτL_sq (by positivity)
      have hid : (K * (3 / 4 : ℝ) + 16 / (1 - ρ)) * ((1 - ρ) ^ 2 / 144) =
          ((49 / 1728 : ℝ) * (1 + ρ) + 1 / 9) * (1 - ρ) := by
        dsimp only [K]; simp only [div_eq_mul_inv]
        linear_combination ((49 / 1728 : ℝ) * (1 + ρ) + 1 / 9) * (1 - ρ) * h1ρ_inv
      have hlhs : K * ((3 / 4 : ℝ) * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2)) +
          2 / (1 - ρ) * (8 * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2)) =
          (K * (3 / 4 : ℝ) + 16 / (1 - ρ)) * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2) := by ring
      nlinarith only [hlhs, h1, hid, hρ_nn, hρ_lt1]
    have h2U₂ : 2 / (1 - ρ) * ∫ ω, ‖U₂ ω‖ ^ 2 ∂μ ≤
        K * ((τ : ℝ)⁻¹ ^ 2 * ED) +
        2 / (1 - ρ) * (8 * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2)) * ((Fintype.card ι : ℝ) * EG) +
        2 / (1 - ρ) * (8 * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2)) *
          ((Fintype.card ι : ℝ) * (σ ^ 2 / (τ : ℝ))) := by
      have hm := mul_le_mul_of_nonneg_left hU₂_le (by positivity : 0 ≤ 2 / (1 - ρ))
      have hsig := mul_le_mul_of_nonneg_left hcard_sig
        (by positivity : 0 ≤ 2 / (1 - ρ) * (8 * (γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2)))
      have hK_def : 2 / (1 - ρ) * ((49 / 18 : ℝ) * (1 + ρ) * ((τ : ℝ)⁻¹ ^ 2 * ED)) =
          K * ((τ : ℝ)⁻¹ ^ 2 * ED) := by dsimp only [K]; ring
      linarith only [hm, hsig, hK_def]
    have hKED := mul_le_mul_of_nonneg_left hED_scaled hK_nn
    have hmX := mul_le_mul_of_nonneg_right hcX hEX_nn
    have hmY := mul_le_mul_of_nonneg_right hcY hEY_nn
    have hmG := mul_le_mul_of_nonneg_right hcG (mul_nonneg hn_pos.le hEG_nn)
    have hmN := mul_le_mul_of_nonneg_right hcN
      (by positivity : 0 ≤ (Fintype.card ι : ℝ) * (σ ^ 2 / (τ : ℝ)))
    linarith

/-- Round-to-round gradient-tracking residual contraction with exact constants
`((3 + ρ) / 4, 27 * (1 + ρ) * L ^ 2 / (1 - ρ), 8 * (1 + ρ) / (1 - ρ), 7)` under
`γ ≤ (1 - ρ) / (12 * τ * L)` and without assuming strong convexity. -/
theorem lem_tracking_err {L ρ σ γ : ℝ} {τ : ℕ} (hτ : 1 ≤ τ) (hL : 0 < L)
    (hγ₀ : 0 ≤ γ) (hγ : γ ≤ (1 - ρ) / (12 * (τ : ℝ) * L))
    {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i))
    {ℱ : Filtration ℕ mΩ} {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω))
    (r : ℕ) :
    ∫ ω, ‖upsilon gradF (X ((r + 1) * τ) ω) (Y ((r + 1) * τ) ω) (G ((r + 1) * τ) ω)‖ ^ 2 ∂μ ≤
      (3 + ρ) / 4 * ∫ ω, ‖upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)‖ ^ 2 ∂μ +
      27 * (1 + ρ) * L ^ 2 / (1 - ρ) *
        ∫ ω, ‖X (r * τ) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ +
      8 * (1 + ρ) / (1 - ρ) * (Fintype.card ι : ℝ) *
        ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ +
      7 * (Fintype.card ι : ℝ) * (σ ^ 2 / (τ : ℝ)) := by
  have htight := lem_tracking_err_tight hτ hL hγ₀ hγ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt r
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hmix.rho_lt_one
  have hρ_nn := hmix.rho_nonneg
  have hX_nn : 0 ≤ ((1 + ρ) * L ^ 2 / (1 - ρ)) *
      ∫ ω, ‖X (r * τ) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hN_nn : 0 ≤ (Fintype.card ι : ℝ) * (σ ^ 2 / (τ : ℝ)) := by positivity
  rw [show 12 * (1 + ρ) * L ^ 2 / (1 - ρ) = 12 * ((1 + ρ) * L ^ 2 / (1 - ρ)) by ring] at htight
  rw [show 27 * (1 + ρ) * L ^ 2 / (1 - ρ) = 27 * ((1 + ρ) * L ^ 2 / (1 - ρ)) by ring]
  linarith

end TrackingError

end Papers.arxiv_2512_01732
