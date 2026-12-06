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

public import Papers.arxiv_2512_01732.TrackingError

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Nonconvex Convergence Analysis of Spatio-Temporal Gradient Tracking

Nonconvex descent (`lem_nc_descent`, `lem_nc_descent_accu`), decoupled accumulated consensus and
tracking bounds (`lem_cons_err_accu`, `lem_tracking_err_accu`, `*_of_rho_pos`), and sublinear
convergence (`thm_nc_general_init`, `thm_nc`, `thm_nc_of_rho_pos`, Theorem 2) for
`arXiv:2512.01732v1`. Proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix NNReal ENNReal

namespace Papers.arxiv_2512_01732

open Matrix (IsBalancedConsensus agentMean completeConsensus)
open Optimization (consensusVec)

/-! ### 1. Private Hilbert-Space, Consensus, and Algebraic Helpers -/

section Helpers

private lemma norm_sq_le_two_sq_add_two_sub_sq {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b : H) : ‖a‖ ^ 2 ≤ 2 * ‖b‖ ^ 2 + 2 * ‖a - b‖ ^ 2 := by
  have h1 : ‖a‖ ^ 2 = ‖b + (a - b)‖ ^ 2 := by rw [add_sub_cancel]
  have h2 : 0 ≤ ‖b - (a - b)‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real] at h1; rw [norm_sub_sq_real] at h2; linarith only [h1, h2]

private lemma nc_polarization_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ L : ℝ} (hγ₀ : 0 ≤ γ) (hγL : γ * L ≤ 1) (g m : E) :
    -γ * ⟪g, m⟫_ℝ + (γ ^ 2 * L / 2) * ‖m‖ ^ 2 ≤ -(γ / 2) * ‖g‖ ^ 2 + (γ / 2) * ‖g - m‖ ^ 2 := by
  have h := mul_nonneg (mul_nonneg (by positivity : 0 ≤ γ / 2) (sub_nonneg.mpr hγL))
    (sq_nonneg ‖m‖)
  rw [norm_sub_sq_real]
  linarith only [h, show -(γ / 2) * ‖g‖ ^ 2 + (γ / 2) * (‖g‖ ^ 2 - 2 * ⟪g, m⟫_ℝ + ‖m‖ ^ 2) -
    (-γ * ⟪g, m⟫_ℝ + (γ ^ 2 * L / 2) * ‖m‖ ^ 2) = (γ / 2) * (1 - γ * L) * ‖m‖ ^ 2 by ring]

private lemma norm_sub_constAgent_agentMean_sq_le {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : PiLp 2 fun _ : ι ↦ E) (z : E) :
    ‖x - consensusVec ι (agentMean x)‖ ^ 2 ≤ ‖x - consensusVec ι z‖ ^ 2 := by
  have h := norm_sub_consensusVec_sq_le (x - consensusVec ι z)
  rwa [agentMean_sub, Optimization.consensusVec_def, Matrix.agentMean_replicate,
    ← Optimization.consensusVec_def, Optimization.consensusVec_sub,
    sub_sub_sub_cancel_right] at h

private lemma norm_globalGrad_sub_agentMean_stackedGrad_sq_le {ι E : Type*} [Fintype ι]
    [Nonempty ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : ℝ} {f : ι → E → ℝ}
    {gradF : ι → E → E} (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i))
    (x : PiLp 2 fun _ : ι ↦ E) (z : E) :
    ‖globalGrad gradF (agentMean x) - agentMean (stackedGrad gradF x)‖ ^ 2 ≤
      L ^ 2 * (Fintype.card ι : ℝ)⁻¹ * ‖x - consensusVec ι z‖ ^ 2 := by
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : ‖globalGrad gradF (agentMean x) - agentMean (stackedGrad gradF x)‖ ^ 2 ≤
      (Fintype.card ι : ℝ)⁻¹ *
        ‖stackedGrad gradF (consensusVec ι (agentMean x)) - stackedGrad gradF x‖ ^ 2 := by
    rw [← agentMean_stackedGrad_consensusVec (gradF := gradF), ← agentMean_sub]
    exact (le_inv_mul_iff₀ hn).mpr (norm_agentMean_sq_le _)
  have h2 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_stackedGrad_sub_le hsmooth (consensusVec ι (agentMean x)) x) 2
  rw [mul_pow, norm_sub_rev (consensusVec ι (agentMean x)) x] at h2
  exact h1.trans ((mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left
    (norm_sub_constAgent_agentMean_sq_le x z) (sq_nonneg L))) (by positivity)).trans_eq
    (by ring))

private lemma integral_norm_add_sq_of_inner_zero {Ω H : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {U V : Ω → H}
    (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) (horth : ∫ ω, ⟪U ω, V ω⟫_ℝ ∂μ = 0) :
    ∫ ω, ‖U ω + V ω‖ ^ 2 ∂μ = ∫ ω, ‖U ω‖ ^ 2 ∂μ + ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
  have hU_int := hU.integrable_norm_pow two_ne_zero
  have hUV_int : Integrable (fun ω ↦ ⟪U ω, V ω⟫_ℝ) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hU hV)
  have h12 : Integrable (fun ω ↦ ‖U ω‖ ^ 2 + 2 * ⟪U ω, V ω⟫_ℝ) μ := hU_int.add (hUV_int.const_mul 2)
  rw [show (fun ω ↦ ‖U ω + V ω‖ ^ 2) = fun ω ↦ (‖U ω‖ ^ 2 + 2 * ⟪U ω, V ω⟫_ℝ) + ‖V ω‖ ^ 2 from
      funext fun ω ↦ norm_add_sq_real _ _,
    integral_add h12 (hV.integrable_norm_pow two_ne_zero),
    integral_add hU_int (hUV_int.const_mul 2), integral_const_mul, horth, mul_zero, add_zero]

private lemma memLp_two_stackedGrad_of_memLp_two {ι E Ω : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L : ℝ} {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) {V : Ω → PiLp 2 fun _ : ι ↦ E}
    (hV_sm : StronglyMeasurable V) (hV_L2 : MemLp V 2 μ) :
    MemLp (fun ω ↦ stackedGrad gradF (V ω)) 2 μ := by
  refine ((hV_L2.norm.const_mul L).add (memLp_const ‖stackedGrad gradF 0‖)).mono
    ((continuous_stackedGrad hsmooth).comp_stronglyMeasurable hV_sm).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  simpa [Real.norm_of_nonneg (add_nonneg (mul_nonneg (hsmooth (Classical.arbitrary ι)).nonneg
    (norm_nonneg _)) (norm_nonneg _))] using norm_stackedGrad_le hsmooth (V ω)

private lemma avg_sum_le_of_contraction {ρ : ℝ} (hρ : ρ < 1) {R : ℕ} (hR : 1 ≤ R)
    (a b : ℕ → ℝ) (ha : ∀ r, 0 ≤ a r) (hstep : ∀ r, a (r + 1) ≤ (3 + ρ) / 4 * a r + b r) :
    (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R, a r ≤
      4 * a 0 / ((1 - ρ) * (R : ℝ)) + 4 / (1 - ρ) * ((R : ℝ)⁻¹ * ∑ r ∈ Finset.range R, b r) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ; have hR_pos : 0 < (R : ℝ) := by positivity
  have hsum := Finset.sum_le_sum (s := Finset.range R) fun r _ ↦ hstep r
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have htele : ∑ r ∈ Finset.range R, a (r + 1) - ∑ r ∈ Finset.range R, a r = a R - a 0 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub a R]
  have hlin : (1 - ρ) / 4 * ∑ r ∈ Finset.range R, a r ≤ a 0 + ∑ r ∈ Finset.range R, b r := by
    linarith only [hsum, htele, ha R]
  calc (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R, a r
      = 4 / ((1 - ρ) * (R : ℝ)) * ((1 - ρ) / 4 * ∑ r ∈ Finset.range R, a r) := by
        field_simp [h1ρ.ne', hR_pos.ne']
    _ ≤ 4 / ((1 - ρ) * (R : ℝ)) * (a 0 + ∑ r ∈ Finset.range R, b r) :=
        mul_le_mul_of_nonneg_left hlin (by positivity)
    _ = _ := by field_simp [h1ρ.ne', hR_pos.ne']

private lemma decouple_two_var {x y a0 b0 A B c d : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A)
    (h1 : x ≤ a0 + A * y + c) (h2 : y ≤ b0 + B * x + d) (hAB : A * B ≤ 1 / 2) :
    x ≤ 2 * a0 + 2 * A * b0 + 2 * c + 2 * A * d := by
  have h3 := (mul_le_mul_of_nonneg_left h2 hA).trans_eq
    (by ring : A * (b0 + B * x + d) = A * b0 + (A * B) * x + A * d)
  linarith only [h1, h3, mul_le_mul_of_nonneg_right hAB hx]

private lemma step_le_eight_inv {γ ρ τ L : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 < τ) (hL : 0 < L)
    (hγ : γ ≤ (1 - ρ) / (12 * τ * L)) : γ ≤ 1 / (8 * τ * L) :=
  hγ.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
    (by have hτL : 0 < τ * L := mul_pos hτ hL; nlinarith only [hρ, hτL]))

private lemma sq_rho_gamma_le {c ρ γ τ L : ℝ} (hρ : 0 ≤ ρ) (hc : 0 ≤ c) (hτ : 0 ≤ τ)
    (hL : 0 ≤ L) (hγ : 0 ≤ γ) (h : c * Real.sqrt ρ * τ * L * γ ≤ (1 - ρ) ^ 2) :
    c ^ 2 * (ρ * γ ^ 2 * τ ^ 2 * L ^ 2) ≤ (1 - ρ) ^ 4 := by
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ c * Real.sqrt ρ * τ * L * γ) h 2
  have hid : (c * Real.sqrt ρ * τ * L * γ) ^ 2 = c ^ 2 * (ρ * γ ^ 2 * τ ^ 2 * L ^ 2) := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hρ]; ring
  linarith only [hsq, hid]

private lemma rho_pos_gamma_bounds {c₁ c₂ ρ γ τ L : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hτ : 0 < τ)
    (hL : 0 < L) (hγ₀ : 0 ≤ γ) (hc₂ : 11 ≤ c₂)
    (hγ : γ ≤ min ((1 - ρ) / (c₁ * τ * L)) ((1 - ρ) ^ 2 / (c₂ * τ * L * Real.sqrt ρ))) :
    γ ≤ (1 - ρ) / (c₁ * τ * L) ∧ 11 * Real.sqrt ρ * γ * τ * L ≤ 1 - ρ ∧
      c₂ * Real.sqrt ρ * τ * L * γ ≤ (1 - ρ) ^ 2 := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h3 : c₂ * Real.sqrt ρ * τ * L * γ ≤ (1 - ρ) ^ 2 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < c₂ * τ * L * Real.sqrt ρ)).mp
      (hγ.trans (min_le_right _ _))]
  have hnn := mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg ρ) hγ₀) hτ.le) hL.le
  exact ⟨hγ.trans (min_le_left _ _),
    by nlinarith only [h3, (by nlinarith only [h1ρ, hρ] : (1 - ρ) ^ 2 ≤ 1 - ρ), hnn, hc₂], h3⟩

private lemma decouple_err_accu_alg {ρ γ τ R L n σ SX SY SG EX0 EY0 : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ < 1) (hτ : 0 < τ) (hR : 0 < R) (hn : 0 ≤ n) (hSX : 0 ≤ SX) (hSY : 0 ≤ SY)
    (hSG : 0 ≤ SG) (h3844 : 3844 * (ρ * γ ^ 2 * τ ^ 2 * L ^ 2) ≤ (1 - ρ) ^ 4)
    (hcx : SX ≤ 4 * EX0 / ((1 - ρ) * R) + 20 * ρ * γ ^ 2 * τ ^ 2 / (1 - ρ) ^ 2 * SY +
      12 * γ ^ 2 * τ * ρ * n * σ ^ 2 / (1 - ρ) +
      36 * γ ^ 2 * τ ^ 2 * ρ * n / (1 - ρ) ^ 2 * SG)
    (hcy : SY ≤ 4 * EY0 / ((1 - ρ) * R) + 96 * L ^ 2 / (1 - ρ) ^ 2 * SX +
      27 * n * σ ^ 2 / (τ * (1 - ρ)) + 64 / (1 - ρ) ^ 2 * n * SG) :
    (SX ≤ 8 * EX0 / ((1 - ρ) * R) + 160 * ρ * γ ^ 2 * τ ^ 2 * EY0 / ((1 - ρ) ^ 3 * R) +
      24 * γ ^ 2 * τ * ρ * n * σ ^ 2 / (1 - ρ) +
      1120 * ρ * γ ^ 2 * τ * n * σ ^ 2 / (1 - ρ) ^ 3 +
      2952 * ρ * γ ^ 2 * τ ^ 2 * n / (1 - ρ) ^ 4 * SG) ∧
    (SY ≤ 8 * EY0 / ((1 - ρ) * R) + 768 * L ^ 2 * EX0 / ((1 - ρ) ^ 3 * R) +
      54 * n * σ ^ 2 / (τ * (1 - ρ)) + 2304 * γ ^ 2 * τ * L ^ 2 * ρ * n * σ ^ 2 / (1 - ρ) ^ 3 +
      146 / (1 - ρ) ^ 2 * n * SG) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁; have h1ρ4 : 0 < (1 - ρ) ^ 4 := pow_pos h1ρ 4
  have h1ρ2 : (1 - ρ) ^ 2 ≤ 1 := by nlinarith only [hρ₀, hρ₁]
  let A := 20 * ρ * γ ^ 2 * τ ^ 2 / (1 - ρ) ^ 2; let B := 96 * L ^ 2 / (1 - ρ) ^ 2
  let c := 12 * γ ^ 2 * τ * ρ * n * σ ^ 2 / (1 - ρ) + 36 * γ ^ 2 * τ ^ 2 * ρ * n / (1 - ρ) ^ 2 * SG
  let d := 27 * n * σ ^ 2 / (τ * (1 - ρ)) + 64 / (1 - ρ) ^ 2 * n * SG
  have h1 : SX ≤ 4 * EX0 / ((1 - ρ) * R) + A * SY + c := hcx.trans_eq (by dsimp only [A, c]; ring)
  have h2 : SY ≤ 4 * EY0 / ((1 - ρ) * R) + B * SX + d := hcy.trans_eq (by dsimp only [B, d]; ring)
  have hAB : A * B ≤ 1 / 2 := by
    rw [show A * B = 1920 * (ρ * γ ^ 2 * τ ^ 2 * L ^ 2) / (1 - ρ) ^ 4 by
      dsimp only [A, B]; field_simp [h1ρ.ne']; ring, div_le_iff₀ h1ρ4]
    linarith only [h3844, h1ρ4]
  constructor
  · refine (decouple_two_var hSX (by positivity : 0 ≤ A) h1 h2 hAB).trans (le_of_sub_nonneg ?_)
    have hpos : 0 ≤ 40 * (ρ * γ ^ 2 * τ * n * σ ^ 2 / (1 - ρ) ^ 3) +
        (392 - 72 * (1 - ρ) ^ 2) * (ρ * γ ^ 2 * τ ^ 2 * n / (1 - ρ) ^ 4 * SG) :=
      add_nonneg (by positivity) (mul_nonneg (by linarith only [h1ρ2]) (by positivity))
    refine hpos.trans_eq ?_; dsimp only [A, c, d]; field_simp [hτ.ne', hR.ne', h1ρ.ne']; ring
  · refine (decouple_two_var hSY (by positivity : 0 ≤ B) h2 h1 (mul_comm B A ▸ hAB)).trans
      (le_of_sub_nonneg ?_)
    have hnum : 0 ≤ 18 * (1 - ρ) ^ 2 - 6912 * (ρ * γ ^ 2 * τ ^ 2 * L ^ 2) := by
      nlinarith only [h3844, h1ρ2, sq_nonneg (1 - ρ)]
    refine (mul_nonneg (div_nonneg hnum (by positivity : 0 ≤ (1 - ρ) ^ 4))
      (by positivity : 0 ≤ n * SG)).trans_eq ?_
    dsimp only [B, c, d]; field_simp [hτ.ne', hR.ne', h1ρ.ne']; ring

private lemma avg_sum_sq_nonneg {R : ℕ} {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] (v : ℕ → Ω → H) :
    0 ≤ (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R, ∫ ω, ‖v r ω‖ ^ 2 ∂μ :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

private lemma thm_nc_combine_alg {ρ γ τ R L n σ Δ EX0 EY0 SX SY SG : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ < 1) (hτ : 0 < τ) (hR : 0 < R) (hn : 0 < n) (hL : 0 < L) (hγ : 0 < γ)
    (hEX0 : 0 ≤ EX0) (hEY0 : 0 ≤ EY0) (hSG : 0 ≤ SG)
    (hγτL : γ ^ 2 * τ ^ 2 * L ^ 2 ≤ (1 - ρ) ^ 2 / 31684)
    (hργτL : ρ * γ ^ 2 * τ ^ 2 * L ^ 2 ≤ (1 - ρ) ^ 4 / 390625)
    (hdes : SG ≤ 4 * Δ / (γ * τ * R) + 2 * γ * L * (σ ^ 2 / n) + 9 * γ ^ 2 * τ * L ^ 2 * σ ^ 2 +
      24 * L ^ 2 * n⁻¹ * SX + 30 * γ ^ 2 * τ ^ 2 * L ^ 2 * n⁻¹ * SY +
      30 * γ ^ 2 * τ ^ 2 * L ^ 2 * SG)
    (hcx : SX ≤ 8 * EX0 / ((1 - ρ) * R) + 160 * ρ * γ ^ 2 * τ ^ 2 * EY0 / ((1 - ρ) ^ 3 * R) +
      24 * γ ^ 2 * τ * ρ * n * σ ^ 2 / (1 - ρ) +
      1120 * ρ * γ ^ 2 * τ * n * σ ^ 2 / (1 - ρ) ^ 3 +
      2952 * ρ * γ ^ 2 * τ ^ 2 * n / (1 - ρ) ^ 4 * SG)
    (hcy : SY ≤ 8 * EY0 / ((1 - ρ) * R) + 768 * L ^ 2 * EX0 / ((1 - ρ) ^ 3 * R) +
      54 * n * σ ^ 2 / (τ * (1 - ρ)) + 2304 * γ ^ 2 * τ * L ^ 2 * ρ * n * σ ^ 2 / (1 - ρ) ^ 3 +
      146 / (1 - ρ) ^ 2 * n * SG) :
    SG ≤ 16 * Δ / (γ * τ * R) + 1160 * L ^ 2 * EX0 / ((1 - ρ) * n * R) + EY0 / (n * R) +
      98 * (γ * L * (σ ^ 2 / n)) + 165000 * (τ * γ ^ 2 * L ^ 2 * σ ^ 2 / (1 - ρ) ^ 3) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁; have h1ρ_le1 : 1 - ρ ≤ 1 := by linarith only [hρ₀]
  have h1ρ2 : (1 - ρ) ^ 2 ≤ 1 := by nlinarith only [hρ₀, hρ₁]
  let FX := L ^ 2 * EX0 / ((1 - ρ) * n * R); let FY := EY0 / (n * R)
  let T := τ * γ ^ 2 * L ^ 2 * σ ^ 2 / (1 - ρ) ^ 3; have hT : 0 ≤ T := by positivity
  have h24 : 24 * L ^ 2 * n⁻¹ * SX ≤ 192 * FX + 3840 * (ρ * γ ^ 2 * τ ^ 2 * L ^ 2 /
      (1 - ρ) ^ 3) * FY + (576 * ρ * (1 - ρ) ^ 2 + 26880 * ρ) * T +
      70848 * (ρ * γ ^ 2 * τ ^ 2 * L ^ 2) / (1 - ρ) ^ 4 * SG :=
    (mul_le_mul_of_nonneg_left hcx (by positivity)).trans_eq
      (by dsimp only [FX, FY, T]; field_simp [hn.ne', hR.ne', h1ρ.ne']; ring)
  have h30 : 30 * γ ^ 2 * τ ^ 2 * L ^ 2 * n⁻¹ * SY ≤ 23040 * (γ ^ 2 * τ ^ 2 * L ^ 2 /
      (1 - ρ) ^ 2) * FX + 240 * (γ ^ 2 * τ ^ 2 * L ^ 2 / (1 - ρ)) * FY +
      (1620 * (1 - ρ) ^ 2 + 69120 * (ρ * γ ^ 2 * τ ^ 2 * L ^ 2)) * T +
      4380 * (γ ^ 2 * τ ^ 2 * L ^ 2) / (1 - ρ) ^ 2 * SG :=
    (mul_le_mul_of_nonneg_left hcy (by positivity)).trans_eq
      (by dsimp only [FX, FY, T]; field_simp [hn.ne', hτ.ne', hR.ne', h1ρ.ne']; ring)
  have hcG : (30 * γ ^ 2 * τ ^ 2 * L ^ 2 + 70848 * (ρ * γ ^ 2 * τ ^ 2 * L ^ 2) / (1 - ρ) ^ 4 +
      4380 * (γ ^ 2 * τ ^ 2 * L ^ 2) / (1 - ρ) ^ 2) * SG ≤ (3 / 4 : ℝ) * SG := by
    have ht1 : 30 * γ ^ 2 * τ ^ 2 * L ^ 2 ≤ 30 / 31684 := by
      linarith only [hγτL, div_le_div_of_nonneg_right h1ρ2 (by positivity : (0 : ℝ) ≤ 31684)]
    have ht2 : 70848 * (ρ * γ ^ 2 * τ ^ 2 * L ^ 2) / (1 - ρ) ^ 4 ≤ 70848 / 390625 :=
      (div_le_iff₀ (pow_pos h1ρ 4)).mpr (by nlinarith only [hργτL, pow_pos h1ρ 4])
    have ht3 : 4380 * (γ ^ 2 * τ ^ 2 * L ^ 2) / (1 - ρ) ^ 2 ≤ 4380 / 31684 :=
      (div_le_iff₀ (pow_pos h1ρ 2)).mpr (by nlinarith only [hγτL, pow_pos h1ρ 2])
    exact mul_le_mul_of_nonneg_right (by linarith only [ht1, ht2, ht3]) hSG
  have hcFX : (192 + 23040 * (γ ^ 2 * τ ^ 2 * L ^ 2 / (1 - ρ) ^ 2)) * FX ≤ 290 * FX := by
    have hf : γ ^ 2 * τ ^ 2 * L ^ 2 / (1 - ρ) ^ 2 ≤ 1 / 31684 :=
      (div_le_iff₀ (pow_pos h1ρ 2)).mpr (by nlinarith only [hγτL, pow_pos h1ρ 2])
    exact mul_le_mul_of_nonneg_right (by linarith only [hf]) (by positivity)
  have hcFY : (3840 * (ρ * γ ^ 2 * τ ^ 2 * L ^ 2 / (1 - ρ) ^ 3) +
      240 * (γ ^ 2 * τ ^ 2 * L ^ 2 / (1 - ρ))) * FY ≤ (1 / 4 : ℝ) * FY := by
    have h1 : ρ * γ ^ 2 * τ ^ 2 * L ^ 2 / (1 - ρ) ^ 3 ≤ 1 / 390625 :=
      (div_le_iff₀ (pow_pos h1ρ 3)).mpr (by nlinarith only [hργτL, h1ρ_le1, pow_pos h1ρ 3])
    have h2 : γ ^ 2 * τ ^ 2 * L ^ 2 / (1 - ρ) ≤ 1 / 31684 :=
      (div_le_iff₀ h1ρ).mpr (by nlinarith only [hγτL, h1ρ_le1, h1ρ])
    exact mul_le_mul_of_nonneg_right (by linarith only [h1, h2]) (by positivity)
  have hT_le : (9 * (1 - ρ) ^ 3 + (576 * ρ * (1 - ρ) ^ 2 + 26880 * ρ) +
      (1620 * (1 - ρ) ^ 2 + 69120 * (ρ * γ ^ 2 * τ ^ 2 * L ^ 2))) * T ≤ 41250 * T := by
    have hbd : 9 * (1 - ρ) ^ 3 + (576 * ρ * (1 - ρ) ^ 2 + 26880 * ρ) +
        (1620 * (1 - ρ) ^ 2 + 69120 * (ρ * γ ^ 2 * τ ^ 2 * L ^ 2)) ≤ 41250 := by
      nlinarith only [hρ₀, hρ₁, h1ρ2, pow_le_one₀ (n := 3) h1ρ.le h1ρ_le1,
        pow_le_one₀ (n := 4) h1ρ.le h1ρ_le1, hργτL]
    exact mul_le_mul_of_nonneg_right hbd hT
  have hT_eq : 9 * γ ^ 2 * τ * L ^ 2 * σ ^ 2 = 9 * (1 - ρ) ^ 3 * T := by
    dsimp only [T]; field_simp [h1ρ.ne']
  rw [add_mul, add_mul] at hcG; rw [add_mul] at hcFX hcFY; simp only [add_mul] at hT_le
  have hq : (1 / 4 : ℝ) * SG ≤ 4 * Δ / (γ * τ * R) + 2 * γ * L * (σ ^ 2 / n) +
      290 * FX + (1 / 4 : ℝ) * FY + 41250 * T := by
    linarith only [hdes, h24, h30, hcG, hcFX, hcFY, hT_le, hT_eq]
  have h4 := mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 4)
  have h4_eq : 4 * (4 * Δ / (γ * τ * R) + 2 * γ * L * (σ ^ 2 / n) + 290 * FX + 1 / 4 * FY +
      41250 * T) = 16 * Δ / (γ * τ * R) + 8 * γ * L * (σ ^ 2 / n) +
      1160 * L ^ 2 * EX0 / ((1 - ρ) * n * R) + EY0 / (n * R) +
      165000 * (τ * γ ^ 2 * L ^ 2 * σ ^ 2 / (1 - ρ) ^ 3) := by dsimp only [FX, FY, T]; ring
  linarith only [h4, h4_eq, (by positivity : 0 ≤ γ * L * (σ ^ 2 / n))]

end Helpers

variable {ι E Ω : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-! ### 2. Nonconvex Descent Lemmas -/

private lemma nc_descent_single_step {L ρ σ γ : ℝ} {τ : ℕ} (hτ : 1 ≤ τ) (hL : 0 < L)
    (hγ_pos : 0 < γ) (hγ : γ ≤ 1 / (2 * (τ : ℝ) * L)) {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) {ℱ : Filtration ℕ mΩ}
    {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G) (r t : ℕ)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω)) :
    ∫ ω, globalObj f (agentMean (X (r * τ + t + 1) ω)) ∂μ -
        ∫ ω, globalObj f (agentMean (X (r * τ + t) ω)) ∂μ ≤
      -(γ / 4) * ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ +
      γ * L ^ 2 * (Fintype.card ι : ℝ)⁻¹ *
        ∫ ω, ‖X (r * τ + t) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ +
      γ ^ 2 * L * σ ^ 2 / (2 * (Fintype.card ι : ℝ)) := by
  let k := r * τ + t
  have hn_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hγL : γ * L ≤ 1 := (mul_le_mul_of_nonneg_left
    (by nlinarith only [hL, (Nat.one_le_cast.mpr hτ : (1 : ℝ) ≤ τ)]) hγ_pos.le).trans
    ((le_div_iff₀ (by positivity : 0 < 2 * (τ : ℝ) * L)).mp hγ)
  have hX_meas := stronglyMeasurable_X hτ hX₀_meas hmix hgrad hstgt
  have hX_L2 := memLp_two_X hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt
  let xb : ℕ → Ω → E := fun j ω ↦ agentMean (X j ω)
  let g : ℕ → Ω → E := fun j ω ↦ globalGrad gradF (xb j ω)
  let mGrad : Ω → E := fun ω ↦ agentMean (stackedGrad gradF (X k ω))
  let mNoise : Ω → E := fun ω ↦ agentMean (G k ω - stackedGrad gradF (X k ω))
  have hmGrad_sm : StronglyMeasurable[ℱ k] mGrad := (continuous_agentMean.comp
    (continuous_stackedGrad hsmooth)).comp_stronglyMeasurable (hX_meas k)
  let mCLM := agentMeanCLM (ι := ι) (E := E)
  have hmGrad_L2 : MemLp mGrad 2 μ := by
    simpa only [Function.comp_def, mCLM, agentMeanCLM_apply] using mCLM.comp_memLp'
      (memLp_two_stackedGrad_of_memLp_two hsmooth ((hX_meas k).mono (ℱ.le k)) (hX_L2 k))
  have hmNoise_L2 : MemLp mNoise 2 μ := by
    simpa only [Function.comp_def, mCLM, agentMeanCLM_apply] using
      mCLM.comp_memLp' (hgrad.memLp_noise k)
  have hmNoise0 : μ[mNoise | ℱ k] =ᵐ[μ] 0 := by
    have hcomm := mCLM.comp_condExp_comm (m := ℱ k)
      (memLp_one_iff_integrable.mp ((hgrad.memLp_noise k).mono_exponent one_le_two))
    simp only [Function.comp_def, mCLM, agentMeanCLM_apply] at hcomm
    refine hcomm.symm.trans ?_
    filter_upwards [hgrad.condExp_noise_eq_zero k] with ω hω
    simpa [mNoise, agentMean_zero] using congrArg agentMean hω
  have hg_sm : StronglyMeasurable[ℱ k] (g k) :=
    ((continuous_globalGrad hsmooth).comp continuous_agentMean).comp_stronglyMeasurable (hX_meas k)
  have hg_L2 := fun j ↦ memLp_two_globalGrad_agentMean hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt j
  have horth_g :=
    integral_inner_eq_zero_of_condExp_eq_zero (ℱ.le k) hg_sm (hg_L2 k) hmNoise_L2 hmNoise0
  have horth_m :=
    integral_inner_eq_zero_of_condExp_eq_zero (ℱ.le k) hmGrad_sm hmGrad_L2 hmNoise_L2 hmNoise0
  have hgs := hasLipschitzGrad_globalObj hsmooth
  have hstep_pt : ∀ ω, globalObj f (xb (k + 1) ω) - globalObj f (xb k ω) ≤
      (-γ * ⟪g k ω, mGrad ω⟫_ℝ - γ * ⟪g k ω, mNoise ω⟫_ℝ) +
        (γ ^ 2 * L / 2) * ‖mGrad ω + mNoise ω‖ ^ 2 := fun ω ↦ by
    have hs := agentMean_X_step hτ hγ_pos.ne' (fun r' ↦ hmix.doublyStochastic r' ω) (hstgt ω) k
    have hdx : xb (k + 1) ω - xb k ω = -(γ • (mGrad ω + mNoise ω)) := by
      dsimp only [xb]; rw [hs, ← agentMean_add, add_sub_cancel]; abel
    have hsm := hgs.apply_le_add_inner_add_div_norm_sq (xb k ω) (xb (k + 1) ω)
    rw [hdx, inner_neg_right, real_inner_smul_right, inner_add_right, norm_neg, norm_smul,
      Real.norm_of_nonneg hγ_pos.le, mul_pow] at hsm; dsimp only [g]; linarith only [hsm]
  have hf_int := integrable_globalObj_agentMean hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt
  have hgm_int : Integrable (fun ω ↦ ⟪g k ω, mGrad ω⟫_ℝ) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (hg_L2 k) hmGrad_L2)
  have hgξ_int : Integrable (fun ω ↦ ⟪g k ω, mNoise ω⟫_ℝ) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (hg_L2 k) hmNoise_L2)
  have hm_sq_int : Integrable (fun ω ↦ ‖mGrad ω + mNoise ω‖ ^ 2) μ :=
    (hmGrad_L2.add hmNoise_L2).integrable_norm_pow two_ne_zero
  have hf_sub : Integrable (fun ω ↦ globalObj f (xb (k + 1) ω) - globalObj f (xb k ω)) μ :=
    (hf_int (k + 1)).sub (hf_int k)
  have h12_int : Integrable (fun ω ↦ -γ * ⟪g k ω, mGrad ω⟫_ℝ - γ * ⟪g k ω, mNoise ω⟫_ℝ) μ :=
    (hgm_int.const_mul (-γ)).sub (hgξ_int.const_mul γ)
  have hrhs1 : Integrable (fun ω ↦ (-γ * ⟪g k ω, mGrad ω⟫_ℝ - γ * ⟪g k ω, mNoise ω⟫_ℝ) +
      (γ ^ 2 * L / 2) * ‖mGrad ω + mNoise ω‖ ^ 2) μ :=
    h12_int.add (hm_sq_int.const_mul (γ ^ 2 * L / 2))
  have hmono1 := integral_mono hf_sub hrhs1 hstep_pt
  rw [integral_sub (hf_int (k + 1)) (hf_int k), integral_add h12_int (hm_sq_int.const_mul _),
    integral_sub (hgm_int.const_mul _) (hgξ_int.const_mul γ), integral_const_mul,
    integral_const_mul, integral_const_mul, horth_g, mul_zero, sub_zero,
    integral_norm_add_sq_of_inner_zero hmGrad_L2 hmNoise_L2 horth_m, mul_add] at hmono1
  have hquad_pt : ∀ ω, -γ * ⟪g k ω, mGrad ω⟫_ℝ + (γ ^ 2 * L / 2) * ‖mGrad ω‖ ^ 2 ≤
      -(γ / 4) * ‖g (r * τ) ω‖ ^ 2 + γ * L ^ 2 * (Fintype.card ι : ℝ)⁻¹ *
        ‖X k ω - consensusVec ι (xb (r * τ) ω)‖ ^ 2 := fun ω ↦ by
    have hlip_g : ‖g (r * τ) ω - g k ω‖ ^ 2 ≤ L ^ 2 * ‖xb k ω - xb (r * τ) ω‖ ^ 2 := by
      rw [norm_sub_rev (xb k ω) (xb (r * τ) ω), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hgs.lipschitz (xb (r * τ) ω) (xb k ω)) 2
    have hxb_div : ‖xb k ω - xb (r * τ) ω‖ ^ 2 ≤
        (Fintype.card ι : ℝ)⁻¹ * ‖X k ω - consensusVec ι (xb (r * τ) ω)‖ ^ 2 := by
      have h1 := norm_agentMean_sq_le (X k ω - consensusVec ι (xb (r * τ) ω))
      rw [agentMean_sub, Optimization.consensusVec_def, Matrix.agentMean_replicate] at h1
      exact (le_inv_mul_iff₀ hn_pos).mpr h1
    linarith only [nc_polarization_le hγ_pos.le hγL (g k ω) (mGrad ω),
      mul_le_mul_of_nonneg_left (norm_sq_le_two_sq_add_two_sub_sq (g (r * τ) ω) (g k ω))
        (by positivity : 0 ≤ γ / 4), mul_le_mul_of_nonneg_left (hlip_g.trans
        (mul_le_mul_of_nonneg_left hxb_div (sq_nonneg L))) (by positivity : 0 ≤ γ / 2),
      mul_le_mul_of_nonneg_left (norm_globalGrad_sub_agentMean_stackedGrad_sq_le hsmooth
        (X k ω) (xb (r * τ) ω)) (by positivity : 0 ≤ γ / 2)]
  have hmGrad_sq_int : Integrable (fun ω ↦ ‖mGrad ω‖ ^ 2) μ :=
    hmGrad_L2.integrable_norm_pow two_ne_zero
  have hconst_L2 : MemLp (fun ω ↦ consensusVec ι (xb (r * τ) ω)) 2 μ := by
    convert (consensusVecCLM ι (E := E)).comp_memLp' (memLp_two_agentMean_X hτ hsmooth
      hX₀_meas hX₀_L2 hmix hgrad hstgt (r * τ)) using 1; ext ω; simp [xb]
  have hcons_int : Integrable (fun ω ↦ ‖X k ω - consensusVec ι (xb (r * τ) ω)‖ ^ 2) μ :=
    ((hX_L2 k).sub hconst_L2).integrable_norm_pow two_ne_zero
  have hg0_int := (hg_L2 (r * τ)).integrable_norm_pow two_ne_zero
  have hlhs2 : Integrable (fun ω ↦ -γ * ⟪g k ω, mGrad ω⟫_ℝ + (γ ^ 2 * L / 2) * ‖mGrad ω‖ ^ 2) μ :=
    (hgm_int.const_mul (-γ)).add (hmGrad_sq_int.const_mul (γ ^ 2 * L / 2))
  have hrhs2 : Integrable (fun ω ↦ -(γ / 4) * ‖g (r * τ) ω‖ ^ 2 +
      γ * L ^ 2 * (Fintype.card ι : ℝ)⁻¹ * ‖X k ω - consensusVec ι (xb (r * τ) ω)‖ ^ 2) μ :=
    (hg0_int.const_mul (-(γ / 4))).add (hcons_int.const_mul (γ * L ^ 2 * (Fintype.card ι : ℝ)⁻¹))
  have hmono2 := integral_mono hlhs2 hrhs2 hquad_pt
  rw [integral_add (hgm_int.const_mul _) (hmGrad_sq_int.const_mul _),
    integral_add (hg0_int.const_mul _) (hcons_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hmono2
  have hnoise_mul := mul_le_mul_of_nonneg_left (integral_norm_agentMean_noise_sq_le hgrad k)
    (by positivity : 0 ≤ γ ^ 2 * L / 2)
  linarith only [hmono1, hmono2, hnoise_mul, show (γ ^ 2 * L / 2) * (σ ^ 2 / (Fintype.card ι : ℝ))
    = γ ^ 2 * L * σ ^ 2 / (2 * (Fintype.card ι : ℝ)) by ring]

/-- **Nonconvex descent lemma** (`main_arXiv.tex:1110-1122`): one-round expected objective
decrease over `τ` local steps under `γ ≤ 1 / (2 * τ * L)` without assuming convexity. -/
theorem lem_nc_descent {L ρ σ γ : ℝ} {τ : ℕ} (hτ : 1 ≤ τ) (hL : 0 < L) (hγ₀ : 0 ≤ γ)
    (hγ : γ ≤ 1 / (2 * (τ : ℝ) * L)) {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) {ℱ : Filtration ℕ mΩ}
    {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω))
    (r : ℕ) :
    ∫ ω, globalObj f (agentMean (X ((r + 1) * τ) ω)) ∂μ ≤
      ∫ ω, globalObj f (agentMean (X (r * τ) ω)) ∂μ -
      γ * (τ : ℝ) / 4 * ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ +
      3 * γ * L ^ 2 * (Fintype.card ι : ℝ)⁻¹ * ∑ t ∈ Finset.range τ,
        ∫ ω, ‖X (r * τ + t) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ +
      γ ^ 2 * (τ : ℝ) * L * σ ^ 2 / (2 * (Fintype.card ι : ℝ)) := by
  rcases eq_or_lt_of_le hγ₀ with rfl | hγ_pos
  · have hmean : ∀ ω, agentMean (X ((r + 1) * τ) ω) = agentMean (X (r * τ) ω) := fun ω ↦ by
      have hs := ((hstgt ω).round_step r).1
      simp only [zero_mul, mul_zero, inv_zero, zero_smul, sub_zero] at hs
      rw [hs, agentMean_kronIdMap_of_isBalancedConsensus (hmix.doublyStochastic r ω)]
    simp only [hmean, mul_zero, zero_mul, zero_div, sub_zero, add_zero, zero_pow two_ne_zero,
      le_refl]
  · have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range τ) ↦ by
      simpa only [add_assoc] using
        nc_descent_single_step hτ hL hγ_pos hγ hsmooth hX₀_meas hX₀_L2 hmix hgrad r t hstgt
    rw [Finset.sum_range_sub (fun t ↦ ∫ ω, globalObj f (agentMean (X (r * τ + t) ω)) ∂μ) τ,
      add_zero, show r * τ + τ = (r + 1) * τ by ring, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    have hcons_nn : 0 ≤ γ * L ^ 2 * (Fintype.card ι : ℝ)⁻¹ * ∑ t ∈ Finset.range τ,
        ∫ ω, ‖X (r * τ + t) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    linarith only [hsum, hcons_nn,
      show (τ : ℝ) * (-(γ / 4) * ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ) =
        -(γ * (τ : ℝ) / 4 * ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ) by ring,
      show (τ : ℝ) * (γ ^ 2 * L * σ ^ 2 / (2 * (Fintype.card ι : ℝ))) =
        γ ^ 2 * (τ : ℝ) * L * σ ^ 2 / (2 * (Fintype.card ι : ℝ)) by ring]

private lemma nc_descent_accu_tight {L ρ σ γ : ℝ} {τ R : ℕ} (hτ : 1 ≤ τ) (hR : 1 ≤ R)
    (hL : 0 < L) (hγ_pos : 0 < γ) (hγ : γ ≤ 1 / (8 * (τ : ℝ) * L))
    {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) {ℱ : Filtration ℕ mΩ}
    {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω)) :
    (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R,
        ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ ≤
      4 * (∫ ω, (globalObj f (agentMean (X 0 ω)) - globalObj f (agentMean (X (R * τ) ω))) ∂μ) /
          (γ * (τ : ℝ) * (R : ℝ)) +
      2 * γ * L * (σ ^ 2 / (Fintype.card ι : ℝ)) + 9 * γ ^ 2 * (τ : ℝ) * L ^ 2 * σ ^ 2 +
      24 * L ^ 2 * ((Fintype.card ι : ℝ) * (R : ℝ))⁻¹ * ∑ r ∈ Finset.range R,
        ∫ ω, ‖X (r * τ) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ +
      30 * γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * ((Fintype.card ι : ℝ) * (R : ℝ))⁻¹ *
        ∑ r ∈ Finset.range R,
          ∫ ω, ‖upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)‖ ^ 2 ∂μ +
      30 * γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * ((R : ℝ)⁻¹ *
        ∑ r ∈ Finset.range R, ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ) := by
  have hτ_pos : 0 < (τ : ℝ) := by positivity
  have hR_pos : 0 < (R : ℝ) := by positivity
  have hn_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hγ2 : γ ≤ 1 / (2 * (τ : ℝ) * L) := hγ.trans
    ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith only [hτ_pos, hL]))
  let fObj : ℕ → ℝ := fun r ↦ ∫ ω, globalObj f (agentMean (X (r * τ) ω)) ∂μ
  let sg : ℕ → ℝ := fun r ↦ ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ
  let sx : ℕ → ℝ := fun r ↦ ∫ ω, ‖X (r * τ) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ
  let sy : ℕ → ℝ := fun r ↦
    ∫ ω, ‖upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)‖ ^ 2 ∂μ
  have hstep (r : ℕ) : γ * (τ : ℝ) / 4 * sg r ≤ (fObj r - fObj (r + 1)) +
      (γ ^ 2 * (τ : ℝ) * L * σ ^ 2 / (2 * (Fintype.card ι : ℝ)) +
        (9 / 4 : ℝ) * γ ^ 3 * (τ : ℝ) ^ 2 * L ^ 2 * σ ^ 2) +
      6 * γ * (τ : ℝ) * L ^ 2 * (Fintype.card ι : ℝ)⁻¹ * sx r +
      (15 / 2 : ℝ) * γ ^ 3 * (τ : ℝ) ^ 3 * L ^ 2 * (Fintype.card ι : ℝ)⁻¹ * sy r +
      (15 / 2 : ℝ) * γ ^ 3 * (τ : ℝ) ^ 3 * L ^ 2 * sg r := by
    have hd := lem_nc_descent hτ hL hγ_pos.le hγ2 hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt r
    have hmul : 3 * γ * L ^ 2 * (Fintype.card ι : ℝ)⁻¹ * ∑ t ∈ Finset.range τ,
        ∫ ω, ‖X (r * τ + t) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ ≤
        3 * γ * L ^ 2 * (2 * (τ : ℝ) * ((Fintype.card ι : ℝ)⁻¹ * sx r) +
          5 / 2 * γ ^ 2 * (τ : ℝ) ^ 3 * ((Fintype.card ι : ℝ)⁻¹ * sy r) +
          5 / 2 * γ ^ 2 * (τ : ℝ) ^ 3 * sg r + 3 / 4 * γ ^ 2 * (τ : ℝ) ^ 2 * σ ^ 2) := by
      simpa only [← mul_assoc] using mul_le_mul_of_nonneg_left (client_divergence_tight hτ hL
        hγ_pos.le hγ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt r) (by positivity : 0 ≤ 3 * γ * L ^ 2)
    dsimp only [fObj, sg, sx, sy] at hmul ⊢; linarith only [hd, hmul]
  have hsum := Finset.sum_le_sum (s := Finset.range R) fun r _ ↦ hstep r
  have hf := integrable_globalObj_agentMean hτ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt
  have htele : ∑ r ∈ Finset.range R, (fObj r - fObj (r + 1)) =
      ∫ ω, (globalObj f (agentMean (X 0 ω)) - globalObj f (agentMean (X (R * τ) ω))) ∂μ := by
    rw [Finset.sum_range_sub' fObj R]; dsimp only [fObj]; rw [zero_mul]
    exact (integral_sub (hf 0) (hf (R * τ))).symm
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, htele] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 4 / (γ * (τ : ℝ) * (R : ℝ)))
  calc (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R, sg r
      = 4 / (γ * (τ : ℝ) * (R : ℝ)) * (γ * (τ : ℝ) / 4 * ∑ r ∈ Finset.range R, sg r) := by
        field_simp [hγ_pos.ne', hτ_pos.ne', hR_pos.ne']
    _ ≤ _ := hmul.trans_eq (by
        dsimp only [sg, sx, sy]; field_simp [hγ_pos.ne', hτ_pos.ne', hR_pos.ne', hn_pos.ne']; ring)

/-- **Round-accumulated nonconvex descent lemma** (`Eq_des_lem_accu`, `main_arXiv.tex:1170-1180`):
average squared global gradient norm over `R` rounds under `γ ≤ 1 / (8 * τ * L)`. -/
theorem lem_nc_descent_accu {L ρ σ γ : ℝ} {τ R : ℕ} (hτ : 1 ≤ τ) (hR : 1 ≤ R) (hL : 0 < L)
    (hγ_pos : 0 < γ) (hγ : γ ≤ 1 / (8 * (τ : ℝ) * L)) {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) {ℱ : Filtration ℕ mΩ}
    {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω)) :
    (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R,
        ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ ≤
      4 * (∫ ω, (globalObj f (agentMean (X 0 ω)) - globalObj f (agentMean (X (R * τ) ω))) ∂μ) /
          (γ * (τ : ℝ) * (R : ℝ)) +
      2 * γ * L * (σ ^ 2 / (Fintype.card ι : ℝ)) + 18 * γ ^ 2 * (τ : ℝ) * L ^ 2 * σ ^ 2 +
      36 * L ^ 2 * ((Fintype.card ι : ℝ) * (R : ℝ))⁻¹ * ∑ r ∈ Finset.range R,
        ∫ ω, ‖X (r * τ) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ +
      54 * γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * ((Fintype.card ι : ℝ) * (R : ℝ))⁻¹ *
        ∑ r ∈ Finset.range R,
          ∫ ω, ‖upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)‖ ^ 2 ∂μ +
      54 * γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * ((R : ℝ)⁻¹ *
        ∑ r ∈ Finset.range R, ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ) :=
  (nc_descent_accu_tight hτ hR hL hγ_pos hγ hsmooth hX₀_meas hX₀_L2 hmix hgrad
    hstgt).trans (by gcongr <;> norm_num)

/-! ### 3. Decoupled Accumulated Consensus and Tracking Error Bounds -/

private lemma cons_err_accu_coupled {L ρ σ γ : ℝ} {τ R : ℕ} (hτ : 1 ≤ τ) (hR : 1 ≤ R)
    (hL : 0 < L) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1 / (8 * (τ : ℝ) * L))
    (hγ₂ : 11 * Real.sqrt ρ * γ * (τ : ℝ) * L ≤ 1 - ρ) {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) {ℱ : Filtration ℕ mΩ}
    {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω)) :
    (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R,
        ∫ ω, ‖X (r * τ) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ ≤
      4 * (∫ ω, ‖X 0 ω - consensusVec ι (agentMean (X 0 ω))‖ ^ 2 ∂μ) / ((1 - ρ) * (R : ℝ)) +
      20 * ρ * γ ^ 2 * (τ : ℝ) ^ 2 / (1 - ρ) ^ 2 * ((R : ℝ)⁻¹ * ∑ r ∈ Finset.range R,
        ∫ ω, ‖upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)‖ ^ 2 ∂μ) +
      12 * γ ^ 2 * (τ : ℝ) * ρ * (Fintype.card ι : ℝ) * σ ^ 2 / (1 - ρ) +
      36 * γ ^ 2 * (τ : ℝ) ^ 2 * ρ * (Fintype.card ι : ℝ) / (1 - ρ) ^ 2 * ((R : ℝ)⁻¹ *
        ∑ r ∈ Finset.range R, ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ) := by
  have h1ρ : (1 - ρ) ≠ 0 := (sub_pos.mpr hmix.rho_lt_one).ne'
  have hR_ne : (R : ℝ) ≠ 0 := by positivity
  let sx : ℕ → ℝ := fun r ↦ ∫ ω, ‖X (r * τ) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ
  let b : ℕ → ℝ := fun r ↦ 5 * ρ / (1 - ρ) * γ ^ 2 * (τ : ℝ) ^ 2 *
      (∫ ω, ‖upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)‖ ^ 2 ∂μ) +
    3 * ρ * γ ^ 2 * (τ : ℝ) * (Fintype.card ι : ℝ) * σ ^ 2 + 9 * ρ / (1 - ρ) * γ ^ 2 *
      (τ : ℝ) ^ 2 * (Fintype.card ι : ℝ) *
      (∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ)
  have havg := avg_sum_le_of_contraction hmix.rho_lt_one hR sx b
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun r ↦ (lem_cons_err hτ hL hγ₀ hγ₁ hγ₂ hsmooth
      hX₀_meas hX₀_L2 hmix hgrad hstgt r).trans_eq (by dsimp only [sx, b]; ring))
  dsimp only [sx] at havg; rw [zero_mul] at havg; refine havg.trans_eq ?_
  simp only [b, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum]; field_simp [h1ρ, hR_ne]; ring

private lemma tracking_err_accu_coupled {L ρ σ γ : ℝ} {τ R : ℕ} (hτ : 1 ≤ τ) (hR : 1 ≤ R)
    (hL : 0 < L) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ (1 - ρ) / (12 * (τ : ℝ) * L))
    {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) {ℱ : Filtration ℕ mΩ}
    {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω)) :
    (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R,
        ∫ ω, ‖upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)‖ ^ 2 ∂μ ≤
      4 * (∫ ω, ‖upsilon gradF (X 0 ω) (Y 0 ω) (G 0 ω)‖ ^ 2 ∂μ) / ((1 - ρ) * (R : ℝ)) +
      96 * L ^ 2 / (1 - ρ) ^ 2 * ((R : ℝ)⁻¹ * ∑ r ∈ Finset.range R,
        ∫ ω, ‖X (r * τ) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ) +
      27 * (Fintype.card ι : ℝ) * σ ^ 2 / ((τ : ℝ) * (1 - ρ)) +
      64 / (1 - ρ) ^ 2 * (Fintype.card ι : ℝ) * ((R : ℝ)⁻¹ * ∑ r ∈ Finset.range R,
        ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hmix.rho_lt_one
  have h1ρ2 : 1 + ρ ≤ 2 := by linarith only [hmix.rho_lt_one]
  have hτ_ne : (τ : ℝ) ≠ 0 := by positivity
  have hR_ne : (R : ℝ) ≠ 0 := by positivity
  let sx : ℕ → ℝ := fun r ↦ ∫ ω, ‖X (r * τ) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ
  let sy : ℕ → ℝ := fun r ↦ ∫ ω, ‖upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)‖ ^ 2 ∂μ
  let sg : ℕ → ℝ := fun r ↦ ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ
  let b : ℕ → ℝ := fun r ↦ 24 * L ^ 2 / (1 - ρ) * sx r +
    16 / (1 - ρ) * (Fintype.card ι : ℝ) * sg r + (27 / 4 : ℝ) * (Fintype.card ι : ℝ) * (σ ^ 2 / τ)
  have hstep : ∀ r, sy (r + 1) ≤ (3 + ρ) / 4 * sy r + b r := fun r ↦ by
    have ht := lem_tracking_err_tight hτ hL hγ₀ hγ₁ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt r
    have hm1 : 12 * (1 + ρ) * L ^ 2 / (1 - ρ) * sx r ≤ 24 * L ^ 2 / (1 - ρ) * sx r := by
      have h : 0 ≤ sx r := integral_nonneg fun _ ↦ sq_nonneg _
      rw [show (24 : ℝ) * L ^ 2 = 12 * 2 * L ^ 2 by ring]; gcongr
    have hm2 : 8 * (1 + ρ) / (1 - ρ) * (Fintype.card ι : ℝ) * sg r ≤
        16 / (1 - ρ) * (Fintype.card ι : ℝ) * sg r := by
      have h : 0 ≤ sg r := integral_nonneg fun _ ↦ sq_nonneg _
      rw [show (16 : ℝ) = 8 * 2 by norm_num]; gcongr
    dsimp only [sx, sy, sg, b] at hm1 hm2 ⊢; linarith only [ht, hm1, hm2]
  have havg := avg_sum_le_of_contraction hmix.rho_lt_one hR sy b
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hstep
  dsimp only [sy] at havg; rw [zero_mul] at havg; refine havg.trans_eq ?_
  simp only [b, sx, sg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum]; field_simp [h1ρ.ne', hτ_ne, hR_ne]; ring

/-- **Accumulated consensus error bound** (Lemma 6, `main_arXiv.tex:1225-1241`) in totalization-safe
product form valid for all `0 ≤ ρ < 1`, including `ρ = 0`. -/
theorem lem_cons_err_accu {L ρ σ γ : ℝ} {τ R : ℕ} (hτ : 1 ≤ τ) (hR : 1 ≤ R) (hL : 0 < L)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ (1 - ρ) / (12 * (τ : ℝ) * L))
    (hγ₂ : 11 * Real.sqrt ρ * γ * (τ : ℝ) * L ≤ 1 - ρ)
    (hγ₃ : 93 * Real.sqrt ρ * (τ : ℝ) * L * γ ≤ (1 - ρ) ^ 2) {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) {ℱ : Filtration ℕ mΩ}
    {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω)) :
    (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R,
        ∫ ω, ‖X (r * τ) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ ≤
      8 * (∫ ω, ‖X 0 ω - consensusVec ι (agentMean (X 0 ω))‖ ^ 2 ∂μ) / ((1 - ρ) * (R : ℝ)) +
      160 * ρ * γ ^ 2 * (τ : ℝ) ^ 2 *
        (∫ ω, ‖upsilon gradF (X 0 ω) (Y 0 ω) (G 0 ω)‖ ^ 2 ∂μ) / ((1 - ρ) ^ 3 * (R : ℝ)) +
      24 * γ ^ 2 * (τ : ℝ) * ρ * (Fintype.card ι : ℝ) * σ ^ 2 / (1 - ρ) +
      1120 * ρ * γ ^ 2 * (τ : ℝ) * (Fintype.card ι : ℝ) * σ ^ 2 / (1 - ρ) ^ 3 +
      2952 * ρ * γ ^ 2 * (τ : ℝ) ^ 2 * (Fintype.card ι : ℝ) / (1 - ρ) ^ 4 * ((R : ℝ)⁻¹ *
        ∑ r ∈ Finset.range R, ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ) := by
  have hρ_nn := hmix.rho_nonneg
  have h3844 : 3844 * (ρ * γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2) ≤ (1 - ρ) ^ 4 := by
    linarith only [sq_rho_gamma_le hρ_nn (by norm_num) (by positivity) hL.le hγ₀ hγ₃,
      (by positivity : 0 ≤ ρ * γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2)]
  exact (decouple_err_accu_alg hρ_nn hmix.rho_lt_one (by positivity) (by positivity)
    (Nat.cast_nonneg _) (avg_sum_sq_nonneg _) (avg_sum_sq_nonneg _) (avg_sum_sq_nonneg _)
    h3844 (cons_err_accu_coupled hτ hR hL hγ₀ (step_le_eight_inv hρ_nn (by positivity) hL hγ₁) hγ₂
      hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt)
    (tracking_err_accu_coupled hτ hR hL hγ₀ hγ₁ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt)).1

/-- Accumulated consensus error bound (`lem_cons_err_accu`) for `0 < ρ` with explicit minimum
stepsize bound `γ ≤ min ((1 - ρ) / (12 * τ * L)) ((1 - ρ)^2 / (93 * τ * L * √ρ))`. -/
theorem lem_cons_err_accu_of_rho_pos {L ρ σ γ : ℝ} (hρ : 0 < ρ) {τ R : ℕ} (hτ : 1 ≤ τ)
    (hR : 1 ≤ R) (hL : 0 < L) (hγ₀ : 0 ≤ γ) (hγ : γ ≤ min ((1 - ρ) / (12 * (τ : ℝ) * L))
      ((1 - ρ) ^ 2 / (93 * (τ : ℝ) * L * Real.sqrt ρ))) {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) {ℱ : Filtration ℕ mΩ}
    {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω)) :
    (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R,
        ∫ ω, ‖X (r * τ) ω - consensusVec ι (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ ≤
      8 * (∫ ω, ‖X 0 ω - consensusVec ι (agentMean (X 0 ω))‖ ^ 2 ∂μ) / ((1 - ρ) * (R : ℝ)) +
      160 * ρ * γ ^ 2 * (τ : ℝ) ^ 2 *
        (∫ ω, ‖upsilon gradF (X 0 ω) (Y 0 ω) (G 0 ω)‖ ^ 2 ∂μ) / ((1 - ρ) ^ 3 * (R : ℝ)) +
      24 * γ ^ 2 * (τ : ℝ) * ρ * (Fintype.card ι : ℝ) * σ ^ 2 / (1 - ρ) +
      1120 * ρ * γ ^ 2 * (τ : ℝ) * (Fintype.card ι : ℝ) * σ ^ 2 / (1 - ρ) ^ 3 +
      2952 * ρ * γ ^ 2 * (τ : ℝ) ^ 2 * (Fintype.card ι : ℝ) / (1 - ρ) ^ 4 * ((R : ℝ)⁻¹ *
        ∑ r ∈ Finset.range R, ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ) := by
  obtain ⟨hγ₁, hγ₂, hγ₃⟩ :=
    rho_pos_gamma_bounds hρ hmix.rho_lt_one (by positivity) hL hγ₀ (by norm_num) hγ
  exact lem_cons_err_accu hτ hR hL hγ₀ hγ₁ hγ₂ hγ₃ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt

/-- **Accumulated gradient-tracking error bound** (Lemma 7, `main_arXiv.tex:1249-1268`) in
totalization-safe product form valid for all `0 ≤ ρ < 1`, including `ρ = 0`. -/
theorem lem_tracking_err_accu {L ρ σ γ : ℝ} {τ R : ℕ} (hτ : 1 ≤ τ) (hR : 1 ≤ R) (hL : 0 < L)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ (1 - ρ) / (12 * (τ : ℝ) * L))
    (hγ₂ : 11 * Real.sqrt ρ * γ * (τ : ℝ) * L ≤ 1 - ρ)
    (hγ₃ : 62 * Real.sqrt ρ * (τ : ℝ) * L * γ ≤ (1 - ρ) ^ 2) {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) {ℱ : Filtration ℕ mΩ}
    {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω)) :
    (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R,
        ∫ ω, ‖upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)‖ ^ 2 ∂μ ≤
      8 * (∫ ω, ‖upsilon gradF (X 0 ω) (Y 0 ω) (G 0 ω)‖ ^ 2 ∂μ) / ((1 - ρ) * (R : ℝ)) +
      768 * L ^ 2 * (∫ ω, ‖X 0 ω - consensusVec ι (agentMean (X 0 ω))‖ ^ 2 ∂μ) /
        ((1 - ρ) ^ 3 * (R : ℝ)) +
      54 * (Fintype.card ι : ℝ) * σ ^ 2 / ((τ : ℝ) * (1 - ρ)) +
      2304 * γ ^ 2 * (τ : ℝ) * L ^ 2 * ρ * (Fintype.card ι : ℝ) * σ ^ 2 / (1 - ρ) ^ 3 +
      146 / (1 - ρ) ^ 2 * (Fintype.card ι : ℝ) * ((R : ℝ)⁻¹ *
        ∑ r ∈ Finset.range R, ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ) := by
  have hρ_nn := hmix.rho_nonneg
  have h3844 : 3844 * (ρ * γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2) ≤ (1 - ρ) ^ 4 := by
    simpa [show (62 : ℝ) ^ 2 = 3844 by norm_num] using
      sq_rho_gamma_le hρ_nn (by norm_num) (by positivity) hL.le hγ₀ hγ₃
  exact (decouple_err_accu_alg hρ_nn hmix.rho_lt_one (by positivity) (by positivity)
    (Nat.cast_nonneg _) (avg_sum_sq_nonneg _) (avg_sum_sq_nonneg _) (avg_sum_sq_nonneg _)
    h3844 (cons_err_accu_coupled hτ hR hL hγ₀ (step_le_eight_inv hρ_nn (by positivity) hL hγ₁) hγ₂
      hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt)
    (tracking_err_accu_coupled hτ hR hL hγ₀ hγ₁ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt)).2

/-- Accumulated gradient-tracking error bound (`lem_tracking_err_accu`) for `0 < ρ` with explicit
minimum stepsize bound `γ ≤ min ((1 - ρ) / (12 * τ * L)) ((1 - ρ)^2 / (62 * τ * L * √ρ))`. -/
theorem lem_tracking_err_accu_of_rho_pos {L ρ σ γ : ℝ} (hρ : 0 < ρ) {τ R : ℕ} (hτ : 1 ≤ τ)
    (hR : 1 ≤ R) (hL : 0 < L) (hγ₀ : 0 ≤ γ) (hγ : γ ≤ min ((1 - ρ) / (12 * (τ : ℝ) * L))
      ((1 - ρ) ^ 2 / (62 * (τ : ℝ) * L * Real.sqrt ρ))) {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) {ℱ : Filtration ℕ mΩ}
    {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω)) :
    (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R,
        ∫ ω, ‖upsilon gradF (X (r * τ) ω) (Y (r * τ) ω) (G (r * τ) ω)‖ ^ 2 ∂μ ≤
      8 * (∫ ω, ‖upsilon gradF (X 0 ω) (Y 0 ω) (G 0 ω)‖ ^ 2 ∂μ) / ((1 - ρ) * (R : ℝ)) +
      768 * L ^ 2 * (∫ ω, ‖X 0 ω - consensusVec ι (agentMean (X 0 ω))‖ ^ 2 ∂μ) /
        ((1 - ρ) ^ 3 * (R : ℝ)) +
      54 * (Fintype.card ι : ℝ) * σ ^ 2 / ((τ : ℝ) * (1 - ρ)) +
      2304 * γ ^ 2 * (τ : ℝ) * L ^ 2 * ρ * (Fintype.card ι : ℝ) * σ ^ 2 / (1 - ρ) ^ 3 +
      146 / (1 - ρ) ^ 2 * (Fintype.card ι : ℝ) * ((R : ℝ)⁻¹ *
        ∑ r ∈ Finset.range R, ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ) := by
  obtain ⟨hγ₁, hγ₂, hγ₃⟩ :=
    rho_pos_gamma_bounds hρ hmix.rho_lt_one (by positivity) hL hγ₀ (by norm_num) hγ
  exact lem_tracking_err_accu hτ hR hL hγ₀ hγ₁ hγ₂ hγ₃ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt

/-! ### 4. Nonconvex Sublinear Convergence Theorems -/

/-- **Nonconvex sublinear convergence rate (general initialization)** (`Thm_nc`, eq.
`Eq_thm_nc_conv` repaired, `main_arXiv.tex:687-701`), valid for all `0 ≤ ρ < 1`. -/
theorem thm_nc_general_init {L ρ σ γ : ℝ} {τ R : ℕ} (hτ : 1 ≤ τ) (hR : 1 ≤ R) (hL : 0 < L)
    (hγ_pos : 0 < γ) (hγ₁ : γ ≤ (1 - ρ) / (178 * (τ : ℝ) * L))
    (hγ₂ : 625 * Real.sqrt ρ * (τ : ℝ) * L * γ ≤ (1 - ρ) ^ 2) {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) {ℱ : Filtration ℕ mΩ}
    {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hmix : HasGraphMixing μ ρ ℱ preMix τ W)
    (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω)) :
    (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R,
        ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ ≤
      16 * (∫ ω, (globalObj f (agentMean (X 0 ω)) - globalObj f (agentMean (X (R * τ) ω))) ∂μ) /
          (γ * (τ : ℝ) * (R : ℝ)) +
        1160 * L ^ 2 * (∫ ω, ‖X 0 ω - consensusVec ι (agentMean (X 0 ω))‖ ^ 2 ∂μ) /
          ((1 - ρ) * (Fintype.card ι : ℝ) * (R : ℝ)) +
        (∫ ω, ‖upsilon gradF (X 0 ω) (Y 0 ω) (G 0 ω)‖ ^ 2 ∂μ) / ((Fintype.card ι : ℝ) * (R : ℝ)) +
        98 * (γ * L * (σ ^ 2 / (Fintype.card ι : ℝ))) +
        165000 * ((τ : ℝ) * γ ^ 2 * L ^ 2 * σ ^ 2 / (1 - ρ) ^ 3) := by
  have hρ_nn := hmix.rho_nonneg; have h1ρ : 0 < 1 - ρ := sub_pos.mpr hmix.rho_lt_one
  have hτ_pos : 0 < (τ : ℝ) := Nat.cast_pos.mpr hτ
  have hR_pos : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hn_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hγ_12 : γ ≤ (1 - ρ) / (12 * (τ : ℝ) * L) := hγ₁.trans
    (div_le_div_of_nonneg_left h1ρ.le (by positivity) (by nlinarith only [hτ_pos, hL]))
  have hsqrt_nn : 0 ≤ Real.sqrt ρ * (τ : ℝ) * L * γ := by positivity
  have hγ_11 : 11 * Real.sqrt ρ * γ * (τ : ℝ) * L ≤ 1 - ρ := by
    nlinarith only [hγ₂, hsqrt_nn, (by nlinarith only [h1ρ, hρ_nn] : (1 - ρ) ^ 2 ≤ 1 - ρ)]
  have hγτL_sq : γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 ≤ (1 - ρ) ^ 2 / 31684 := by
    have hγτL : γ * (τ : ℝ) * L ≤ (1 - ρ) / 178 := by
      linarith only [(le_div_iff₀ (by positivity : 0 < 178 * (τ : ℝ) * L)).mp hγ₁]
    linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ γ * (τ : ℝ) * L) hγτL 2]
  have hργτL_sq : ρ * γ ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 ≤ (1 - ρ) ^ 4 / 390625 :=
    by linarith only [sq_rho_gamma_le hρ_nn (by norm_num) hτ_pos.le hL.le hγ_pos.le hγ₂]
  exact thm_nc_combine_alg hρ_nn hmix.rho_lt_one hτ_pos hR_pos hn_pos hL hγ_pos
    (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    (avg_sum_sq_nonneg _) hγτL_sq hργτL_sq ((nc_descent_accu_tight hτ hR hL hγ_pos
      (step_le_eight_inv hρ_nn hτ_pos hL hγ_12) hsmooth hX₀_meas hX₀_L2 hmix hgrad
      hstgt).trans_eq (by field_simp [hn_pos.ne', hR_pos.ne', hγ_pos.ne', hτ_pos.ne']))
    (lem_cons_err_accu hτ hR hL hγ_pos.le hγ_12 hγ_11 (by nlinarith only [hγ₂, hsqrt_nn])
      hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt)
    (lem_tracking_err_accu hτ hR hL hγ_pos.le hγ_12 hγ_11 (by nlinarith only [hγ₂, hsqrt_nn])
      hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt)

/-- **Nonconvex sublinear convergence theorem with consensus initialization** (Theorem 2, eq.
`Eq_thm_nc_conv` repaired, `main_arXiv.tex:687-701`), valid for all `0 ≤ ρ < 1`. -/
theorem thm_nc {L ρ σ γ : ℝ} {τ R : ℕ} (hτ : 1 ≤ τ) (hR : 1 ≤ R) (hL : 0 < L)
    (hγ_pos : 0 < γ) (hγ₁ : γ ≤ (1 - ρ) / (178 * (τ : ℝ) * L))
    (hγ₂ : 625 * Real.sqrt ρ * (τ : ℝ) * L * γ ≤ (1 - ρ) ^ 2) {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) {ℱ : Filtration ℕ mΩ}
    {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hX₀_cons : ∀ ω, X 0 ω = consensusVec ι (agentMean (X 0 ω)))
    (hmix : HasGraphMixing μ ρ ℱ preMix τ W) (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω)) :
    (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R,
        ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ ≤
      16 * (∫ ω, (globalObj f (agentMean (X 0 ω)) - globalObj f (agentMean (X (R * τ) ω))) ∂μ) /
          (γ * (τ : ℝ) * (R : ℝ)) +
        (∫ ω, ‖upsilon gradF (X 0 ω) (Y 0 ω) (G 0 ω)‖ ^ 2 ∂μ) / ((Fintype.card ι : ℝ) * (R : ℝ)) +
        98 * (γ * L * (σ ^ 2 / (Fintype.card ι : ℝ))) +
        165000 * ((τ : ℝ) * γ ^ 2 * L ^ 2 * σ ^ 2 / (1 - ρ) ^ 3) := by
  have hgen := thm_nc_general_init hτ hR hL hγ_pos hγ₁ hγ₂ hsmooth hX₀_meas hX₀_L2 hmix hgrad hstgt
  have hzero : ∫ ω, ‖X 0 ω - consensusVec ι (agentMean (X 0 ω))‖ ^ 2 ∂μ = 0 := by
    simp only [fun ω ↦ sub_eq_zero.mpr (hX₀_cons ω), norm_zero, zero_pow two_ne_zero, integral_zero]
  rwa [hzero, mul_zero, zero_div, add_zero] at hgen

/-- **Nonconvex sublinear convergence theorem** (`thm_nc`) for `0 < ρ` with explicit minimum
stepsize condition `γ ≤ min ((1 - ρ) / (178 * τ * L)) ((1 - ρ)^2 / (625 * √ρ * τ * L))`. -/
theorem thm_nc_of_rho_pos {L ρ σ γ : ℝ} (hρ : 0 < ρ) {τ R : ℕ} (hτ : 1 ≤ τ) (hR : 1 ≤ R)
    (hL : 0 < L) (hγ_pos : 0 < γ) (hγ : γ ≤ min ((1 - ρ) / (178 * (τ : ℝ) * L))
      ((1 - ρ) ^ 2 / (625 * Real.sqrt ρ * (τ : ℝ) * L))) {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) {ℱ : Filtration ℕ mΩ}
    {preMix : ℕ → MeasurableSpace Ω} {W : ℕ → Ω → Matrix ι ι ℝ}
    {X Y G : ℕ → Ω → PiLp 2 fun _ : ι ↦ E} (hX₀_meas : StronglyMeasurable[ℱ 0] (X 0))
    (hX₀_L2 : MemLp (X 0) 2 μ) (hX₀_cons : ∀ ω, X 0 ω = consensusVec ι (agentMean (X 0 ω)))
    (hmix : HasGraphMixing μ ρ ℱ preMix τ W) (hgrad : IsStochasticGrad μ ℱ preMix τ gradF σ X G)
    (hstgt : ∀ ω, IsSTGTSeq τ γ (fun r ↦ W r ω) (fun k ↦ X k ω) (fun k ↦ Y k ω) (fun k ↦ G k ω)) :
    (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R,
        ∫ ω, ‖globalGrad gradF (agentMean (X (r * τ) ω))‖ ^ 2 ∂μ ≤
      16 * (∫ ω, (globalObj f (agentMean (X 0 ω)) - globalObj f (agentMean (X (R * τ) ω))) ∂μ) /
          (γ * (τ : ℝ) * (R : ℝ)) +
        (∫ ω, ‖upsilon gradF (X 0 ω) (Y 0 ω) (G 0 ω)‖ ^ 2 ∂μ) / ((Fintype.card ι : ℝ) * (R : ℝ)) +
        98 * (γ * L * (σ ^ 2 / (Fintype.card ι : ℝ))) +
        165000 * ((τ : ℝ) * γ ^ 2 * L ^ 2 * σ ^ 2 / (1 - ρ) ^ 3) := by
  rcases le_min_iff.mp hγ with ⟨hγ₁, hγ₂⟩; rw [le_div_iff₀ (by positivity)] at hγ₂
  exact thm_nc hτ hR hL hγ_pos hγ₁ (by linarith only [hγ₂]) hsmooth hX₀_meas hX₀_L2 hX₀_cons
    hmix hgrad hstgt

end Papers.arxiv_2512_01732
