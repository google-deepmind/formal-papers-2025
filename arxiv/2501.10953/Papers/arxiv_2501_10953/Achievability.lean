/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, Aaron B. Wagner, "Channel
   Coding for Gaussian Channels With Mean and Variance Constraints", arXiv:2501.10953v2,
   https://arxiv.org/abs/2501.10953v2, DOI: https://doi.org/10.1109/tit.2025.3614670. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10953.KFunction
public import Papers.arxiv_2501_10953.Preliminaries
public import Papers.arxiv_2501_10953.SphereOutputDensity

import PaperLib.InformationTheory.ChannelCoding.MetaConverse
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2501_10953.SphereOutputAsymptotics

/-!
# AWGN Mean-and-Variance Coding: Achievability Result

Lean 4 formalization under standard Lean axioms of Section III (`Achievability Result`: Lemma 4
`\label{aaron'slemma}` and Theorem 1 `\label{Achievability_Theorem}` for all $V \ge 0$) of
`main.tex` (`arXiv:2501.10953`, lines 728–1014):

1. **Anti-junk upper bound on normalized code sizes**: `isBoundedUnder_normRateSeq` shows
   `n ↦ (Real.log (maxCodeSize n ε Γ V N : ℝ) - n * C(Γ)) / √n` is bounded above eventually via
   `qStarDensity` and Chebyshev concentration on `blockCost` and `centeredInfoSum`, preventing
   `Filter.liminf` on `ℝ` from returning the totalized default `0`.
2. **Lemma 4 (`\label{aaron'slemma}`)**: `aaron_feinstein_bound` (explicit output density form)
   and `aaron_feinstein_bound_marginal` (general marginal form) formalize `(\ref{patanahimujhe})`,
   and `aaron_socr_of_limsup_lt` formalizes `(\ref{ghi}) → (\ref{ghi2})`.
3. **Theorem 1 (`\label{Achievability_Theorem}`)**: constructs the 3-sphere mixture input law
   using `exists_threePoint_minimizer_KFun`, verifies `IsMVCostInputDist`, bounds the mixture
   output log-likelihood ratio uniformly on `typicalOutputSet` via Lemmas 6–7 and Berry–Esseen,
   and establishes both `achievability_rate_liminf_ge` and `achievability_errorProb_limsup_le` for
   all `V ≥ 0`.

## Main declarations

In `namespace Papers.«arxiv-2501.10953»`:
* `awgnInfoDensity_eq_log_awgnChannelPDF_div_qStarDensity`.
* `isBoundedUnder_normRateSeq`.
* `aaron_feinstein_bound`, `aaron_feinstein_bound_marginal`, `aaron_socr_of_limsup_lt`.
* `achievability_rate_liminf_ge`, `achievability_errorProb_limsup_le`.

## Source correspondence

In `namespace Papers.«arxiv-2501.10953»`:
* Lemma 4 (`\label{aaron'slemma}`), `(\ref{patanahimujhe})`: `aaron_feinstein_bound`,
  `aaron_feinstein_bound_marginal`.
* Lemma 4 (`\label{aaron'slemma}`), `(\ref{ghi})`–`(\ref{ghi2})`: `aaron_socr_of_limsup_lt`
  (guarded by `isBoundedUnder_normRateSeq`).
* Theorem 1 (`\label{Achievability_Theorem}`): `achievability_rate_liminf_ge`,
  `achievability_errorProb_limsup_le`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2501_10953

open InformationTheory

/-! ### 1. AWGN transition density and asymptotic helpers -/

section DensityAndAsymptotics

/-- Identification of `awgnInfoDensity n N Γ x y` with `log (awgnChannelPDF / qStarDensity)`. -/
theorem awgnInfoDensity_eq_log_awgnChannelPDF_div_qStarDensity {n : ℕ} {N Γ : ℝ} (hN : 0 < N)
    (hΓ : 0 ≤ Γ) (x y : EuclideanSpace ℝ (Fin n)) :
    awgnInfoDensity n N Γ x y =
      Real.log (awgnChannelPDF n N x y / qStarDensity n Γ N y) := by
  rw [awgnInfoDensity_eq_log_div hN hΓ, awgnChannelPDF_def, qStarDensity_def]

private lemma memLp_centeredInfoDensityOne_two {N Γ : ℝ} (hN : 0 < N) (hΓ : 0 ≤ Γ) (a : ℝ) :
    MemLp (centeredInfoDensityOne N Γ a) 2 (awgnKernelOne N a) := by
  refine (memLp_two_iff_integrable_sq
    (measurable_centeredInfoDensityOne_right N Γ a).aestronglyMeasurable).mpr ?_
  have hbound : Integrable (fun y ↦ 1 + |centeredInfoDensityOne N Γ a y| ^ 3)
      (awgnKernelOne N a) :=
    (integrable_const (1 : ℝ)).add (integrable_abs_cube_centeredInfoDensityOne hN hΓ a)
  refine hbound.mono'
    ((measurable_centeredInfoDensityOne_right N Γ a).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rcases le_or_gt |centeredInfoDensityOne N Γ a y| 1 with hle | hgt
  · have hsq : (centeredInfoDensityOne N Γ a y) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (centeredInfoDensityOne N Γ a y)]
    linarith [pow_nonneg (abs_nonneg (centeredInfoDensityOne N Γ a y)) 3]
  · have hcube : (centeredInfoDensityOne N Γ a y) ^ 2 ≤ |centeredInfoDensityOne N Γ a y| ^ 3 := by
      rw [← sq_abs]
      nlinarith [sq_nonneg (centeredInfoDensityOne N Γ a y)]
    linarith

private lemma memLp_and_integral_centeredInfoSum_awgnVectorKernel {n : ℕ} {N Γ : ℝ} (hN : 0 < N)
    (hΓ : 0 ≤ Γ) (x : EuclideanSpace ℝ (Fin n)) :
    MemLp (centeredInfoSum n N Γ x) 2 (awgnVectorKernel n N x) ∧
      ∫ y, centeredInfoSum n N Γ x y ∂awgnVectorKernel n N x = 0 := by
  let μπ : Measure (Fin n → ℝ) := Measure.pi fun i : Fin n ↦ awgnKernelOne N (x i)
  have hcomp : centeredInfoSum n N Γ x ∘ MeasurableEquiv.toLp 2 (Fin n → ℝ) =
      fun z : Fin n → ℝ ↦ ∑ i : Fin n, centeredInfoDensityOne N Γ (x i) (z i) := by
    ext z
    simp [centeredInfoSum_def]
  have hmem_coord : ∀ i : Fin n,
      MemLp (fun z : Fin n → ℝ ↦ centeredInfoDensityOne N Γ (x i) (z i)) 2 μπ := fun i ↦
    (memLp_centeredInfoDensityOne_two hN hΓ (x i)).comp_measurePreserving
      (measurePreserving_eval (fun j : Fin n ↦ awgnKernelOne N (x j)) i)
  have hmem_sum : MemLp (fun z : Fin n → ℝ ↦
      ∑ i : Fin n, centeredInfoDensityOne N Γ (x i) (z i)) 2 μπ :=
    memLp_finsetSum Finset.univ fun i _ ↦ hmem_coord i
  have hmem : MemLp (centeredInfoSum n N Γ x) 2 (awgnVectorKernel n N x) := by
    rw [awgnVectorKernel_eq_map_pi, memLp_map_measure_iff
      (measurable_centeredInfoSum_right n N Γ x).aestronglyMeasurable
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.aemeasurable, hcomp]
    exact hmem_sum
  have hint : ∫ y, centeredInfoSum n N Γ x y ∂awgnVectorKernel n N x = 0 := by
    rw [awgnVectorKernel_eq_map_pi, integral_map
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.aemeasurable
      (measurable_centeredInfoSum_right n N Γ x).aestronglyMeasurable]
    change ∫ z : Fin n → ℝ, (centeredInfoSum n N Γ x ∘ MeasurableEquiv.toLp 2 (Fin n → ℝ)) z ∂μπ = 0
    rw [hcomp, integral_finsetSum Finset.univ fun i _ ↦ (hmem_coord i).integrable one_le_two]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmp := measurePreserving_eval (fun j : Fin n ↦ awgnKernelOne N (x j)) i
    have hev := (integral_map (μ := μπ) (φ := Function.eval i)
      (measurable_pi_apply i).aemeasurable
      (measurable_centeredInfoDensityOne_right N Γ (x i)).aestronglyMeasurable).symm
    rw [hev, hmp.map_eq, integral_centeredInfoDensityOne hN hΓ (x i)]
  exact ⟨hmem, hint⟩

private lemma tendsto_sqrt_natCast_atTop :
    Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
  tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp tendsto_natCast_atTop_atTop |>.congr
    fun n ↦ (Real.sqrt_eq_rpow (n : ℝ)).symm

private lemma tendsto_log_div_sqrt_natCast :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / √(n : ℝ)) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).congr fun n ↦ by simp [Real.sqrt_eq_rpow]

private lemma tendsto_exp_neg_mul_sqrt {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * (c / √(n : ℝ))))) atTop (𝓝 0) := by
  have h_mul : Tendsto (fun n : ℕ ↦ c * √(n : ℝ)) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop hc tendsto_sqrt_natCast_atTop
  have h_exp : Tendsto (fun n : ℕ ↦ Real.exp (-(c * √(n : ℝ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h_mul)
  refine h_exp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  congr 1
  field_simp [hsq]
  rw [Real.sq_sqrt hn_pos.le]

end DensityAndAsymptotics

/-! ### 2. Normalized rate upper bound (anti-junk guard for `Filter.liminf`) -/

section NormRateUpperBound

/-- **Normalized rate upper bound (anti-junk guard)**: for `0 < N`, `0 < Γ`, `0 ≤ V`, and
`ε ∈ (0, 1)`, the normalized second-order rate sequence
`n ↦ (log (maxCodeSize n ε Γ V N) - n * C(Γ)) / √n` is bounded above eventually (`IsBoundedUnder
(· ≤ ·) atTop`), preventing `Filter.liminf` on `ℝ` from returning the totalized default `0`. -/
theorem isBoundedUnder_normRateSeq {N Γ V ε : ℝ} (hN : 0 < N) (hΓ : 0 < Γ) (hV : 0 ≤ V)
    (hε : ε ∈ Ioo (0 : ℝ) 1) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦
        (Real.log (maxCodeSize n ε Γ V N : ℝ) - (n : ℝ) * awgnCapacityCost N Γ) / √(n : ℝ)) := by
  let δ : ℝ := (1 - ε) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith [hε.2]
  have hGN : 0 < Γ + N := add_pos hΓ hN
  let C' : ℝ := awgnCapacityCostDeriv N Γ
  have hC' : 0 < C' := awgnCapacityCostDeriv_pos hGN
  let c₁ : ℝ := 4 * C' ^ 2 * V + 4 * (Γ ^ 2 + 2 * N * Γ) / (2 * (Γ + N) ^ 2)
  let c₂ : ℝ := 4 * (2 * N / (2 * C')) / (2 * (Γ + N) ^ 2)
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; positivity
  let K : ℝ := max 1 (4 * (c₁ + c₂ + 1) / δ)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  have hK_tail : c₁ / K ^ 2 + c₂ / K ≤ δ / 2 := by
    have hK_ge : 4 * (c₁ + c₂ + 1) / δ ≤ K := le_max_right _ _
    have h1 : c₁ / K ^ 2 ≤ c₁ / K := div_le_div_of_nonneg_left hc₁ hK_pos (by nlinarith)
    have h2 : (c₁ + c₂) / K ≤ δ / 4 := by
      rw [div_le_iff₀ hK_pos]; rw [div_le_iff₀ hδ] at hK_ge; linarith
    linarith [show (c₁ + c₂) / K = c₁ / K + c₂ / K by ring]
  refine ⟨K + max 0 (-Real.log δ), eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn_ge1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hsqn_pos : 0 < √(n : ℝ) := zero_lt_one.trans_le hsqn_ge1
  let M₀ : ℕ := maxCodeSize n ε Γ V N
  have hM₀_ge1 : 1 ≤ M₀ := one_le_maxCodeSize hn hN hΓ.le hV hε.1.le hε.2
  have hM₀_pos : 0 < M₀ := hM₀_ge1
  obtain ⟨Ω, _, c, hc, hc_err⟩ :=
    exists_randomCode_of_maxCodeSize hn hN hΓ.le hV hε.1.le hε.2 (by positivity : 0 < 2 * δ)
  have hc_seed : IsProbabilityMeasure c.seedMeasure := hc.1
  have hc_enc : IsMarkovKernel c.enc := hc.2.1
  have hc_dec : IsMarkovKernel c.dec := hc.2.2.1
  have hP : IsMVCostInputDist n Γ V c.inputDist := hc.2.2.2
  have hP_prob : IsProbabilityMeasure c.inputDist := hP.1
  let P := c.inputDist
  let w := awgnChannelPDF n N
  let q_pdf := qStarDensity n Γ N
  have hq_prob : IsProbabilityMeasure (volume.withDensity (fun y ↦ ENNReal.ofReal (q_pdf y))) := by
    rw [← qStarMeasure_eq_withDensity n hGN]; infer_instance
  let ρ : ℝ := Real.exp ((n : ℝ) * awgnCapacityCost N Γ + √(n : ℝ) * K)
  have hρ : 0 < ρ := Real.exp_pos _
  have hmeta := c.one_sub_avgErrorProb_le_of_withDensity hM₀_pos
    (measurable_awgnChannelPDF n N) (fun x ↦ awgnVectorKernel_eq_withDensity_awgnChannelPDF n hN x)
    (measurable_qStarDensity n Γ N) (fun y ↦ qStarDensity_pos n hGN y) hρ
  let E_bad : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    {p | ρ < w p.1 p.2 / q_pdf p.2}
  let thresh : ℝ := K / (2 * C' * √(n : ℝ))
  have hthresh_pos : 0 < thresh := by dsimp [thresh]; positivity
  let E₁ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    {p | Γ + thresh < blockCost n p.1}
  let E₂ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    {p | blockCost n p.1 ≤ Γ + thresh ∧ √(n : ℝ) * K / 2 < centeredInfoSum n N Γ p.1 p.2}
  have hsub : E_bad ⊆ E₁ ∪ E₂ := by
    rintro ⟨x, y⟩ hxy
    have hlog : (n : ℝ) * awgnCapacityCost N Γ + √(n : ℝ) * K < awgnInfoDensity n N Γ x y := by
      rw [awgnInfoDensity_eq_log_awgnChannelPDF_div_qStarDensity hN hΓ.le x y,
        ← Real.log_exp ((n : ℝ) * awgnCapacityCost N Γ + √(n : ℝ) * K)]
      exact Real.log_lt_log hρ hxy
    have hcent : √(n : ℝ) * K <
        centeredInfoSum n N Γ x y + (n : ℝ) * C' * (blockCost n x - Γ) := by
      have hrel := centeredInfoSum_eq_sub hn N Γ x y; change _ at hrel; linarith
    by_cases hx : Γ + thresh < blockCost n x
    · exact Or.inl hx
    · right
      refine ⟨le_of_not_gt hx, ?_⟩
      have hlin : (n : ℝ) * C' * (blockCost n x - Γ) ≤ √(n : ℝ) * K / 2 := by
        have h1 : blockCost n x - Γ ≤ thresh := by linarith [le_of_not_gt hx]
        calc (n : ℝ) * C' * (blockCost n x - Γ)
            ≤ (n : ℝ) * C' * (K / (2 * C' * √(n : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = √(n : ℝ) * √(n : ℝ) * C' * (K / (2 * C' * √(n : ℝ))) := by
              rw [Real.mul_self_sqrt hn_pos.le]
          _ = √(n : ℝ) * K / 2 := by
              field_simp [hC'.ne', hsqn_pos.ne']
      linarith
  have hE1_le : (P ⊗ₘ awgnVectorKernel n N).real E₁ ≤ 4 * C' ^ 2 * V / K ^ 2 := by
    let S₁ : Set (EuclideanSpace ℝ (Fin n)) := {x | Γ + thresh < blockCost n x}
    have hS₁_meas : MeasurableSet S₁ :=
      measurableSet_lt measurable_const (measurable_blockCost n)
    have hfst : (P ⊗ₘ awgnVectorKernel n N).real E₁ = P.real S₁ := by
      have hfst_eq : (P ⊗ₘ awgnVectorKernel n N).real (Prod.fst ⁻¹' S₁) = P.real S₁ := by
        rw [← map_measureReal_apply measurable_fst hS₁_meas]
        change ((P ⊗ₘ awgnVectorKernel n N).fst).real S₁ = P.real S₁
        rw [Measure.fst_compProd]
      exact hfst_eq
    have hS₁_sub : S₁ ⊆ {x | thresh ≤ |blockCost n x - ∫ z, blockCost n z ∂P|} := by
      intro x hx
      have hx' : Γ + thresh < blockCost n x := hx
      have hmean_le : ∫ z, blockCost n z ∂P ≤ Γ := hP.2.2.1
      rw [Set.mem_ofPred_eq]
      exact le_trans (by linarith) (le_abs_self _)
    have hcheb := (measure_mono hS₁_sub).trans (meas_ge_le_variance_div_sq hP.2.1 hthresh_pos)
    have hvar_bd : Var[blockCost n; P] / thresh ^ 2 ≤ 4 * C' ^ 2 * V / K ^ 2 := by
      have h1 : Var[blockCost n; P] ≤ V / (n : ℝ) := hP.2.2.2
      calc Var[blockCost n; P] / thresh ^ 2
          ≤ (V / (n : ℝ)) / (K / (2 * C' * √(n : ℝ))) ^ 2 :=
            div_le_div_of_nonneg_right h1 (sq_nonneg _)
        _ = 4 * C' ^ 2 * V / K ^ 2 := by
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]
            field_simp [hn_pos.ne', hK_pos.ne', hC'.ne']; ring
    rw [hfst, measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hcheb.trans (ENNReal.ofReal_le_ofReal hvar_bd))).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hE2_le : (P ⊗ₘ awgnVectorKernel n N).real E₂ ≤
      4 * (Γ ^ 2 + 2 * N * Γ) / (2 * (Γ + N) ^ 2) / K ^ 2 + c₂ / K := by
    have hE2_meas : MeasurableSet E₂ :=
      ((measurableSet_le (measurable_blockCost n) measurable_const).preimage measurable_fst).inter
        (measurableSet_lt measurable_const (measurable_centeredInfoSum n N Γ))
    let B₂ : ℝ := 4 * (Γ ^ 2 + 2 * N * Γ) / (2 * (Γ + N) ^ 2) / K ^ 2 + c₂ / K
    have hB₂_nn : 0 ≤ B₂ := by dsimp [B₂]; positivity
    have hfiber : ∀ x : EuclideanSpace ℝ (Fin n),
        (awgnVectorKernel n N x) (Prod.mk x ⁻¹' E₂) ≤ ENNReal.ofReal B₂ := fun x ↦ by
      by_cases hx : blockCost n x ≤ Γ + thresh
      · obtain ⟨hmem, hmean0⟩ := memLp_and_integral_centeredInfoSum_awgnVectorKernel hN hΓ.le x
        let th := √(n : ℝ) * K / 2
        have hth : 0 < th := by dsimp [th]; positivity
        have hsub_x : Prod.mk x ⁻¹' E₂ ⊆ {y | th ≤ |centeredInfoSum n N Γ x y -
            ∫ y', centeredInfoSum n N Γ x y' ∂awgnVectorKernel n N x|} := by
          intro y hy
          have hy' : √(n : ℝ) * K / 2 < centeredInfoSum n N Γ x y := hy.2
          rw [Set.mem_ofPred_eq, hmean0, sub_zero]
          exact le_trans hy'.le (le_abs_self _)
        have hcheb := (measure_mono hsub_x).trans (meas_ge_le_variance_div_sq hmem hth)
        have hvar_x : Var[centeredInfoSum n N Γ x; awgnVectorKernel n N x] / th ^ 2 ≤ B₂ := by
          rw [variance_centeredInfoSum_awgnVectorKernel hN hΓ.le x]
          have hthresh_le : thresh ≤ K / (2 * C') := by
            dsimp [thresh]; exact div_le_div_of_nonneg_left hK_pos.le (by positivity)
              (le_mul_of_one_le_right (by positivity) hsqn_ge1)
          have hcost_le : blockCost n x ≤ Γ + K / (2 * C') := hx.trans (by linarith)
          have hnum : (n : ℝ) * Γ ^ 2 + 2 * N * (n : ℝ) * blockCost n x ≤
              (n : ℝ) * (Γ ^ 2 + 2 * N * Γ) + (n : ℝ) * (2 * N * (K / (2 * C'))) := by
            nlinarith [mul_nonneg hN.le hn_pos.le]
          have hth_sq : th ^ 2 = (n : ℝ) * K ^ 2 / 4 := by
            dsimp [th]; rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
          calc ((n : ℝ) * Γ ^ 2 + 2 * N * (n : ℝ) * blockCost n x) / (2 * (Γ + N) ^ 2) / th ^ 2
              ≤ ((n : ℝ) * (Γ ^ 2 + 2 * N * Γ) + (n : ℝ) * (2 * N * (K / (2 * C')))) /
                  (2 * (Γ + N) ^ 2) / ((n : ℝ) * K ^ 2 / 4) := by
                rw [hth_sq]; gcongr
            _ = B₂ := by
                dsimp [B₂, c₂]
                field_simp [hn_pos.ne', hGN.ne', hK_pos.ne', hC'.ne']
        exact hcheb.trans (ENNReal.ofReal_le_ofReal hvar_x)
      · have hempty : Prod.mk x ⁻¹' E₂ = ∅ := by
          ext y; simp [E₂, hx]
        simp [hempty]
    rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal hB₂_nn ?_
    rw [Measure.compProd_apply hE2_meas]
    calc ∫⁻ x, (awgnVectorKernel n N x) (Prod.mk x ⁻¹' E₂) ∂P
        ≤ ∫⁻ _, ENNReal.ofReal B₂ ∂P := lintegral_mono hfiber
      _ = ENNReal.ofReal B₂ := by rw [lintegral_const, measure_univ, mul_one]
  have hbad_le : (P ⊗ₘ awgnVectorKernel n N).real E_bad ≤ δ / 2 := by
    calc (P ⊗ₘ awgnVectorKernel n N).real E_bad
        ≤ (P ⊗ₘ awgnVectorKernel n N).real (E₁ ∪ E₂) := measureReal_mono hsub
      _ ≤ (P ⊗ₘ awgnVectorKernel n N).real E₁ + (P ⊗ₘ awgnVectorKernel n N).real E₂ :=
          measureReal_union_le E₁ E₂
      _ ≤ 4 * C' ^ 2 * V / K ^ 2 +
            (4 * (Γ ^ 2 + 2 * N * Γ) / (2 * (Γ + N) ^ 2) / K ^ 2 + c₂ / K) :=
          add_le_add hE1_le hE2_le
      _ = c₁ / K ^ 2 + c₂ / K := by dsimp [c₁]; ring
      _ ≤ δ / 2 := hK_tail
  have h1_sub : δ ≤ ρ / (M₀ : ℝ) := by
    have hmeta' : max 0 (1 - c.avgErrorProb (awgnVectorKernel n N) -
        (P ⊗ₘ awgnVectorKernel n N).real E_bad) ≤ ρ / (M₀ : ℝ) := hmeta
    have hleft : δ ≤ 1 - c.avgErrorProb (awgnVectorKernel n N) -
        (P ⊗ₘ awgnVectorKernel n N).real E_bad := by
      calc δ ≤ (1 - ε) / 2 - δ / 2 := by dsimp only [δ]; linarith [hε.2]
        _ ≤ (1 - c.avgErrorProb (awgnVectorKernel n N)) - (P ⊗ₘ awgnVectorKernel n N).real E_bad :=
            sub_le_sub (by dsimp only [δ] at hc_err; linarith) hbad_le
        _ = 1 - c.avgErrorProb (awgnVectorKernel n N) -
              (P ⊗ₘ awgnVectorKernel n N).real E_bad := by ring
    exact hleft.trans ((le_max_right 0 _).trans hmeta')
  have hM₀_le : (M₀ : ℝ) ≤ ρ / δ := by
    rw [le_div_iff₀ hδ, mul_comm]; exact (le_div_iff₀ (Nat.cast_pos.mpr hM₀_pos)).mp h1_sub
  have hlog_le : Real.log (M₀ : ℝ) ≤
      (n : ℝ) * awgnCapacityCost N Γ + √(n : ℝ) * K + (-Real.log δ) := by
    calc Real.log (M₀ : ℝ) ≤ Real.log (ρ / δ) := Real.log_le_log (Nat.cast_pos.mpr hM₀_pos) hM₀_le
      _ = Real.log ρ - Real.log δ := Real.log_div hρ.ne' hδ.ne'
      _ = (n : ℝ) * awgnCapacityCost N Γ + √(n : ℝ) * K + (-Real.log δ) := by
          rw [Real.log_exp]; ring
  have hdiv_le : (Real.log (M₀ : ℝ) - (n : ℝ) * awgnCapacityCost N Γ) / √(n : ℝ) ≤
      K + (-Real.log δ) / √(n : ℝ) := by
    rw [div_le_iff₀ hsqn_pos]
    calc Real.log (M₀ : ℝ) - (n : ℝ) * awgnCapacityCost N Γ
        ≤ √(n : ℝ) * K + (-Real.log δ) := by linarith
      _ = (K + (-Real.log δ) / √(n : ℝ)) * √(n : ℝ) := by field_simp [hsqn_pos.ne']
  have htail_le : (-Real.log δ) / √(n : ℝ) ≤ max 0 (-Real.log δ) :=
    (div_le_div_of_nonneg_right (le_max_right 0 (-Real.log δ)) hsqn_pos.le).trans
      (div_le_self (le_max_left 0 _) hsqn_ge1)
  change (Real.log (M₀ : ℝ) - (n : ℝ) * awgnCapacityCost N Γ) / √(n : ℝ) ≤ K + max 0 (-Real.log δ)
  exact hdiv_le.trans (add_le_add le_rfl htail_le)

end NormRateUpperBound

/-! ### 3. Lemma 4 (`\label{aaron'slemma}`): Random-coding / Feinstein bound and SOCR criterion -/

section AaronsLemma

private lemma measurable_awgnChannelPDF_left (n : ℕ) (N : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Measurable (fun x ↦ awgnChannelPDF n N x y) := by
  simp only [awgnChannelPDF_def]; fun_prop

private lemma msgCount_exp_mul_le (n : ℕ) (R θ : ℝ) :
    ((msgCount n R - 1 : ℕ) : ℝ) * Real.exp (-((n : ℝ) * (R + θ))) ≤
      Real.exp (-(n : ℝ) * θ) := by
  calc ((msgCount n R - 1 : ℕ) : ℝ) * Real.exp (-((n : ℝ) * (R + θ)))
      ≤ Real.exp ((n : ℝ) * R) * Real.exp (-((n : ℝ) * (R + θ))) :=
        mul_le_mul_of_nonneg_right (msgCount_sub_one_lt_exp n R).le (Real.exp_pos _).le
    _ = Real.exp (-(n : ℝ) * θ) := by rw [← Real.exp_add]; congr 1; ring

private lemma event_one_div_log_eq {n : ℕ} (hn_pos : (0 : ℝ) < n)
    (num den : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) (θ R : ℝ) :
    {p | Real.log (num p / den p) ≤ (n : ℝ) * (R + θ)} =
      {p | (1 / (n : ℝ)) * Real.log (num p / den p) ≤ R + θ} := by
  ext p; simp only [Set.mem_ofPred_eq, one_div]; rw [inv_mul_eq_div, div_le_iff₀ hn_pos, mul_comm]

/-- **Random-coding / Feinstein information-density upper bound** (explicit output density form):
for `1 ≤ n`, noise variance `0 < N`, any input distribution `P` satisfying
`IsMVCostInputDist n Γ V P`, any `θ R : ℝ`, and any measurable positive output density `q_pdf`
representing `awgnVectorKernel n N ∘ₘ P`, the minimum average error probability `infAvgErrorProb` is
bounded above by the information-density tail probability plus `exp (-n * θ)`. -/
theorem aaron_feinstein_bound {n : ℕ} (hn : 1 ≤ n) {N Γ V : ℝ} (hN : 0 < N)
    {P : Measure (EuclideanSpace ℝ (Fin n))} (hP : IsMVCostInputDist n Γ V P)
    (θ R : ℝ) {q_pdf : EuclideanSpace ℝ (Fin n) → ℝ} (hq_meas : Measurable q_pdf)
    (hq_pos : ∀ y, 0 < q_pdf y)
    (hq_comp : awgnVectorKernel n N ∘ₘ P = volume.withDensity (fun y ↦ ENNReal.ofReal (q_pdf y))) :
    infAvgErrorProb n R Γ V N ≤
      (P ⊗ₘ awgnVectorKernel n N).real
        {p | (1 / (n : ℝ)) * Real.log (awgnChannelPDF n N p.1 p.2 / q_pdf p.2) ≤ R + θ} +
        Real.exp (-(n : ℝ) * θ) := by
  have hP_prob : IsProbabilityMeasure P := hP.1
  have hw_meas : Measurable (Function.uncurry (awgnChannelPDF n N)) := measurable_awgnChannelPDF n N
  have hM : 0 < msgCount n R := msgCount_pos n R
  let c := randomCodebook P (awgnChannelPDF n N) hw_meas hM
  have hinf := infAvgErrorProb_le_avgErrorProb (N := N) c
    (isMVCostCode_randomCodebook hP (awgnChannelPDF n N) hw_meas hM)
  have hfein := avgErrorProb_randomCodebook_ml_log_le_of_withDensity (P := P)
    (W := awgnVectorKernel n N) (μ := volume) hw_meas (fun x y ↦ awgnChannelPDF_pos hN x y)
    (fun x ↦ awgnVectorKernel_eq_withDensity_awgnChannelPDF n hN x)
    hq_meas hq_pos hq_comp hM ((n : ℝ) * (R + θ))
  rw [event_one_div_log_eq (Nat.cast_pos.mpr hn)] at hfein
  exact hinf.trans (hfein.trans (add_le_add le_rfl (msgCount_exp_mul_le n R θ)))

/-- **Random-coding / Feinstein information-density upper bound** (general marginal output density
form): for `1 ≤ n`, noise variance `0 < N`, any input distribution `P` satisfying
`IsMVCostInputDist n Γ V P`, and any `θ R : ℝ`, using the marginal output density
`y ↦ ∫ x, awgnChannelPDF n N x y ∂P`. -/
theorem aaron_feinstein_bound_marginal {n : ℕ} (hn : 1 ≤ n) {N Γ V : ℝ} (hN : 0 < N)
    {P : Measure (EuclideanSpace ℝ (Fin n))} (hP : IsMVCostInputDist n Γ V P) (θ R : ℝ) :
    infAvgErrorProb n R Γ V N ≤
      (P ⊗ₘ awgnVectorKernel n N).real
        {p | (1 / (n : ℝ)) *
          Real.log (awgnChannelPDF n N p.1 p.2 / ∫ x, awgnChannelPDF n N x p.2 ∂P) ≤ R + θ} +
        Real.exp (-(n : ℝ) * θ) := by
  have hP_prob : IsProbabilityMeasure P := hP.1
  have hw_meas : Measurable (Function.uncurry (awgnChannelPDF n N)) := measurable_awgnChannelPDF n N
  have hq_pos : ∀ y : EuclideanSpace ℝ (Fin n), 0 < ∫ x, awgnChannelPDF n N x y ∂P := fun y ↦ by
    have hint : Integrable (fun x ↦ awgnChannelPDF n N x y) P := by
      refine Integrable.of_bound (measurable_awgnChannelPDF_left n N y).aestronglyMeasurable
        ((2 * Real.pi * N) ^ (-(n : ℝ) / 2)) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (awgnChannelPDF_pos hN x y).le, awgnChannelPDF_def]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity)))
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun x ↦ (awgnChannelPDF_pos hN x y).le) hint]
    have hsupp : Function.support (fun x ↦ awgnChannelPDF n N x y) = Set.univ := by
      ext x; simp [(awgnChannelPDF_pos hN x y).ne']
    rw [hsupp, measure_univ]; exact zero_lt_one
  have hM : 0 < msgCount n R := msgCount_pos n R
  let c := randomCodebook P (awgnChannelPDF n N) hw_meas hM
  have hinf := infAvgErrorProb_le_avgErrorProb (N := N) c
    (isMVCostCode_randomCodebook hP (awgnChannelPDF n N) hw_meas hM)
  have hfein := avgErrorProb_randomCodebook_ml_log_le (P := P) (W := awgnVectorKernel n N)
    (μ := volume) hw_meas (fun x y ↦ awgnChannelPDF_pos hN x y)
    (fun x ↦ awgnVectorKernel_eq_withDensity_awgnChannelPDF n hN x) hM hq_pos ((n : ℝ) * (R + θ))
  rw [event_one_div_log_eq (Nat.cast_pos.mpr hn)] at hfein
  exact hinf.trans (hfein.trans (add_le_add le_rfl (msgCount_exp_mul_le n R θ)))

/-- **Second-order coding rate achievability criterion**:
if a sequence of `(Γ, V)`-feasible input laws `P n` with positive output densities `q_pdf n`
has asymptotic information-density outage limsup strictly below `ε ∈ (0, 1)` at second-order rate
`α`, then `α` is bounded above by the `Filter.liminf` of normalized maximum achievable rates. -/
theorem aaron_socr_of_limsup_lt {N Γ V ε α : ℝ} (hN : 0 < N) (hΓ : 0 < Γ) (hV : 0 ≤ V)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    {P : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n))}
    {q_pdf : ∀ n : ℕ, EuclideanSpace ℝ (Fin n) → ℝ}
    (hP : ∀ᶠ n in atTop, IsMVCostInputDist n Γ V (P n))
    (hq_meas : ∀ᶠ n in atTop, Measurable (q_pdf n))
    (hq_pos : ∀ᶠ n in atTop, ∀ y, 0 < q_pdf n y)
    (hq_comp : ∀ᶠ n in atTop,
      awgnVectorKernel n N ∘ₘ P n = volume.withDensity (fun y ↦ ENNReal.ofReal (q_pdf n y)))
    (h_limsup : Filter.limsup (fun n : ℕ ↦
      (P n ⊗ₘ awgnVectorKernel n N).real
        {p | (1 / (n : ℝ)) * Real.log (awgnChannelPDF n N p.1 p.2 / q_pdf n p.2) ≤
          awgnCapacityCost N Γ + α / √(n : ℝ)}) atTop < ε) :
    α ≤ Filter.liminf (fun n : ℕ ↦
      (Real.log (maxCodeSize n ε Γ V N : ℝ) - (n : ℝ) * awgnCapacityCost N Γ) / √(n : ℝ))
      atTop := by
  let u : ℕ → ℝ := fun n ↦ (P n ⊗ₘ awgnVectorKernel n N).real
    {p | (1 / (n : ℝ)) * Real.log (awgnChannelPDF n N p.1 p.2 / q_pdf n p.2) ≤
      awgnCapacityCost N Γ + α / √(n : ℝ)}
  have hu_bdd_le : IsBoundedUnder (· ≤ ·) atTop u := by
    refine ⟨1, eventually_map.2 ?_⟩
    filter_upwards [hP] with n hPn
    have hPn_prob : IsProbabilityMeasure (P n) := hPn.1
    exact measureReal_le_one
  let L : ℝ := Filter.limsup u atTop
  have hL_lt : L < ε := h_limsup
  have hu_ev : ∀ᶠ n in atTop, u n < (L + ε) / 2 :=
    eventually_lt_of_limsup_lt (by dsimp [L]; linarith) hu_bdd_le
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let α' : ℝ := α - δ
  have hc_pos : 0 < (α - α') / 2 := by dsimp [α']; linarith
  let R : ℕ → ℝ := fun n ↦ awgnCapacityCost N Γ + α' / √(n : ℝ)
  let θ : ℕ → ℝ := fun n ↦ ((α - α') / 2) / √(n : ℝ)
  have hexp_ev : ∀ᶠ n : ℕ in atTop, Real.exp (-((n : ℝ) * θ n)) < (ε - L) / 2 :=
    (tendsto_exp_neg_mul_sqrt hc_pos).eventually (Iio_mem_nhds (by linarith))
  have hrate_ev : ∀ᶠ n in atTop, α' ≤
      (Real.log (maxCodeSize n ε Γ V N : ℝ) - (n : ℝ) * awgnCapacityCost N Γ) / √(n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1, hP, hq_meas, hq_pos, hq_comp, hu_ev, hexp_ev]
      with n hn hPn hqmn hqpn hqcn hun hexpn
    have hPn_prob : IsProbabilityMeasure (P n) := hPn.1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hRθ_le : R n + θ n ≤ awgnCapacityCost N Γ + α / √(n : ℝ) := by
      dsimp [R, θ]
      have hmid : (α' + (α - α') / 2) / √(n : ℝ) ≤ α / √(n : ℝ) :=
        div_le_div_of_nonneg_right (by dsimp [α']; linarith) hsqn_pos.le
      linarith [show awgnCapacityCost N Γ + α' / √(n : ℝ) + (α - α') / 2 / √(n : ℝ) =
        awgnCapacityCost N Γ + (α' + (α - α') / 2) / √(n : ℝ) by ring]
    have hmono_prob : (P n ⊗ₘ awgnVectorKernel n N).real
        {p | (1 / (n : ℝ)) * Real.log (awgnChannelPDF n N p.1 p.2 / q_pdf n p.2) ≤
          R n + θ n} ≤ u n :=
      measureReal_mono fun _ hp ↦ hp.trans hRθ_le
    have hfein := aaron_feinstein_bound hn hN hPn (θ n) (R n) hqmn hqpn hqcn
    rw [neg_mul] at hfein
    have herr_le : infAvgErrorProb n (R n) Γ V N ≤ ε := by linarith
    have hmsg_le : msgCount n (R n) ≤ maxCodeSize n ε Γ V N :=
      msgCount_le_maxCodeSize hn hN hΓ.le hV hε.2 herr_le
    have hlog_M : (n : ℝ) * R n ≤ Real.log (maxCodeSize n ε Γ V N : ℝ) :=
      (log_msgCount_ge n (R n)).trans (Real.log_le_log (Nat.cast_pos.mpr (msgCount_pos n (R n)))
        (Nat.cast_le.mpr hmsg_le))
    have hRn_eq : (n : ℝ) * R n = (n : ℝ) * awgnCapacityCost N Γ + α' * √(n : ℝ) := by
      dsimp [R]
      calc (n : ℝ) * (awgnCapacityCost N Γ + α' / √(n : ℝ))
          = (n : ℝ) * awgnCapacityCost N Γ + (n : ℝ) * (α' / √(n : ℝ)) := by ring
        _ = (n : ℝ) * awgnCapacityCost N Γ + (√(n : ℝ) * √(n : ℝ)) * (α' / √(n : ℝ)) := by
            rw [Real.mul_self_sqrt hn_pos.le]
        _ = (n : ℝ) * awgnCapacityCost N Γ + α' * √(n : ℝ) := by
            field_simp [hsqn_pos.ne']
    rw [le_div_iff₀ hsqn_pos]
    linarith
  have hle := le_liminf_of_le (isBoundedUnder_normRateSeq hN hΓ hV hε).isCoboundedUnder_ge hrate_ev
  dsimp [α'] at hle
  linarith

end AaronsLemma

/-! ### 4. Theorem 1 (`\label{Achievability_Theorem}`): 3-sphere mixture achievability -/

section AchievabilityTheorem

private def achGamma (N Γ r : ℝ) (pts : Fin 3 → ℝ) (n : ℕ) (j : Fin 3) : ℝ :=
  Γ - √(awgnDispersion N Γ) / (awgnCapacityCostDeriv N Γ * √(n : ℝ)) * pts j +
    r / (awgnCapacityCostDeriv N Γ * √(n : ℝ))

private def achMix (N Γ r : ℝ) (p pts : Fin 3 → ℝ) (n : ℕ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  ∑ j : Fin 3, ENNReal.ofReal (p j) • sphereUniformMeasure n (√((n : ℝ) * achGamma N Γ r pts n j))

private def achQMix (N Γ r : ℝ) (p pts : Fin 3 → ℝ) (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin 3, p j * qccDensity n (√((n : ℝ) * achGamma N Γ r pts n j)) N y

private lemma achGamma_tendsto (N Γ r : ℝ) (pts : Fin 3 → ℝ) (j : Fin 3) :
    Tendsto (fun n : ℕ ↦ achGamma N Γ r pts n j) atTop (𝓝 Γ) := by
  have hinv : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_sqrt_natCast_atTop
  have heq : (fun n : ℕ ↦ achGamma N Γ r pts n j) =
      fun n : ℕ ↦ Γ + (r / awgnCapacityCostDeriv N Γ -
        √(awgnDispersion N Γ) / awgnCapacityCostDeriv N Γ * pts j) * (√(n : ℝ))⁻¹ := by
    ext n; dsimp [achGamma]; ring
  rw [heq]
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)

private lemma achGamma_eventually_mem_Icc (N Γ r : ℝ) (hΓ : 0 < Γ) (pts : Fin 3 → ℝ) :
    ∀ᶠ n in atTop, ∀ j : Fin 3, achGamma N Γ r pts n j ∈ Icc (Γ / 2) (2 * Γ) := by
  have hj : ∀ j : Fin 3, ∀ᶠ n in atTop, achGamma N Γ r pts n j ∈ Icc (Γ / 2) (2 * Γ) := fun j ↦
    (achGamma_tendsto N Γ r pts j).eventually (Icc_mem_nhds (by linarith) (by linarith))
  filter_upwards [hj 0, hj 1, hj 2] with n h0 h1 h2 j
  fin_cases j <;> assumption

private lemma achGamma_mean_and_var {n : ℕ} (hn : 1 ≤ n) {N Γ V r : ℝ} (hN : 0 < N) (hΓ : 0 < Γ)
    {p pts : Fin 3 → ℝ} (hp₁ : ∑ j, p j = 1)
    (hmean : ∑ j, p j * pts j = r / √(awgnDispersion N Γ))
    (hvar : ∑ j, p j * (pts j - r / √(awgnDispersion N Γ)) ^ 2 ≤
      awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ) :
    ∑ j, p j * achGamma N Γ r pts n j = Γ ∧
      ∑ j, p j * (achGamma N Γ r pts n j - Γ) ^ 2 ≤ V / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hVΓ_pos : 0 < awgnDispersion N Γ := awgnDispersion_pos hN hΓ
  have hC'_pos : 0 < awgnCapacityCostDeriv N Γ := awgnCapacityCostDeriv_pos (add_pos hΓ hN)
  have hdiff : ∀ j : Fin 3, achGamma N Γ r pts n j - Γ =
      -(√(awgnDispersion N Γ) / (awgnCapacityCostDeriv N Γ * √(n : ℝ))) *
        (pts j - r / √(awgnDispersion N Γ)) := fun j ↦ by
    dsimp [achGamma]
    field_simp [(Real.sqrt_pos.mpr hVΓ_pos).ne', hC'_pos.ne', hsqn_pos.ne']
    ring
  refine ⟨?_, ?_⟩
  · calc ∑ j, p j * achGamma N Γ r pts n j
        = ∑ j, (p j * Γ + p j * (achGamma N Γ r pts n j - Γ)) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j, p j) * Γ +
            ∑ j, p j * (-(√(awgnDispersion N Γ) / (awgnCapacityCostDeriv N Γ * √(n : ℝ))) *
              (pts j - r / √(awgnDispersion N Γ))) := by
          simp_rw [hdiff, Finset.sum_add_distrib, Finset.sum_mul]
      _ = (∑ j, p j) * Γ - (√(awgnDispersion N Γ) / (awgnCapacityCostDeriv N Γ * √(n : ℝ))) *
            (∑ j, p j * pts j - (r / √(awgnDispersion N Γ)) * ∑ j, p j) := by
          have hsub_eq : ∀ j : Fin 3,
              p j * (-(√(awgnDispersion N Γ) / (awgnCapacityCostDeriv N Γ * √(n : ℝ))) *
                (pts j - r / √(awgnDispersion N Γ))) =
              -(√(awgnDispersion N Γ) / (awgnCapacityCostDeriv N Γ * √(n : ℝ))) *
                (p j * pts j - r / √(awgnDispersion N Γ) * p j) := fun j ↦ by ring
          simp_rw [hsub_eq, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
          ring
      _ = Γ := by rw [hp₁, hmean, mul_one, sub_self, mul_zero, sub_zero, one_mul]
  · have hsq_eq : ∑ j, p j * (achGamma N Γ r pts n j - Γ) ^ 2 =
        (awgnDispersion N Γ / (awgnCapacityCostDeriv N Γ ^ 2 * (n : ℝ))) *
          ∑ j, p j * (pts j - r / √(awgnDispersion N Γ)) ^ 2 := by
      simp_rw [hdiff, mul_pow, neg_sq, div_pow, mul_pow, Real.sq_sqrt hVΓ_pos.le,
        Real.sq_sqrt hn_pos.le, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsq_eq]
    calc (awgnDispersion N Γ / (awgnCapacityCostDeriv N Γ ^ 2 * (n : ℝ))) *
          ∑ j, p j * (pts j - r / √(awgnDispersion N Γ)) ^ 2
        ≤ (awgnDispersion N Γ / (awgnCapacityCostDeriv N Γ ^ 2 * (n : ℝ))) *
            (awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ) :=
          mul_le_mul_of_nonneg_left hvar (by positivity)
      _ = V / (n : ℝ) := by
          field_simp [hVΓ_pos.ne', hC'_pos.ne', hn_pos.ne']

private lemma isProbabilityMeasure_finThree_mix {n : ℕ} {p : Fin 3 → ℝ} (hp₀ : ∀ j, 0 ≤ p j)
    (hp₁ : ∑ j, p j = 1) (μ : Fin 3 → Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : ∀ j, IsProbabilityMeasure (μ j)) :
    IsProbabilityMeasure (∑ j : Fin 3, ENNReal.ofReal (p j) • μ j) := by
  refine ⟨?_⟩
  rw [Fin.sum_univ_three]
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (hp₀ 0) (hp₀ 1),
    ← ENNReal.ofReal_add (add_nonneg (hp₀ 0) (hp₀ 1)) (hp₀ 2), ← Fin.sum_univ_three, hp₁,
    ENNReal.ofReal_one]

private lemma achMix_isMVCostInputDist {N Γ V r : ℝ} (hN : 0 < N) (hΓ : 0 < Γ)
    {p pts : Fin 3 → ℝ} (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∑ j, p j = 1)
    (hmean : ∑ j, p j * pts j = r / √(awgnDispersion N Γ))
    (hvar : ∑ j, p j * (pts j - r / √(awgnDispersion N Γ)) ^ 2 ≤
      awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ) :
    ∀ᶠ n in atTop, IsMVCostInputDist n Γ V (achMix N Γ r p pts n) := by
  filter_upwards [eventually_ge_atTop 1, achGamma_eventually_mem_Icc N Γ r hΓ pts]
    with n hn hΓ_mem
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let μ : Fin 3 → Measure (EuclideanSpace ℝ (Fin n)) :=
    fun j ↦ sphereUniformMeasure n (√((n : ℝ) * achGamma N Γ r pts n j))
  have hμ_prob : ∀ j, IsProbabilityMeasure (μ j) :=
    fun j ↦ isProbabilityMeasure_sphereUniformMeasure hn _
  have hmix_prob : IsProbabilityMeasure (achMix N Γ r p pts n) :=
    isProbabilityMeasure_finThree_mix hp₀ hp₁ μ hμ_prob
  have h_ae_cost : ∀ j : Fin 3,
      ∀ᵐ x ∂(μ j), blockCost n x = achGamma N Γ r pts n j := fun j ↦ by
    have hΓj_nn : 0 ≤ achGamma N Γ r pts n j := by linarith [(hΓ_mem j).1]
    filter_upwards [ae_norm_sq_eq_of_sphereUniformMeasure n (√((n : ℝ) * achGamma N Γ r pts n j))]
      with x hx
    rw [blockCost_def, hx, Real.sq_sqrt (mul_nonneg hn_pos.le hΓj_nn),
      mul_div_cancel_left₀ _ hn_pos.ne']
  have hmem_j : ∀ j : Fin 3, MemLp (blockCost n) 2 (μ j) := fun j ↦ by
    have heq : blockCost n = fun x : EuclideanSpace ℝ (Fin n) ↦ (n : ℝ)⁻¹ * ‖x‖ ^ 2 := by
      ext x; rw [blockCost_def, div_eq_inv_mul]
    rw [heq]
    exact (memLp_norm_sq_sphereUniformMeasure n _ 2).const_mul (n : ℝ)⁻¹
  have hmem_mix : MemLp (blockCost n) 2 (achMix N Γ r p pts n) := by
    change MemLp (blockCost n) 2 (∑ j ∈ Finset.univ, ENNReal.ofReal (p j) • μ j)
    have hs (s : Finset (Fin 3)) :
        MemLp (blockCost n) 2 (∑ j ∈ s, ENNReal.ofReal (p j) • μ j) := by
      induction s using Finset.induction with
      | empty => simp [MemLp]
      | insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact ((hmem_j i).smul_measure ENNReal.ofReal_ne_top).add_measure ih
    exact hs Finset.univ
  have hint_mix (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (hf : ∀ j : Fin 3, Integrable f (μ j)) :
      ∫ x, f x ∂(achMix N Γ r p pts n) = ∑ j : Fin 3, p j * ∫ x, f x ∂(μ j) := by
    rw [achMix, integral_finsetSum_measure (fun j _ ↦ (hf j).smul_measure ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hp₀ j)]
  obtain ⟨hm_eq, hv_le⟩ := achGamma_mean_and_var hn hN hΓ hp₁ hmean hvar
  have hE_eq : ∫ x, blockCost n x ∂(achMix N Γ r p pts n) = Γ := by
    rw [hint_mix (blockCost n) fun j ↦ (hmem_j j).integrable one_le_two]
    have hj_int : ∀ j : Fin 3, ∫ x, blockCost n x ∂(μ j) = achGamma N Γ r pts n j := fun j ↦ by
      rw [integral_congr_ae (h_ae_cost j), integral_const, probReal_univ, smul_eq_mul, one_mul]
    simp_rw [hj_int]
    exact hm_eq
  have hV_le : Var[blockCost n; achMix N Γ r p pts n] ≤ V / (n : ℝ) := by
    rw [variance_eq_integral (measurable_blockCost n).aemeasurable, hE_eq]
    have hsq_j : ∀ j : Fin 3, Integrable (fun x ↦ (blockCost n x - Γ) ^ 2) (μ j) := fun j ↦
      ((hmem_j j).sub (memLp_const Γ)).integrable_sq
    rw [hint_mix (fun x ↦ (blockCost n x - Γ) ^ 2) hsq_j]
    have hj_sq : ∀ j : Fin 3,
        ∫ x, (blockCost n x - Γ) ^ 2 ∂(μ j) = (achGamma N Γ r pts n j - Γ) ^ 2 := fun j ↦ by
      rw [integral_congr_ae ((h_ae_cost j).mono fun x hx ↦ by rw [hx]), integral_const,
        probReal_univ, smul_eq_mul, one_mul]
    simp_rw [hj_sq]
    exact hv_le
  exact ⟨hmix_prob, hmem_mix, hE_eq.le, hV_le⟩

private lemma achQMix_pos {n : ℕ} (hn : 1 ≤ n) {N : ℝ} (hN : 0 < N) (Γ r : ℝ)
    {p : Fin 3 → ℝ} (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∑ j, p j = 1) (pts : Fin 3 → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : 0 < achQMix N Γ r p pts n y := by
  have hne : (Finset.univ.filter fun j : Fin 3 ↦ 0 < p j).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : ∑ j : Fin 3, p j = 0 := Finset.sum_eq_zero fun j _ ↦ by
      have hj : j ∉ Finset.univ.filter fun k : Fin 3 ↦ 0 < p k := hempty ▸ Finset.notMem_empty j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      exact le_antisymm hj (hp₀ j)
    linarith
  obtain ⟨j₀, hj₀⟩ := hne
  have hterm_pos : 0 < p j₀ * qccDensity n (√((n : ℝ) * achGamma N Γ r pts n j₀)) N y :=
    mul_pos (Finset.mem_filter.mp hj₀).2 (qccDensity_pos hn _ hN y)
  exact hterm_pos.trans_le (Finset.single_le_sum
    (f := fun j : Fin 3 ↦ p j * qccDensity n (√((n : ℝ) * achGamma N Γ r pts n j)) N y)
    (fun j _ ↦ mul_nonneg (hp₀ j) (qccDensity_nonneg n _ hN y)) (Finset.mem_univ j₀))

private lemma achQMix_props (N Γ r : ℝ) (hN : 0 < N) (p pts : Fin 3 → ℝ) (hp₀ : ∀ j, 0 ≤ p j)
    (hp₁ : ∑ j, p j = 1) :
    ∀ᶠ n in atTop, Measurable (achQMix N Γ r p pts n) ∧
      (∀ y, 0 < achQMix N Γ r p pts n y) ∧
      awgnVectorKernel n N ∘ₘ achMix N Γ r p pts n =
        volume.withDensity (fun y ↦ ENNReal.ofReal (achQMix N Γ r p pts n y)) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine ⟨Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (measurable_qccDensity n _ N),
    fun y ↦ achQMix_pos hn hN Γ r hp₀ hp₁ pts y, ?_⟩
  · ext s hs
    rw [Measure.bind_apply hs (awgnVectorKernel n N).aemeasurable, achMix,
      lintegral_finsetSum_measure, withDensity_apply _ hs]
    have hterm (j : Fin 3) :
        ∫⁻ x, (awgnVectorKernel n N x) s ∂(ENNReal.ofReal (p j) •
            sphereUniformMeasure n (√((n : ℝ) * achGamma N Γ r pts n j))) =
          ∫⁻ y in s,
            ENNReal.ofReal (p j * qccDensity n (√((n : ℝ) * achGamma N Γ r pts n j)) N y)
            ∂volume := by
      rw [lintegral_smul_measure, smul_eq_mul,
        ← Measure.bind_apply hs (awgnVectorKernel n N).aemeasurable, ← qccMeasure_def,
        qccMeasure_eq_withDensity n _ hN, withDensity_apply _ hs, ← lintegral_const_mul _
          (measurable_qccDensity n _ N).ennreal_ofReal]
      refine setLIntegral_congr_fun hs fun y _ ↦ ?_
      rw [← ENNReal.ofReal_mul (hp₀ j)]
    simp_rw [hterm]
    have hsum_eq :
        (∑ j : Fin 3, ∫⁻ y in s,
          ENNReal.ofReal (p j * qccDensity n (√((n : ℝ) * achGamma N Γ r pts n j)) N y)
            ∂volume) =
        ∫⁻ y in s, ∑ j : Fin 3,
          ENNReal.ofReal (p j * qccDensity n (√((n : ℝ) * achGamma N Γ r pts n j)) N y)
            ∂volume :=
      (lintegral_finsetSum Finset.univ fun j _ ↦
        (measurable_const.mul (measurable_qccDensity n _ N)).ennreal_ofReal).symm
    rw [hsum_eq]
    refine setLIntegral_congr_fun hs fun y _ ↦ ?_
    rw [achQMix, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hp₀ j)
      (qccDensity_nonneg n _ hN y)]

private lemma achMix_compProd_real_eq (N Γ r : ℝ) {p : Fin 3 → ℝ} (hp₀ : ∀ j, 0 ≤ p j)
    (pts : Fin 3 → ℝ) (n : ℕ)
    {E : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hE : MeasurableSet E) :
    (achMix N Γ r p pts n ⊗ₘ awgnVectorKernel n N).real E =
      ∑ j : Fin 3, p j *
        (sphereUniformMeasure n (√((n : ℝ) * achGamma N Γ r pts n j)) ⊗ₘ
          awgnVectorKernel n N).real E := by
  have hfin : IsFiniteMeasure (achMix N Γ r p pts n) := by
    refine ⟨?_⟩
    rw [achMix, Fin.sum_univ_three]
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _),
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hmeas : (achMix N Γ r p pts n ⊗ₘ awgnVectorKernel n N) E =
      ∑ j : Fin 3, ENNReal.ofReal (p j) *
        (sphereUniformMeasure n (√((n : ℝ) * achGamma N Γ r pts n j)) ⊗ₘ
          awgnVectorKernel n N) E := by
    rw [Measure.compProd_apply hE, achMix, lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lintegral_smul_measure, smul_eq_mul, Measure.compProd_apply hE]
  rw [measureReal_def, hmeas, ENNReal.toReal_sum fun j _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp₀ j), measureReal_def]

private lemma uniform_log_qcc_error_bound {N Γ r : ℝ} (hN : 0 < N) (hΓ : 0 < Γ)
    {p pts : Fin 3 → ℝ} (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∑ j, p j = 1) :
    ∃ κ > 0, ∀ᶠ n in atTop, ∀ (j : Fin 3) (x y : EuclideanSpace ℝ (Fin n)),
      y ∈ typicalOutputSet n (achGamma N Γ r pts n j) N (√(Real.log (n : ℝ) / (n : ℝ))) →
      Real.log (awgnChannelPDF n N x y / qStarDensity n (achGamma N Γ r pts n j) N y) ≤
        Real.log (awgnChannelPDF n N x y / achQMix N Γ r p pts n y) + κ * Real.log (n : ℝ) := by
  have ha : 0 < Γ / 2 := by positivity
  have hab : Γ / 2 ≤ 2 * Γ := by linarith
  obtain ⟨ε₀, hε₀, Δ₀, hΔ₀, n₀_r, hn₀_r, C₀, hC₀, C₁, hC₁, C₂, hC₂, C₃, hC₃, hrat⟩ :=
    exists_abs_log_qccDensity_ratio_le_on ha hab hN
  obtain ⟨Δ₀', hΔ₀', n₀_s, hn₀_s, D₀, hD₀, D₁, hD₁, hstar⟩ :=
    exists_abs_log_qccDensity_div_qStar_le_on ha hab hN
  let M_pi : ℝ := (Finset.univ.sup' Finset.univ_nonempty fun k : Fin 3 ↦ |pts k|)
  let A_eps : ℝ := √(awgnDispersion N Γ) / awgnCapacityCostDeriv N Γ * (2 * M_pi)
  have hA_eps_nn : 0 ≤ A_eps := by
    dsimp [A_eps]
    have hM_nn : 0 ≤ M_pi := (abs_nonneg (pts 0)).trans (Finset.le_sup' (fun k : Fin 3 ↦ |pts k|)
      (Finset.mem_univ (0 : Fin 3)))
    have hC'_pos : 0 < awgnCapacityCostDeriv N Γ := awgnCapacityCostDeriv_pos (add_pos hΓ hN)
    positivity
  let κ : ℝ := (C₀ + C₁ * A_eps ^ 2 + C₂ + C₃ * A_eps) + (D₀ + D₁)
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hΔ_lim : Tendsto (fun n : ℕ ↦ √(Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.rpow_one] using
        (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp h1
  have hε_lim : Tendsto (fun n : ℕ ↦ A_eps / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_natCast_atTop
  have hΔ_ev : ∀ᶠ n : ℕ in atTop, √(Real.log (n : ℝ) / (n : ℝ)) ≤ min Δ₀ Δ₀' :=
    hΔ_lim.eventually (Iic_mem_nhds (lt_min hΔ₀ hΔ₀'))
  have hε_ev : ∀ᶠ n : ℕ in atTop, A_eps / √(n : ℝ) ≤ ε₀ :=
    hε_lim.eventually (Iic_mem_nhds hε₀)
  refine ⟨κ, hκ_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (max 3 (max n₀_r n₀_s)),
    achGamma_eventually_mem_Icc N Γ r hΓ pts, hΔ_ev, hε_ev] with n hn hΓ_mem hΔ_le hε_le
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have h3 : Real.exp 1 < (n : ℝ) := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      linarith [Real.exp_one_lt_d9]
    exact (Real.log_lt_log (Real.exp_pos 1) h3).le.trans' (by rw [Real.log_exp])
  have hΔ_nn : 0 ≤ √(Real.log (n : ℝ) / (n : ℝ)) := Real.sqrt_nonneg _
  have hnΔ_eq : (n : ℝ) * (√(Real.log (n : ℝ) / (n : ℝ))) ^ 2 = Real.log (n : ℝ) := by
    rw [Real.sq_sqrt (div_nonneg (by positivity) hn_pos.le), mul_div_cancel₀ _ hn_pos.ne']
  have hsqrt_log_le : √(Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
    have h := Real.sqrt_le_sqrt (by nlinarith : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2)
    rwa [Real.sqrt_sq (by linarith)] at h
  intro j x y hy
  obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun k ↦ qccDensity n (√((n : ℝ) * achGamma N Γ r pts n k)) N y) ⟨0, Finset.mem_univ _⟩
  let R_k : Fin 3 → ℝ := fun k ↦ √((n : ℝ) * achGamma N Γ r pts n k)
  have hqmix_le : achQMix N Γ r p pts n y ≤ qccDensity n (R_k i) N y := by
    calc achQMix N Γ r p pts n y
        = ∑ k : Fin 3, p k * qccDensity n (R_k k) N y := rfl
      _ ≤ ∑ k : Fin 3, p k * qccDensity n (R_k i) N y :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hi_max k (Finset.mem_univ k))
            (hp₀ k)
      _ = qccDensity n (R_k i) N y := by rw [← Finset.sum_mul, hp₁, one_mul]
  have hqmix_pos : 0 < achQMix N Γ r p pts n y := achQMix_pos hn1 hN Γ r hp₀ hp₁ pts y
  have hw_pos : 0 < awgnChannelPDF n N x y := awgnChannelPDF_pos hN x y
  have hqi_pos : 0 < qccDensity n (R_k i) N y := qccDensity_pos hn1 _ hN y
  have hqj_pos : 0 < qccDensity n (R_k j) N y := qccDensity_pos hn1 _ hN y
  have hqs_pos : 0 < qStarDensity n (achGamma N Γ r pts n j) N y :=
    qStarDensity_pos n (by linarith [(hΓ_mem j).1]) y
  let ε : ℝ := achGamma N Γ r pts n i - achGamma N Γ r pts n j
  have hε_abs : |ε| ≤ A_eps / √(n : ℝ) := by
    have hε_eq :
        ε = √(awgnDispersion N Γ) / awgnCapacityCostDeriv N Γ * (pts j - pts i) / √(n : ℝ) := by
      dsimp [ε, achGamma]; ring
    rw [hε_eq, abs_div, abs_mul, abs_of_pos hsqn_pos]
    have hpi_diff : |pts j - pts i| ≤ 2 * M_pi := by
      have hj_le := Finset.le_sup' (fun k : Fin 3 ↦ |pts k|) (Finset.mem_univ j)
      have hi_le := Finset.le_sup' (fun k : Fin 3 ↦ |pts k|) (Finset.mem_univ i)
      calc |pts j - pts i| ≤ |pts j| + |pts i| := abs_sub _ _
        _ ≤ M_pi + M_pi := add_le_add hj_le hi_le
        _ = 2 * M_pi := by ring
    have hcoef_nn : 0 ≤ √(awgnDispersion N Γ) / awgnCapacityCostDeriv N Γ :=
      div_nonneg (Real.sqrt_nonneg _) (awgnCapacityCostDeriv_pos (add_pos hΓ hN)).le
    rw [abs_of_nonneg hcoef_nn]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpi_diff hcoef_nn) hsqn_pos.le
  have hrat_bd := hrat (achGamma N Γ r pts n j) (hΓ_mem j) n
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    ε (√(Real.log (n : ℝ) / (n : ℝ))) (hε_abs.trans hε_le) hΔ_nn
    (hΔ_le.trans (min_le_left _ _)) y hy
  have hstar_bd := hstar (achGamma N Γ r pts n j) (hΓ_mem j) n
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
    (√(Real.log (n : ℝ) / (n : ℝ))) hΔ_nn (hΔ_le.trans (min_le_right _ _)) y hy
  have hrat_simp : Real.log (qccDensity n (R_k i) N y / qccDensity n (R_k j) N y) ≤
      (C₀ + C₁ * A_eps ^ 2 + C₂ + C₃ * A_eps) * Real.log (n : ℝ) := by
    have h1 : (n : ℝ) * ε ^ 2 ≤ A_eps ^ 2 * Real.log (n : ℝ) := by
      have hsq : ε ^ 2 ≤ A_eps ^ 2 / (n : ℝ) := by
        rw [← sq_abs ε]
        calc |ε| ^ 2 ≤ (A_eps / √(n : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hε_abs 2
          _ = A_eps ^ 2 / (n : ℝ) := by rw [div_pow, Real.sq_sqrt hn_pos.le]
      calc (n : ℝ) * ε ^ 2 ≤ (n : ℝ) * (A_eps ^ 2 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hsq hn_pos.le
        _ = A_eps ^ 2 := mul_div_cancel₀ _ hn_pos.ne'
        _ ≤ A_eps ^ 2 * Real.log (n : ℝ) := le_mul_of_one_le_right (sq_nonneg _) hlog_ge1
    have h2 : (n : ℝ) * |ε| * √(Real.log (n : ℝ) / (n : ℝ)) ≤ A_eps * Real.log (n : ℝ) := by
      calc (n : ℝ) * |ε| * √(Real.log (n : ℝ) / (n : ℝ))
          ≤ (n : ℝ) * (A_eps / √(n : ℝ)) * (√(Real.log (n : ℝ)) / √(n : ℝ)) := by
            gcongr; rw [Real.sqrt_div (by linarith)]
        _ = (√(n : ℝ) * √(n : ℝ)) * (A_eps / √(n : ℝ)) * (√(Real.log (n : ℝ)) / √(n : ℝ)) := by
            rw [Real.mul_self_sqrt hn_pos.le]
        _ = A_eps * √(Real.log (n : ℝ)) := by
            field_simp [hsqn_pos.ne']
        _ ≤ A_eps * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hsqrt_log_le hA_eps_nn
    have h_add : achGamma N Γ r pts n j + ε = achGamma N Γ r pts n i := by dsimp [ε]; ring
    rw [h_add] at hrat_bd
    have h_le_abs := (le_abs_self _).trans hrat_bd
    nlinarith [hnΔ_eq]
  have hstar_simp :
      Real.log (qccDensity n (R_k j) N y / qStarDensity n (achGamma N Γ r pts n j) N y) ≤
        (D₀ + D₁) * Real.log (n : ℝ) := by
    have h_le_abs := (le_abs_self _).trans hstar_bd
    rw [hnΔ_eq] at h_le_abs
    linarith
  have hlog_mix_le : Real.log (achQMix N Γ r p pts n y / qccDensity n (R_k i) N y) ≤ 0 :=
    Real.log_nonpos (div_nonneg hqmix_pos.le hqi_pos.le) ((div_le_one hqi_pos).mpr hqmix_le)
  have hlog_sum :
      Real.log (awgnChannelPDF n N x y / qStarDensity n (achGamma N Γ r pts n j) N y) =
        Real.log (awgnChannelPDF n N x y / achQMix N Γ r p pts n y) +
          Real.log (achQMix N Γ r p pts n y / qccDensity n (R_k i) N y) +
          Real.log (qccDensity n (R_k i) N y / qccDensity n (R_k j) N y) +
          Real.log (qccDensity n (R_k j) N y / qStarDensity n (achGamma N Γ r pts n j) N y) := by
    rw [← Real.log_mul (div_pos hw_pos hqmix_pos).ne' (div_pos hqmix_pos hqi_pos).ne',
      ← Real.log_mul (mul_pos (div_pos hw_pos hqmix_pos) (div_pos hqmix_pos hqi_pos)).ne'
        (div_pos hqi_pos hqj_pos).ne',
      ← Real.log_mul (mul_pos (mul_pos (div_pos hw_pos hqmix_pos) (div_pos hqmix_pos hqi_pos))
        (div_pos hqi_pos hqj_pos)).ne' (div_pos hqj_pos hqs_pos).ne']
    congr 1
    field_simp [hqmix_pos.ne', hqi_pos.ne', hqj_pos.ne', hqs_pos.ne']
  rw [hlog_sum]
  dsimp [κ]
  linarith

private lemma tendsto_berryEsseen_arg_sphere {N Γ r κ : ℝ} (hN : 0 < N) (hΓ : 0 < Γ)
    (pts : Fin 3 → ℝ) (j : Fin 3) :
    Tendsto (fun n : ℕ ↦
      ((n : ℝ) * (awgnCapacityCost N Γ - awgnCapacityCost N (achGamma N Γ r pts n j)) +
        r * √(n : ℝ) + κ * Real.log (n : ℝ)) /
        (√(awgnDispersion N (achGamma N Γ r pts n j)) * √(n : ℝ)))
      atTop (𝓝 (pts j)) := by
  let c : ℝ := (r - √(awgnDispersion N Γ) * pts j) / awgnCapacityCostDeriv N Γ
  have hC'_pos : 0 < awgnCapacityCostDeriv N Γ := awgnCapacityCostDeriv_pos (add_pos hΓ hN)
  have hVΓ_pos : 0 < awgnDispersion N Γ := awgnDispersion_pos hN hΓ
  have hΓj_eq : ∀ n : ℕ, achGamma N Γ r pts n j = Γ + c / √(n : ℝ) := fun n ↦ by
    dsimp [achGamma, c]; field_simp [hC'_pos.ne']; ring
  have h_deriv : Tendsto (fun n : ℕ ↦
      √(n : ℝ) * (awgnCapacityCost N Γ - awgnCapacityCost N (Γ + c / √(n : ℝ))))
      atTop (𝓝 (-c * awgnCapacityCostDeriv N Γ)) := by
    by_cases hc : c = 0
    · simp [hc]
    · have ht : Tendsto (fun n : ℕ ↦ c / √(n : ℝ)) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_sqrt_natCast_atTop,
          ?_⟩
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact div_ne_zero hc (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
      have hslope := (hasDerivAt_awgnCapacityCost hN (add_pos hΓ hN)).tendsto_slope_zero.comp ht
      have hmul := (tendsto_const_nhds (x := -c)).mul hslope
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
      simp only [Function.comp_apply, smul_eq_mul]
      field_simp [hc, hsq_pos.ne']
      ring
  have h_disp : Tendsto (fun n : ℕ ↦ √(awgnDispersion N (achGamma N Γ r pts n j))) atTop
      (𝓝 (√(awgnDispersion N Γ))) := by
    have hcont : ContinuousAt (fun g : ℝ ↦ √((g ^ 2 + 2 * g * N) / (2 * (N + g) ^ 2))) Γ := by
      refine (ContinuousAt.sqrt ?_)
      have hden : 2 * (N + Γ) ^ 2 ≠ 0 := (mul_pos two_pos (sq_pos_of_pos (add_pos hN hΓ))).ne'
      exact ((continuousAt_id.pow 2).add ((continuousAt_id.const_mul 2).mul
        continuousAt_const)).div (continuousAt_const.mul ((continuousAt_const.add
          continuousAt_id).pow 2)) hden
    have hlim := hcont.tendsto.comp (achGamma_tendsto N Γ r pts j)
    rw [awgnDispersion_eq hN hΓ.le]
    refine hlim.congr' ?_
    filter_upwards [achGamma_eventually_mem_Icc N Γ r hΓ pts] with n hΓ_mem
    have hΓj_nn : 0 ≤ achGamma N Γ r pts n j := by linarith [(hΓ_mem j).1]
    simp only [Function.comp_apply]
    rw [awgnDispersion_eq hN hΓj_nn]
  have h_log : Tendsto (fun n : ℕ ↦ κ * (Real.log (n : ℝ) / √(n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := κ)).mul tendsto_log_div_sqrt_natCast
  have h_num : Tendsto (fun n : ℕ ↦
      √(n : ℝ) * (awgnCapacityCost N Γ - awgnCapacityCost N (Γ + c / √(n : ℝ))) + r +
        κ * (Real.log (n : ℝ) / √(n : ℝ)))
      atTop (𝓝 (-c * awgnCapacityCostDeriv N Γ + r + 0)) :=
    (h_deriv.add tendsto_const_nhds).add h_log
  have h_quot := h_num.div h_disp (Real.sqrt_pos.mpr hVΓ_pos).ne'
  have h_lim_eq : (-c * awgnCapacityCostDeriv N Γ + r + 0) / √(awgnDispersion N Γ) = pts j := by
    dsimp [c]
    field_simp [hC'_pos.ne', (Real.sqrt_pos.mpr hVΓ_pos).ne']
    ring
  rw [h_lim_eq] at h_quot
  refine h_quot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hnum_eq :
      (√(n : ℝ) * (awgnCapacityCost N Γ - awgnCapacityCost N (Γ + c / √(n : ℝ))) + r +
        κ * (Real.log (n : ℝ) / √(n : ℝ))) * √(n : ℝ) =
      (n : ℝ) * (awgnCapacityCost N Γ - awgnCapacityCost N (achGamma N Γ r pts n j)) +
        r * √(n : ℝ) + κ * Real.log (n : ℝ) := by
    rw [hΓj_eq n]
    calc (√(n : ℝ) * (awgnCapacityCost N Γ - awgnCapacityCost N (Γ + c / √(n : ℝ))) + r +
            κ * (Real.log (n : ℝ) / √(n : ℝ))) * √(n : ℝ)
        = (√(n : ℝ) * √(n : ℝ)) *
            (awgnCapacityCost N Γ - awgnCapacityCost N (Γ + c / √(n : ℝ))) +
            r * √(n : ℝ) + κ * (Real.log (n : ℝ) * (√(n : ℝ) / √(n : ℝ))) := by ring
      _ = (n : ℝ) * (awgnCapacityCost N Γ - awgnCapacityCost N (Γ + c / √(n : ℝ))) +
            r * √(n : ℝ) + κ * Real.log (n : ℝ) := by
          rw [Real.mul_self_sqrt hn_pos.le, div_self hsq_pos.ne', mul_one]
  dsimp only [Pi.div_apply]
  rw [← mul_div_mul_right _ _ hsq_pos.ne', hnum_eq]

private lemma tendsto_sphere_component_upper_bound {N Γ r : ℝ} (hN : 0 < N) (hΓ : 0 < Γ)
    {p pts : Fin 3 → ℝ} (hp₀ : ∀ j, 0 ≤ p j) (hp₁ : ∑ j, p j = 1) :
    ∃ (κ : ℝ) (rem : ℕ → ℝ),
      Tendsto rem atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ j : Fin 3,
        (sphereUniformMeasure n (√((n : ℝ) * achGamma N Γ r pts n j)) ⊗ₘ awgnVectorKernel n N).real
          {p_xy | (1 / (n : ℝ)) *
            Real.log (awgnChannelPDF n N p_xy.1 p_xy.2 / achQMix N Γ r p pts n p_xy.2) ≤
              awgnCapacityCost N Γ + r / √(n : ℝ)} ≤
          cdf (gaussianReal 0 1)
            (((n : ℝ) * (awgnCapacityCost N Γ - awgnCapacityCost N (achGamma N Γ r pts n j)) +
              r * √(n : ℝ) + κ * Real.log (n : ℝ)) /
              (√(awgnDispersion N (achGamma N Γ r pts n j)) * √(n : ℝ))) + rem n := by
  obtain ⟨κ, hκ, hlog_ev⟩ := uniform_log_qcc_error_bound (r := r) hN hΓ hp₀ hp₁
  obtain ⟨C_be, hC_be_nn, hC_be⟩ :=
    exists_abs_cube_centeredInfoDensityOne_le_uniform hN (by positivity : 0 ≤ 2 * Γ)
  let V_min : ℝ := ((Γ / 2) ^ 2 + 2 * (Γ / 2) * N) / (2 * (N + 2 * Γ) ^ 2)
  have hV_min_pos : 0 < V_min := by dsimp [V_min]; positivity
  let rem : ℕ → ℝ := fun n ↦
    (4 * N * (2 * Γ) + 2 * N ^ 2) / Real.log (n : ℝ) +
      27 * C_be / ((√V_min) ^ 3 * √(n : ℝ))
  have hrem_tendsto : Tendsto rem atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (4 * N * (2 * Γ) + 2 * N ^ 2) / Real.log (n : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun n : ℕ ↦ 27 * C_be / ((√V_min) ^ 3 * √(n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_const_nhds.pos_mul_atTop
        (pow_pos (Real.sqrt_pos.mpr hV_min_pos) 3) tendsto_sqrt_natCast_atTop)
    simpa only [add_zero] using h1.add h2
  refine ⟨κ, rem, hrem_tendsto, ?_⟩
  filter_upwards [eventually_ge_atTop 2, achGamma_eventually_mem_Icc N Γ r hΓ pts, hlog_ev]
    with n hn2 hΓ_mem hlog_bd
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  intro j
  let Γj : ℝ := achGamma N Γ r pts n j
  have hΓj_pos : 0 < Γj := by dsimp [Γj]; linarith [(hΓ_mem j).1]
  let Rj : ℝ := √((n : ℝ) * Γj)
  let μj : Measure (EuclideanSpace ℝ (Fin n)) := sphereUniformMeasure n Rj
  have hμj_prob : IsProbabilityMeasure μj := isProbabilityMeasure_sphereUniformMeasure hn1 Rj
  let Δ : ℝ := √(Real.log (n : ℝ) / (n : ℝ))
  let S_typ : Set (EuclideanSpace ℝ (Fin n)) := typicalOutputSet n Γj N Δ
  let E_n : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    {p_xy | (1 / (n : ℝ)) *
      Real.log (awgnChannelPDF n N p_xy.1 p_xy.2 / achQMix N Γ r p pts n p_xy.2) ≤
        awgnCapacityCost N Γ + r / √(n : ℝ)}
  let B_n : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    {p_xy | awgnInfoDensity n N Γj p_xy.1 p_xy.2 ≤
      (n : ℝ) * awgnCapacityCost N Γ + r * √(n : ℝ) + κ * Real.log (n : ℝ)}
  have hsub : E_n ⊆ (Prod.snd ⁻¹' S_typᶜ) ∪ B_n := by
    rintro ⟨x, y⟩ hxy
    by_cases hy : y ∈ S_typ
    · right
      have hxy' : Real.log (awgnChannelPDF n N x y / achQMix N Γ r p pts n y) ≤
          (n : ℝ) * awgnCapacityCost N Γ + r * √(n : ℝ) := by
        have h1 : (1 / (n : ℝ)) * Real.log (awgnChannelPDF n N x y / achQMix N Γ r p pts n y) ≤
            awgnCapacityCost N Γ + r / √(n : ℝ) := hxy
        have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
        calc Real.log (awgnChannelPDF n N x y / achQMix N Γ r p pts n y)
            = (n : ℝ) * ((1 / (n : ℝ)) *
                Real.log (awgnChannelPDF n N x y / achQMix N Γ r p pts n y)) := by
              field_simp [hn_pos.ne']
          _ ≤ (n : ℝ) * (awgnCapacityCost N Γ + r / √(n : ℝ)) := h2
          _ = (n : ℝ) * awgnCapacityCost N Γ + (n : ℝ) * (r / √(n : ℝ)) := by ring
          _ = (n : ℝ) * awgnCapacityCost N Γ + (√(n : ℝ) * √(n : ℝ)) * (r / √(n : ℝ)) := by
              rw [Real.mul_self_sqrt hn_pos.le]
          _ = (n : ℝ) * awgnCapacityCost N Γ + r * √(n : ℝ) := by
              field_simp [hsqn_pos.ne']
      have hlog_y := hlog_bd j x y hy
      change awgnInfoDensity n N Γj x y ≤
        (n : ℝ) * awgnCapacityCost N Γ + r * √(n : ℝ) + κ * Real.log (n : ℝ)
      rw [awgnInfoDensity_eq_log_awgnChannelPDF_div_qStarDensity hN hΓj_pos.le x y]
      exact hlog_y.trans (by linarith)
    · exact Or.inl hy
  have htail_le : (μj ⊗ₘ awgnVectorKernel n N).real (Prod.snd ⁻¹' S_typᶜ) ≤
      (4 * N * (2 * Γ) + 2 * N ^ 2) / Real.log (n : ℝ) := by
    have hsnd : ((μj ⊗ₘ awgnVectorKernel n N).snd) = qccMeasure n Rj N := by
      rw [Measure.snd_compProd, qccMeasure_def]
    have hm_snd : (μj ⊗ₘ awgnVectorKernel n N).real (Prod.snd ⁻¹' S_typᶜ) =
        (qccMeasure n Rj N).real S_typᶜ := by
      rw [← hsnd,
        ← map_measureReal_apply measurable_snd (measurableSet_typicalOutputSet n Γj N Δ).compl]
      rfl
    rw [hm_snd]
    have hcheb := qccMeasure_compl_typicalOutputSet_sqrt_log_le hn2 hΓj_pos.le hN
    exact hcheb.trans (div_le_div_of_nonneg_right (by gcongr; exact (hΓ_mem j).2) hlog_pos.le)
  have hB_meas : MeasurableSet B_n :=
    measurableSet_le (measurable_awgnInfoDensity n N Γj) measurable_const
  let t : ℝ := ((n : ℝ) * (awgnCapacityCost N Γ - awgnCapacityCost N Γj) +
      r * √(n : ℝ) + κ * Real.log (n : ℝ)) / (√(awgnDispersion N Γj) * √(n : ℝ))
  let be_err : ℝ := 27 * C_be / ((√V_min) ^ 3 * √(n : ℝ))
  have hbe_nn : 0 ≤ be_err := by dsimp [be_err]; positivity
  have hdisp_ge : V_min ≤ awgnDispersion N Γj := by
    rw [awgnDispersion_eq hN hΓj_pos.le]; dsimp [V_min]
    exact div_le_div₀ (by positivity) (by gcongr <;> exact (hΓ_mem j).1) (by positivity)
      (by gcongr; exact (hΓ_mem j).2)
  have hdisp_pos : 0 < awgnDispersion N Γj := hV_min_pos.trans_le hdisp_ge
  have hB_le : (μj ⊗ₘ awgnVectorKernel n N).real B_n ≤ cdf (gaussianReal 0 1) t + be_err := by
    have h_ae_x : ∀ᵐ x ∂μj, blockCost n x = Γj := by
      filter_upwards [ae_norm_sq_eq_of_sphereUniformMeasure n Rj] with x hx
      rw [blockCost_def, hx, show Rj ^ 2 = (n : ℝ) * Γj from
        Real.sq_sqrt (mul_nonneg hn_pos.le hΓj_pos.le), mul_div_cancel_left₀ _ hn_pos.ne']
    have hfiber : ∀ᵐ x ∂μj, (awgnVectorKernel n N x) (Prod.mk x ⁻¹' B_n) ≤
        ENNReal.ofReal (cdf (gaussianReal 0 1) t + be_err) := by
      filter_upwards [h_ae_x] with x hx
      have hvar_eq : awgnInfoVarianceAt N Γj (√(blockCost n x)) = awgnDispersion N Γj := by
        rw [hx, awgnInfoVarianceAt_eq hN hΓj_pos.le,
          Real.sq_sqrt hΓj_pos.le, awgnDispersion_eq hN hΓj_pos.le]
      have hbe := sSup_abs_measureReal_centeredInfoSum_awgnVectorKernel_sub_cdf_le hn1 hN hΓj_pos x
      have hbdd : BddAbove (Set.range fun s : ℝ ↦
          |(awgnVectorKernel n N x).real {y | (√(awgnInfoVarianceAt N Γj (√(blockCost n x))) *
            √(n : ℝ))⁻¹ * centeredInfoSum n N Γj x y ≤ s} - cdf (gaussianReal 0 1) s|) := by
        refine ⟨2, ?_⟩; rintro _ ⟨s, rfl⟩
        have h1 : |((awgnVectorKernel n N) x).real
            {y | (√(awgnInfoVarianceAt N Γj (√(blockCost n x))) *
              √(n : ℝ))⁻¹ * centeredInfoSum n N Γj x y ≤ s}| ≤ 1 := by
          rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
        have h2 : |cdf (gaussianReal 0 1) s| ≤ 1 := by
          rw [abs_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _
        exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by norm_num))
      have hbe_t := (le_abs_self _).trans ((le_csSup hbdd ⟨t, rfl⟩).trans hbe)
      have hev_x : Prod.mk x ⁻¹' B_n = {y | (√(awgnInfoVarianceAt N Γj (√(blockCost n x))) *
          √(n : ℝ))⁻¹ * centeredInfoSum n N Γj x y ≤ t} := by
        ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, B_n]
        rw [hvar_eq, centeredInfoSum_eq_sub hn1 N Γj x y, hx, sub_self, mul_zero, sub_zero]
        have hden_pos : 0 < √(awgnDispersion N Γj) * √(n : ℝ) :=
          mul_pos (Real.sqrt_pos.mpr hdisp_pos) hsqn_pos
        rw [inv_mul_le_iff₀ hden_pos]; dsimp [t]; rw [mul_div_cancel₀ _ hden_pos.ne']
        constructor <;> intro h <;> linarith
      have hcub_x : 27 * (∫ y, |centeredInfoDensityOne N Γj (√(blockCost n x)) y| ^ 3
            ∂awgnKernelOne N (√(blockCost n x))) /
          ((√(awgnInfoVarianceAt N Γj (√(blockCost n x)))) ^ 3 * √(n : ℝ)) ≤ be_err := by
        rw [hvar_eq, hx]
        have hcub_le := hC_be Γj (√Γj) hΓj_pos.le (by
          rw [Real.sq_sqrt hΓj_pos.le]; linarith [(hΓ_mem j).2])
        have hsqv_le : (√V_min) ^ 3 ≤ (√(awgnDispersion N Γj)) ^ 3 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hdisp_ge) 3
        dsimp [be_err]
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hcub_le (by positivity))
          (by positivity) (mul_le_mul_of_nonneg_right hsqv_le hsqn_pos.le)
      have hreal_le : (awgnVectorKernel n N x).real (Prod.mk x ⁻¹' B_n) ≤
          cdf (gaussianReal 0 1) t + be_err := by rw [hev_x]; linarith
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]; exact ENNReal.ofReal_le_ofReal hreal_le
    rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal (add_nonneg (cdf_nonneg _ _) hbe_nn) ?_
    rw [Measure.compProd_apply hB_meas]
    calc ∫⁻ x, (awgnVectorKernel n N x) (Prod.mk x ⁻¹' B_n) ∂μj
        ≤ ∫⁻ _, ENNReal.ofReal (cdf (gaussianReal 0 1) t + be_err) ∂μj := lintegral_mono_ae hfiber
      _ = ENNReal.ofReal (cdf (gaussianReal 0 1) t + be_err) := by
          rw [lintegral_const, measure_univ, mul_one]
  calc (μj ⊗ₘ awgnVectorKernel n N).real E_n
      ≤ (μj ⊗ₘ awgnVectorKernel n N).real ((Prod.snd ⁻¹' S_typᶜ) ∪ B_n) := measureReal_mono hsub
    _ ≤ (μj ⊗ₘ awgnVectorKernel n N).real (Prod.snd ⁻¹' S_typᶜ) +
          (μj ⊗ₘ awgnVectorKernel n N).real B_n := measureReal_union_le _ _
    _ ≤ cdf (gaussianReal 0 1) t + rem n := by dsimp [rem, be_err] at htail_le hB_le ⊢; linarith

private lemma limsup_achMix_infoDensity_le {N Γ V : ℝ} (hN : 0 < N) (hΓ : 0 < Γ) (hV : 0 ≤ V)
    (r : ℝ) :
    ∃ (P : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n)))
      (q_pdf : ∀ n : ℕ, EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ᶠ n in atTop, IsMVCostInputDist n Γ V (P n)) ∧
      (∀ᶠ n in atTop, Measurable (q_pdf n)) ∧
      (∀ᶠ n in atTop, ∀ y, 0 < q_pdf n y) ∧
      (∀ᶠ n in atTop,
        awgnVectorKernel n N ∘ₘ P n = volume.withDensity (fun y ↦ ENNReal.ofReal (q_pdf n y))) ∧
      Filter.limsup (fun n : ℕ ↦ (P n ⊗ₘ awgnVectorKernel n N).real
        {p_xy | (1 / (n : ℝ)) * Real.log (awgnChannelPDF n N p_xy.1 p_xy.2 / q_pdf n p_xy.2) ≤
          awgnCapacityCost N Γ + r / √(n : ℝ)}) atTop ≤
        KFun (r / √(awgnDispersion N Γ))
          (awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ) := by
  have hVΓ_pos : 0 < awgnDispersion N Γ := awgnDispersion_pos hN hΓ
  have hV_eff : 0 ≤ awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ := by positivity
  obtain ⟨p, pts, hp₀, hp₁, hmean, hvar, hmin⟩ :=
    exists_threePoint_minimizer_KFun (r / √(awgnDispersion N Γ)) hV_eff
  let P : ∀ n : ℕ, Measure (EuclideanSpace ℝ (Fin n)) := achMix N Γ r p pts
  let q_pdf : ∀ n : ℕ, EuclideanSpace ℝ (Fin n) → ℝ := achQMix N Γ r p pts
  have hP_ev := achMix_isMVCostInputDist (r := r) hN hΓ hp₀ hp₁ hmean hvar
  have hQ_ev := achQMix_props N Γ r hN p pts hp₀ hp₁
  obtain ⟨κ, rem, hrem_lim, hcomp_ev⟩ :=
    tendsto_sphere_component_upper_bound (r := r) hN hΓ hp₀ hp₁
  let g : ℕ → ℝ := fun n ↦ ∑ j : Fin 3, p j *
    (cdf (gaussianReal 0 1)
      (((n : ℝ) * (awgnCapacityCost N Γ - awgnCapacityCost N (achGamma N Γ r pts n j)) +
        r * √(n : ℝ) + κ * Real.log (n : ℝ)) /
        (√(awgnDispersion N (achGamma N Γ r pts n j)) * √(n : ℝ))) + rem n)
  have hcdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  have hg_lim : Tendsto g atTop (𝓝 (KFun (r / √(awgnDispersion N Γ))
      (awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ))) := by
    rw [← hmin]
    have hterm : ∀ j : Fin 3, Tendsto (fun n : ℕ ↦ p j *
        (cdf (gaussianReal 0 1)
          (((n : ℝ) * (awgnCapacityCost N Γ - awgnCapacityCost N (achGamma N Γ r pts n j)) +
            r * √(n : ℝ) + κ * Real.log (n : ℝ)) /
            (√(awgnDispersion N (achGamma N Γ r pts n j)) * √(n : ℝ))) + rem n))
        atTop (𝓝 (p j * cdf (gaussianReal 0 1) (pts j))) := fun j ↦ by
      have harg := tendsto_berryEsseen_arg_sphere (r := r) (κ := κ) hN hΓ pts j
      simpa only [Function.comp_def, add_zero] using
        tendsto_const_nhds.mul ((hcdf_cont.continuousAt.tendsto.comp harg).add hrem_lim)
    rw [show g = fun n ↦ (p 0 * _ + p 1 * _) + p 2 * _ from by
      ext n; dsimp [g]; rw [Fin.sum_univ_three]]
    rw [Fin.sum_univ_three]
    simpa only [add_assoc] using ((hterm 0).add (hterm 1)).add (hterm 2)
  let u : ℕ → ℝ := fun n ↦ (P n ⊗ₘ awgnVectorKernel n N).real
    {p_xy | (1 / (n : ℝ)) * Real.log (awgnChannelPDF n N p_xy.1 p_xy.2 / q_pdf n p_xy.2) ≤
      awgnCapacityCost N Γ + r / √(n : ℝ)}
  have hu_le_g : u ≤ᶠ[atTop] g := by
    filter_upwards [hQ_ev, hcomp_ev] with n ⟨hqm, _, _⟩ hcomp
    let E_n : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
      {p_xy | (1 / (n : ℝ)) * Real.log (awgnChannelPDF n N p_xy.1 p_xy.2 / q_pdf n p_xy.2) ≤
        awgnCapacityCost N Γ + r / √(n : ℝ)}
    have hE_meas : MeasurableSet E_n := by
      refine measurableSet_le (measurable_const.mul ?_) measurable_const
      exact ((measurable_awgnChannelPDF n N).div (hqm.comp measurable_snd)).log
    rw [show u n = (P n ⊗ₘ awgnVectorKernel n N).real E_n from rfl,
      achMix_compProd_real_eq N Γ r hp₀ pts n hE_meas]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcomp j) (hp₀ j)
  have hu_cobdd : IsCoboundedUnder (· ≤ ·) atTop u :=
    IsBoundedUnder.isCoboundedUnder_le
      ⟨0, eventually_map.2 (Eventually.of_forall fun _ ↦ measureReal_nonneg)⟩
  have hlimsup_le : Filter.limsup u atTop ≤
      KFun (r / √(awgnDispersion N Γ))
        (awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ) :=
    (limsup_le_limsup hu_le_g hu_cobdd hg_lim.isBoundedUnder_le).trans_eq hg_lim.limsup_eq
  exact ⟨P, q_pdf, hP_ev, hQ_ev.mono fun _ h ↦ h.1, hQ_ev.mono fun _ h ↦ h.2.1,
    hQ_ev.mono fun _ h ↦ h.2.2, hlimsup_le⟩

/-- **Achievability theorem (second-order coding rate form)**: for `ε ∈ (0, 1)`, noise variance
`0 < N`, and mean-variance cost constraint `(Γ, V)` with `0 < Γ` and `0 ≤ V`, the `liminf` of
normalized maximum achievable rates is at least the unique second-order coding rate `r*` solving
`KFun (r* / √V(Γ)) (C'(Γ)^2 V / V(Γ)) = ε`. -/
theorem achievability_rate_liminf_ge {ε N Γ V : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hN : 0 < N) (hΓ : 0 < Γ) (hV : 0 ≤ V) :
    sSup { r : ℝ | KFun (r / √(awgnDispersion N Γ))
        (awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ) ≤ ε } ≤
      Filter.liminf (fun n : ℕ ↦
        (Real.log (maxCodeSize n ε Γ V N : ℝ) - (n : ℝ) * awgnCapacityCost N Γ) / √(n : ℝ))
        Filter.atTop := by
  have hVΓ_pos : 0 < awgnDispersion N Γ := awgnDispersion_pos hN hΓ
  have hsqV_pos : 0 < √(awgnDispersion N Γ) := Real.sqrt_pos.mpr hVΓ_pos
  let V_eff : ℝ := awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ
  have hV_eff : 0 ≤ V_eff := by dsimp [V_eff]; positivity
  obtain ⟨uStar, huStar_eq, _⟩ := existsUnique_KFun_eq hV_eff hε
  let rStar : ℝ := uStar * √(awgnDispersion N Γ)
  have hset_eq : { r : ℝ | KFun (r / √(awgnDispersion N Γ)) V_eff ≤ ε } = Iic rStar := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    rw [← huStar_eq, (strictMono_KFun_left hV_eff).le_iff_le, div_le_iff₀ hsqV_pos]
  rw [show { r : ℝ | KFun (r / √(awgnDispersion N Γ))
        (awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ) ≤ ε } = Iic rStar from hset_eq,
    csSup_Iic]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hr_lt : rStar - δ < rStar := by linarith
  have hK_lt : KFun ((rStar - δ) / √(awgnDispersion N Γ)) V_eff < ε := by
    rw [← huStar_eq]
    exact strictMono_KFun_left hV_eff ((div_lt_iff₀ hsqV_pos).mpr hr_lt)
  obtain ⟨P, q_pdf, hP_ev, hq_meas, hq_pos, hq_comp, hlim_le⟩ :=
    limsup_achMix_infoDensity_le hN hΓ hV (rStar - δ)
  have hle := aaron_socr_of_limsup_lt hN hΓ hV hε hP_ev hq_meas hq_pos hq_comp
    (hlim_le.trans_lt hK_lt)
  linarith

/-- **Achievability theorem (average error probability form)**: for noise variance `0 < N`,
mean-variance cost constraint `(Γ, V)` with `0 < Γ` and `0 ≤ V`, and any second-order coding rate
`r : ℝ`, the `limsup` of minimum average error probabilities at rate `C(Γ) + r / √n` is at most
`KFun (r / √V(Γ)) (C'(Γ)^2 V / V(Γ))`. -/
theorem achievability_errorProb_limsup_le {N Γ V : ℝ} (hN : 0 < N) (hΓ : 0 < Γ) (hV : 0 ≤ V)
    (r : ℝ) :
    Filter.limsup (fun n : ℕ ↦
        infAvgErrorProb n (awgnCapacityCost N Γ + r / √(n : ℝ)) Γ V N) Filter.atTop ≤
      KFun (r / √(awgnDispersion N Γ))
        (awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ) := by
  have hVΓ_pos : 0 < awgnDispersion N Γ := awgnDispersion_pos hN hΓ
  let V_eff : ℝ := awgnCapacityCostDeriv N Γ ^ 2 * V / awgnDispersion N Γ
  have hV_eff : 0 ≤ V_eff := by dsimp [V_eff]; positivity
  let e : ℕ → ℝ := fun n ↦ infAvgErrorProb n (awgnCapacityCost N Γ + r / √(n : ℝ)) Γ V N
  have he_cobdd : IsCoboundedUnder (· ≤ ·) atTop e :=
    IsBoundedUnder.isCoboundedUnder_le
      ⟨0, eventually_map.2 (Eventually.of_forall fun _ ↦ infAvgErrorProb_nonneg _ _ _ _ _)⟩
  have he_le_r' : ∀ r' : ℝ, r < r' →
      Filter.limsup e atTop ≤ KFun (r' / √(awgnDispersion N Γ)) V_eff := by
    intro r' hr'
    obtain ⟨P, q_pdf, hP_ev, hq_meas, hq_pos, hq_comp, hlim_le⟩ :=
      limsup_achMix_infoDensity_le hN hΓ hV r'
    let θ : ℕ → ℝ := fun n ↦ ((r' - r) / 2) / √(n : ℝ)
    let u : ℕ → ℝ := fun n ↦ (P n ⊗ₘ awgnVectorKernel n N).real
      {p_xy | (1 / (n : ℝ)) * Real.log (awgnChannelPDF n N p_xy.1 p_xy.2 / q_pdf n p_xy.2) ≤
        awgnCapacityCost N Γ + r' / √(n : ℝ)}
    let g : ℕ → ℝ := fun n ↦ Real.exp (-((n : ℝ) * θ n))
    have hu_bdd_ge : IsBoundedUnder (· ≥ ·) atTop u :=
      ⟨0, eventually_map.2 (Eventually.of_forall fun _ ↦ measureReal_nonneg)⟩
    have hu_bdd_le : IsBoundedUnder (· ≤ ·) atTop u := by
      refine ⟨1, eventually_map.2 ?_⟩
      filter_upwards [hP_ev] with n hPn
      have hPn_prob : IsProbabilityMeasure (P n) := hPn.1
      exact measureReal_le_one
    have hg_lim : Tendsto g atTop (𝓝 0) :=
      tendsto_exp_neg_mul_sqrt (by linarith : 0 < (r' - r) / 2)
    have he_le_ug : e ≤ᶠ[atTop] (u + g) := by
      filter_upwards [eventually_ge_atTop 1, hP_ev, hq_meas, hq_pos, hq_comp]
        with n hn hPn hqmn hqpn hqcn
      have hPn_prob : IsProbabilityMeasure (P n) := hPn.1
      have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      have hfein := aaron_feinstein_bound hn hN hPn (θ n)
        (awgnCapacityCost N Γ + r / √(n : ℝ)) hqmn hqpn hqcn
      have hrate_le : awgnCapacityCost N Γ + r / √(n : ℝ) + θ n ≤
          awgnCapacityCost N Γ + r' / √(n : ℝ) := by
        dsimp [θ]
        have hmid : (r + (r' - r) / 2) / √(n : ℝ) ≤ r' / √(n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hsqn_pos.le
        linarith [show awgnCapacityCost N Γ + r / √(n : ℝ) + (r' - r) / 2 / √(n : ℝ) =
          awgnCapacityCost N Γ + (r + (r' - r) / 2) / √(n : ℝ) by ring]
      have hmono : (P n ⊗ₘ awgnVectorKernel n N).real
          {p_xy | (1 / (n : ℝ)) * Real.log (awgnChannelPDF n N p_xy.1 p_xy.2 / q_pdf n p_xy.2) ≤
            awgnCapacityCost N Γ + r / √(n : ℝ) + θ n} ≤ u n :=
        measureReal_mono fun _ hp ↦ hp.trans hrate_le
      exact hfein.trans (add_le_add hmono (by dsimp [g]; rw [neg_mul]))
    calc Filter.limsup e atTop
        ≤ Filter.limsup (u + g) atTop :=
          limsup_le_limsup he_le_ug he_cobdd
            (isBoundedUnder_le_add hu_bdd_le hg_lim.isBoundedUnder_le)
      _ ≤ Filter.limsup u atTop + Filter.limsup g atTop :=
          limsup_add_le hu_bdd_ge hu_bdd_le hg_lim.isBoundedUnder_ge.isCoboundedUnder_le
            hg_lim.isBoundedUnder_le
      _ ≤ KFun (r' / √(awgnDispersion N Γ)) V_eff + 0 := by
          rw [hg_lim.limsup_eq]
          exact add_le_add hlim_le le_rfl
      _ = KFun (r' / √(awgnDispersion N Γ)) V_eff := add_zero _
  have hK_cont : Continuous (fun s : ℝ ↦ KFun (s / √(awgnDispersion N Γ)) V_eff) :=
    continuousOn_KFun.comp_continuous ((continuous_id.div_const _).prodMk continuous_const)
      fun _ ↦ ⟨trivial, hV_eff⟩
  have hr_seq : Tendsto (fun k : ℕ ↦ KFun ((r + 1 / ((k : ℝ) + 1)) / √(awgnDispersion N Γ)) V_eff)
      atTop (𝓝 (KFun (r / √(awgnDispersion N Γ)) V_eff)) := by
    have h1 : Tendsto (fun k : ℕ ↦ r + 1 / ((k : ℝ) + 1)) atTop (𝓝 r) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact hK_cont.continuousAt.tendsto.comp h1
  exact ge_of_tendsto hr_seq (Eventually.of_forall fun k ↦
    he_le_r' (r + 1 / ((k : ℝ) + 1)) (lt_add_of_pos_right r (by positivity)))

end AchievabilityTheorem

end Papers.arxiv_2501_10953
