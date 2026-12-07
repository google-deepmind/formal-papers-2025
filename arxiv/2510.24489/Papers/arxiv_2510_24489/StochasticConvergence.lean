module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqian Qin, Yuchao Tang, Jigen Peng,
   "Nonlinear forward-backward-half forward splitting with momentum for monotone inclusions",
   arXiv:2510.24489 (arXiv:2510.24489v2), https://arxiv.org/abs/2510.24489. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2510_24489.StochasticProductSpace

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Stochastic Variance-Reduced Descent and Weak Almost-Sure Convergence

Formalizes Section 4.1 of Qin, Tang, and Peng (`arXiv:2510.24489v2`, L690–915):

- **Repaired Lemma 4.1** (`stochLyapunov_condExp_succ_le`): supermartingale
  one-step conditional descent of `stochLyapunov` for `0 ≤ lam ≤ 1` and `k ≥ 1`, together with
  its strongly-monotone refinement (`stochLyapunov_condExp_succ_le_of_stronglyMonotone`).
- **Theorem 4.1** (`stochX_weak_ae_convergence`, L875–915): almost-sure
  summability of `‖y_k - x_k‖_S^2` and `‖y_k - ω_k‖_S^2`, simultaneous `P`-a.s. convergence of
  `‖x_k(ω) - z‖_S` for all `z ∈ Ω*`, and weak `P`-a.s. convergence of `{x_k}` to an `Ω*`-valued
  Borel-measurable random variable.
-/

public section

namespace Papers.arxiv_2510_24489

open Bornology Filter Finset MeasureTheory ProbabilityTheory Set Topology
open MonotoneOperator VariationalAnalysis
open scoped ENNReal InnerProductSpace NNReal

section StochasticConvergence

variable {Ω Ξ_idx H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ ℱ_half : Filtration ℕ mΩ} {S : H →L[ℝ] H} {A : H → Set H} {B C : H → H}
  {B_ξ : Ξ_idx → H → H} {M : ℕ → H → H} {LSeq : ℕ → ℝ} {θ β γ p : ℝ}
  {ξ : ℕ → Ω → Ξ_idx} {δ : ℕ → Ω → Bool}

/-! ### Helper Bounds and Repaired Lemma 4.1 -/

omit [CompleteSpace H] [IsProbabilityMeasure P] in
private lemma integrable_metricNorm_sq' (T : H →L[ℝ] H) {Y : Ω → H} (hY : MemLp Y 2 P) :
    Integrable (fun ω ↦ metricNorm T (Y ω) ^ 2) P := by
  have hnorm_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).mp hY
  have hsm : AEStronglyMeasurable (fun ω ↦ metricNorm T (Y ω) ^ 2) P :=
    ((continuous_pow 2).comp (continuous_metricNorm T)).comp_aestronglyMeasurable
      hY.aestronglyMeasurable
  refine (hnorm_sq.const_mul ‖T‖).mono' hsm (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), metricNorm_def]
  have hle_max : ⟪Y ω, T (Y ω)⟫_ℝ ≤ ‖T‖ * ‖Y ω‖ ^ 2 := by
    calc
      ⟪Y ω, T (Y ω)⟫_ℝ ≤ ‖Y ω‖ * ‖T (Y ω)‖ := real_inner_le_norm _ _
      _ ≤ ‖Y ω‖ * (‖T‖ * ‖Y ω‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
      _ = ‖T‖ * ‖Y ω‖ ^ 2 := by ring
  calc
    Real.sqrt ⟪Y ω, T (Y ω)⟫_ℝ ^ 2 ≤ max 0 ⟪Y ω, T (Y ω)⟫_ℝ := by
      rcases le_total 0 ⟪Y ω, T (Y ω)⟫_ℝ with h0 | h0
      · rw [Real.sq_sqrt h0, max_eq_right h0]
      · rw [Real.sqrt_eq_zero_of_nonpos h0, sq, mul_zero, max_eq_left h0]
    _ ≤ ‖T‖ * ‖Y ω‖ ^ 2 := max_le (mul_nonneg (norm_nonneg T) (sq_nonneg _)) hle_max

private theorem stochLyapunov_condExp_succ_step_core
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    {ρ₀ η₀ : ℝ} (hη₀ : 0 < η₀)
    (hB_str : ∀ x y : H, ρ₀ * metricNorm S (x - y) ^ 2 ≤ ⟪B x - B y, x - y⟫_ℝ)
    (lam : ℝ) (x₀ w₀ u₀ : H) {xStar : H} (hxStar : xStar ∈ zeroSet (threeOpSum A B C))
    {k : ℕ} (hk : 1 ≤ k) :
    P[fun ω ↦ 2 * γ * ρ₀ * metricNorm S
          (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - xStar) ^ 2 +
        stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ (k + 1) xStar ω | ℱ k] ≤ᵐ[P]
      fun ω ↦ stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ k xStar ω -
        (lam - LSeq (k - 1)) *
          metricNorm S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
            stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2 -
        (1 - lam - γ ^ 2 * θ ^ 2 - γ * β / 2 - γ * LSeq k * θ / η₀) *
          metricNorm S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
            stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2 +
        (γ * LSeq k * θ * η₀ + LSeq k) *
          metricNorm S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
            stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2 := by
  have hS := hAssump.mem_P
  have hγ := hAssump.γ_pos
  have hθ := hAssump.θ_pos
  have hp := hAssump.p_pos
  set xk := stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k
  set wk := stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k
  set uk := stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k
  set xBark := stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k
  set yk := stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k
  set xk1 := stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1)
  set wk1 := stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1)
  set uk1 := stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1)
  have hx_m := stronglyAdapted_stochX hAssump lam x₀ w₀ u₀ k
  have hw_m := stronglyAdapted_stochW hAssump lam x₀ w₀ u₀ k
  have hu_m := stronglyAdapted_stochU hAssump lam x₀ w₀ u₀ k
  have hxBar_m := stronglyAdapted_stochXBar hAssump lam x₀ w₀ u₀ k
  have hy_m := stronglyAdapted_stochY hAssump lam x₀ w₀ u₀ k
  have hx_L2 := memLp_stochX hAssump lam x₀ w₀ u₀ k
  have hw_L2 := memLp_stochW hAssump lam x₀ w₀ u₀ k
  have hu_L2 := memLp_stochU hAssump lam x₀ w₀ u₀ k
  have hxBar_L2 := memLp_stochXBar hAssump lam x₀ w₀ u₀ k
  have hy_L2 := memLp_stochY hAssump lam x₀ w₀ u₀ k
  have hxk1_L2 := memLp_stochX hAssump lam x₀ w₀ u₀ (k + 1)
  have huk1_L2 := memLp_stochU hAssump lam x₀ w₀ u₀ (k + 1)
  have hBy_L2 := hAssump.oracle_memLp k hy_m hy_L2
  have hBw_L2 := hAssump.oracle_memLp k hw_m hw_L2
  obtain ⟨_, hK_B⟩ := hAssump.lipschitz_B.exists_lipschitzWith hS
  have hBwk_L2 : MemLp (fun ω ↦ B (wk ω)) 2 P := by
    have h0 : MemLp (fun _ : Ω ↦ B 0) 2 P := memLp_const (B 0)
    have hsub : LipschitzWith _ (fun z ↦ B z - B 0) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hK_B.norm_sub_le a b
    have heq : (fun ω ↦ B (wk ω) - B 0) + (fun _ : Ω ↦ B 0) = fun ω ↦ B (wk ω) := by
      ext ω; exact sub_add_cancel _ _
    exact heq ▸ (hsub.comp_memLp (sub_self _) hw_L2).add h0
  -- Pathwise deterministic + stochastic step inequalities (eqs. (22)-(27), (824)):
  have hpath : ∀ ω : Ω,
      2 * γ * ⟪B (wk ω) - B xStar + B_ξ (ξ k ω) (yk ω) - B_ξ (ξ k ω) (wk ω),
          yk ω - xStar⟫_ℝ +
        metricNorm S (xk1 ω - xStar) ^ 2 +
        2 * ⟪uk1 ω, xk1 ω - xStar⟫_ℝ ≤
      lam * metricNorm S (xk ω - xStar) ^ 2 +
        (1 - lam) * metricNorm S (wk ω - xStar) ^ 2 +
        2 * ⟪uk ω, xk ω - xStar⟫_ℝ +
        LSeq (k - 1) * metricNorm S
          (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω -
            stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω) ^ 2 +
        metricNorm S (xk1 ω - yk ω) ^ 2 -
        (lam - LSeq (k - 1)) * metricNorm S (yk ω - xk ω) ^ 2 -
        (1 - lam - γ * β / 2) * metricNorm S (yk ω - wk ω) ^ 2 +
        γ * LSeq k * θ * η₀ * metricNorm S (yk ω - xBark ω) ^ 2 +
        (γ * LSeq k / (θ * η₀)) * metricNorm (metricInv S)
          (B_ξ (ξ k ω) (yk ω) - B_ξ (ξ k ω) (wk ω)) ^ 2 := fun ω ↦ by
    have hy_mem := stochY_inclusion hAssump lam x₀ w₀ u₀ k ω
    have hA_in : 0 ≤ ⟪(M k (xBark ω) - M k (yk ω) - (B (wk ω) + C (wk ω)) + γ⁻¹ • uk ω) -
        (-(B xStar + C xStar)), yk ω - xStar⟫_ℝ := by
      simpa [real_inner_comm] using
        hAssump.maximalMonotone_A.isSetMonotone hy_mem (mem_zeroSet_threeOpSum_iff.mp hxStar)
    have hvec_id : γ • ((M k (xBark ω) - M k (yk ω) - (B (wk ω) + C (wk ω)) + γ⁻¹ • uk ω) -
          (-(B xStar + C xStar))) =
        (S (xBark ω) - S (yk ω)) + (uk ω - uk1 ω) - γ • (B (wk ω) - B xStar) -
          γ • (C (wk ω) - C xStar) := by
      have huk1 : uk1 ω = (γ • M k (yk ω) - S (yk ω)) - (γ • M k (xBark ω) - S (xBark ω)) :=
        stochU_succ S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω
      rw [huk1]
      simp only [smul_sub, smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]
      abel
    have heq23 : 0 ≤ 2 * ⟪S (xBark ω) - S (yk ω), yk ω - xStar⟫_ℝ +
        2 * ⟪uk ω - uk1 ω, yk ω - xStar⟫_ℝ -
        2 * γ * ⟪B (wk ω) - B xStar, yk ω - xStar⟫_ℝ -
        2 * γ * ⟪C (wk ω) - C xStar, yk ω - xStar⟫_ℝ := by
      have hmul := mul_le_mul_of_nonneg_left hA_in (by positivity : 0 ≤ 2 * γ)
      have hrhs : 2 * γ * ⟪(M k (xBark ω) - M k (yk ω) - (B (wk ω) + C (wk ω)) + γ⁻¹ • uk ω) -
          (-(B xStar + C xStar)), yk ω - xStar⟫_ℝ =
          2 * ⟪γ • ((M k (xBark ω) - M k (yk ω) - (B (wk ω) + C (wk ω)) + γ⁻¹ • uk ω) -
            (-(B xStar + C xStar))), yk ω - xStar⟫_ℝ := by
        rw [real_inner_smul_left]; ring
      rw [hrhs, hvec_id, inner_sub_left, inner_sub_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left] at hmul
      linarith
    -- eq (24): 2⟪S(xBark - yk), yk - x*⟫
    have heq24 : 2 * ⟪S (xBark ω) - S (yk ω), yk ω - xStar⟫_ℝ =
        metricNorm S (xk1 ω - yk ω) ^ 2 - metricNorm S (xk1 ω - xStar) ^ 2 +
          lam * metricNorm S (xk ω - xStar) ^ 2 - lam * metricNorm S (yk ω - xk ω) ^ 2 +
          (1 - lam) * metricNorm S (wk ω - xStar) ^ 2 - (1 - lam) * metricNorm S (yk ω - wk ω) ^ 2 +
          2 * γ * ⟪B_ξ (ξ k ω) (wk ω) - B_ξ (ξ k ω) (yk ω), yk ω - xStar⟫_ℝ := by
      have hBx_diff : xBark ω - xk1 ω =
          (xBark ω - yk ω) + γ • metricInv S (B_ξ (ξ k ω) (yk ω) - B_ξ (ξ k ω) (wk ω)) := by
        have hxk1 : xk1 ω = yk ω - γ • metricInv S (B_ξ (ξ k ω) (yk ω)) +
            γ • metricInv S (B_ξ (ξ k ω) (wk ω)) :=
          stochX_succ S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω
        rw [hxk1, map_sub, smul_sub]
        abel
      have hS_split : S (xBark ω) - S (yk ω) =
          S (xBark ω - xk1 ω) + γ • (B_ξ (ξ k ω) (wk ω) - B_ξ (ξ k ω) (yk ω)) := by
        have hstep : S (xBark ω - yk ω) =
            S (xBark ω - xk1 ω) - γ • (B_ξ (ξ k ω) (yk ω) - B_ξ (ξ k ω) (wk ω)) := by
          have h1 := congrArg S hBx_diff
          rw [map_add, map_smul, apply_metricInv_self hS] at h1
          exact eq_sub_of_add_eq h1.symm
        rw [← map_sub, hstep, smul_sub, smul_sub]
        abel
      have hpol1 : 2 * ⟪S (xk1 ω - yk ω), xStar - yk ω⟫_ℝ =
          metricNorm S (xk1 ω - yk ω) ^ 2 + metricNorm S (yk ω - xStar) ^ 2 -
            metricNorm S (xk1 ω - xStar) ^ 2 := by
        have hpol := hS.metricNorm_sub_sq (xk1 ω - yk ω) (xStar - yk ω)
        have hsub : (xk1 ω - yk ω) - (xStar - yk ω) = xk1 ω - xStar := by abel
        rw [hsub, metricNorm_sub_comm S xStar (yk ω)] at hpol
        rw [hS.inner_symm]
        linarith
      have hpol_x : 2 * ⟪S (yk ω - xk ω), xStar - yk ω⟫_ℝ =
          metricNorm S (xk ω - xStar) ^ 2 - metricNorm S (yk ω - xk ω) ^ 2 -
            metricNorm S (yk ω - xStar) ^ 2 := by
        have hpol := hS.two_mul_metricInner_sub (xk ω) (yk ω) xStar
        rw [metricInner_def, metricNorm_sub_comm S (xk ω) (yk ω)] at hpol
        have hneg : S (yk ω - xk ω) = -S (xk ω - yk ω) := by rw [← map_neg]; congr 1; abel
        have hneg2 : xStar - yk ω = -(yk ω - xStar) := by abel
        rw [hneg, hneg2, inner_neg_left, inner_neg_right, neg_neg]
        linarith
      have hpol_w : 2 * ⟪S (yk ω - wk ω), xStar - yk ω⟫_ℝ =
          metricNorm S (wk ω - xStar) ^ 2 - metricNorm S (yk ω - wk ω) ^ 2 -
            metricNorm S (yk ω - xStar) ^ 2 := by
        have hpol := hS.two_mul_metricInner_sub (wk ω) (yk ω) xStar
        rw [metricInner_def, metricNorm_sub_comm S (wk ω) (yk ω)] at hpol
        have hneg : S (yk ω - wk ω) = -S (wk ω - yk ω) := by rw [← map_neg]; congr 1; abel
        have hneg2 : xStar - yk ω = -(yk ω - xStar) := by abel
        rw [hneg, hneg2, inner_neg_left, inner_neg_right, neg_neg]
        linarith
      have hmid : 2 * ⟪S (xBark ω - xk1 ω), xStar - yk ω⟫_ℝ =
          -(2 * ⟪S (xk1 ω - yk ω), xStar - yk ω⟫_ℝ +
            lam * (2 * ⟪S (yk ω - xk ω), xStar - yk ω⟫_ℝ) +
            (1 - lam) * (2 * ⟪S (yk ω - wk ω), xStar - yk ω⟫_ℝ)) := by
        have hx1 : xBark ω - xk1 ω =
            -(xk1 ω - yk ω) - lam • (yk ω - xk ω) - (1 - lam) • (yk ω - wk ω) := by
          have hxB : xBark ω = lam • xk ω + (1 - lam) • wk ω :=
            stochXBar_def S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω
          rw [hxB]
          simp only [smul_sub, sub_smul, one_smul]
          abel
        rw [hx1, map_sub, map_sub, map_neg, map_smul, map_smul, inner_sub_left, inner_sub_left,
          inner_neg_left, real_inner_smul_left, real_inner_smul_left]
        ring
      have hfull : 2 * ⟪S (xBark ω) - S (yk ω), yk ω - xStar⟫_ℝ =
          -2 * ⟪S (xBark ω - xk1 ω), xStar - yk ω⟫_ℝ +
            2 * γ * ⟪B_ξ (ξ k ω) (wk ω) - B_ξ (ξ k ω) (yk ω), yk ω - xStar⟫_ℝ := by
        have hxy : yk ω - xStar = -(xStar - yk ω) := by abel
        have hSx : S (xBark ω) - S (yk ω) = S (xBark ω - xk1 ω) +
            γ • (B_ξ (ξ k ω) (wk ω) - B_ξ (ξ k ω) (yk ω)) := hS_split
        rw [hSx, inner_add_left, real_inner_smul_left]
        have hneg : ⟪S (xBark ω - xk1 ω), yk ω - xStar⟫_ℝ =
            -⟪S (xBark ω - xk1 ω), xStar - yk ω⟫_ℝ := by
          rw [hxy, inner_neg_right]
        rw [hneg]
        ring
      rw [hfull]
      have hneg_mid : -2 * ⟪S (xBark ω - xk1 ω), xStar - yk ω⟫_ℝ =
          -(2 * ⟪S (xBark ω - xk1 ω), xStar - yk ω⟫_ℝ) := by ring
      rw [hneg_mid, hmid, hpol1, hpol_x, hpol_w]
      ring
    -- Repaired eq (25) + Young (824)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk
    have hu_prev : metricNorm (metricInv S) (uk ω) ≤
        LSeq (k - 1) * metricNorm S
          (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω -
            stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω) := by
      have hkm : k - 1 = m := by omega
      have huk_eq : uk ω = stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (m + 1) ω := by
        dsimp only [uk]; rw [← hm]
      rw [huk_eq, hkm, stochU_succ]
      exact (hAssump.lipschitz_kernel m).bound _ _
    have hu_curr : metricNorm (metricInv S) (uk1 ω) ≤
        LSeq k * metricNorm S (yk ω - xBark ω) := by
      have huk1 : uk1 ω = (γ • M k (yk ω) - S (yk ω)) - (γ • M k (xBark ω) - S (xBark ω)) :=
        stochU_succ S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω
      rw [huk1]
      exact (hAssump.lipschitz_kernel k).bound _ _
    have heq25 : 2 * ⟪uk ω - uk1 ω, yk ω - xStar⟫_ℝ ≤
        2 * ⟪uk ω, xk ω - xStar⟫_ℝ - 2 * ⟪uk1 ω, xk1 ω - xStar⟫_ℝ +
          LSeq (k - 1) * metricNorm S
            (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω -
              stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω) ^ 2 +
          LSeq (k - 1) * metricNorm S (yk ω - xk ω) ^ 2 +
          γ * LSeq k * θ * η₀ * metricNorm S (yk ω - xBark ω) ^ 2 +
          (γ * LSeq k / (θ * η₀)) * metricNorm (metricInv S)
            (B_ξ (ξ k ω) (yk ω) - B_ξ (ξ k ω) (wk ω)) ^ 2 := by
      have hsplit_u : ⟪uk ω - uk1 ω, yk ω - xStar⟫_ℝ =
          ⟪uk ω, xk ω - xStar⟫_ℝ + ⟪uk ω, yk ω - xk ω⟫_ℝ -
            ⟪uk1 ω, xk1 ω - xStar⟫_ℝ -
            γ * ⟪uk1 ω, metricInv S (B_ξ (ξ k ω) (yk ω) - B_ξ (ξ k ω) (wk ω))⟫_ℝ := by
        have hy1 : yk ω - xStar = (xk ω - xStar) + (yk ω - xk ω) := by abel
        have hy2 : yk ω - xStar =
            (xk1 ω - xStar) + γ • metricInv S (B_ξ (ξ k ω) (yk ω) - B_ξ (ξ k ω) (wk ω)) := by
          have hxk1 : xk1 ω = yk ω - γ • metricInv S (B_ξ (ξ k ω) (yk ω)) +
              γ • metricInv S (B_ξ (ξ k ω) (wk ω)) :=
            stochX_succ S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω
          rw [hxk1, map_sub, smul_sub]
          abel
        rw [inner_sub_left]
        conv_lhs => enter [1]; rw [hy1, inner_add_right]
        conv_lhs => enter [2]; rw [hy2, inner_add_right, real_inner_smul_right]
        ring
      have hterm1 : 2 * ⟪uk ω, yk ω - xk ω⟫_ℝ ≤
          LSeq (k - 1) * metricNorm S
            (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω -
              stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω) ^ 2 +
            LSeq (k - 1) * metricNorm S (yk ω - xk ω) ^ 2 := by
        have habs := abs_inner_le_metricNorm_metricInv_mul_metricNorm hS (uk ω) (yk ω - xk ω)
        have hmul := mul_le_mul_of_nonneg_right hu_prev (metricNorm_nonneg S (yk ω - xk ω))
        have hsq := mul_nonneg (hAssump.L_nonneg (k - 1))
          (sq_nonneg (metricNorm S
            (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω -
              stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω) -
            metricNorm S (yk ω - xk ω)))
        linarith [abs_le.mp habs]
      have hterm2 : -2 * γ * ⟪uk1 ω,
            metricInv S (B_ξ (ξ k ω) (yk ω) - B_ξ (ξ k ω) (wk ω))⟫_ℝ ≤
          γ * LSeq k * θ * η₀ * metricNorm S (yk ω - xBark ω) ^ 2 +
            (γ * LSeq k / (θ * η₀)) * metricNorm (metricInv S)
              (B_ξ (ξ k ω) (yk ω) - B_ξ (ξ k ω) (wk ω)) ^ 2 := by
        have habs := abs_inner_le_metricNorm_metricInv_mul_metricNorm hS (uk1 ω)
          (metricInv S (B_ξ (ξ k ω) (yk ω) - B_ξ (ξ k ω) (wk ω)))
        rw [metricNorm_apply_metricInv hS] at habs
        set a := metricNorm S (yk ω - xBark ω)
        set b := metricNorm (metricInv S) (B_ξ (ξ k ω) (yk ω) - B_ξ (ξ k ω) (wk ω))
        have hprod := mul_le_mul_of_nonneg_right hu_curr
          (metricNorm_nonneg (metricInv S) (B_ξ (ξ k ω) (yk ω) - B_ξ (ξ k ω) (wk ω)))
        have hsq : 0 ≤ γ * LSeq k * θ * η₀ * (a - b / (θ * η₀)) ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hγ.le (hAssump.L_nonneg k)) hθ.le)
            hη₀.le) (sq_nonneg _)
        have hid : γ * LSeq k * θ * η₀ * (a - b / (θ * η₀)) ^ 2 =
            γ * LSeq k * θ * η₀ * a ^ 2 - 2 * γ * (LSeq k * a * b) +
              (γ * LSeq k / (θ * η₀)) * b ^ 2 := by
          field_simp [hθ.ne', hη₀.ne']; ring
        have hmul_in : -2 * γ * ⟪uk1 ω,
            metricInv S (B_ξ (ξ k ω) (yk ω) - B_ξ (ξ k ω) (wk ω))⟫_ℝ ≤
            2 * γ * (LSeq k * a * b) := by
          have h1 : -⟪uk1 ω, metricInv S (B_ξ (ξ k ω) (yk ω) - B_ξ (ξ k ω) (wk ω))⟫_ℝ ≤
              LSeq k * a * b := (neg_le_abs _).trans (habs.trans hprod)
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * γ)
          linarith
        dsimp only [a, b] at hsq hid hmul_in ⊢
        linarith
      linarith
    -- eq (26): cocoercivity
    have heq26 : -2 * γ * ⟪C (wk ω) - C xStar, yk ω - xStar⟫_ℝ ≤
        (γ * β / 2) * metricNorm S (yk ω - wk ω) ^ 2 := by
      have hco := cocoercive_three_point_ineq hS hAssump.cocoercive_C (wk ω) xStar (yk ω)
      have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hco) (by positivity : 0 ≤ 2 * γ)
      linarith
    have hB_rew : 2 * γ * ⟪B (wk ω) - B xStar + B_ξ (ξ k ω) (yk ω) - B_ξ (ξ k ω) (wk ω),
          yk ω - xStar⟫_ℝ =
        2 * γ * ⟪B (wk ω) - B xStar, yk ω - xStar⟫_ℝ -
          2 * γ * ⟪B_ξ (ξ k ω) (wk ω) - B_ξ (ξ k ω) (yk ω), yk ω - xStar⟫_ℝ := by
      have hvec : B (wk ω) - B xStar + B_ξ (ξ k ω) (yk ω) - B_ξ (ξ k ω) (wk ω) =
          (B (wk ω) - B xStar) - (B_ξ (ξ k ω) (wk ω) - B_ξ (ξ k ω) (yk ω)) := by abel
      rw [hvec, inner_sub_left]
      ring
    linarith
  -- Integrability of LHS and RHS of `hpath`
  have hint_unb : Integrable (fun ω ↦ 2 * γ *
      ⟪B (wk ω) - B xStar + B_ξ (ξ k ω) (yk ω) - B_ξ (ξ k ω) (wk ω), yk ω - xStar⟫_ℝ) P := by
    have hL2_l : MemLp (fun ω ↦ B (wk ω) - B xStar +
        B_ξ (ξ k ω) (yk ω) - B_ξ (ξ k ω) (wk ω)) 2 P :=
      ((hBwk_L2.sub (memLp_const (B xStar))).add hBy_L2).sub hBw_L2
    exact (hL2_l.integrable_inner (hy_L2.sub (memLp_const xStar))).const_mul (2 * γ)
  have hint_xk1 : Integrable (fun ω ↦ metricNorm S (xk1 ω - xStar) ^ 2) P :=
    integrable_metricNorm_sq' S (hxk1_L2.sub (memLp_const xStar))
  have hint_uk1 : Integrable (fun ω ↦ 2 * ⟪uk1 ω, xk1 ω - xStar⟫_ℝ) P :=
    (huk1_L2.integrable_inner (hxk1_L2.sub (memLp_const xStar))).const_mul 2
  have hint_lhs : Integrable (fun ω ↦ 2 * γ *
      ⟪B (wk ω) - B xStar + B_ξ (ξ k ω) (yk ω) - B_ξ (ξ k ω) (wk ω), yk ω - xStar⟫_ℝ +
        metricNorm S (xk1 ω - xStar) ^ 2 + 2 * ⟪uk1 ω, xk1 ω - xStar⟫_ℝ) P :=
    (hint_unb.add hint_xk1).add hint_uk1
  have hint_xk : Integrable (fun ω ↦ metricNorm S (xk ω - xStar) ^ 2) P :=
    integrable_metricNorm_sq' S (hx_L2.sub (memLp_const xStar))
  have hint_wk : Integrable (fun ω ↦ metricNorm S (wk ω - xStar) ^ 2) P :=
    integrable_metricNorm_sq' S (hw_L2.sub (memLp_const xStar))
  have hint_uk : Integrable (fun ω ↦ 2 * ⟪uk ω, xk ω - xStar⟫_ℝ) P :=
    (hu_L2.integrable_inner (hx_L2.sub (memLp_const xStar))).const_mul 2
  have hint_prev : Integrable (fun ω ↦ metricNorm S
      (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω -
        stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω) ^ 2) P :=
    integrable_metricNorm_sq' S
      ((memLp_stochY hAssump lam x₀ w₀ u₀ (k - 1)).sub
        (memLp_stochXBar hAssump lam x₀ w₀ u₀ (k - 1)))
  have hint_xk1_yk : Integrable (fun ω ↦ metricNorm S (xk1 ω - yk ω) ^ 2) P :=
    integrable_metricNorm_sq' S (hxk1_L2.sub hy_L2)
  have hint_yk_xk : Integrable (fun ω ↦ metricNorm S (yk ω - xk ω) ^ 2) P :=
    integrable_metricNorm_sq' S (hy_L2.sub hx_L2)
  have hint_yk_wk : Integrable (fun ω ↦ metricNorm S (yk ω - wk ω) ^ 2) P :=
    integrable_metricNorm_sq' S (hy_L2.sub hw_L2)
  have hint_yk_xBar : Integrable (fun ω ↦ metricNorm S (yk ω - xBark ω) ^ 2) P :=
    integrable_metricNorm_sq' S (hy_L2.sub hxBar_L2)
  have hint_Bξ_diff : Integrable (fun ω ↦ metricNorm (metricInv S)
      (B_ξ (ξ k ω) (yk ω) - B_ξ (ξ k ω) (wk ω)) ^ 2) P :=
    integrable_metricNorm_sq' (metricInv S) (hBy_L2.sub hBw_L2)
  have hint_rhs : Integrable (fun ω ↦
      lam * metricNorm S (xk ω - xStar) ^ 2 +
        (1 - lam) * metricNorm S (wk ω - xStar) ^ 2 +
        2 * ⟪uk ω, xk ω - xStar⟫_ℝ +
        LSeq (k - 1) * metricNorm S
          (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω -
            stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω) ^ 2 +
        metricNorm S (xk1 ω - yk ω) ^ 2 -
        (lam - LSeq (k - 1)) * metricNorm S (yk ω - xk ω) ^ 2 -
        (1 - lam - γ * β / 2) * metricNorm S (yk ω - wk ω) ^ 2 +
        γ * LSeq k * θ * η₀ * metricNorm S (yk ω - xBark ω) ^ 2 +
        (γ * LSeq k / (θ * η₀)) * metricNorm (metricInv S)
          (B_ξ (ξ k ω) (yk ω) - B_ξ (ξ k ω) (wk ω)) ^ 2) P :=
    ((((((((hint_xk.const_mul lam).add (hint_wk.const_mul (1 - lam))).add hint_uk).add
      (hint_prev.const_mul (LSeq (k - 1)))).add hint_xk1_yk).sub
      (hint_yk_xk.const_mul (lam - LSeq (k - 1)))).sub
      (hint_yk_wk.const_mul (1 - lam - γ * β / 2))).add
      (hint_yk_xBar.const_mul (γ * LSeq k * θ * η₀))).add
      (hint_Bξ_diff.const_mul (γ * LSeq k / (θ * η₀)))
  -- Apply conditional expectation monotonicity + linearity
  have hcond_mono := condExp_mono hint_lhs hint_rhs (ae_of_all P hpath) (m := ℱ k)
  -- Linearity on LHS and RHS
  have hlhs_add1 := condExp_add (hint_unb.add hint_xk1) hint_uk1 (ℱ k) (μ := P)
  have hlhs_add0 := condExp_add hint_unb hint_xk1 (ℱ k) (μ := P)
  have hsm_unb : P[fun ω ↦ 2 * γ *
      ⟪B (wk ω) - B xStar + B_ξ (ξ k ω) (yk ω) - B_ξ (ξ k ω) (wk ω), yk ω - xStar⟫_ℝ | ℱ k] =ᵐ[P]
      fun ω ↦ 2 * γ * ⟪B (yk ω) - B xStar, yk ω - xStar⟫_ℝ := by
    have hsm := condExp_smul (2 * γ)
      (fun ω ↦ ⟪B (wk ω) - B xStar + B_ξ (ξ k ω) (yk ω) - B_ξ (ξ k ω) (wk ω), yk ω - xStar⟫_ℝ)
      (ℱ k) (μ := P)
    have hunb := condExp_stoch_unbiased_pairing hAssump lam x₀ w₀ u₀ xStar k
    filter_upwards [hsm, hunb] with ω hs hu
    change P[(2 * γ) • fun ω' ↦
        ⟪B (wk ω') - B xStar + B_ξ (ξ k ω') (yk ω') - B_ξ (ξ k ω') (wk ω'),
          yk ω' - xStar⟫_ℝ | ℱ k] ω = _
    rw [hs]
    dsimp only [Pi.smul_apply, smul_eq_mul]
    rw [hu]
  -- ℱ_k-measurability of the deterministic RHS pieces
  have hm_xk : StronglyMeasurable[ℱ k] (fun ω ↦ lam * metricNorm S (xk ω - xStar) ^ 2) :=
    (((continuous_pow 2).comp (continuous_metricNorm S)).comp_stronglyMeasurable
      (hx_m.sub stronglyMeasurable_const)).const_mul lam
  have hm_wk : StronglyMeasurable[ℱ k] (fun ω ↦ (1 - lam) * metricNorm S (wk ω - xStar) ^ 2) :=
    (((continuous_pow 2).comp (continuous_metricNorm S)).comp_stronglyMeasurable
      (hw_m.sub stronglyMeasurable_const)).const_mul (1 - lam)
  have hm_uk : StronglyMeasurable[ℱ k] (fun ω ↦ 2 * ⟪uk ω, xk ω - xStar⟫_ℝ) :=
    (@StronglyMeasurable.inner Ω ℝ H _ _ _ (ℱ k) _ _
      hu_m (hx_m.sub stronglyMeasurable_const)).const_mul 2
  have hm_prev : StronglyMeasurable[ℱ k] (fun ω ↦ LSeq (k - 1) * metricNorm S
      (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω -
        stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω) ^ 2) :=
    ((((continuous_pow 2).comp (continuous_metricNorm S)).comp_stronglyMeasurable
      ((stronglyAdapted_stochY hAssump lam x₀ w₀ u₀ (k - 1)).sub
        (stronglyAdapted_stochXBar hAssump lam x₀ w₀ u₀ (k - 1)))).mono
      (ℱ.mono (Nat.sub_le k 1))).const_mul (LSeq (k - 1))
  have hm_yk_xk : StronglyMeasurable[ℱ k]
      (fun ω ↦ (lam - LSeq (k - 1)) * metricNorm S (yk ω - xk ω) ^ 2) :=
    (((continuous_pow 2).comp (continuous_metricNorm S)).comp_stronglyMeasurable
      (hy_m.sub hx_m)).const_mul (lam - LSeq (k - 1))
  have hm_yk_wk : StronglyMeasurable[ℱ k]
      (fun ω ↦ (1 - lam - γ * β / 2) * metricNorm S (yk ω - wk ω) ^ 2) :=
    (((continuous_pow 2).comp (continuous_metricNorm S)).comp_stronglyMeasurable
      (hy_m.sub hw_m)).const_mul (1 - lam - γ * β / 2)
  have hm_yk_xBar : StronglyMeasurable[ℱ k]
      (fun ω ↦ γ * LSeq k * θ * η₀ * metricNorm S (yk ω - xBark ω) ^ 2) :=
    (((continuous_pow 2).comp (continuous_metricNorm S)).comp_stronglyMeasurable
      (hy_m.sub hxBar_m)).const_mul (γ * LSeq k * θ * η₀)
  have hm_det : StronglyMeasurable[ℱ k] (fun ω ↦
      lam * metricNorm S (xk ω - xStar) ^ 2 +
        (1 - lam) * metricNorm S (wk ω - xStar) ^ 2 +
        2 * ⟪uk ω, xk ω - xStar⟫_ℝ +
        LSeq (k - 1) * metricNorm S
          (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω -
            stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω) ^ 2 -
        (lam - LSeq (k - 1)) * metricNorm S (yk ω - xk ω) ^ 2 -
        (1 - lam - γ * β / 2) * metricNorm S (yk ω - wk ω) ^ 2 +
        γ * LSeq k * θ * η₀ * metricNorm S (yk ω - xBark ω) ^ 2) :=
    (((((hm_xk.add hm_wk).add hm_uk).add hm_prev).sub hm_yk_xk).sub hm_yk_wk).add hm_yk_xBar
  have hint_det : Integrable (fun ω ↦
      lam * metricNorm S (xk ω - xStar) ^ 2 +
        (1 - lam) * metricNorm S (wk ω - xStar) ^ 2 +
        2 * ⟪uk ω, xk ω - xStar⟫_ℝ +
        LSeq (k - 1) * metricNorm S
          (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω -
            stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω) ^ 2 -
        (lam - LSeq (k - 1)) * metricNorm S (yk ω - xk ω) ^ 2 -
        (1 - lam - γ * β / 2) * metricNorm S (yk ω - wk ω) ^ 2 +
        γ * LSeq k * θ * η₀ * metricNorm S (yk ω - xBark ω) ^ 2) P :=
    (((((((hint_xk.const_mul lam).add (hint_wk.const_mul (1 - lam))).add hint_uk).add
      (hint_prev.const_mul (LSeq (k - 1)))).sub
      (hint_yk_xk.const_mul (lam - LSeq (k - 1)))).sub
      (hint_yk_wk.const_mul (1 - lam - γ * β / 2))).add
      (hint_yk_xBar.const_mul (γ * LSeq k * θ * η₀)))
  have hrhs_eq : (fun ω ↦
      lam * metricNorm S (xk ω - xStar) ^ 2 +
        (1 - lam) * metricNorm S (wk ω - xStar) ^ 2 +
        2 * ⟪uk ω, xk ω - xStar⟫_ℝ +
        LSeq (k - 1) * metricNorm S
          (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω -
            stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω) ^ 2 +
        metricNorm S (xk1 ω - yk ω) ^ 2 -
        (lam - LSeq (k - 1)) * metricNorm S (yk ω - xk ω) ^ 2 -
        (1 - lam - γ * β / 2) * metricNorm S (yk ω - wk ω) ^ 2 +
        γ * LSeq k * θ * η₀ * metricNorm S (yk ω - xBark ω) ^ 2 +
        (γ * LSeq k / (θ * η₀)) * metricNorm (metricInv S)
          (B_ξ (ξ k ω) (yk ω) - B_ξ (ξ k ω) (wk ω)) ^ 2) =
      (fun ω ↦
        (lam * metricNorm S (xk ω - xStar) ^ 2 +
          (1 - lam) * metricNorm S (wk ω - xStar) ^ 2 +
          2 * ⟪uk ω, xk ω - xStar⟫_ℝ +
          LSeq (k - 1) * metricNorm S
            (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω -
              stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω) ^ 2 -
          (lam - LSeq (k - 1)) * metricNorm S (yk ω - xk ω) ^ 2 -
          (1 - lam - γ * β / 2) * metricNorm S (yk ω - wk ω) ^ 2 +
          γ * LSeq k * θ * η₀ * metricNorm S (yk ω - xBark ω) ^ 2) +
          (metricNorm S (xk1 ω - yk ω) ^ 2 +
          (γ * LSeq k / (θ * η₀)) * metricNorm (metricInv S)
            (B_ξ (ξ k ω) (yk ω) - B_ξ (ξ k ω) (wk ω)) ^ 2)) := by
    ext ω; ring
  have hrhs_add1 := condExp_add hint_det
    (hint_xk1_yk.add (hint_Bξ_diff.const_mul (γ * LSeq k / (θ * η₀)))) (ℱ k) (μ := P)
  have hrhs_add2 := condExp_add hint_xk1_yk (hint_Bξ_diff.const_mul (γ * LSeq k / (θ * η₀)))
    (ℱ k) (μ := P)
  have hself_det := condExp_of_stronglyMeasurable (ℱ.le k) hm_det hint_det (μ := P)
  have hvar_bd := condExp_stochX_succ_sub_stochY_sq_le hAssump lam x₀ w₀ u₀ k
  have hBξ_bd := hAssump.oracle_condExp_sq_le k hy_m hw_m hy_L2 hw_L2
  have hsm_Bξ := condExp_smul (γ * LSeq k / (θ * η₀)) (fun ω ↦ metricNorm (metricInv S)
    (B_ξ (ξ k ω) (yk ω) - B_ξ (ξ k ω) (wk ω)) ^ 2) (ℱ k) (μ := P)
  -- Anchor term `((1 - lam) / p) E_k[‖ω_{k+1} - x*‖_S^2]` (eq. (33))
  have hw_cond := (condExp_stochW_succ_sub_sq hAssump lam x₀ w₀ u₀ xStar k).2
  have hint_wk1 : Integrable (fun ω ↦ metricNorm S (wk1 ω - xStar) ^ 2) P :=
    integrable_metricNorm_sq' S
      ((memLp_stochW hAssump lam x₀ w₀ u₀ (k + 1)).sub (memLp_const xStar))
  have hint_By : Integrable (fun ω ↦ 2 * γ * ρ₀ * metricNorm S (yk ω - xStar) ^ 2) P :=
    (integrable_metricNorm_sq' S (hy_L2.sub (memLp_const xStar))).const_mul (2 * γ * ρ₀)
  have hm_By : StronglyMeasurable[ℱ k]
      (fun ω ↦ 2 * γ * ρ₀ * metricNorm S (yk ω - xStar) ^ 2) :=
    (((continuous_pow 2).comp (continuous_metricNorm S)).comp_stronglyMeasurable
      (hy_m.sub stronglyMeasurable_const)).const_mul (2 * γ * ρ₀)
  have hint_yk_xBar_L : Integrable (fun ω ↦ LSeq k * metricNorm S (yk ω - xBark ω) ^ 2) P :=
    hint_yk_xBar.const_mul (LSeq k)
  have hm_yk_xBar_L : StronglyMeasurable[ℱ k]
      (fun ω ↦ LSeq k * metricNorm S (yk ω - xBark ω) ^ 2) :=
    (((continuous_pow 2).comp (continuous_metricNorm S)).comp_stronglyMeasurable
      (hy_m.sub hxBar_m)).const_mul (LSeq k)
  have hgoal_eq : (fun ω ↦ 2 * γ * ρ₀ * metricNorm S (yk ω - xStar) ^ 2 +
      stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ (k + 1) xStar ω) =
      (fun ω ↦ ((2 * γ * ρ₀ * metricNorm S (yk ω - xStar) ^ 2 +
        LSeq k * metricNorm S (yk ω - xBark ω) ^ 2) +
        (lam * metricNorm S (xk1 ω - xStar) ^ 2 +
          ((1 - lam) / p) * metricNorm S (wk1 ω - xStar) ^ 2)) +
        2 * ⟪uk1 ω, xk1 ω - xStar⟫_ℝ) := by
    ext ω
    rw [stochLyapunov_succ]
    ring
  have hca_1 := condExp_add
    ((hint_By.add hint_yk_xBar_L).add ((hint_xk1.const_mul lam).add
      (hint_wk1.const_mul ((1 - lam) / p)))) hint_uk1 (ℱ k) (μ := P)
  have hca_2 := condExp_add (hint_By.add hint_yk_xBar_L)
    ((hint_xk1.const_mul lam).add (hint_wk1.const_mul ((1 - lam) / p))) (ℱ k) (μ := P)
  have hca_3 := condExp_add hint_By hint_yk_xBar_L (ℱ k) (μ := P)
  have hca_4 := condExp_add (hint_xk1.const_mul lam) (hint_wk1.const_mul ((1 - lam) / p))
    (ℱ k) (μ := P)
  have hs_lam := condExp_smul lam (fun ω ↦ metricNorm S (xk1 ω - xStar) ^ 2) (ℱ k) (μ := P)
  have hs_wlam := condExp_smul ((1 - lam) / p) (fun ω ↦ metricNorm S (wk1 ω - xStar) ^ 2)
    (ℱ k) (μ := P)
  have hself_By := condExp_of_stronglyMeasurable (ℱ.le k) hm_By hint_By (μ := P)
  have hself_LxB := condExp_of_stronglyMeasurable (ℱ.le k) hm_yk_xBar_L hint_yk_xBar_L (μ := P)
  filter_upwards [hcond_mono, hlhs_add1, hlhs_add0, hsm_unb, hrhs_add1, hrhs_add2, hvar_bd,
    hBξ_bd, hsm_Bξ, hw_cond, hca_1, hca_2, hca_3, hca_4, hs_lam, hs_wlam] with
    ω hcm hla1 hla0 hunb hra1 hra2 hvb hbb hsb hwc hc1 hc2 hc3 hc4 hsl hswl
  have hc_lhs : P[fun ω' ↦ 2 * γ * ρ₀ * metricNorm S (yk ω' - xStar) ^ 2 +
        stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ (k + 1) xStar ω' | ℱ k] ω =
      2 * γ * ρ₀ * metricNorm S (yk ω - xStar) ^ 2 +
        LSeq k * metricNorm S (yk ω - xBark ω) ^ 2 +
        lam * P[fun ω' ↦ metricNorm S (xk1 ω' - xStar) ^ 2 | ℱ k] ω +
        ((1 - lam) / p) *
          (p * P[fun ω' ↦ metricNorm S (xk1 ω' - xStar) ^ 2 | ℱ k] ω +
            (1 - p) * metricNorm S (wk ω - xStar) ^ 2) +
        P[fun ω' ↦ 2 * ⟪uk1 ω', xk1 ω' - xStar⟫_ℝ | ℱ k] ω := by
    rw [hgoal_eq]
    change P[((fun ω' ↦ 2 * γ * ρ₀ * metricNorm S (yk ω' - xStar) ^ 2) +
          fun ω' ↦ LSeq k * metricNorm S (yk ω' - xBark ω') ^ 2) +
          ((fun ω' ↦ lam * metricNorm S (xk1 ω' - xStar) ^ 2) +
          fun ω' ↦ ((1 - lam) / p) * metricNorm S (wk1 ω' - xStar) ^ 2) +
          fun ω' ↦ 2 * ⟪uk1 ω', xk1 ω' - xStar⟫_ℝ | ℱ k] ω = _
    rw [hc1]
    dsimp only [Pi.add_apply]
    change P[((fun ω' ↦ 2 * γ * ρ₀ * metricNorm S (yk ω' - xStar) ^ 2) +
          fun ω' ↦ LSeq k * metricNorm S (yk ω' - xBark ω') ^ 2) +
          ((fun ω' ↦ lam * metricNorm S (xk1 ω' - xStar) ^ 2) +
          fun ω' ↦ ((1 - lam) / p) * metricNorm S (wk1 ω' - xStar) ^ 2) | ℱ k] ω + _ = _
    rw [hc2]
    dsimp only [Pi.add_apply]
    change (P[(fun ω' ↦ 2 * γ * ρ₀ * metricNorm S (yk ω' - xStar) ^ 2) +
          fun ω' ↦ LSeq k * metricNorm S (yk ω' - xBark ω') ^ 2 | ℱ k] ω +
          P[(fun ω' ↦ lam * metricNorm S (xk1 ω' - xStar) ^ 2) +
          fun ω' ↦ ((1 - lam) / p) * metricNorm S (wk1 ω' - xStar) ^ 2 | ℱ k] ω) + _ = _
    rw [hc3, hc4]
    dsimp only [Pi.add_apply]
    rw [hself_By, hself_LxB]
    have hsl' : P[lam • fun ω' ↦ metricNorm S (xk1 ω' - xStar) ^ 2 | ℱ k] ω =
        lam * P[fun ω' ↦ metricNorm S (xk1 ω' - xStar) ^ 2 | ℱ k] ω := hsl
    have hswl' : P[((1 - lam) / p) • fun ω' ↦ metricNorm S (wk1 ω' - xStar) ^ 2 | ℱ k] ω =
        ((1 - lam) / p) * P[fun ω' ↦ metricNorm S (wk1 ω' - xStar) ^ 2 | ℱ k] ω := hswl
    change _ + _ + (P[lam • fun ω' ↦ metricNorm S (xk1 ω' - xStar) ^ 2 | ℱ k] ω +
        P[((1 - lam) / p) • fun ω' ↦ metricNorm S (wk1 ω' - xStar) ^ 2 | ℱ k] ω) + _ = _
    rw [hsl', hswl', hwc]
    ring
  have hc_ineq31 : P[fun ω' ↦ metricNorm S (xk1 ω' - xStar) ^ 2 | ℱ k] ω +
        P[fun ω' ↦ 2 * ⟪uk1 ω', xk1 ω' - xStar⟫_ℝ | ℱ k] ω +
        2 * γ * ⟪B (yk ω) - B xStar, yk ω - xStar⟫_ℝ ≤
      lam * metricNorm S (xk ω - xStar) ^ 2 +
        (1 - lam) * metricNorm S (wk ω - xStar) ^ 2 +
        2 * ⟪uk ω, xk ω - xStar⟫_ℝ +
        LSeq (k - 1) * metricNorm S
          (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω -
            stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω) ^ 2 -
        (lam - LSeq (k - 1)) * metricNorm S (yk ω - xk ω) ^ 2 -
        (1 - lam - γ ^ 2 * θ ^ 2 - γ * β / 2 - γ * LSeq k * θ / η₀) *
          metricNorm S (yk ω - wk ω) ^ 2 +
        γ * LSeq k * θ * η₀ * metricNorm S (yk ω - xBark ω) ^ 2 := by
    change P[((fun ω' ↦ 2 * γ *
          ⟪B (wk ω') - B xStar + B_ξ (ξ k ω') (yk ω') - B_ξ (ξ k ω') (wk ω'),
            yk ω' - xStar⟫_ℝ) +
          fun ω' ↦ metricNorm S (xk1 ω' - xStar) ^ 2) +
          fun ω' ↦ 2 * ⟪uk1 ω', xk1 ω' - xStar⟫_ℝ | ℱ k] ω ≤ _ at hcm
    rw [hla1] at hcm
    dsimp only [Pi.add_apply] at hcm
    change P[(fun ω' ↦ 2 * γ *
          ⟪B (wk ω') - B xStar + B_ξ (ξ k ω') (yk ω') - B_ξ (ξ k ω') (wk ω'),
            yk ω' - xStar⟫_ℝ) +
          fun ω' ↦ metricNorm S (xk1 ω' - xStar) ^ 2 | ℱ k] ω + _ ≤ _ at hcm
    rw [hla0] at hcm
    dsimp only [Pi.add_apply] at hcm
    rw [hunb, hrhs_eq] at hcm
    change _ ≤ P[(fun ω' ↦
        lam * metricNorm S (xk ω' - xStar) ^ 2 +
          (1 - lam) * metricNorm S (wk ω' - xStar) ^ 2 +
          2 * ⟪uk ω', xk ω' - xStar⟫_ℝ +
          LSeq (k - 1) * metricNorm S
            (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω' -
              stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω') ^ 2 -
          (lam - LSeq (k - 1)) * metricNorm S (yk ω' - xk ω') ^ 2 -
          (1 - lam - γ * β / 2) * metricNorm S (yk ω' - wk ω') ^ 2 +
          γ * LSeq k * θ * η₀ * metricNorm S (yk ω' - xBark ω') ^ 2) +
        ((fun ω' ↦ metricNorm S (xk1 ω' - yk ω') ^ 2) +
          fun ω' ↦ (γ * LSeq k / (θ * η₀)) * metricNorm (metricInv S)
            (B_ξ (ξ k ω') (yk ω') - B_ξ (ξ k ω') (wk ω')) ^ 2) | ℱ k] ω at hcm
    rw [hra1] at hcm
    dsimp only [Pi.add_apply] at hcm
    rw [hself_det] at hcm
    change _ ≤ _ + P[(fun ω' ↦ metricNorm S (xk1 ω' - yk ω') ^ 2) +
        fun ω' ↦ (γ * LSeq k / (θ * η₀)) * metricNorm (metricInv S)
          (B_ξ (ξ k ω') (yk ω') - B_ξ (ξ k ω') (wk ω')) ^ 2 | ℱ k] ω at hcm
    rw [hra2] at hcm
    dsimp only [Pi.add_apply] at hcm
    have hsb' : P[(γ * LSeq k / (θ * η₀)) • fun ω' ↦ metricNorm (metricInv S)
          (B_ξ (ξ k ω') (yk ω') - B_ξ (ξ k ω') (wk ω')) ^ 2 | ℱ k] ω =
        (γ * LSeq k / (θ * η₀)) * P[fun ω' ↦ metricNorm (metricInv S)
          (B_ξ (ξ k ω') (yk ω') - B_ξ (ξ k ω') (wk ω')) ^ 2 | ℱ k] ω := hsb
    change _ ≤ _ + (_ + P[(γ * LSeq k / (θ * η₀)) • fun ω' ↦ metricNorm (metricInv S)
          (B_ξ (ξ k ω') (yk ω') - B_ξ (ξ k ω') (wk ω')) ^ 2 | ℱ k] ω) at hcm
    rw [hsb'] at hcm
    have hbb_scaled : (γ * LSeq k / (θ * η₀)) * P[fun ω' ↦ metricNorm (metricInv S)
          (B_ξ (ξ k ω') (yk ω') - B_ξ (ξ k ω') (wk ω')) ^ 2 | ℱ k] ω ≤
        (γ * LSeq k * θ / η₀) * metricNorm S (yk ω - wk ω) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hbb
        (div_nonneg (mul_nonneg hγ.le (hAssump.L_nonneg k)) (mul_nonneg hθ.le hη₀.le))
      calc
        (γ * LSeq k / (θ * η₀)) * P[fun ω' ↦ metricNorm (metricInv S)
              (B_ξ (ξ k ω') (yk ω') - B_ξ (ξ k ω') (wk ω')) ^ 2 | ℱ k] ω
            ≤ (γ * LSeq k / (θ * η₀)) * (θ ^ 2 * metricNorm S (yk ω - wk ω) ^ 2) := hmul
        _ = (γ * LSeq k * θ / η₀) * metricNorm S (yk ω - wk ω) ^ 2 := by
              field_simp [hθ.ne', hη₀.ne']
    linarith
  have hB_lb : 2 * γ * ρ₀ * metricNorm S (yk ω - xStar) ^ 2 ≤
      2 * γ * ⟪B (yk ω) - B xStar, yk ω - xStar⟫_ℝ := by
    have h1 := mul_le_mul_of_nonneg_left (hB_str (yk ω) xStar) (by positivity : 0 ≤ 2 * γ)
    linarith
  have hcoef_w : lam * P[fun ω' ↦ metricNorm S (xk1 ω' - xStar) ^ 2 | ℱ k] ω +
      ((1 - lam) / p) * (p * P[fun ω' ↦ metricNorm S (xk1 ω' - xStar) ^ 2 | ℱ k] ω +
        (1 - p) * metricNorm S (wk ω - xStar) ^ 2) =
      P[fun ω' ↦ metricNorm S (xk1 ω' - xStar) ^ 2 | ℱ k] ω +
        (1 - lam) * ((1 - p) / p) * metricNorm S (wk ω - xStar) ^ 2 := by
    field_simp [hp.ne']
    ring
  have hGamma_k : stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ k xStar ω =
      lam * metricNorm S (xk ω - xStar) ^ 2 +
        ((1 - lam) / p) * metricNorm S (wk ω - xStar) ^ 2 +
        2 * ⟪uk ω, xk ω - xStar⟫_ℝ +
        LSeq (k - 1) * metricNorm S
          (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω -
            stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω) ^ 2 :=
    stochLyapunov_def S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ k xStar ω
  have hw_comb : (1 - lam) * ((1 - p) / p) * metricNorm S (wk ω - xStar) ^ 2 +
      (1 - lam) * metricNorm S (wk ω - xStar) ^ 2 =
      ((1 - lam) / p) * metricNorm S (wk ω - xStar) ^ 2 := by
    field_simp [hp.ne']
    ring
  rw [hc_lhs, hGamma_k]
  set E1 := P[fun ω' ↦ metricNorm S (xk1 ω' - xStar) ^ 2 | ℱ k] ω
  set E2 := P[fun ω' ↦ 2 * ⟪uk1 ω', xk1 ω' - xStar⟫_ℝ | ℱ k] ω
  set dBx := ⟪B (yk ω) - B xStar, yk ω - xStar⟫_ℝ
  set mx := metricNorm S (xk ω - xStar) ^ 2
  set mw := metricNorm S (wk ω - xStar) ^ 2
  set uy := ⟪uk ω, xk ω - xStar⟫_ℝ
  set dp := metricNorm S
    (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω -
      stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k - 1) ω) ^ 2
  set dyx := metricNorm S (yk ω - xk ω) ^ 2
  set dyw := metricNorm S (yk ω - wk ω) ^ 2
  set dyb := metricNorm S (yk ω - xBark ω) ^ 2
  set dyz := metricNorm S (yk ω - xStar) ^ 2
  have h1 : 2 * γ * ρ₀ * dyz ≤ 2 * γ * dBx := hB_lb
  have h2 : E1 + E2 + 2 * γ * dBx ≤
      lam * mx + (1 - lam) * mw + 2 * uy + LSeq (k - 1) * dp -
        (lam - LSeq (k - 1)) * dyx -
        (1 - lam - γ ^ 2 * θ ^ 2 - γ * β / 2 - γ * LSeq k * θ / η₀) * dyw +
        γ * LSeq k * θ * η₀ * dyb := hc_ineq31
  have h4 : (1 - lam) * ((1 - p) / p) * mw + (1 - lam) * mw = ((1 - lam) / p) * mw := hw_comb
  have hcoef : lam * E1 + ((1 - lam) / p) * (p * E1 + (1 - p) * mw) =
      E1 + (1 - lam) * ((1 - p) / p) * mw := hcoef_w
  calc
    2 * γ * ρ₀ * dyz + LSeq k * dyb + lam * E1 +
          ((1 - lam) / p) * (p * E1 + (1 - p) * mw) + E2
        = 2 * γ * ρ₀ * dyz + LSeq k * dyb +
            (lam * E1 + ((1 - lam) / p) * (p * E1 + (1 - p) * mw)) + E2 := by ring
    _ = 2 * γ * ρ₀ * dyz + LSeq k * dyb + (E1 + (1 - lam) * ((1 - p) / p) * mw) + E2 := by
          rw [hcoef]
    _ = (E1 + E2 + 2 * γ * ρ₀ * dyz) + LSeq k * dyb + (1 - lam) * ((1 - p) / p) * mw := by
          ring
    _ ≤ (E1 + E2 + 2 * γ * dBx) + LSeq k * dyb + (1 - lam) * ((1 - p) / p) * mw := by
          gcongr
    _ ≤ (lam * mx + (1 - lam) * mw + 2 * uy + LSeq (k - 1) * dp -
          (lam - LSeq (k - 1)) * dyx -
          (1 - lam - γ ^ 2 * θ ^ 2 - γ * β / 2 - γ * LSeq k * θ / η₀) * dyw +
          γ * LSeq k * θ * η₀ * dyb) + LSeq k * dyb + (1 - lam) * ((1 - p) / p) * mw := by
          gcongr
    _ = (lam * mx + ((1 - lam) / p) * mw + 2 * uy + LSeq (k - 1) * dp) -
          (lam - LSeq (k - 1)) * dyx -
          (1 - lam - γ ^ 2 * θ ^ 2 - γ * β / 2 - γ * LSeq k * θ / η₀) * dyw +
          (γ * LSeq k * θ * η₀ + LSeq k) * dyb := by
          rw [← h4]
          ring

private theorem stochLyapunov_condExp_succ_step_split
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    {lam ρ₀ : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hB_str : ∀ x y : H, ρ₀ * metricNorm S (x - y) ^ 2 ≤ ⟪B x - B y, x - y⟫_ℝ)
    (x₀ w₀ u₀ : H) {xStar : H} (hxStar : xStar ∈ zeroSet (threeOpSum A B C))
    {k : ℕ} (hk : 1 ≤ k) :
    P[fun ω ↦ 2 * γ * ρ₀ * metricNorm S
          (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - xStar) ^ 2 +
        stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ (k + 1) xStar ω | ℱ k] ≤ᵐ[P]
      fun ω ↦ stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ k xStar ω -
        (lam - LSeq (k - 1) - lam * (γ * LSeq k * θ + LSeq k)) *
          metricNorm S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
            stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2 -
        (1 - lam - γ ^ 2 * θ ^ 2 - γ * β / 2 - γ * LSeq k * θ -
          (1 - lam) * (γ * LSeq k * θ + LSeq k)) *
          metricNorm S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
            stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2 := by
  have hcore := stochLyapunov_condExp_succ_step_core hAssump zero_lt_one hB_str
    lam x₀ w₀ u₀ hxStar hk
  have hS := hAssump.mem_P
  have hγ := hAssump.γ_pos
  have hθ := hAssump.θ_pos
  have hLk := hAssump.L_nonneg k
  filter_upwards [hcore] with ω hω
  have hcb := metricNorm_stochY_sub_stochXBar_sq_le hS A B C B_ξ M γ hlam0 hlam1 ξ δ x₀ w₀ u₀ k ω
  have hnonneg : 0 ≤ γ * LSeq k * θ * 1 + LSeq k := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcb hnonneg
  linarith

/-- Repaired Lemma 4.1 (`\label{lemma2}`, eq. `\label{lypunov}`, L720–874):
under Assumption 4.1, `0 ≤ λ ≤ 1`, and `k ≥ 1`,
`E_k[Γ_{k+1}(x*)] ≤ᵐ[P] Γ_k(x*) - c₁ ‖y_k - x_k‖_S^2 - c₂ ‖y_k - ω_k‖_S^2`,
with `c₁ = λ - L_{k-1} - λ (γ L_k θ + L_k)` and
`c₂ = 1 - λ - γ^2 θ^2 - γ β / 2 - γ L_k θ - (1 - λ) (γ L_k θ + L_k)`.
(Repairing both `λ ≥ 0 ↦ 0 ≤ λ ≤ 1` and the `- γ L_k θ` term that belongs on `‖y_k - ω_k‖_S^2`
rather than `‖y_k - x_k‖_S^2`.) -/
theorem stochLyapunov_condExp_succ_le
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (x₀ w₀ u₀ : H) {xStar : H} (hxStar : xStar ∈ zeroSet (threeOpSum A B C))
    {k : ℕ} (hk : 1 ≤ k) :
    P[stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ (k + 1) xStar | ℱ k] ≤ᵐ[P]
      fun ω ↦ stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ k xStar ω -
        (lam - LSeq (k - 1) - lam * (γ * LSeq k * θ + LSeq k)) *
          metricNorm S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
            stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2 -
        (1 - lam - γ ^ 2 * θ ^ 2 - γ * β / 2 - γ * LSeq k * θ -
          (1 - lam) * (γ * LSeq k * θ + LSeq k)) *
          metricNorm S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
            stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2 := by
  have hcore := stochLyapunov_condExp_succ_step_split hAssump hlam0 hlam1 (ρ₀ := 0)
    (fun x y ↦ by simpa using hAssump.monotone_B x y) x₀ w₀ u₀ hxStar hk
  simpa only [mul_zero, zero_mul, zero_add] using hcore

/-- Strongly monotone one-step Lyapunov refinement (repaired eq. `\label{39}`, L947–955):
when `B` is `ρ`-strongly monotone w.r.t. `S`, the extra term `2 γ ρ ‖y_k - x*‖_S^2` is retained
on the left-hand side of the conditional Lyapunov descent inequality. -/
theorem stochLyapunov_condExp_succ_le_of_stronglyMonotone
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    {ρ : ℝ} (hStrB : IsStronglyMonotoneWrt S ρ (ofFun B))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (x₀ w₀ u₀ : H) {xStar : H} (hxStar : xStar ∈ zeroSet (threeOpSum A B C))
    {k : ℕ} (hk : 1 ≤ k) :
    P[fun ω ↦ 2 * γ * ρ * metricNorm S
          (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - xStar) ^ 2 +
        stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ (k + 1) xStar ω | ℱ k] ≤ᵐ[P]
      fun ω ↦ stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ k xStar ω -
        (lam - LSeq (k - 1) - lam * (γ * LSeq k * θ + LSeq k)) *
          metricNorm S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
            stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2 -
        (1 - lam - γ ^ 2 * θ ^ 2 - γ * β / 2 - γ * LSeq k * θ -
          (1 - lam) * (γ * LSeq k * θ + LSeq k)) *
          metricNorm S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
            stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2 :=
  stochLyapunov_condExp_succ_step_split hAssump hlam0 hlam1
    (fun _ _ ↦ hStrB.le_inner (mem_ofFun_iff.mpr rfl) (mem_ofFun_iff.mpr rfl))
    x₀ w₀ u₀ hxStar hk

/-- Parameterized strongly-monotone one-step Lyapunov refinement with Young weight `η₀ > 0`
leaving `(γ L_k θ η₀ + L_k) ‖y_k - x̄_k‖_S^2` unsplit on the right-hand side for the `L²(P)`
triangle inequality analysis in Theorem 4.2. -/
theorem stochLyapunov_condExp_succ_le_of_stronglyMonotone_young
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    {ρ η₀ : ℝ} (hStrB : IsStronglyMonotoneWrt S ρ (ofFun B)) (hη₀ : 0 < η₀)
    (lam : ℝ) (x₀ w₀ u₀ : H) {xStar : H} (hxStar : xStar ∈ zeroSet (threeOpSum A B C))
    {k : ℕ} (hk : 1 ≤ k) :
    P[fun ω ↦ 2 * γ * ρ * metricNorm S
          (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - xStar) ^ 2 +
        stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ (k + 1) xStar ω | ℱ k] ≤ᵐ[P]
      fun ω ↦ stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ k xStar ω -
        (lam - LSeq (k - 1)) *
          metricNorm S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
            stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2 -
        (1 - lam - γ ^ 2 * θ ^ 2 - γ * β / 2 - γ * LSeq k * θ / η₀) *
          metricNorm S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
            stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2 +
        (γ * LSeq k * θ * η₀ + LSeq k) *
          metricNorm S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
            stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2 :=
  stochLyapunov_condExp_succ_step_core hAssump hη₀
    (fun _ _ ↦ hStrB.le_inner (mem_ofFun_iff.mpr rfl) (mem_ofFun_iff.mpr rfl))
    lam x₀ w₀ u₀ hxStar hk

/-! ### Theorem 4.1 (`\label{theorem2}`, L875–915): Weak Almost-Sure Convergence -/

/-- Repaired Theorem 4.1 (`\label{theorem2}`, L875–915): under Assumption 4.1 on a separable
real Hilbert space with `0 ≤ λ ≤ 1`, `p ∈ (0, 1]`, and the repaired uniform step-size margin
`ε > 0` for all `k ≥ 1` (placing `-γ L_k θ` on `‖y_k - ω_k‖_S^2` per repaired Lemma 4.1; see
`counterexample_unrepaired_thm_4_1_lyapunov` in `StochasticThm41Counterexample.lean` and
`README.md#formalization-notes`
showing that under exact `\eqref{assumption3}`, `Γ_k` itself fails conditional supermartingale
descent `E_1[Γ_2(0)] ≤ Γ_1(0)`):
1. `∑_k ‖y_k - x_k‖_S^2 < ∞` and `∑_k ‖y_k - ω_k‖_S^2 < ∞` `P`-almost surely (so `y_k - x_k → 0`,
   `y_k - ω_k → 0`, and `ω_k - x̄_k → 0` strongly `P`-a.s.),
2. for every `z ∈ Ω*`, `‖x_k(ω) - z‖_S` converges `P`-a.s., and
3. there exists an `Ω*`-valued Borel-measurable random variable `xBar : Ω → H` such that
   `x_k(ω) ⇀ xBar(ω)` weakly for `P`-a.e. `ω`. -/
theorem stochX_weak_ae_convergence
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (hAssump : StochAssumption4_1 P ℱ ℱ_half S A B C B_ξ M LSeq θ β γ p ξ δ)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hStep : ∃ ε > 0, ∀ k : ℕ, 1 ≤ k →
      ε ≤ lam - LSeq (k - 1) - lam * (γ * LSeq k * θ + LSeq k) ∧
      ε ≤ 1 - lam - γ ^ 2 * θ ^ 2 - γ * β / 2 - γ * LSeq k * θ -
        (1 - lam) * (γ * LSeq k * θ + LSeq k))
    (x₀ w₀ u₀ : H) :
    (∀ᵐ ω ∂P,
      Summable (fun k ↦ metricNorm S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
        stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2) ∧
      Summable (fun k ↦ metricNorm S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
        stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2) ∧
      Tendsto (fun k ↦ stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
        stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
        stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
        stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) atTop (𝓝 0)) ∧
      (∀ z ∈ zeroSet (threeOpSum A B C), ∀ᵐ ω ∂P,
        ∃ l : ℝ, Tendsto (fun k ↦ metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - z))
          atTop (𝓝 l)) ∧
      ∃ xBar : Ω → H, Measurable xBar ∧ (∀ ω, xBar ω ∈ zeroSet (threeOpSum A B C)) ∧
        ∀ᵐ ω ∂P, Tendsto (fun k ↦ toWeakSpace ℝ H
          (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)) atTop (𝓝 (toWeakSpace ℝ H (xBar ω))) := by
  obtain ⟨ε, hε, hε_le⟩ := hStep
  have hS := hAssump.mem_P
  have hγ := hAssump.γ_pos
  have hθ := hAssump.θ_pos
  have hp := hAssump.p_pos
  have hL_le_lam : ∀ k : ℕ, 1 ≤ k → LSeq (k - 1) ≤ lam := fun k hk ↦ by
    have h1 := (hε_le k hk).1
    have hLk := hAssump.L_nonneg k
    have h2 : 0 ≤ lam * (γ * LSeq k * θ + LSeq k) := by positivity
    linarith
  have hε_le_lam_sub : ∀ k : ℕ, 1 ≤ k → ε ≤ lam - LSeq (k - 1) := fun k hk ↦ by
    have h1 := (hε_le k hk).1
    have hLk := hAssump.L_nonneg k
    have h2 : 0 ≤ lam * (γ * LSeq k * θ + LSeq k) := by positivity
    linarith
  let ℱ_shift : Filtration ℕ mΩ :=
    { seq := fun n ↦ ℱ (n + 1)
      mono' := fun m n hmn ↦ ℱ.mono (Nat.add_le_add_right hmn 1)
      le' := fun n ↦ ℱ.le (n + 1) }
  let D : ℕ → Ω → ℝ := fun n ω ↦
    (lam - LSeq n - lam * (γ * LSeq (n + 1) * θ + LSeq (n + 1))) *
      metricNorm S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω -
        stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω) ^ 2 +
    (1 - lam - γ ^ 2 * θ ^ 2 - γ * β / 2 - γ * LSeq (n + 1) * θ -
      (1 - lam) * (γ * LSeq (n + 1) * θ + LSeq (n + 1))) *
      metricNorm S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω -
        stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω) ^ 2
  have hD_adapt : StronglyAdapted ℱ_shift D := fun n ↦ by
    have hy_m := stronglyAdapted_stochY hAssump lam x₀ w₀ u₀ (n + 1)
    have hx_m := stronglyAdapted_stochX hAssump lam x₀ w₀ u₀ (n + 1)
    have hw_m := stronglyAdapted_stochW hAssump lam x₀ w₀ u₀ (n + 1)
    have h1 : StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ metricNorm S
        (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω -
          stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω) ^ 2) :=
      ((continuous_pow 2).comp (continuous_metricNorm S)).comp_stronglyMeasurable (hy_m.sub hx_m)
    have h2 : StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ metricNorm S
        (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω -
          stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω) ^ 2) :=
      ((continuous_pow 2).comp (continuous_metricNorm S)).comp_stronglyMeasurable (hy_m.sub hw_m)
    exact (h1.const_mul _).add (h2.const_mul _)
  have hD_nn : ∀ n, 0 ≤ᵐ[P] D n := fun n ↦ ae_of_all P fun ω ↦ by
    rcases hε_le (n + 1) (Nat.le_add_left 1 n) with ⟨h1, h2⟩
    rw [Nat.add_sub_cancel] at h1
    exact add_nonneg (mul_nonneg (hε.le.trans h1) (sq_nonneg _))
      (mul_nonneg (hε.le.trans h2) (sq_nonneg _))
  have hRS : ∀ z ∈ zeroSet (threeOpSum A B C),
      IsAlmostSupermartingale
        (fun n ω ↦ stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ (n + 1) z ω)
        0 D 0 ℱ_shift P := fun z hz ↦ by
    rw [isAlmostSupermartingale_iff]
    refine ⟨fun n ↦ stronglyAdapted_stochLyapunov_succ hAssump lam x₀ w₀ u₀ z n,
      (stronglyAdapted_const (f := ℱ_shift) (x := (0 : ℝ)) : StronglyAdapted ℱ_shift 0),
      hD_adapt,
      (stronglyAdapted_const (f := ℱ_shift) (x := (0 : ℝ)) : StronglyAdapted ℱ_shift 0),
      fun n ↦ integrable_stochLyapunov hAssump lam x₀ w₀ u₀ z (n + 1),
      fun n ↦ ae_of_all P fun ω ↦ stochLyapunov_nonneg hS hp hlam1 hAssump.lipschitz_kernel
        hAssump.L_nonneg ξ δ x₀ w₀ u₀ (Nat.le_add_left 1 n)
        (hL_le_lam (n + 1) (Nat.le_add_left 1 n)) z ω,
      fun _ ↦ ae_of_all P fun _ ↦ le_rfl, hD_nn, fun _ ↦ ae_of_all P fun _ ↦ le_rfl, fun n ↦ ?_⟩
    have hstep := stochLyapunov_condExp_succ_le hAssump hlam0 hlam1 x₀ w₀ u₀ hz
      (Nat.le_add_left 1 n)
    filter_upwards [hstep] with ω hω
    rw [Nat.add_sub_cancel] at hω
    change P[stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ (n + 1 + 1) z | ℱ (n + 1)] ω ≤
      (1 + 0) * stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ (n + 1) z ω - D n ω + 0
    simp only [add_zero, one_mul]
    dsimp only [D]
    exact hω.trans_eq (by ring)
  obtain ⟨xStar, hxStar⟩ := hAssump.nonempty_sol
  have hAE_D : ∀ᵐ ω ∂P, Summable (fun n ↦ D n ω) ∧
      ∃ v ≥ 0, Tendsto
        (fun n ↦ stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ (n + 1) xStar ω)
        atTop (𝓝 v) := by
    have h := (hRS xStar hxStar).ae_summable_and_exists_tendsto
      (ae_of_all P fun _ ↦ summable_zero) (ae_of_all P fun _ ↦ summable_zero)
    exact h.1.and h.2
  obtain ⟨_, C₂, _, hC₂, hEqS⟩ := hS.norm_equiv
  have hAE_reg : ∀ᵐ ω ∂P,
      Summable (fun k ↦ metricNorm S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
        stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2) ∧
      Summable (fun k ↦ metricNorm S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
        stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2) ∧
      Tendsto (fun k ↦ stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
        stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
        stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
        stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) atTop (𝓝 0) := by
    filter_upwards [hAE_D] with ω hD_all
    have hD_sum := hD_all.1
    have hsum_yx_succ : Summable (fun n ↦ metricNorm S
        (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω -
          stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
        (hD_sum.mul_left ε⁻¹)
      rcases hε_le (n + 1) (Nat.le_add_left 1 n) with ⟨h1, h2⟩
      rw [Nat.add_sub_cancel] at h1
      have hterm : ε * metricNorm S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω -
          stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω) ^ 2 ≤ D n ω := by
        have h1' := mul_le_mul_of_nonneg_right h1 (sq_nonneg (metricNorm S
          (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω -
            stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω)))
        have h2' : 0 ≤ (1 - lam - γ ^ 2 * θ ^ 2 - γ * β / 2 - γ * LSeq (n + 1) * θ -
            (1 - lam) * (γ * LSeq (n + 1) * θ + LSeq (n + 1))) *
            metricNorm S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω -
              stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω) ^ 2 :=
          mul_nonneg (hε.le.trans h2) (sq_nonneg _)
        dsimp only [D]
        linarith
      exact (le_inv_mul_iff₀ hε).mpr hterm
    have hsum_yw_succ : Summable (fun n ↦ metricNorm S
        (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω -
          stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
        (hD_sum.mul_left ε⁻¹)
      rcases hε_le (n + 1) (Nat.le_add_left 1 n) with ⟨h1, h2⟩
      rw [Nat.add_sub_cancel] at h1
      have hterm : ε * metricNorm S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω -
          stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω) ^ 2 ≤ D n ω := by
        have h2' := mul_le_mul_of_nonneg_right h2 (sq_nonneg (metricNorm S
          (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω -
            stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω)))
        have h1' : 0 ≤ (lam - LSeq n - lam * (γ * LSeq (n + 1) * θ + LSeq (n + 1))) *
            metricNorm S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω -
              stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω) ^ 2 :=
          mul_nonneg (hε.le.trans h1) (sq_nonneg _)
        dsimp only [D]
        linarith
      exact (le_inv_mul_iff₀ hε).mpr hterm
    have hsum_yx : Summable (fun k ↦ metricNorm S
        (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
          stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2) :=
      (summable_nat_add_iff 1).mp hsum_yx_succ
    have hsum_yw : Summable (fun k ↦ metricNorm S
        (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
          stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2) :=
      (summable_nat_add_iff 1).mp hsum_yw_succ
    have htend_yx : Tendsto (fun k ↦ stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
        stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsq0 := hsum_yx.tendsto_atTop_zero
      have hrt0 : Tendsto (fun k ↦ metricNorm S
          (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
            stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)) atTop (𝓝 0) := by
        have h := (Real.continuous_sqrt.tendsto 0).comp hsq0
        rw [Real.sqrt_zero] at h
        exact h.congr fun k ↦ Real.sqrt_sq (metricNorm_nonneg _ _)
      have hdiv := hrt0.div_const C₂; rw [zero_div] at hdiv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
        (fun _ ↦ norm_nonneg _) fun k ↦ (le_div_iff₀ hC₂).mpr ?_
      linarith [(hEqS (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
        stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)).1]
    have htend_yw : Tendsto (fun k ↦ stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
        stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsq0 := hsum_yw.tendsto_atTop_zero
      have hrt0 : Tendsto (fun k ↦ metricNorm S
          (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
            stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)) atTop (𝓝 0) := by
        have h := (Real.continuous_sqrt.tendsto 0).comp hsq0
        rw [Real.sqrt_zero] at h
        exact h.congr fun k ↦ Real.sqrt_sq (metricNorm_nonneg _ _)
      have hdiv := hrt0.div_const C₂; rw [zero_div] at hdiv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
        (fun _ ↦ norm_nonneg _) fun k ↦ (le_div_iff₀ hC₂).mpr ?_
      linarith [(hEqS (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
        stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)).1]
    have htend_wxb : Tendsto (fun k ↦ stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
        stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) atTop (𝓝 0) := by
      have hid : (fun k ↦ stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
          stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) =
          fun k ↦ lam • ((stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
            stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) -
            (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
            stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)) := by
        ext k
        rw [stochXBar_def]
        simp only [smul_sub, sub_smul, one_smul]
        abel
      rw [hid]
      simpa using ((htend_yx.sub htend_yw).const_smul lam)
    exact ⟨hsum_yx, hsum_yw, htend_yx, htend_yw, htend_wxb⟩
  have hAE_metric : ∀ z ∈ zeroSet (threeOpSum A B C), ∀ᵐ ω ∂P,
      ∃ l : ℝ, Tendsto (fun k ↦ metricNorm S
        (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω - z)) atTop (𝓝 l) := by
    intro z hz
    have hAE_z := (hRS z hz).ae_summable_and_exists_tendsto
      (ae_of_all P fun _ ↦ summable_zero) (ae_of_all P fun _ ↦ summable_zero)
    filter_upwards [hAE_reg, hAE_z.2] with ω hreg hv_ex
    rcases hreg with ⟨hsum_yx, hsum_yw, htend_yx, htend_yw, _⟩
    rcases hv_ex with ⟨v, _, hv⟩
    have hsum_yxb : Summable (fun k ↦ metricNorm S
        (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
          stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦
        metricNorm_stochY_sub_stochXBar_sq_le hS A B C B_ξ M γ hlam0 hlam1 ξ δ x₀ w₀ u₀ k ω)
        ((hsum_yx.mul_left lam).add (hsum_yw.mul_left (1 - lam)))
    have hL_yxb_zero : Tendsto (fun n ↦ LSeq n * metricNorm S
        (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ n ω -
          stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ n ω) ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        hsum_yxb.tendsto_atTop_zero
        (fun n ↦ mul_nonneg (hAssump.L_nonneg n) (sq_nonneg _)) fun n ↦ ?_
      simpa using mul_le_mul_of_nonneg_right (hAssump.L_lt_one n).le (sq_nonneg _)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv 1 zero_lt_one
    set M_bd : ℝ := max (v + 1)
      (∑ i ∈ Finset.range N,
        stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ (i + 1) z ω)
    have hΓ_le : ∀ n : ℕ,
        stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ (n + 1) z ω ≤ M_bd := fun n ↦ by
      by_cases hn : n < N
      · exact (Finset.single_le_sum (fun i _ ↦ stochLyapunov_nonneg hS hp hlam1
          hAssump.lipschitz_kernel hAssump.L_nonneg ξ δ x₀ w₀ u₀ (Nat.le_add_left 1 i)
          (hL_le_lam (i + 1) (Nat.le_add_left 1 i)) z ω)
          (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
      · have hdist := hN n (not_lt.mp hn)
        rw [Real.dist_eq] at hdist
        linarith [abs_lt.mp hdist, le_max_left (v + 1)
          (∑ i ∈ Finset.range N,
            stochLyapunov S A B C B_ξ M LSeq γ lam p ξ δ x₀ w₀ u₀ (i + 1) z ω)]
    set R : ℝ := Real.sqrt (M_bd / ε)
    have hbdd_x : ∀ n : ℕ,
        metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω - z) ≤ R := fun n ↦ by
      have hlow := stochLyapunov_lower_bound (A := A) (B := B) (C := C) (B_ξ := B_ξ)
        (p := p) (lam := lam) hS hAssump.lipschitz_kernel hAssump.L_nonneg ξ δ x₀ w₀ u₀
        (Nat.le_add_left 1 n) z ω
      rw [Nat.add_sub_cancel] at hlow
      have hw_nn : 0 ≤ ((1 - lam) / p) * metricNorm S
          (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω - z) ^ 2 :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr hlam1) hp.le) (sq_nonneg _)
      have hsq_le : ε * metricNorm S
          (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω - z) ^ 2 ≤ M_bd :=
        (mul_le_mul_of_nonneg_right ((hε_le_lam_sub (n + 1) (Nat.le_add_left 1 n)).trans_eq
          (by rw [Nat.add_sub_cancel])) (sq_nonneg _)).trans (by linarith [hΓ_le n])
      exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hε).mpr (by linarith))
    have h_yxb_norm : Tendsto (fun n ↦ metricNorm S
        (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ n ω -
          stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ n ω)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hsum_yxb.tendsto_atTop_zero
      rw [Real.sqrt_zero] at h
      exact h.congr fun n ↦ Real.sqrt_sq (metricNorm_nonneg _ _)
    have hinner_zero : Tendsto (fun n ↦ 2 * ⟪stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω,
        stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω - z⟫_ℝ) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hmaj := h_yxb_norm.const_mul (2 * R); rw [mul_zero] at hmaj
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj
        (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
      have habs := abs_inner_le_metricNorm_metricInv_mul_metricNorm hS
        (stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω)
        (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω - z)
      have hu_le : metricNorm (metricInv S) (stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω) ≤
          metricNorm S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ n ω -
            stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ n ω) := by
        rw [stochU_succ]
        exact ((hAssump.lipschitz_kernel n).bound _ _).trans (by
          simpa using mul_le_mul_of_nonneg_right (hAssump.L_lt_one n).le (metricNorm_nonneg _ _))
      have hprod := mul_le_mul hu_le (hbdd_x n) (metricNorm_nonneg _ _) (metricNorm_nonneg _ _)
      linarith
    have h_xw_zero : Tendsto (fun n ↦ stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ n ω -
        stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ n ω) atTop (𝓝 0) := by
      have hid : (fun n ↦ stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ n ω -
          stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ n ω) =
          fun n ↦ (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ n ω -
            stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ n ω) -
            (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ n ω -
            stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ n ω) := by
        ext n; abel
      rw [hid]
      simpa only [sub_zero] using htend_yw.sub htend_yx
    have h_xw_norm : Tendsto (fun n ↦ metricNorm S
        (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ n ω -
          stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ n ω)) atTop (𝓝 0) := by
      have h := (continuous_metricNorm S).continuousAt.tendsto.comp h_xw_zero
      simpa only [Function.comp_def, metricNorm_zero] using h
    have hdiff_sq_zero : Tendsto (fun n ↦
        metricNorm S (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω - z) ^ 2 -
          metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω - z) ^ 2)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hxw1 := h_xw_norm.comp (tendsto_add_atTop_nat 1)
      have hmaj := hxw1.mul (hxw1.add (tendsto_const_nhds (x := 2 * R)))
      rw [zero_mul] at hmaj
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj
        (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      set aw := metricNorm S (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω - z)
      set ax := metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω - z)
      have hrev : |aw - ax| ≤ metricNorm S
          (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω -
            stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω) := by
        have h1 : (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω - z) -
            (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω - z) =
            -(stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω -
              stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω) := by abel
        simpa only [h1, metricNorm_neg] using abs_metricNorm_sub_metricNorm_le hS
          (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω - z)
          (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω - z)
      have haw_le : aw + ax ≤ metricNorm S
          (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω -
            stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω) + 2 * R := by
        have hle := (le_abs_self (aw - ax)).trans hrev
        linarith [hbdd_x n]
      rw [Real.norm_eq_abs, show aw ^ 2 - ax ^ 2 = (aw - ax) * (aw + ax) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (metricNorm_nonneg _ _) (metricNorm_nonneg _ _))]
      exact mul_le_mul hrev haw_le (add_nonneg (metricNorm_nonneg _ _) (metricNorm_nonneg _ _))
        (metricNorm_nonneg _ _)
    have hcoeff_pos : 0 < lam + (1 - lam) / p := by
      have h1 : 1 - lam ≤ (1 - lam) / p :=
        le_div_self (sub_nonneg.mpr hlam1) hp hAssump.p_le_one
      linarith
    have h_core : Tendsto (fun n ↦ (lam + (1 - lam) / p) * metricNorm S
        (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω - z) ^ 2) atTop (𝓝 v) := by
      have h1 := ((hv.sub hinner_zero).sub hL_yxb_zero).sub
        (hdiff_sq_zero.const_mul ((1 - lam) / p))
      simp only [sub_zero, mul_zero] at h1
      refine h1.congr fun n ↦ ?_
      rw [stochLyapunov_succ]
      ring
    have hsq_lim : Tendsto (fun n ↦ metricNorm S
        (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω - z) ^ 2)
        atTop (𝓝 (v / (lam + (1 - lam) / p))) :=
      (h_core.div_const (lam + (1 - lam) / p)).congr fun _ ↦
        mul_div_cancel_left₀ _ hcoeff_pos.ne'
    have hrt := (Real.continuous_sqrt.tendsto (v / (lam + (1 - lam) / p))).comp hsq_lim
    exact ⟨Real.sqrt (v / (lam + (1 - lam) / p)), (tendsto_add_atTop_iff_nat 1).mp
      (hrt.congr fun _ ↦ Real.sqrt_sq (metricNorm_nonneg _ _))⟩
  have hAE_cluster : ∀ᵐ ω ∂P, ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (ψ k) ω))
        atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ zeroSet (threeOpSum A B C) := by
    have hMaxSum := isMaximalMonotone_threeOpSum hS hAssump.maximalMonotone_A
      hAssump.monotone_B hAssump.lipschitz_B hAssump.cocoercive_C
    obtain ⟨_, C_inv, _, hC_inv, hEqInv⟩ := hS.metricInv.norm_equiv
    obtain ⟨KBC, hKBC⟩ := hAssump.exists_lipschitzWith_B_add_C
    filter_upwards [hAE_reg] with ω hreg ψ hψ z hweak_x
    rcases hreg with ⟨hsum_yx, hsum_yw, htend_yx, htend_yw, _⟩
    have hsum_yxb : Summable (fun k ↦ metricNorm S
        (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
          stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦
        metricNorm_stochY_sub_stochXBar_sq_le hS A B C B_ξ M γ hlam0 hlam1 ξ δ x₀ w₀ u₀ k ω)
        ((hsum_yx.mul_left lam).add (hsum_yw.mul_left (1 - lam)))
    have h_yxb_norm : Tendsto (fun k ↦ metricNorm S
        (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
          stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hsum_yxb.tendsto_atTop_zero
      rw [Real.sqrt_zero] at h
      exact h.congr fun k ↦ Real.sqrt_sq (metricNorm_nonneg _ _)
    let res : ℕ → H := fun k ↦
      M k (stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) -
        M k (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) -
        (B (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) +
          C (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)) +
        (B (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) +
          C (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)) +
        γ⁻¹ • stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω
    have h_res_mem : ∀ k : ℕ, (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω, res k) ∈
        graph (threeOpSum A B C) := fun k ↦ by
      change res k ∈ threeOpSum A B C (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)
      rw [mem_threeOpSum_iff]
      have hmem := stochY_inclusion hAssump lam x₀ w₀ u₀ k ω
      convert hmem using 1
      dsimp only [res]
      abel
    have h_res_tendsto : Tendsto res atTop (𝓝 0) := by
      have hM_term : Tendsto (fun n ↦
          M (n + 1) (stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω) -
            M (n + 1) (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω)) atTop (𝓝 0) := by
        have hSinv : Tendsto (fun n ↦ metricNorm (metricInv S)
            (M (n + 1) (stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω) -
              M (n + 1) (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω)))
            atTop (𝓝 0) := by
          have hmaj := (h_yxb_norm.comp (tendsto_add_atTop_nat 1)).const_mul (2 * γ⁻¹)
          rw [mul_zero] at hmaj
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj
            (fun _ ↦ metricNorm_nonneg _ _) fun n ↦ ?_
          have hLipM := warpedKernel_isMetricLipschitz hS hγ le_rfl (hAssump.L_lt_one (n + 1))
            (hAssump.lipschitz_kernel (n + 1))
          dsimp only [Function.comp_def]
          rw [metricNorm_sub_comm S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω)
            (stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω)]
          exact hLipM.bound _ _
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hdiv := hSinv.div_const C_inv; rw [zero_div] at hdiv
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
          (fun _ ↦ norm_nonneg _) fun n ↦ (le_div_iff₀ hC_inv).mpr ?_
        rw [mul_comm]
        exact (hEqInv _).1
      have hBC_term : Tendsto (fun n ↦
          (B (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω) +
            C (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω)) -
          (B (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω) +
            C (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hwy_norm : Tendsto (fun n ↦ ‖stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω -
            stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω‖) atTop (𝓝 0) :=
          (tendsto_zero_iff_norm_tendsto_zero.mp htend_yw).comp (tendsto_add_atTop_nat 1)
        have hmaj := hwy_norm.const_mul (KBC : ℝ); rw [mul_zero] at hmaj
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj
          (fun _ ↦ norm_nonneg _) fun n ↦ ?_
        simpa [dist_eq_norm] using hKBC.dist_le_mul
          (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω)
          (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω)
      have hu_term : Tendsto (fun n ↦ γ⁻¹ • stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω)
          atTop (𝓝 0) := by
        have hSinv : Tendsto (fun n ↦ metricNorm (metricInv S)
            (γ⁻¹ • stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (n + 1) ω)) atTop (𝓝 0) := by
          have hmaj := h_yxb_norm.const_mul γ⁻¹; rw [mul_zero] at hmaj
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj
            (fun _ ↦ metricNorm_nonneg _ _) fun n ↦ ?_
          rw [metricNorm_smul, abs_of_pos (inv_pos.mpr hγ), stochU_succ]
          refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hγ).le
          exact ((hAssump.lipschitz_kernel n).bound _ _).trans (by
            simpa using mul_le_mul_of_nonneg_right (hAssump.L_lt_one n).le (metricNorm_nonneg _ _))
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hdiv := hSinv.div_const C_inv; rw [zero_div] at hdiv
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
          (fun _ ↦ norm_nonneg _) fun n ↦ (le_div_iff₀ hC_inv).mpr ?_
        rw [mul_comm]
        exact (hEqInv _).1
      have h_res_succ : Tendsto (fun n ↦ res (n + 1)) atTop (𝓝 0) := by
        have hcomb := (hM_term.add hBC_term).add hu_term
        rw [add_zero, add_zero] at hcomb
        refine hcomb.congr fun n ↦ ?_
        dsimp only [res]
        abel
      exact (tendsto_add_atTop_iff_nat 1).mp h_res_succ
    have hweak_y : Tendsto (fun k ↦ toWeakSpace ℝ H
        (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (ψ k) ω)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f
      have hx_f := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak_x) f
      have hd_f := (f.continuous.tendsto 0).comp (htend_yx.comp hψ.tendsto_atTop)
      rw [map_zero] at hd_f
      have hsum := hx_f.add hd_f; rw [add_zero] at hsum
      exact hsum.congr fun k ↦ by
        change f (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (ψ k) ω) +
          f (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (ψ k) ω -
            stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (ψ k) ω) =
          f (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (ψ k) ω)
        rw [← map_add, add_sub_cancel]
    exact graph_weak_strong_seq_closed hMaxSum
      (fun k ↦ h_res_mem (ψ k)) hweak_y (h_res_tendsto.comp hψ.tendsto_atTop)
  have hx_meas : ∀ k : ℕ, StronglyMeasurable (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k) :=
    fun k ↦ (stronglyAdapted_stochX hAssump lam x₀ w₀ u₀ k).mono (ℱ.le k)
  exact ⟨hAE_reg, hAE_metric, exists_measurable_weak_limit_of_ae_opial P hS hAssump.nonempty_sol
    hx_meas hAE_metric hAE_cluster⟩

end StochasticConvergence

end Papers.arxiv_2510_24489

