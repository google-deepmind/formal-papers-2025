module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Woocheol Choi, Piljae Jang, "Adaptive
   Consensus with Exponential Decay", arXiv:2506.07203 (v1), https://arxiv.org/abs/2506.07203v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Bornology.Basic
public import Papers.arxiv_2506_07203.Defs
public import Papers.arxiv_2506_07203.Krasovskii
public import Papers.arxiv_2506_07203.QuantizedConsensus

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Quantized Adaptive Consensus: Exponential Practical Consensus and Benchmark

This module completes the formalization of Section 4 of Woocheol Choi and Piljae Jang,
*Adaptive Consensus with Exponential Decay*, `arXiv:2506.07203v1`, building on
`Papers/arxiv_2506_07203/QuantizedConsensus.lean`:

1. **Exponential practical adaptive consensus under quantized communication**:
   `quantized_adaptive_consensus_exp_decay` establishes the non-strict $O(\sigma^2)$ exponential
   Lyapunov decay together with explicit $O(\sigma)$ exponential practical consensus bounds on both
   the pairwise Euclidean configuration diameter `Dynamics.configDiam` and every agent's Euclidean
   parameter estimation error `‖WithLp.toLp 2 (paramErr (θHat t) θ i)‖`.
2. **Continuous-stabilizability specialization**:
   `quantized_adaptive_consensus_exp_decay_of_stabilizable` specializes the main theorem directly
   to `P := areSolution hAB` for any continuously stabilizable pair `(A, B)`.
3. **Non-degenerate double-integrator benchmark witness**:
   `quantized_adaptive_consensus_double_integrator_witness` instantiates all hypotheses of
   `exists_quantizedConsensusKrasovskiiSol` and
   `quantized_adaptive_consensus_exp_decay_of_stabilizable` on a three-agent unstable
   double-integrator system with nonlinear state-and-time-dependent regressors.

## Main declarations

- `quantized_adaptive_consensus_exp_decay`
- `quantized_adaptive_consensus_exp_decay_of_stabilizable`
- `quantized_adaptive_consensus_double_integrator_witness`

## Source correspondence

Corresponds to Theorem 4.1 and lines 463–491 of
`AdCL_v7.tex` (`arXiv:2506.07203v1`).
-/

@[expose] public section

namespace Papers.arxiv_2506_07203

open Filter Function MeasureTheory Metric PaperLib Set
open scoped Matrix Kronecker Matrix.Norms.Elementwise Topology

section PrivateSqrtHelpers

private lemma dotProduct_self_nonneg' {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun i _ ↦ by simpa only [sq] using sq_nonneg (u i)

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩

end PrivateSqrtHelpers

variable {n p q m r : ℕ}

/-- **Exponential practical adaptive consensus under quantized communication.**
For `2 ≤ n`, connected `G`, CARE solution `P`, coupling gain
`α ≥ 1 / (2 * G.algebraicConnectivity)`, jointly continuous and bounded uncertainty regressors
`Φ i`, and concurrent-learning `IsConditionOne`, there exists `C ≥ 0` (independent of `σ`, `θ`,
`t₀`, `x`, and `θHat`) such that for every quantizer step `0 < σ`, every global Krasovskii
trajectory `(x, θHat)`, and every `t ≥ t₀`:
1. `quantizedConsensusLyapunov` decays exponentially at rate `quantizedDecayRate` up to `C * σ ^ 2`;
2. `Dynamics.configDiam` decays exponentially at half-rate up to an explicit `O(σ)` practical
   radius;
3. Every agent's Euclidean parameter error `‖paramErr (θHat t) θ i‖₂` decays exponentially at
   half-rate up to `√C * σ`. -/
theorem quantized_adaptive_consensus_exp_decay [NeZero n]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 2 ≤ n) (hG : G.Connected)
    {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin q) ℝ}
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : IsConsensusARE A B P)
    {α : ℝ} (hα : 1 / (2 * G.algebraicConnectivity) ≤ α)
    {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    (hΦ_cont : ∀ i : Fin n, Continuous (Function.uncurry (Φ i)))
    (hΦ_bdd : ∀ i : Fin n, Bornology.IsBounded (Set.range (Function.uncurry (Φ i))))
    {tHist : Fin n → Fin r → ℝ} {xHist : Fin n → Fin r → Fin p → ℝ}
    (hCond : IsConditionOne Φ tHist xHist) :
    ∃ C ≥ (0 : ℝ),
      ∀ {σ : ℝ}, 0 < σ →
      ∀ (θ : Fin n → Fin m → ℝ) (t₀ : ℝ)
        (x : ℝ → Fin n → Fin p → ℝ) (θHat : ℝ → Fin n → Fin m → ℝ),
      IsQuantizedConsensusKrasovskiiSol G A B P α σ Φ tHist xHist θ t₀ x θHat →
      ∀ t ≥ t₀,
        quantizedConsensusLyapunov G P θ (x t) (θHat t) ≤
          Real.exp (-quantizedDecayRate G P (NeZero.pos n) hCond * (t - t₀)) *
            quantizedConsensusLyapunov G P θ (x t₀) (θHat t₀) + C * σ ^ 2 ∧
        Dynamics.configDiam (fun i s ↦ WithLp.toLp 2 (x s i)) t ≤
          Real.sqrt (2 / (G.algebraicConnectivity * posDefMinBound hP.posDef)) *
            (Real.exp (-(quantizedDecayRate G P (NeZero.pos n) hCond / 2) * (t - t₀)) *
              Real.sqrt (quantizedConsensusLyapunov G P θ (x t₀) (θHat t₀)) +
              Real.sqrt C * σ) ∧
        ∀ i : Fin n,
          ‖WithLp.toLp 2 (paramErr (θHat t) θ i)‖ ≤
            Real.exp (-(quantizedDecayRate G P (NeZero.pos n) hCond / 2) * (t - t₀)) *
              Real.sqrt (quantizedConsensusLyapunov G P θ (x t₀) (θHat t₀)) +
              Real.sqrt C * σ := by
  obtain ⟨B_const, hB_nn, hae_lyap⟩ :=
    ae_deriv_quantizedConsensusLyapunov_le G hn hG hP hα hΦ_cont hΦ_bdd hCond
  set μ : ℝ := quantizedDecayRate G P (NeZero.pos n) hCond
  have hμ_pos : 0 < μ := quantizedDecayRate_pos G hn hG hP.posDef (NeZero.pos n) hCond
  set C : ℝ := B_const / μ
  have hC_nn : 0 ≤ C := div_nonneg hB_nn hμ_pos.le
  refine ⟨C, hC_nn, fun {σ} hσ θ t₀ x θHat hSol t ht ↦ ?_⟩
  obtain ⟨hW_ac, hderiv⟩ := hae_lyap hσ θ ht hSol
  have hBσ_nn : 0 ≤ B_const * σ ^ 2 := mul_nonneg hB_nn (sq_nonneg σ)
  have hV_le : quantizedConsensusLyapunov G P θ (x t) (θHat t) ≤
      Real.exp (-μ * (t - t₀)) * quantizedConsensusLyapunov G P θ (x t₀) (θHat t₀) +
        C * σ ^ 2 := by
    have hdec := ac_exp_decay_le_of_ae_deriv_le ht hμ_pos hBσ_nn hW_ac hderiv
    have hdiv : (B_const * σ ^ 2) / μ = C * σ ^ 2 := by dsimp only [C]; ring
    rwa [hdiv] at hdec
  have hV0_nn : 0 ≤ quantizedConsensusLyapunov G P θ (x t₀) (θHat t₀) :=
    quantizedConsensusLyapunov_nonneg G hP.posDef.posSemidef θ (x t₀) (θHat t₀)
  have hsqrt_rhs : Real.sqrt
      (Real.exp (-μ * (t - t₀)) * quantizedConsensusLyapunov G P θ (x t₀) (θHat t₀) +
        C * σ ^ 2) ≤
      Real.exp (-(μ / 2) * (t - t₀)) *
        Real.sqrt (quantizedConsensusLyapunov G P θ (x t₀) (θHat t₀)) +
        Real.sqrt C * σ := by
    have ha_nn : 0 ≤
        Real.exp (-μ * (t - t₀)) * quantizedConsensusLyapunov G P θ (x t₀) (θHat t₀) :=
      mul_nonneg (Real.exp_nonneg _) hV0_nn
    have hexp_sq : Real.sqrt (Real.exp (-μ * (t - t₀))) = Real.exp (-(μ / 2) * (t - t₀)) := by
      have harg : -μ * (t - t₀) = 2 * (-(μ / 2) * (t - t₀)) := by ring
      rw [harg, mul_comm 2, Real.exp_mul, Real.rpow_two, Real.sqrt_sq (Real.exp_nonneg _)]
    calc Real.sqrt
          (Real.exp (-μ * (t - t₀)) * quantizedConsensusLyapunov G P θ (x t₀) (θHat t₀) +
            C * σ ^ 2)
        ≤ Real.sqrt
            (Real.exp (-μ * (t - t₀)) * quantizedConsensusLyapunov G P θ (x t₀) (θHat t₀)) +
          Real.sqrt (C * σ ^ 2) :=
          sqrt_add_le_sqrt_add_sqrt ha_nn (mul_nonneg hC_nn (sq_nonneg σ))
      _ = Real.exp (-(μ / 2) * (t - t₀)) *
            Real.sqrt (quantizedConsensusLyapunov G P θ (x t₀) (θHat t₀)) +
            Real.sqrt C * σ := by
          rw [Real.sqrt_mul (Real.exp_nonneg _), hexp_sq, Real.sqrt_mul hC_nn,
            Real.sqrt_sq hσ.le]
  refine ⟨hV_le, ?_, ?_⟩
  · set cP : ℝ := G.algebraicConnectivity * posDefMinBound hP.posDef
    have hcP_pos : 0 < cP :=
      mul_pos (algebraicConnectivity_pos_of_connected G hn hG) (posDefMinBound_pos hP.posDef)
    have hcoerc : cP * (stackVec (consensusErr (x t)) ⬝ᵥ stackVec (consensusErr (x t))) ≤
        quantizedConsensusLyapunov G P θ (x t) (θHat t) := by
      rw [quantizedConsensusLyapunov_def]
      have h1 := consensusErr_mul_le_lapMatrix_kronecker_posDef G (NeZero.pos n) hP.posDef (x t)
      have h2 : 0 ≤ ∑ i : Fin n, paramErr (θHat t) θ i ⬝ᵥ paramErr (θHat t) θ i :=
        Finset.sum_nonneg fun i _ ↦ dotProduct_self_nonneg' _
      linarith
    have hdiam_sq : (Dynamics.configDiam (fun i s ↦ WithLp.toLp 2 (x s i)) t) ^ 2 ≤
        (2 / cP) * quantizedConsensusLyapunov G P θ (x t) (θHat t) := by
      have h1 := configDiam_toLp_sq_le_consensusErr x t
      have h2 : stackVec (consensusErr (x t)) ⬝ᵥ stackVec (consensusErr (x t)) ≤
          quantizedConsensusLyapunov G P θ (x t) (θHat t) / cP :=
        (le_div_iff₀ hcP_pos).mpr (by rwa [mul_comm])
      calc (Dynamics.configDiam (fun i s ↦ WithLp.toLp 2 (x s i)) t) ^ 2
          ≤ 2 * (quantizedConsensusLyapunov G P θ (x t) (θHat t) / cP) := by linarith
        _ = (2 / cP) * quantizedConsensusLyapunov G P θ (x t) (θHat t) := by ring
    have hdiam_sqrt : Dynamics.configDiam (fun i s ↦ WithLp.toLp 2 (x s i)) t ≤
        Real.sqrt (2 / cP) * Real.sqrt (quantizedConsensusLyapunov G P θ (x t) (θHat t)) := by
      rw [← Real.sqrt_sq (Dynamics.configDiam_nonneg _ t),
        ← Real.sqrt_mul (div_nonneg zero_le_two hcP_pos.le)]
      exact Real.sqrt_le_sqrt hdiam_sq
    exact hdiam_sqrt.trans (mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt hV_le).trans hsqrt_rhs) (Real.sqrt_nonneg _))
  · intro i
    have hpe_sq : ‖WithLp.toLp 2 (paramErr (θHat t) θ i)‖ ^ 2 ≤
        quantizedConsensusLyapunov G P θ (x t) (θHat t) := by
      rw [EuclideanSpace.norm_sq_eq, quantizedConsensusLyapunov_def]
      have h1 : 0 ≤ stackVec (x t) ⬝ᵥ ((G.lapMatrix ℝ ⊗ₖ P) *ᵥ stackVec (x t)) := by
        simpa only [star_trivial] using
          (posSemidef_kronecker (G.posSemidef_lapMatrix ℝ)
            hP.posDef.posSemidef).dotProduct_mulVec_nonneg (stackVec (x t))
      have h2 : paramErr (θHat t) θ i ⬝ᵥ paramErr (θHat t) θ i ≤
          ∑ j : Fin n, paramErr (θHat t) θ j ⬝ᵥ paramErr (θHat t) θ j :=
        Finset.single_le_sum (fun j _ ↦ dotProduct_self_nonneg' _) (Finset.mem_univ i)
      have h3 : (∑ l : Fin m, ‖WithLp.toLp 2 (paramErr (θHat t) θ i) l‖ ^ 2) =
          paramErr (θHat t) θ i ⬝ᵥ paramErr (θHat t) θ i := by
        simp [dotProduct, sq, Real.norm_eq_abs]
      linarith
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact (Real.sqrt_le_sqrt hpe_sq).trans ((Real.sqrt_le_sqrt hV_le).trans hsqrt_rhs)

/-- **Exponential practical adaptive consensus for continuously stabilizable agent dynamics.**
Specializes `quantized_adaptive_consensus_exp_decay` to `P := areSolution hAB` for any
continuously stabilizable pair `(A, B)`. -/
theorem quantized_adaptive_consensus_exp_decay_of_stabilizable [NeZero n]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 2 ≤ n) (hG : G.Connected)
    {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin q) ℝ}
    (hAB : A.IsContinuousStabilizable B)
    {α : ℝ} (hα : 1 / (2 * G.algebraicConnectivity) ≤ α)
    {Φ : Fin n → ℝ → (Fin p → ℝ) → Matrix (Fin q) (Fin m) ℝ}
    (hΦ_cont : ∀ i : Fin n, Continuous (Function.uncurry (Φ i)))
    (hΦ_bdd : ∀ i : Fin n, Bornology.IsBounded (Set.range (Function.uncurry (Φ i))))
    {tHist : Fin n → Fin r → ℝ} {xHist : Fin n → Fin r → Fin p → ℝ}
    (hCond : IsConditionOne Φ tHist xHist) :
    ∃ C ≥ (0 : ℝ),
      ∀ {σ : ℝ}, 0 < σ →
      ∀ (θ : Fin n → Fin m → ℝ) (t₀ : ℝ)
        (x : ℝ → Fin n → Fin p → ℝ) (θHat : ℝ → Fin n → Fin m → ℝ),
      IsQuantizedConsensusKrasovskiiSol G A B (areSolution hAB) α σ Φ tHist xHist θ t₀ x θHat →
      ∀ t ≥ t₀,
        quantizedConsensusLyapunov G (areSolution hAB) θ (x t) (θHat t) ≤
          Real.exp (-quantizedDecayRate G (areSolution hAB) (NeZero.pos n) hCond * (t - t₀)) *
            quantizedConsensusLyapunov G (areSolution hAB) θ (x t₀) (θHat t₀) + C * σ ^ 2 ∧
        Dynamics.configDiam (fun i s ↦ WithLp.toLp 2 (x s i)) t ≤
          Real.sqrt
              (2 / (G.algebraicConnectivity * posDefMinBound (areSolution_spec hAB).posDef)) *
            (Real.exp
                (-(quantizedDecayRate G (areSolution hAB) (NeZero.pos n) hCond / 2) * (t - t₀)) *
              Real.sqrt (quantizedConsensusLyapunov G (areSolution hAB) θ (x t₀) (θHat t₀)) +
              Real.sqrt C * σ) ∧
        ∀ i : Fin n,
          ‖WithLp.toLp 2 (paramErr (θHat t) θ i)‖ ≤
            Real.exp
                (-(quantizedDecayRate G (areSolution hAB) (NeZero.pos n) hCond / 2) * (t - t₀)) *
              Real.sqrt (quantizedConsensusLyapunov G (areSolution hAB) θ (x t₀) (θHat t₀)) +
              Real.sqrt C * σ :=
  quantized_adaptive_consensus_exp_decay G hn hG (areSolution_spec hAB) hα hΦ_cont hΦ_bdd hCond

/-- **Non-degenerate three-agent unstable double-integrator benchmark witness.**
Verifies joint satisfiability of all hypotheses of `exists_quantizedConsensusKrasovskiiSol` and
`quantized_adaptive_consensus_exp_decay_of_stabilizable` on the complete graph on `Fin 3` with
unstable double-integrator dynamics $A = \begin{psmallmatrix} 0 & 1 \\ 0 & 0 \end{psmallmatrix}$,
$B = \begin{psmallmatrix} 0 \\ 1 \end{psmallmatrix}$, and nonlinear state-and-time-dependent
uncertainty regressors $\Phi_i(t, y) = 1 + \frac{1}{2} \sin(t + y_0)$. -/
theorem quantized_adaptive_consensus_double_integrator_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    let Φ : Fin 3 → ℝ → (Fin 2 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun _ t y ↦ Matrix.of fun _ _ ↦ 1 + (1 / 2 : ℝ) * Real.sin (t + y 0)
    let tHist : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 0
    let xHist : Fin 3 → Fin 1 → Fin 2 → ℝ := fun _ _ _ ↦ 0
    ∃ (hG : G.Connected) (hAB : A.IsContinuousStabilizable B)
      (hCond : IsConditionOne Φ tHist xHist),
      let α : ℝ := 1 / (2 * G.algebraicConnectivity)
      ∃ C ≥ (0 : ℝ),
        ∀ {σ : ℝ}, 0 < σ →
        ∀ (θ : Fin 3 → Fin 1 → ℝ) (t₀ : ℝ)
          (x₀ : Fin 3 → Fin 2 → ℝ) (θHat₀ : Fin 3 → Fin 1 → ℝ),
        ∃ (x : ℝ → Fin 3 → Fin 2 → ℝ) (θHat : ℝ → Fin 3 → Fin 1 → ℝ),
          x t₀ = x₀ ∧ θHat t₀ = θHat₀ ∧
          IsQuantizedConsensusKrasovskiiSol G A B (areSolution hAB) α σ Φ tHist xHist θ t₀ x θHat ∧
          ∀ t ≥ t₀,
            Dynamics.configDiam (fun i s ↦ WithLp.toLp 2 (x s i)) t ≤
              Real.sqrt
                  (2 / (G.algebraicConnectivity * posDefMinBound (areSolution_spec hAB).posDef)) *
                (Real.exp
                    (-(quantizedDecayRate G (areSolution hAB) (by decide) hCond / 2) * (t - t₀)) *
                  Real.sqrt (quantizedConsensusLyapunov G (areSolution hAB) θ x₀ θHat₀) +
                  Real.sqrt C * σ) := by
  intro G A B Φ tHist xHist
  have hG : G.Connected := SimpleGraph.connected_top
  have hctrl : A.IsControllable B := by
    rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro v
    have h0_mem : (fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else 0) ∈
        Matrix.reachableSubmodule A B := by
      rw [Matrix.mem_reachableSubmodule_iff_exists_control]
      exact ⟨2, fun k _ ↦ if k = 0 then 1 else 0, by
        ext i; fin_cases i <;>
          simp [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero,
            Matrix.mulVec, Matrix.mul_apply, A, B, dotProduct]⟩
    have h1_mem : (fun j : Fin 2 ↦ if j = 1 then (1 : ℝ) else 0) ∈
        Matrix.reachableSubmodule A B := by
      rw [Matrix.mem_reachableSubmodule_iff_exists_control]
      exact ⟨1, fun _ _ ↦ 1, by
        ext i; fin_cases i <;>
          simp [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero,
            Matrix.mulVec, B, dotProduct]⟩
    have hv_eq : v = v 0 • (fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else 0) +
        v 1 • (fun j : Fin 2 ↦ if j = 1 then (1 : ℝ) else 0) := by
      ext i; fin_cases i <;> simp
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0_mem) (Submodule.smul_mem _ _ h1_mem)
  have hAB : A.IsContinuousStabilizable B := hctrl.isContinuousStabilizable
  have hCond : IsConditionOne Φ tHist xHist := by
    rw [isConditionOne_iff_posDef_historyGram]; intro i
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (posSemidef_historyGram Φ tHist xHist i).isHermitian fun w hw ↦ ?_
    have hw0 : w 0 ≠ 0 := fun h0 ↦ hw (by ext j; fin_cases j; exact h0)
    have hval : w ⬝ᵥ (historyGram Φ tHist xHist i *ᵥ w) = (w 0) ^ 2 := by
      simp [historyGram_def, Φ, tHist, xHist, Matrix.mulVec, dotProduct, Matrix.mul_apply, sq]
    rw [star_trivial, hval]
    exact sq_pos_of_ne_zero hw0
  have hΦ_cont : ∀ i : Fin 3, Continuous (Function.uncurry (Φ i)) := fun _ ↦
    continuous_pi fun _ ↦ continuous_pi fun _ ↦
      continuous_const.add (continuous_const.mul
        (Real.continuous_sin.comp
          (continuous_fst.add ((continuous_apply 0).comp continuous_snd))))
  have hΦ_bdd : ∀ i : Fin 3, Bornology.IsBounded (Set.range (Function.uncurry (Φ i))) := fun i ↦ by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨2, ?_⟩
    rintro _ ⟨⟨t, y⟩, rfl⟩
    rw [mem_closedBall_zero_iff]
    refine (Matrix.norm_le_iff (by norm_num : (0 : ℝ) ≤ 2)).mpr fun _ _ ↦ ?_
    rw [Real.norm_eq_abs]
    dsimp only [Function.uncurry, Φ, Matrix.of_apply]
    have hsin := Real.abs_sin_le_one (t + y 0)
    linarith [abs_add_le (1 : ℝ) ((1 / 2 : ℝ) * Real.sin (t + y 0)),
      show |(1 / 2 : ℝ) * Real.sin (t + y 0)| ≤ 1 / 2 by rw [abs_mul]; norm_num; exact hsin]
  refine ⟨hG, hAB, hCond, ?_⟩
  dsimp only
  set α : ℝ := 1 / (2 * G.algebraicConnectivity)
  obtain ⟨C, hC_nn, hexp⟩ := quantized_adaptive_consensus_exp_decay_of_stabilizable
    G (by decide : 2 ≤ 3) hG hAB (le_rfl : 1 / (2 * G.algebraicConnectivity) ≤ α)
    hΦ_cont hΦ_bdd hCond
  refine ⟨C, hC_nn, fun {σ} hσ θ t₀ x₀ θHat₀ ↦ ?_⟩
  obtain ⟨x, θHat, hx0, hθ0, hSol⟩ := exists_quantizedConsensusKrasovskiiSol
    G A B (areSolution hAB) α hσ hΦ_cont hΦ_bdd tHist xHist θ t₀ x₀ θHat₀
  refine ⟨x, θHat, hx0, hθ0, hSol, fun t ht ↦ ?_⟩
  have hbound := (hexp hσ θ t₀ x θHat hSol t ht).2.1
  rwa [hx0, hθ0] at hbound

end Papers.arxiv_2506_07203
