module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avneet Kaur, Kirsten Morris, "State
   estimator design using Jordan based long short-term memory networks", arXiv:2502.04518,
   https://arxiv.org/abs/2502.04518. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04518.FeedforwardApprox

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Universal Approximation of State Estimators by Jordan Recurrent and LSTM Networks

This module formalizes Section 2 Theorem 2.11 (`main.tex:189–223`) and the Section 3 JLSTM
universal approximation claim (`main.tex:275`) of Avneet Kaur and Kirsten Morris, *State estimator
design using Jordan based long short-term memory networks* (`arXiv:2502.04518`), under standard
Lean axioms, strictly inside `namespace Papers.arxiv_2502_04518`:

- **Single-step JRN approximation**:
  `exists_jrn_step_approx_compact`.
- **Finite-horizon stability of continuous discrete-time estimators**:
  `exists_compact_delta_rollout_close`.
- **Theorem 2.11 (Sharp repaired uniform statement, `Continuous F`)**:
  `theorem_jrn_universal_approx_compact`,
  `theorem_jrn_universal_approx_dynamical_system`.
- **Theorem 2.11 (Single fixed trajectory, arbitrary measurable `F`)**:
  `theorem_jrn_universal_approx_fixed_trajectory`.
- **Theorem 2.11 (Counterexample to literal uniform measurable statement & non-vacuity)**:
  `counterexample_discontinuous_measurable_estimator_not_uniformly_approximable`,
  `exists_standing_hypotheses_witness`.
- **Section 3 (`main.tex:275`) — Exact JRN embedding into JLSTM and JLSTM universal approximation**:
  `exists_jlstm_gate_points`, `JordanRNParam.toJordanLSTM`,
  `JordanRNParam.rollout_toJordanLSTM_eq_toJordanRN`, `JordanRNParam.rollout_toJordanLSTM`,
  `theorem_jlstm_universal_approx_compact`, `theorem_jlstm_zero_init_universal_approx_compact`,
  `theorem_jlstm_zero_init_unit_universal_approx_compact`,
  `theorem_jlstm_zero_init_continuous_universal_approx_compact`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Topology

namespace Papers.arxiv_2502_04518

/-! ### Single-Step JRN Approximation and Finite-Horizon Stability -/

section StabilityAndStepApprox

private def pairToConcat {n m : ℕ} (p : (Fin n → ℝ) × (Fin m → ℝ)) : Fin (n + m) → ℝ :=
  Fin.append p.1 p.2

private def concatToPair {n m : ℕ} (z : Fin (n + m) → ℝ) : (Fin n → ℝ) × (Fin m → ℝ) :=
  (fun i ↦ z (Fin.castAdd m i), fun j ↦ z (Fin.natAdd n j))

private lemma concatToPair_pairToConcat {n m : ℕ} (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    concatToPair (pairToConcat p) = p := by
  ext i
  · simp [concatToPair, pairToConcat, Fin.append_left]
  · simp [concatToPair, pairToConcat, Fin.append_right]

private lemma continuous_pairToConcat {n m : ℕ} :
    Continuous (pairToConcat (n := n) (m := m)) := by
  refine continuous_pi fun k ↦ ?_
  refine Fin.addCases (motive := fun k ↦ Continuous fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
    pairToConcat p k) ?_ ?_ k
  · intro i
    have hfun : (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ pairToConcat p (Fin.castAdd m i)) =
        fun p ↦ p.1 i := by
      ext p; simp [pairToConcat, Fin.append_left]
    rw [hfun]
    exact (continuous_apply i).comp continuous_fst
  · intro j
    have hfun : (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ pairToConcat p (Fin.natAdd n j)) =
        fun p ↦ p.2 j := by
      ext p; simp [pairToConcat, Fin.append_right]
    rw [hfun]
    exact (continuous_apply j).comp continuous_snd

private lemma continuous_concatToPair {n m : ℕ} :
    Continuous (concatToPair (n := n) (m := m)) :=
  Continuous.prodMk
    (continuous_pi fun i ↦ continuous_apply (Fin.castAdd m i))
    (continuous_pi fun j ↦ continuous_apply (Fin.natAdd n j))

/-- Single-step uniform approximation on a compact set `K ⊆ ℝ^n × ℝ^m` by a `JordanRNParam`
in `JRN^{m, n}(σ)` for any activation function `σ` on `[a, b]` (`a < b`). -/
theorem exists_jrn_step_approx_compact {n m : ℕ} {a b : ℝ} (hab : a < b) {σ : ℝ → ℝ}
    (hσ : IsActivationFunction a b σ) {K : Set ((Fin n → ℝ) × (Fin m → ℝ))} (hK : IsCompact K)
    {F : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)} (hF : ContinuousOn F K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (hDim : ℕ) (net : JordanRNParam m hDim n),
      ∀ p ∈ K, dist (net.step σ p.1 p.2) (F p) < δ := by
  let K' : Set (Fin (n + m) → ℝ) := pairToConcat '' K
  have hK' : IsCompact K' := hK.image continuous_pairToConcat
  let F' : (Fin (n + m) → ℝ) → (Fin n → ℝ) := F ∘ concatToPair
  have hF' : ContinuousOn F' K' :=
    hF.comp continuous_concatToPair.continuousOn (by
      rintro _ ⟨p, hp, rfl⟩
      rwa [concatToPair_pairToConcat])
  have hsq : NeuralNetwork.IsSquashingOn a b σ :=
    (isActivationFunction_iff_isSquashingOn hab σ).mp hσ
  obtain ⟨hDim, W₁, b₁, W₂, happrox⟩ :=
    NeuralNetwork.exists_singleHiddenLayerMulti_squashing_approx_compact hsq hK' hF' (half_pos hδ)
  let net : JordanRNParam m hDim n :=
    { W_ax := Matrix.of fun k i ↦ W₁ k (Fin.castAdd m i)
      W_ay := Matrix.of fun k j ↦ W₁ k (Fin.natAdd n j)
      W_xa := W₂
      b := -b₁ }
  refine ⟨hDim, net, fun p hp ↦ ?_⟩
  have hp' : pairToConcat p ∈ K' := Set.mem_image_of_mem pairToConcat hp
  have hstep_eq :
      net.step σ p.1 p.2 =
        (NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize σ (pairToConcat p) := by
    rw [JordanRNParam.step_def, NeuralNetwork.ANN.realize_singleHiddenLayerMulti]
    ext l
    simp only [net, Matrix.mulVec, dotProduct, NeuralNetwork.multidimAct_apply, Pi.sub_apply,
      Pi.add_apply, Pi.neg_apply, Matrix.of_apply, pairToConcat]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2
    rw [Fin.sum_univ_add]
    have h1 : ∑ i : Fin n, W₁ k (Fin.castAdd m i) * Fin.append p.1 p.2 (Fin.castAdd m i) =
        ∑ i : Fin n, W₁ k (Fin.castAdd m i) * p.1 i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Fin.append_left]
    have h2 : ∑ j : Fin m, W₁ k (Fin.natAdd n j) * Fin.append p.1 p.2 (Fin.natAdd n j) =
        ∑ j : Fin m, W₁ k (Fin.natAdd n j) * p.2 j :=
      Finset.sum_congr rfl fun j _ ↦ by simp [Fin.append_right]
    rw [h1, h2]
    ring
  have hle : dist (net.step σ p.1 p.2) (F p) ≤ δ / 2 := by
    rw [dist_pi_le_iff (half_pos hδ).le]
    intro l
    rw [hstep_eq, Real.dist_eq]
    have hl := happrox (pairToConcat p) hp' l
    simpa [F', concatToPair_pairToConcat] using hl.le
  exact hle.trans_lt (half_lt_self hδ)

private def rolloutFin {n m : ℕ} (F : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)) :
    (T : ℕ) → (Fin n → ℝ) × (Fin T → Fin m → ℝ) → (Fin n → ℝ)
  | 0, p => p.1
  | T + 1, p => F (rolloutFin F T (p.1, fun t ↦ p.2 t.castSucc), p.2 (Fin.last T))

private lemma continuous_rolloutFin {n m : ℕ}
    {F : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)} (hF : Continuous F) :
    ∀ T : ℕ, Continuous (rolloutFin F T)
  | 0 => continuous_fst
  | T + 1 => by
    have hprev : Continuous (fun p : (Fin n → ℝ) × (Fin (T + 1) → Fin m → ℝ) ↦
        (p.1, fun t : Fin T ↦ p.2 t.castSucc)) :=
      Continuous.prodMk continuous_fst
        (continuous_pi fun t ↦ (continuous_apply t.castSucc).comp continuous_snd)
    have hlast : Continuous (fun p : (Fin n → ℝ) × (Fin (T + 1) → Fin m → ℝ) ↦
        p.2 (Fin.last T)) :=
      (continuous_apply (Fin.last T)).comp continuous_snd
    exact hF.comp (Continuous.prodMk ((continuous_rolloutFin hF T).comp hprev) hlast)

private lemma rolloutFin_eq_estimatorRollout {n m : ℕ}
    (F : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)) (xbar₀ : Fin n → ℝ) (y : ℕ → Fin m → ℝ) :
    ∀ T : ℕ, rolloutFin F T (xbar₀, fun t : Fin T ↦ y t) = estimatorRollout F xbar₀ y T
  | 0 => (estimatorRollout_zero F xbar₀ y).symm
  | T + 1 => by
    simp only [rolloutFin, estimatorRollout_succ, Fin.val_castSucc, Fin.val_last]
    rw [rolloutFin_eq_estimatorRollout F xbar₀ y T]

/-- **Finite-Horizon Perturbation Stability**: for any continuous estimator update
`F : ℝ^n × ℝ^m → ℝ^n`, compact initial-estimate set `K₀ ⊆ ℝ^n`, compact measurement set
`K_y ⊆ ℝ^m`, finite horizon `T`, and tolerance `ε > 0`, there exist a compact set
`K ⊆ ℝ^n × ℝ^m` and `δ > 0` such that any perturbed rollout `xhat : ℕ → ℝ^n` starting at
`xhat 0 = xbar₀` whose one-step residuals satisfy `dist (xhat (s + 1)) (F (xhat s, y s)) < δ`
whenever `(xhat s, y s) ∈ K` stays within `ε` of `estimatorRollout F xbar₀ y` for all `t ≤ T`,
uniformly over all `xbar₀ ∈ K₀` and all measurement sequences taking values in `K_y`. -/
theorem exists_compact_delta_rollout_close {n m : ℕ}
    {F : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)} (hF : Continuous F)
    {K₀ : Set (Fin n → ℝ)} (hK₀ : IsCompact K₀)
    {K_y : Set (Fin m → ℝ)} (hK_y : IsCompact K_y) :
    ∀ (T : ℕ) {ε : ℝ}, 0 < ε →
      ∃ (K : Set ((Fin n → ℝ) × (Fin m → ℝ))) (δ : ℝ),
        IsCompact K ∧ 0 < δ ∧
          ∀ xbar₀ ∈ K₀, ∀ y : ℕ → Fin m → ℝ, (∀ t < T, y t ∈ K_y) →
            ∀ xhat : ℕ → Fin n → ℝ, xhat 0 = xbar₀ →
              (∀ s < T, (xhat s, y s) ∈ K → dist (xhat (s + 1)) (F (xhat s, y s)) < δ) →
              ∀ t ≤ T, dist (estimatorRollout F xbar₀ y t) (xhat t) < ε
  | 0, ε, hε =>
    ⟨∅, 1, isCompact_empty, zero_lt_one, fun xbar₀ _ _ _ xhat hx0 _ t ht ↦ by
      have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
      subst ht0
      simpa [hx0] using hε⟩
  | T + 1, ε, hε => by
    let K_seq : Set (Fin T → Fin m → ℝ) := Set.pi Set.univ fun _ : Fin T ↦ K_y
    have hK_seq : IsCompact K_seq := isCompact_univ_pi fun _ ↦ hK_y
    let S_T : Set (Fin n → ℝ) := rolloutFin F T '' (K₀ ×ˢ K_seq)
    have hS_T : IsCompact S_T := (hK₀.prod hK_seq).image (continuous_rolloutFin hF T)
    obtain ⟨R, hR⟩ := hS_T.isBounded.subset_closedBall (0 : Fin n → ℝ)
    let R' : ℝ := max R 0
    have hS_T_sub : S_T ⊆ closedBall (0 : Fin n → ℝ) R' :=
      hR.trans (closedBall_subset_closedBall (le_max_left R 0))
    let K_step : Set ((Fin n → ℝ) × (Fin m → ℝ)) := closedBall (0 : Fin n → ℝ) (R' + 1) ×ˢ K_y
    have hK_step : IsCompact K_step := (isCompact_closedBall (0 : Fin n → ℝ) (R' + 1)).prod hK_y
    have huc : UniformContinuousOn F K_step :=
      hK_step.uniformContinuousOn_of_continuous hF.continuousOn
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
    let η : ℝ := min (min η₁ 1) ε
    have hη_pos : 0 < η := lt_min (lt_min hη₁_pos zero_lt_one) hε
    obtain ⟨K_prev, δ_prev, hK_prev, hδ_prev_pos, hIH⟩ :=
      exists_compact_delta_rollout_close hF hK₀ hK_y T hη_pos
    refine ⟨K_prev ∪ K_step, min δ_prev (ε / 2), hK_prev.union hK_step,
      lt_min hδ_prev_pos (half_pos hε), fun xbar₀ hxbar₀ y hy xhat hx0 hstep t ht ↦ ?_⟩
    have hstep_prev : ∀ s < T, (xhat s, y s) ∈ K_prev →
        dist (xhat (s + 1)) (F (xhat s, y s)) < δ_prev := fun s hs hmem ↦
      (hstep s (Nat.lt_succ_of_lt hs) (Or.inl hmem)).trans_le (min_le_left _ _)
    have hy_prev : ∀ s < T, y s ∈ K_y := fun s hs ↦ hy s (Nat.lt_succ_of_lt hs)
    rcases Nat.lt_or_eq_of_le ht with hlt | rfl
    · have hleT : t ≤ T := Nat.lt_succ_iff.mp hlt
      exact (hIH xbar₀ hxbar₀ y hy_prev xhat hx0 hstep_prev t hleT).trans_le (min_le_right _ _)
    · have hdistT : dist (estimatorRollout F xbar₀ y T) (xhat T) < η :=
        hIH xbar₀ hxbar₀ y hy_prev xhat hx0 hstep_prev T le_rfl
      have hdistT_lt_one : dist (estimatorRollout F xbar₀ y T) (xhat T) < 1 :=
        hdistT.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hdistT_lt_η₁ : dist (estimatorRollout F xbar₀ y T) (xhat T) < η₁ :=
        hdistT.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hxbarT_mem : estimatorRollout F xbar₀ y T ∈ S_T := by
        refine ⟨(xbar₀, fun s : Fin T ↦ y s), ⟨hxbar₀, fun s _ ↦ hy_prev s s.isLt⟩, ?_⟩
        exact rolloutFin_eq_estimatorRollout F xbar₀ y T
      have hxbarT_ball : estimatorRollout F xbar₀ y T ∈ closedBall (0 : Fin n → ℝ) R' :=
        hS_T_sub hxbarT_mem
      have hxhatT_ball : xhat T ∈ closedBall (0 : Fin n → ℝ) (R' + 1) := by
        rw [mem_closedBall] at hxbarT_ball ⊢
        calc dist (xhat T) 0
            ≤ dist (xhat T) (estimatorRollout F xbar₀ y T) +
              dist (estimatorRollout F xbar₀ y T) 0 := dist_triangle _ _ _
          _ = dist (estimatorRollout F xbar₀ y T) (xhat T) +
              dist (estimatorRollout F xbar₀ y T) 0 := by rw [dist_comm]
          _ ≤ 1 + R' := add_le_add hdistT_lt_one.le hxbarT_ball
          _ = R' + 1 := add_comm _ _
      have hxbarT_ball' : estimatorRollout F xbar₀ y T ∈ closedBall (0 : Fin n → ℝ) (R' + 1) :=
        closedBall_subset_closedBall (by linarith) hxbarT_ball
      have hyT_mem : y T ∈ K_y := hy T (Nat.lt_succ_self T)
      have hp1 : (estimatorRollout F xbar₀ y T, y T) ∈ K_step := ⟨hxbarT_ball', hyT_mem⟩
      have hp2 : (xhat T, y T) ∈ K_step := ⟨hxhatT_ball, hyT_mem⟩
      have hp_dist : dist (estimatorRollout F xbar₀ y T, y T) (xhat T, y T) < η₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hdistT_lt_η₁
      have hF_close :
          dist (F (estimatorRollout F xbar₀ y T, y T)) (F (xhat T, y T)) < ε / 2 :=
        hη₁ _ hp1 _ hp2 hp_dist
      have hG_close : dist (F (xhat T, y T)) (xhat (T + 1)) < ε / 2 := by
        rw [dist_comm]
        exact (hstep T (Nat.lt_succ_self T) (Or.inr hp2)).trans_le (min_le_right _ _)
      simp only [estimatorRollout_succ]
      calc dist (F (estimatorRollout F xbar₀ y T, y T)) (xhat (T + 1))
          ≤ dist (F (estimatorRollout F xbar₀ y T, y T)) (F (xhat T, y T)) +
            dist (F (xhat T, y T)) (xhat (T + 1)) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hF_close hG_close
        _ = ε := add_halves ε

end StabilityAndStepApprox

/-! ### Theorem 2.11: Universal Approximation of State Estimators Using JRNs -/

section JRNUniversalApproximation

/-- **Theorem 2.11 (Sharp Repaired Uniform Version, `main.tex:189–223`)**: for any continuous
state estimator `F : ℝ^n × ℝ^m → ℝ^n`, compact initial-estimate set `K₀ ⊆ ℝ^n`, compact
measurement set `K_y ⊆ ℝ^m`, finite horizon `T`, non-degenerate activation function
`IsActivationFunction a b σ` (`a < b`), and `ε > 0`, there exists a Jordan recurrent neural
network `net : JordanRNParam m hDim n` (in `JRN^{m, n}(σ)`) whose rollout approximates
`estimatorRollout F` uniformly within `ε` in `ℓ^∞` norm across all `t ≤ T`, all `xbar₀ ∈ K₀`, and
all measurement sequences taking values in `K_y`. -/
theorem theorem_jrn_universal_approx_compact {n m : ℕ} {a b : ℝ} (hab : a < b) {σ : ℝ → ℝ}
    (hσ : IsActivationFunction a b σ)
    {F : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)} (hF : Continuous F)
    {K₀ : Set (Fin n → ℝ)} (hK₀ : IsCompact K₀)
    {K_y : Set (Fin m → ℝ)} (hK_y : IsCompact K_y)
    (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (hDim : ℕ) (net : JordanRNParam m hDim n),
      ∀ xbar₀ ∈ K₀, ∀ y : ℕ → Fin m → ℝ, (∀ t < T, y t ∈ K_y) →
        ∀ t ≤ T, dist (estimatorRollout F xbar₀ y t) (net.rollout σ xbar₀ y t) < ε := by
  obtain ⟨K, δ, hK, hδ, hstab⟩ := exists_compact_delta_rollout_close hF hK₀ hK_y T hε
  obtain ⟨hDim, net, hstep⟩ := exists_jrn_step_approx_compact hab hσ hK hF.continuousOn hδ
  refine ⟨hDim, net, fun xbar₀ hxbar₀ y hy t ht ↦ ?_⟩
  exact hstab xbar₀ hxbar₀ y hy (net.rollout σ xbar₀ y) (net.rollout_zero σ xbar₀ y)
    (fun s _ hmem ↦ by rw [net.rollout_succ]; exact hstep _ hmem) t ht

/-- **Theorem 2.11 (Dynamical System Formulation, Eq. (6), `main.tex:189–200`)**: for a
discrete-time dynamical system `x^{(t+1)} = f(x^{(t)})`, `y^{(t)} = h(x^{(t)})` with continuous
`f` and `h`, any continuous state estimator `x̄^{(t+1)} = F(x̄^{(t)}, y^{(t)})`, compact sets of
true and initial-estimated states `K_x, K_xbar ⊆ ℝ^n`, finite horizon `T`, non-degenerate
activation function `σ` (`a < b`), and `ε > 0`, there exists a JRN in `JRN^{m, n}(σ)`
approximating `x̄^{(t)}` within `ε` in `ℓ^∞` norm for all `t ≤ T`, uniformly over `K_x × K_xbar`.
-/
theorem theorem_jrn_universal_approx_dynamical_system {n m : ℕ}
    (sys : DiscreteStateSpaceSystem n m) (hf : Continuous sys.f) (hh : Continuous sys.h)
    {a b : ℝ} (hab : a < b) {σ : ℝ → ℝ} (hσ : IsActivationFunction a b σ)
    {F : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)} (hF : Continuous F)
    {K_x K_xbar : Set (Fin n → ℝ)} (hK_x : IsCompact K_x) (hK_xbar : IsCompact K_xbar)
    (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (hDim : ℕ) (net : JordanRNParam m hDim n),
      ∀ x₀ ∈ K_x, ∀ xbar₀ ∈ K_xbar, ∀ t ≤ T,
        dist (estimatorRollout F xbar₀ (sys.detMeasSeq x₀) t)
          (net.rollout σ xbar₀ (sys.detMeasSeq x₀) t) < ε := by
  have hstate_cont : ∀ t : ℕ, Continuous (fun x₀ : Fin n → ℝ ↦ sys.detStateSeq x₀ t) := fun t ↦ by
    induction t with
    | zero =>
      have hfun : (fun x₀ : Fin n → ℝ ↦ sys.detStateSeq x₀ 0) = id :=
        funext fun x₀ ↦ sys.detStateSeq_zero x₀
      rw [hfun]
      exact continuous_id
    | succ s ih =>
      have hfun : (fun x₀ : Fin n → ℝ ↦ sys.detStateSeq x₀ (s + 1)) =
          sys.f ∘ fun x₀ ↦ sys.detStateSeq x₀ s :=
        funext fun x₀ ↦ sys.detStateSeq_succ x₀ s
      rw [hfun]
      exact hf.comp ih
  have hmeas_cont : ∀ t : ℕ, Continuous (fun x₀ : Fin n → ℝ ↦ sys.detMeasSeq x₀ t) := fun t ↦ by
    have hfun : (fun x₀ : Fin n → ℝ ↦ sys.detMeasSeq x₀ t) =
        sys.h ∘ fun x₀ ↦ sys.detStateSeq x₀ t :=
      funext fun x₀ ↦ sys.detMeasSeq_apply x₀ t
    rw [hfun]
    exact hh.comp (hstate_cont t)
  let K_y : Set (Fin m → ℝ) := ⋃ t : Fin T, (fun x₀ ↦ sys.detMeasSeq x₀ t) '' K_x
  have hK_y : IsCompact K_y :=
    isCompact_iUnion fun t : Fin T ↦ hK_x.image (hmeas_cont t)
  obtain ⟨hDim, net, happrox⟩ :=
    theorem_jrn_universal_approx_compact hab hσ hF hK_xbar hK_y T hε
  refine ⟨hDim, net, fun x₀ hx₀ xbar₀ hxbar₀ t ht ↦ ?_⟩
  refine happrox xbar₀ hxbar₀ (sys.detMeasSeq x₀) (fun s hs ↦ ?_) t ht
  exact Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Set.mem_image_of_mem _ hx₀⟩

/-- **Theorem 2.11 (Single Fixed Trajectory Version, Arbitrary `F`)**: for a single fixed
initial state `x₀`, initial estimate `xbar₀`, finite horizon `T`, and any (possibly discontinuous
or merely measurable) estimator `F : ℝ^n × ℝ^m → ℝ^n`, the finite trajectory
`(x̄^{(t)})_{t ≤ T}` can be approximated within any `ε > 0` by a JRN in `JRN^{m, n}(σ)`. -/
theorem theorem_jrn_universal_approx_fixed_trajectory {n m : ℕ}
    (sys : DiscreteStateSpaceSystem n m)
    {a b : ℝ} (hab : a < b) {σ : ℝ → ℝ} (hσ : IsActivationFunction a b σ)
    (F : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ))
    (x₀ xbar₀ : Fin n → ℝ) (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (hDim : ℕ) (net : JordanRNParam m hDim n),
      ∀ t ≤ T,
        dist (estimatorRollout F xbar₀ (sys.detMeasSeq x₀) t)
          (net.rollout σ xbar₀ (sys.detMeasSeq x₀) t) < ε := by
  classical
  let y : ℕ → Fin m → ℝ := sys.detMeasSeq x₀
  let P : Finset ((Fin n → ℝ) × (Fin m → ℝ)) :=
    Finset.univ.image fun t : Fin T ↦ (estimatorRollout F xbar₀ y t, y t)
  have hexG : ∃ G : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ),
      Continuous G ∧ ∀ p ∈ P, G p = F p := by
    let pairs : Finset (((Fin n → ℝ) × (Fin m → ℝ)) × ((Fin n → ℝ) × (Fin m → ℝ))) :=
      (P ×ˢ P).filter fun q ↦ q.1 ≠ q.2
    by_cases hpairs : pairs.Nonempty
    · let r : ℝ := pairs.inf' hpairs fun q ↦ dist q.1 q.2
      have hr_pos : 0 < r := by
        rw [Finset.lt_inf'_iff]
        intro q hq
        exact dist_pos.mpr (Finset.mem_filter.mp hq).2
      let G : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) :=
        fun z ↦ ∑ p ∈ P, max (0 : ℝ) (1 - dist z p / r) • F p
      refine ⟨G, ?_, fun q hq ↦ ?_⟩
      · dsimp only [G]
        refine Finset.induction_on P (by simp [continuous_const]) fun p S hpS ih ↦ ?_
        have hfun : (fun z : (Fin n → ℝ) × (Fin m → ℝ) ↦
            ∑ q ∈ insert p S, max (0 : ℝ) (1 - dist z q / r) • F q) =
            fun z ↦ max (0 : ℝ) (1 - dist z p / r) • F p +
              ∑ q ∈ S, max (0 : ℝ) (1 - dist z q / r) • F q :=
          funext fun z ↦ Finset.sum_insert hpS
        rw [hfun]
        have hphi : Continuous fun z : (Fin n → ℝ) × (Fin m → ℝ) ↦
            max (0 : ℝ) (1 - dist z p / r) :=
          continuous_const.max
            (continuous_const.sub ((continuous_id.dist continuous_const).div_const r))
        exact (hphi.smul continuous_const).add ih
      · dsimp only [G]
        rw [Finset.sum_eq_single q]
        · simp [dist_self]
        · intro p hp hpq
          have hmem : (q, p) ∈ pairs :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq, hp⟩, hpq.symm⟩
          have hr_le : r ≤ dist q p := Finset.inf'_le (fun u ↦ dist u.1 u.2) hmem
          have hdiv : 1 ≤ dist q p / r := (one_le_div hr_pos).mpr hr_le
          have hmax : max (0 : ℝ) (1 - dist q p / r) = 0 := max_eq_left (by linarith)
          rw [hmax, zero_smul]
        · intro hq'
          exact absurd hq hq'
    · rcases P.eq_empty_or_nonempty with hP | ⟨p₀, hp₀⟩
      · exact ⟨fun _ ↦ 0, continuous_const, fun p hp ↦ by
          rw [hP] at hp; exact absurd hp (Finset.notMem_empty _)⟩
      · refine ⟨fun _ ↦ F p₀, continuous_const, fun p hp ↦ ?_⟩
        have hpeq : p = p₀ := by
          by_contra hne
          exact hpairs ⟨(p, p₀), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hp₀⟩, hne⟩⟩
        rw [hpeq]
  obtain ⟨G, hG_cont, hG_eq⟩ := hexG
  have hroll_eq : ∀ t ≤ T, estimatorRollout G xbar₀ y t = estimatorRollout F xbar₀ y t := by
    intro t ht
    induction t with
    | zero => simp [estimatorRollout_zero]
    | succ s ih =>
      have hs : s < T := Nat.lt_of_succ_le ht
      simp only [estimatorRollout_succ]
      rw [ih (Nat.le_of_lt hs)]
      exact hG_eq _ (Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_univ _, rfl⟩)
  let K_y : Set (Fin m → ℝ) := (Finset.univ.image fun t : Fin T ↦ y t : Set (Fin m → ℝ))
  have hK_y : IsCompact K_y := Finset.finite_toSet _ |>.isCompact
  obtain ⟨hDim, net, happrox⟩ :=
    theorem_jrn_universal_approx_compact hab hσ hG_cont isCompact_singleton hK_y T hε
  refine ⟨hDim, net, fun t ht ↦ ?_⟩
  rw [← hroll_eq t ht]
  refine happrox xbar₀ (Set.mem_singleton xbar₀) y (fun s hs ↦ ?_) t ht
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_univ _, rfl⟩)

end JRNUniversalApproximation

/-! ### Counterexample (Discontinuous Measurable `F`) and Non-Vacuity Witness -/

section CounterexampleAndNonVacuity

/-- **Discrepancy Counterexample (Theorem 2.11, `main.tex:189–215`)**:
Theorem 2.11 states only that `F : ℝ^n × ℝ^m → ℝ^n` is Borel measurable, yet its proof invokes
uniform `sup`-norm approximation on a compact set `K` (Eq. (7)) and then continuity of `F`
(`main.tex:207, 218`). Under all standing hypotheses (`n = m = 1`, `T = 1`, continuously
differentiable dynamics `f = h = id`, continuous `[0, 1]`-activation `σ = Real.sigmoid`, compact
initial set `K₀ = [-1, 1]`), the Borel-measurable step estimator
`F (x, _) _ = if 0 ≤ x 0 then 1 else 0` cannot be uniformly approximated within `1 / 2` on `K₀`
by any continuous JRN in `JRN^{1, 1}(Real.sigmoid)` (already at `t = 1`). -/
theorem counterexample_discontinuous_measurable_estimator_not_uniformly_approximable :
    let sys : DiscreteStateSpaceSystem 1 1 := ⟨id, id⟩
    let F : (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
      fun p _ ↦ if 0 ≤ p.1 0 then 1 else 0
    let K₀ : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ : Fin 1 ↦ Icc (-1 : ℝ) 1
    Continuous sys.f ∧ Continuous sys.h ∧ Measurable F ∧ IsCompact K₀ ∧
      IsUnitActivationFunction Real.sigmoid ∧ Continuous Real.sigmoid ∧
      ¬ ∃ (hDim : ℕ) (net : JordanRNParam 1 hDim 1),
          ∀ x₀ ∈ K₀,
            dist (estimatorRollout F x₀ (sys.detMeasSeq x₀) 1)
              (net.rollout Real.sigmoid x₀ (sys.detMeasSeq x₀) 1) < 1 / 2 := by
  intro sys F K₀
  refine ⟨continuous_id, continuous_id, ?_, isCompact_univ_pi fun _ ↦ isCompact_Icc,
    (isUnitActivationFunction_iff_isSquashing Real.sigmoid).mpr NeuralNetwork.isSquashing_sigmoid,
    (NeuralNetwork.contDiff_sigmoid' (k := 0)).continuous, ?_⟩
  · refine measurable_pi_iff.mpr fun _ ↦ ?_
    have hset : MeasurableSet {p : (Fin 1 → ℝ) × (Fin 1 → ℝ) | (0 : ℝ) ≤ p.1 0} :=
      measurableSet_le measurable_const ((measurable_pi_apply 0).comp measurable_fst)
    exact measurable_const.ite hset measurable_const
  · rintro ⟨hDim, net, happrox⟩
    let g : ℝ → ℝ := fun s ↦ net.step Real.sigmoid (fun _ ↦ s) (fun _ ↦ s) 0
    have hg_cont : Continuous g := by
      have hvec : Continuous (fun s : ℝ ↦ (fun _ : Fin 1 ↦ s)) :=
        continuous_pi fun _ ↦ continuous_id
      have hstep_cont : Continuous (fun s : ℝ ↦ net.step Real.sigmoid (fun _ ↦ s) (fun _ ↦ s)) := by
        have hfun : (fun s : ℝ ↦ net.step Real.sigmoid (fun _ ↦ s) (fun _ ↦ s)) =
            fun s ↦ net.toANN.realize Real.sigmoid
              (Fin.append (fun _ : Fin 1 ↦ s) (fun _ : Fin 1 ↦ s)) := by
          ext s j
          exact (congrFun (net.realize_toANN Real.sigmoid _ _) j).symm
        rw [hfun]
        have hsig_cont : Continuous Real.sigmoid :=
          (NeuralNetwork.contDiff_sigmoid' (k := 0)).continuous
        exact (net.toANN.continuous_realize hsig_cont).comp
          (continuous_pairToConcat.comp (Continuous.prodMk hvec hvec))
      exact (continuous_apply 0).comp hstep_cont
    have h0_mem : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ K₀ := fun _ _ ↦ ⟨by norm_num, by norm_num⟩
    have h0 := happrox (fun _ ↦ 0) h0_mem
    have h0_coord : |1 - g 0| < 1 / 2 := by
      have hle := dist_le_pi_dist (estimatorRollout F (fun _ ↦ 0) (sys.detMeasSeq fun _ ↦ 0) 1)
        (net.rollout Real.sigmoid (fun _ ↦ 0) (sys.detMeasSeq fun _ ↦ 0) 1) 0
      have hlt := lt_of_le_of_lt hle h0
      simpa [F, g, sys, Real.dist_eq] using hlt
    have hg0_pos : 1 / 2 < g 0 := by
      have := (abs_lt.mp h0_coord).2
      linarith
    have hten : Tendsto (fun k : ℕ ↦ g (-1 / ((k : ℝ) + 1))) atTop (𝓝 (g 0)) := by
      have harg : Tendsto (fun k : ℕ ↦ (-1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        simpa [neg_div, neg_zero] using h1.neg
      exact (hg_cont.tendsto 0).comp harg
    obtain ⟨k, hk⟩ := (hten.eventually (lt_mem_nhds hg0_pos)).exists
    let s : ℝ := -1 / ((k : ℝ) + 1)
    have hs_neg : s < 0 := by dsimp [s]; exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
    have hs_ge : -1 ≤ s := by
      dsimp [s]
      rw [neg_div, neg_le_neg_iff]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    have hs_mem : (fun _ : Fin 1 ↦ s) ∈ K₀ := fun _ _ ↦ ⟨hs_ge, hs_neg.le.trans zero_le_one⟩
    have hs := happrox (fun _ ↦ s) hs_mem
    have hs_coord : |0 - g s| < 1 / 2 := by
      have hle := dist_le_pi_dist (estimatorRollout F (fun _ ↦ s) (sys.detMeasSeq fun _ ↦ s) 1)
        (net.rollout Real.sigmoid (fun _ ↦ s) (sys.detMeasSeq fun _ ↦ s) 1) 0
      have hlt := lt_of_le_of_lt hle hs
      simpa [F, g, sys, Real.dist_eq, not_le.mpr hs_neg] using hlt
    have : g s < 1 / 2 := by
      have := (abs_lt.mp hs_coord).1
      linarith
    linarith

/-- **Non-Vacuity Witness**: all standing hypotheses of the repaired Theorem 2.11 are jointly
inhabited on a genuine nonlinear 2D state-space system (Euler-discretized damped pendulum
`x₁' = x₁ + 0.01 x₂`, `x₂' = x₂ - 0.01 (9.8 sin x₁ + 0.45 x₂)`, `y = x₁`), a continuous nonlinear
innovation estimator `F`, compact initial-state boxes `[-2, 2]^2`, and `Real.sigmoid`. -/
theorem exists_standing_hypotheses_witness :
    ∃ (sys : DiscreteStateSpaceSystem 2 1)
      (F : (Fin 2 → ℝ) × (Fin 1 → ℝ) → (Fin 2 → ℝ))
      (K_x K_xbar : Set (Fin 2 → ℝ))
      (σ : ℝ → ℝ),
      Continuous sys.f ∧ Continuous sys.h ∧ Continuous F ∧
      IsCompact K_x ∧ K_x.Nonempty ∧ IsCompact K_xbar ∧ K_xbar.Nonempty ∧
      IsUnitActivationFunction σ ∧ Continuous σ ∧
      sys.f ![1, 0] ≠ ![1, 0] := by
  let sys : DiscreteStateSpaceSystem 2 1 :=
    { f := fun x ↦ ![x 0 + (1 / 100 : ℝ) * x 1,
        x 1 - (1 / 100 : ℝ) * ((98 / 10 : ℝ) * Real.sin (x 0) + (45 / 100 : ℝ) * x 1)]
      h := fun x ↦ ![x 0] }
  let F : (Fin 2 → ℝ) × (Fin 1 → ℝ) → (Fin 2 → ℝ) :=
    fun p ↦ ![sys.f p.1 0 + (1 / 2 : ℝ) * (p.2 0 - p.1 0), sys.f p.1 1]
  let box : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Icc (-2 : ℝ) 2
  have hf_cont : Continuous sys.f := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · dsimp only [sys, Matrix.cons_val_zero, Matrix.cons_val_one]
      fun_prop
    · dsimp only [sys, Matrix.cons_val_zero, Matrix.cons_val_one]
      fun_prop
  have hh_cont : Continuous sys.h := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    dsimp only [sys, Matrix.cons_val_zero]
    fun_prop
  have hF_cont : Continuous F := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · dsimp only [F, Matrix.cons_val_zero, Matrix.cons_val_one]
      fun_prop
    · dsimp only [F, Matrix.cons_val_zero, Matrix.cons_val_one]
      fun_prop
  have hbox_comp : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hbox_ne : box.Nonempty := ⟨0, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩
  refine ⟨sys, F, box, box, Real.sigmoid, hf_cont, hh_cont, hF_cont, hbox_comp, hbox_ne,
    hbox_comp, hbox_ne,
    (isUnitActivationFunction_iff_isSquashing Real.sigmoid).mpr NeuralNetwork.isSquashing_sigmoid,
    (NeuralNetwork.contDiff_sigmoid' (k := 0)).continuous, ?_⟩
  intro heq
  have h1 := congrFun heq 1
  simp only [sys, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, add_zero, zero_sub] at h1
  have hsin : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
  linarith

end CounterexampleAndNonVacuity

/-! ### Section 3 (`main.tex:275`): Exact JRN Embedding into JLSTM and JLSTM UAT -/

section JLSTMUniversalApproximation

private lemma tanh_ne_zero_of_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.tanh x ≠ 0 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  refine div_ne_zero ?_ (Real.cosh_pos x).ne'
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have hpos : 0 < Real.sinh (-x) := Real.sinh_pos_iff.mpr (neg_pos.mpr hlt)
    rw [Real.sinh_neg] at hpos
    linarith
  · exact absurd rfl hx
  · exact (Real.sinh_pos_iff.mpr hgt).ne'

/-- Equilibrium cell state `c_eq = (σ(r_i) / (1 - σ(r_f))) * tanh 1` satisfying
`σ(r_f) * c_eq + σ(r_i) * tanh 1 = c_eq`. -/
def jlstmEquilibriumCell (σ : ℝ → ℝ) (rf ri : ℝ) : ℝ :=
  (σ ri / (1 - σ rf)) * Real.tanh 1

lemma jlstmEquilibriumCell_def (σ : ℝ → ℝ) (rf ri : ℝ) :
    jlstmEquilibriumCell σ rf ri = (σ ri / (1 - σ rf)) * Real.tanh 1 := by rfl

lemma jlstmEquilibriumCell_ne_zero {σ : ℝ → ℝ} {rf ri : ℝ} (hf : σ rf ≠ 1) (hi : σ ri ≠ 0) :
    jlstmEquilibriumCell σ rf ri ≠ 0 := by
  dsimp [jlstmEquilibriumCell]
  have ht1 : Real.tanh 1 ≠ 0 := tanh_ne_zero_of_ne_zero one_ne_zero
  have hden : 1 - σ rf ≠ 0 := sub_ne_zero.mpr hf.symm
  exact mul_ne_zero (div_ne_zero hi hden) ht1

/-- Every non-degenerate activation function `IsActivationFunction a b σ` (`a < b`) attains values
`σ(r_f) ≠ 1` and `σ(r_i) ≠ 0`. -/
theorem exists_jlstm_gate_points {a b : ℝ} (hab : a < b) {σ : ℝ → ℝ}
    (hσ : IsActivationFunction a b σ) :
    ∃ rf ri : ℝ, σ rf ≠ 1 ∧ σ ri ≠ 0 := by
  obtain ⟨_, _, hσ_bot, hσ_top⟩ := (isActivationFunction_def a b σ).mp hσ
  have hrf : ∃ rf : ℝ, σ rf ≠ 1 := by
    by_cases ha1 : a < 1
    · obtain ⟨rf, hlt⟩ := (hσ_bot.eventually (Iio_mem_nhds ha1)).exists
      exact ⟨rf, ne_of_lt hlt⟩
    · have hb1 : 1 < b := lt_of_le_of_lt (not_lt.mp ha1) hab
      obtain ⟨rf, hgt⟩ := (hσ_top.eventually (Ioi_mem_nhds hb1)).exists
      exact ⟨rf, ne_of_gt hgt⟩
  have hri : ∃ ri : ℝ, σ ri ≠ 0 := by
    by_cases ha0 : a < 0
    · obtain ⟨ri, hlt⟩ := (hσ_bot.eventually (Iio_mem_nhds ha0)).exists
      exact ⟨ri, ne_of_lt hlt⟩
    · have hb0 : 0 < b := lt_of_le_of_lt (not_lt.mp ha0) hab
      obtain ⟨ri, hgt⟩ := (hσ_top.eventually (Ioi_mem_nhds hb0)).exists
      exact ⟨ri, ne_of_gt hgt⟩
  obtain ⟨rf, hrf'⟩ := hrf
  obtain ⟨ri, hri'⟩ := hri
  exact ⟨rf, ri, hrf', hri'⟩

/-- Embed any `JordanRNParam m hDim n` exactly into a `JordanLSTM m hDim n` (Section 3,
`main.tex:254–275`) using forget-gate bias `r_f` (`σ(r_f) ≠ 1`) and input-gate bias `r_i`
(`σ(r_i) ≠ 0`). With constant equilibrium cell state `c₀ = fun _ ↦ jlstmEquilibriumCell σ rf ri`,
the cell state remains invariant and the JLSTM output coincides identically with the embedded JRN at
every time step. -/
def JordanRNParam.toJordanLSTM {m hDim n : ℕ} (net : JordanRNParam m hDim n)
    (σ : ℝ → ℝ) (rf ri : ℝ) : JordanLSTM m hDim n where
  W_fy := 0
  W_fx := 0
  b_f := fun _ ↦ rf
  W_iy := 0
  W_ix := 0
  b_i := fun _ ↦ ri
  W_oy := net.W_ay
  W_ox := net.W_ax
  b_o := -net.b
  W_cy := 0
  W_cx := 0
  b_c := fun _ ↦ 1
  W_xa := (Real.tanh (jlstmEquilibriumCell σ rf ri))⁻¹ • net.W_xa
  b_x := 0

lemma JordanRNParam.toJordanLSTM_W_xa {m hDim n : ℕ} (net : JordanRNParam m hDim n)
    (σ : ℝ → ℝ) (rf ri : ℝ) :
    (net.toJordanLSTM σ rf ri).W_xa =
      (Real.tanh (jlstmEquilibriumCell σ rf ri))⁻¹ • net.W_xa := by rfl

/-- **Exact JRN-in-JLSTM Realization (Eq. (9) = Eq. (3), `main.tex:275`)**: for any
`net : JordanRNParam m hDim n` and any `σ` with `σ(r_f) ≠ 1` and `σ(r_i) ≠ 0`, the `JordanLSTM`
constructed by `net.toJordanLSTM σ rf ri` initialized at `c₀ = fun _ ↦ jlstmEquilibriumCell σ rf ri`
produces the exact same state-estimate trajectory as `net.toJordanRN.rollout σ` along any
measurement sequence `y`. -/
theorem JordanRNParam.rollout_toJordanLSTM_eq_toJordanRN {m hDim n : ℕ}
    (net : JordanRNParam m hDim n) {σ : ℝ → ℝ} {rf ri : ℝ} (hf : σ rf ≠ 1) (hi : σ ri ≠ 0)
    (x₀ : Fin n → ℝ) (y : ℕ → Fin m → ℝ) (t : ℕ) :
    (net.toJordanLSTM σ rf ri).rollout σ x₀ (fun _ ↦ jlstmEquilibriumCell σ rf ri) y t =
      net.toJordanRN.rollout σ x₀ y t := by
  let c₀ : Fin hDim → ℝ := fun _ ↦ jlstmEquilibriumCell σ rf ri
  let jnet := net.toJordanLSTM σ rf ri
  have hden : 1 - σ rf ≠ 0 := sub_ne_zero.mpr hf.symm
  have hc_inv : ∀ (x : Fin n → ℝ) (yv : Fin m → ℝ), jnet.stepCell σ x c₀ yv = c₀ := fun x yv ↦ by
    ext k
    simp only [JordanLSTM.stepCell_apply, JordanLSTM.forgetGate_apply, JordanLSTM.inputGate_apply,
      JordanLSTM.candCell_apply, jnet, JordanRNParam.toJordanLSTM, Matrix.zero_mulVec,
      Pi.zero_apply, zero_add, c₀, jlstmEquilibriumCell]
    field_simp [hden]
    ring
  have hstep : ∀ (x : Fin n → ℝ) (yv : Fin m → ℝ),
      jnet.stepOut σ x c₀ yv = net.toJordanRN.step σ x yv := by
    intro x yv
    have htc_ne : Real.tanh (jlstmEquilibriumCell σ rf ri) ≠ 0 :=
      tanh_ne_zero_of_ne_zero (jlstmEquilibriumCell_ne_zero hf hi)
    have hWxa : jnet.W_xa = (Real.tanh (jlstmEquilibriumCell σ rf ri))⁻¹ • net.W_xa := rfl
    have hbx : jnet.b_x = 0 := rfl
    ext l
    rw [JordanLSTM.stepOut_def, net.toJordanRN_step, JordanRNParam.step_def, hWxa, hbx, add_zero]
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [JordanLSTM.stepHidden_apply, hc_inv x yv, JordanLSTM.outputGate_apply]
    simp only [jnet, JordanRNParam.toJordanLSTM, c₀,
      NeuralNetwork.multidimAct_apply, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
    have hinv : (Real.tanh (jlstmEquilibriumCell σ rf ri))⁻¹ *
        Real.tanh (jlstmEquilibriumCell σ rf ri) = 1 := inv_mul_cancel₀ htc_ne
    calc (Real.tanh (jlstmEquilibriumCell σ rf ri))⁻¹ * net.W_xa l k *
          (σ ((net.W_ay.mulVec yv) k + (net.W_ax.mulVec x) k + -(net.b k)) *
            Real.tanh (jlstmEquilibriumCell σ rf ri))
        = net.W_xa l k * σ ((net.W_ay.mulVec yv) k + (net.W_ax.mulVec x) k + -(net.b k)) *
          ((Real.tanh (jlstmEquilibriumCell σ rf ri))⁻¹ *
            Real.tanh (jlstmEquilibriumCell σ rf ri)) := by ring
      _ = net.W_xa l k * σ ((net.W_ay.mulVec yv) k + (net.W_ax.mulVec x) k + -(net.b k)) := by
          rw [hinv, mul_one]
  suffices hpair : ∀ s : ℕ, jnet.rolloutPair σ x₀ c₀ y s = (net.toJordanRN.rollout σ x₀ y s, c₀) by
    rw [JordanLSTM.rollout_def, hpair t]
  intro s
  induction s with
  | zero => simp [JordanLSTM.rolloutPair_zero, JordanRN.rollout_zero]
  | succ s ih =>
    rw [JordanLSTM.rolloutPair_succ, ih, JordanRN.rollout_succ]
    exact Prod.ext (hstep _ _) (hc_inv _ _)

/-- **Exact JRN-in-JLSTM Realization (shifted to Def. 2.10 `JordanRNParam.rollout`)**:
under the 1-step measurement-index alignment between Eq. (9) and Definition 2.10, `net.toJordanLSTM`
reproduces `net.rollout` identically at every time step. -/
theorem JordanRNParam.rollout_toJordanLSTM {m hDim n : ℕ} (net : JordanRNParam m hDim n)
    {σ : ℝ → ℝ} {rf ri : ℝ} (hf : σ rf ≠ 1) (hi : σ ri ≠ 0)
    (x₀ : Fin n → ℝ) (y : ℕ → Fin m → ℝ) (t : ℕ) :
    (net.toJordanLSTM σ rf ri).rollout σ x₀ (fun _ ↦ jlstmEquilibriumCell σ rf ri)
        (fun s ↦ y (s - 1)) t =
      net.rollout σ x₀ y t := by
  rw [net.rollout_toJordanLSTM_eq_toJordanRN hf hi, net.toJordanRN_rollout_shift]

/-- **Section 3 (`main.tex:275`): Universal Approximation of State Estimators by JLSTM**:
for any continuous state estimator `F : ℝ^n × ℝ^m → ℝ^n`, compact `K₀ ⊆ ℝ^n` and `K_y ⊆ ℝ^m`,
finite horizon `T`, arbitrary non-degenerate activation `IsActivationFunction a b σ` (`a < b`,
covering `Real.sigmoid`, `Real.tanh`, and binary step activations), and `ε > 0`, there exist
`hDim`, a `JordanLSTM m hDim n`, and an initial cell state `c₀` whose Eq. (9) rollout
approximates `x̄^{(t+1)} = F(x̄^{(t)}, y^{(t+1)})` uniformly within `ε` across all `t ≤ T`. -/
theorem theorem_jlstm_universal_approx_compact {n m : ℕ} {a b : ℝ} (hab : a < b) {σ : ℝ → ℝ}
    (hσ : IsActivationFunction a b σ)
    {F : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)} (hF : Continuous F)
    {K₀ : Set (Fin n → ℝ)} (hK₀ : IsCompact K₀)
    {K_y : Set (Fin m → ℝ)} (hK_y : IsCompact K_y)
    (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (hDim : ℕ) (net : JordanLSTM m hDim n) (c₀ : Fin hDim → ℝ),
      ∀ xbar₀ ∈ K₀, ∀ y : ℕ → Fin m → ℝ, (∀ t, 1 ≤ t → t ≤ T → y t ∈ K_y) →
        ∀ t ≤ T,
          dist (estimatorRollout F xbar₀ (fun s ↦ y (s + 1)) t)
            (net.rollout σ xbar₀ c₀ y t) < ε := by
  obtain ⟨rf, ri, hrf, hri⟩ := exists_jlstm_gate_points hab hσ
  obtain ⟨hDim, jrn, happrox⟩ := theorem_jrn_universal_approx_compact hab hσ hF hK₀ hK_y T hε
  refine ⟨hDim, jrn.toJordanLSTM σ rf ri, fun _ ↦ jlstmEquilibriumCell σ rf ri,
    fun xbar₀ hxbar₀ y hy t ht ↦ ?_⟩
  rw [jrn.rollout_toJordanLSTM_eq_toJordanRN hrf hri, jrn.toJordanRN_rollout]
  exact happrox xbar₀ hxbar₀ (fun s ↦ y (s + 1))
    (fun s hs ↦ hy (s + 1) (Nat.succ_pos s) hs) t ht

/-- **Section 3 (`main.tex:275`) with Zero Initial Cell State `c₀ = 0`**: for any non-degenerate
activation `IsActivationFunction a b σ` (`a < b`) taking values arbitrarily close to `0`
(`∀ η > 0, ∃ r, |σ r| < η`), a `JordanLSTM` initialized at `c₀ = 0` universally approximates any
continuous state estimator uniformly on compact initial sets across any finite horizon `T`. -/
theorem theorem_jlstm_zero_init_universal_approx_compact {n m : ℕ} {a b : ℝ} (hab : a < b)
    {σ : ℝ → ℝ} (hσ : IsActivationFunction a b σ)
    (hzero : ∀ η : ℝ, 0 < η → ∃ r : ℝ, |σ r| < η)
    {F : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)} (hF : Continuous F)
    {K₀ : Set (Fin n → ℝ)} (hK₀ : IsCompact K₀)
    {K_y : Set (Fin m → ℝ)} (hK_y : IsCompact K_y)
    (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (hDim : ℕ) (net : JordanLSTM m hDim n),
      ∀ xbar₀ ∈ K₀, ∀ y : ℕ → Fin m → ℝ, (∀ t, 1 ≤ t → t ≤ T → y t ∈ K_y) →
        ∀ t ≤ T,
          dist (estimatorRollout F xbar₀ (fun s ↦ y (s + 1)) t)
            (net.rollout σ xbar₀ 0 y t) < ε := by
  obtain ⟨K, δ, hK, hδ, hstab⟩ := exists_compact_delta_rollout_close hF hK₀ hK_y T hε
  obtain ⟨_, ri, _, hri⟩ := exists_jlstm_gate_points hab hσ
  obtain ⟨hDim, jrn, hjrn⟩ :=
    exists_jrn_step_approx_compact hab hσ hK hF.continuousOn (half_pos hδ)
  let c₁ : ℝ := σ ri * Real.tanh 1
  have ht1_ne : Real.tanh 1 ≠ 0 := tanh_ne_zero_of_ne_zero one_ne_zero
  have hc₁_ne : c₁ ≠ 0 := mul_ne_zero hri ht1_ne
  have htc₁_ne : Real.tanh c₁ ≠ 0 := tanh_ne_zero_of_ne_zero hc₁_ne
  have htc₁_abs_pos : 0 < |Real.tanh c₁| := abs_pos.mpr htc₁_ne
  let Mσ : ℝ := max |a| |b| + 1
  have hMσ_pos : 0 < Mσ := by
    have : 0 ≤ max |a| |b| := le_max_of_le_left (abs_nonneg a)
    linarith
  have hσ_bound : ∀ z : ℝ, |σ z| ≤ Mσ := fun z ↦ by
    have hz := ((isActivationFunction_def a b σ).mp hσ).1 z
    have habs : |σ z| ≤ max |a| |b| :=
      abs_le.mpr ⟨le_trans (neg_le_neg (le_max_left |a| |b|)) (le_trans (neg_abs_le a) hz.1),
        le_trans hz.2 (le_trans (le_abs_self b) (le_max_right |a| |b|))⟩
    linarith
  let Wnorm : ℝ := ∑ l : Fin n, ∑ k : Fin hDim, |jrn.W_xa l k|
  have hWnorm_nonneg : 0 ≤ Wnorm :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let η : ℝ := (δ / 2) * |Real.tanh c₁| / ((Wnorm + 1) * Mσ)
  have hη_pos : 0 < η := by positivity
  have htanh_cont : Continuous Real.tanh := by
    have hfun : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x :=
      funext Real.tanh_eq_sinh_div_cosh
    rw [hfun]
    exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
  obtain ⟨γ, hγ_pos, hγ⟩ :=
    Metric.continuousAt_iff.mp (htanh_cont.continuousAt (x := c₁)) η hη_pos
  let α_max : ℝ := min (1 / 2 : ℝ) (γ / (2 * |c₁| + 1))
  have hα_max_pos : 0 < α_max := lt_min (by norm_num) (by positivity)
  obtain ⟨bf, hbf⟩ := hzero α_max hα_max_pos
  let α : ℝ := σ bf
  have hα_half : |α| < 1 / 2 := lt_of_lt_of_le hbf (min_le_left _ _)
  have hα_γ : |α| < γ / (2 * |c₁| + 1) := lt_of_lt_of_le hbf (min_le_right _ _)
  let net : JordanLSTM m hDim n :=
    { W_fy := 0, W_fx := 0, b_f := fun _ ↦ bf
      W_iy := 0, W_ix := 0, b_i := fun _ ↦ ri
      W_oy := jrn.W_ay, W_ox := jrn.W_ax, b_o := -jrn.b
      W_cy := 0, W_cx := 0, b_c := fun _ ↦ 1
      W_xa := (Real.tanh c₁)⁻¹ • jrn.W_xa
      b_x := 0 }
  have hcell_rec : ∀ (x : Fin n → ℝ) (c : Fin hDim → ℝ) (yv : Fin m → ℝ) (k : Fin hDim),
      net.stepCell σ x c yv k = α * c k + c₁ := fun x c yv k ↦ by
    simp only [JordanLSTM.stepCell_apply, JordanLSTM.forgetGate_apply, JordanLSTM.inputGate_apply,
      JordanLSTM.candCell_apply, net, Matrix.zero_mulVec, Pi.zero_apply, zero_add, c₁, α]
  have hcell_bound : ∀ (xbar₀ : Fin n → ℝ) (y : ℕ → Fin m → ℝ) (s : ℕ) (k : Fin hDim),
      |(net.rolloutPair σ xbar₀ 0 y s).2 k| ≤ 2 * |c₁| := fun xbar₀ y s k ↦ by
    induction s with
    | zero =>
      simp only [JordanLSTM.rolloutPair_zero, Pi.zero_apply, abs_zero]
      positivity
    | succ s ih =>
      rw [JordanLSTM.rolloutPair_succ]
      change |net.stepCell σ _ _ _ k| ≤ 2 * |c₁|
      rw [hcell_rec]
      have hprod : |α| * |(net.rolloutPair σ xbar₀ 0 y s).2 k| ≤ (1 / 2) * (2 * |c₁|) :=
        mul_le_mul hα_half.le ih (abs_nonneg _) (by norm_num)
      calc |α * (net.rolloutPair σ xbar₀ 0 y s).2 k + c₁|
          ≤ |α * (net.rolloutPair σ xbar₀ 0 y s).2 k| + |c₁| := abs_add_le _ _
        _ = |α| * |(net.rolloutPair σ xbar₀ 0 y s).2 k| + |c₁| := by rw [abs_mul]
        _ ≤ (1 / 2) * (2 * |c₁|) + |c₁| := by linarith
        _ = 2 * |c₁| := by ring
  have hstep_close : ∀ (x : Fin n → ℝ) (c : Fin hDim → ℝ) (yv : Fin m → ℝ),
      (∀ k, |c k| ≤ 2 * |c₁|) →
      (x, yv) ∈ K →
      dist (net.stepOut σ x c yv) (F (x, yv)) < δ := by
    intro x c yv hc hxyK
    have hdiff_jrn :
        dist (net.stepOut σ x c yv) (jrn.step σ x yv) < δ / 2 := by
      have hWxa : net.W_xa = (Real.tanh c₁)⁻¹ • jrn.W_xa := rfl
      have hbx : net.b_x = 0 := rfl
      have hgate : ∀ k : Fin hDim,
          net.outputGate σ x yv k =
            NeuralNetwork.multidimAct σ
              (jrn.W_ay.mulVec yv + jrn.W_ax.mulVec x - jrn.b) k := fun k ↦ by
        rw [JordanLSTM.outputGate_apply]
        simp only [net, NeuralNetwork.multidimAct_apply, Pi.add_apply, Pi.neg_apply,
          sub_eq_add_neg]
      have hcoord : ∀ l : Fin n,
          |net.stepOut σ x c yv l - jrn.step σ x yv l| ≤
            (∑ k : Fin hDim, |jrn.W_xa l k|) * (Mσ * (η / |Real.tanh c₁|)) := fun l ↦ by
        rw [JordanLSTM.stepOut_def, JordanRNParam.step_def, hWxa, hbx, add_zero]
        simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
        rw [← Finset.sum_sub_distrib]
        calc |∑ k : Fin hDim,
                ((Real.tanh c₁)⁻¹ * jrn.W_xa l k * net.stepHidden σ x c yv k -
                  jrn.W_xa l k *
                    NeuralNetwork.multidimAct σ
                      (jrn.W_ay.mulVec yv + jrn.W_ax.mulVec x - jrn.b) k)|
            ≤ ∑ k : Fin hDim,
                |(Real.tanh c₁)⁻¹ * jrn.W_xa l k * net.stepHidden σ x c yv k -
                  jrn.W_xa l k *
                    NeuralNetwork.multidimAct σ
                      (jrn.W_ay.mulVec yv + jrn.W_ax.mulVec x - jrn.b) k| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin hDim, |jrn.W_xa l k| * (Mσ * (η / |Real.tanh c₁|)) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [JordanLSTM.stepHidden_apply, hgate k]
              set s_val : ℝ :=
                NeuralNetwork.multidimAct σ
                  (jrn.W_ay.mulVec yv + jrn.W_ax.mulVec x - jrn.b) k
              have hs_bound : |s_val| ≤ Mσ := hσ_bound _
              have hck_dist : dist (net.stepCell σ x c yv k) c₁ < γ := by
                rw [hcell_rec, Real.dist_eq, show α * c k + c₁ - c₁ = α * c k by ring, abs_mul]
                have h1 : |α| * |c k| ≤ |α| * (2 * |c₁|) :=
                  mul_le_mul_of_nonneg_left (hc k) (abs_nonneg α)
                have h2 : |α| * (2 * |c₁| + 1) < γ := (lt_div_iff₀ (by positivity)).mp hα_γ
                linarith [abs_nonneg α]
              have htanh_diff :
                  |Real.tanh (net.stepCell σ x c yv k) - Real.tanh c₁| < η := by
                simpa [Real.dist_eq] using hγ hck_dist
              have hfac :
                  (Real.tanh c₁)⁻¹ * jrn.W_xa l k *
                      (s_val * Real.tanh (net.stepCell σ x c yv k)) -
                    jrn.W_xa l k * s_val =
                  jrn.W_xa l k * s_val *
                    ((Real.tanh (net.stepCell σ x c yv k) - Real.tanh c₁) /
                      Real.tanh c₁) := by
                field_simp [htc₁_ne]
              rw [hfac, abs_mul, abs_mul, abs_div]
              calc |jrn.W_xa l k| * |s_val| *
                      (|Real.tanh (net.stepCell σ x c yv k) - Real.tanh c₁| /
                        |Real.tanh c₁|)
                  ≤ |jrn.W_xa l k| * Mσ * (η / |Real.tanh c₁|) := by
                    gcongr
                _ = |jrn.W_xa l k| * (Mσ * (η / |Real.tanh c₁|)) := by ring
          _ = (∑ k : Fin hDim, |jrn.W_xa l k|) * (Mσ * (η / |Real.tanh c₁|)) := by
              rw [← Finset.sum_mul]
      have hW_le : ∀ l : Fin n, (∑ k : Fin hDim, |jrn.W_xa l k|) ≤ Wnorm := fun l ↦
        Finset.single_le_sum (f := fun i ↦ ∑ k : Fin hDim, |jrn.W_xa i k|)
          (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)
      have hbound_lt : Wnorm * (Mσ * (η / |Real.tanh c₁|)) < δ / 2 := by
        have h1 : Mσ * (η / |Real.tanh c₁|) = (δ / 2) / (Wnorm + 1) := by
          dsimp [η]
          field_simp [htc₁_ne, hMσ_pos.ne', (by positivity : Wnorm + 1 ≠ 0)]
        rw [h1]
        have hpos : 0 < Wnorm + 1 := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hpos]
        nlinarith
      rw [dist_pi_lt_iff (half_pos hδ)]
      intro l
      rw [Real.dist_eq]
      exact (hcoord l).trans_lt
        ((mul_le_mul_of_nonneg_right (hW_le l) (by positivity)).trans_lt hbound_lt)
    calc dist (net.stepOut σ x c yv) (F (x, yv))
        ≤ dist (net.stepOut σ x c yv) (jrn.step σ x yv) +
          dist (jrn.step σ x yv) (F (x, yv)) := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add hdiff_jrn (hjrn (x, yv) hxyK)
      _ = δ := add_halves δ
  refine ⟨hDim, net, fun xbar₀ hxbar₀ y hy t ht ↦ ?_⟩
  refine hstab xbar₀ hxbar₀ (fun s ↦ y (s + 1))
    (fun s hs ↦ hy (s + 1) (Nat.succ_pos s) hs) (net.rollout σ xbar₀ 0 y)
    (by rw [JordanLSTM.rollout_def, JordanLSTM.rolloutPair_zero]) (fun s _ hmem ↦ ?_) t ht
  rw [JordanLSTM.rollout_def, JordanLSTM.rolloutPair_succ]
  dsimp only
  rw [← JordanLSTM.rollout_def]
  exact hstep_close _ _ _ (hcell_bound xbar₀ y s) hmem

/-- **Section 3 (`main.tex:275`) with Zero Initial Cell State `c₀ = 0` (`[0, 1]`-activation)**:
holds for every (possibly discontinuous) `IsUnitActivationFunction σ`, including `Real.sigmoid`. -/
theorem theorem_jlstm_zero_init_unit_universal_approx_compact {n m : ℕ} {σ : ℝ → ℝ}
    (hσ : IsUnitActivationFunction σ)
    {F : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)} (hF : Continuous F)
    {K₀ : Set (Fin n → ℝ)} (hK₀ : IsCompact K₀)
    {K_y : Set (Fin m → ℝ)} (hK_y : IsCompact K_y)
    (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (hDim : ℕ) (net : JordanLSTM m hDim n),
      ∀ xbar₀ ∈ K₀, ∀ y : ℕ → Fin m → ℝ, (∀ t, 1 ≤ t → t ≤ T → y t ∈ K_y) →
        ∀ t ≤ T,
          dist (estimatorRollout F xbar₀ (fun s ↦ y (s + 1)) t)
            (net.rollout σ xbar₀ 0 y t) < ε := by
  have hσ' : IsActivationFunction 0 1 σ := (isUnitActivationFunction_def σ).mp hσ
  obtain ⟨_, _, hσ_bot, _⟩ := (isActivationFunction_def 0 1 σ).mp hσ'
  refine theorem_jlstm_zero_init_universal_approx_compact zero_lt_one hσ'
    (fun η hη ↦ ?_) hF hK₀ hK_y T hε
  obtain ⟨r, hr⟩ := (Metric.tendsto_nhds.mp hσ_bot η hη).exists
  exact ⟨r, by simpa [Real.dist_eq] using hr⟩

/-- **Section 3 (`main.tex:275`) with Zero Initial Cell State `c₀ = 0` for Continuous `[a, b]`
Activations (`a ≤ 0 ≤ b`)**: covers `Real.tanh` and every continuous zero-crossing activation. -/
theorem theorem_jlstm_zero_init_continuous_universal_approx_compact {n m : ℕ} {a b : ℝ}
    (hab : a < b) (ha : a ≤ 0) (hb : 0 ≤ b) {σ : ℝ → ℝ}
    (hσ : IsActivationFunction a b σ) (hcont : Continuous σ)
    {F : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)} (hF : Continuous F)
    {K₀ : Set (Fin n → ℝ)} (hK₀ : IsCompact K₀)
    {K_y : Set (Fin m → ℝ)} (hK_y : IsCompact K_y)
    (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (hDim : ℕ) (net : JordanLSTM m hDim n),
      ∀ xbar₀ ∈ K₀, ∀ y : ℕ → Fin m → ℝ, (∀ t, 1 ≤ t → t ≤ T → y t ∈ K_y) →
        ∀ t ≤ T,
          dist (estimatorRollout F xbar₀ (fun s ↦ y (s + 1)) t)
            (net.rollout σ xbar₀ 0 y t) < ε := by
  obtain ⟨_, hσ_mono, hσ_bot, hσ_top⟩ := (isActivationFunction_def a b σ).mp hσ
  refine theorem_jlstm_zero_init_universal_approx_compact hab hσ
    (fun η hη ↦ ?_) hF hK₀ hK_y T hε
  rcases ha.lt_or_eq with ha_lt | rfl
  · rcases hb.lt_or_eq with hb_lt | rfl
    · obtain ⟨r₁, hr₁⟩ := (hσ_bot.eventually (Iio_mem_nhds ha_lt)).exists
      obtain ⟨r₂, hr₂⟩ := (hσ_top.eventually (Ioi_mem_nhds hb_lt)).exists
      have hr₁₂ : r₁ ≤ r₂ := by
        by_contra hlt
        have hmono := hσ_mono (not_le.mp hlt).le
        linarith
      obtain ⟨r, -, hr0⟩ := intermediate_value_Icc hr₁₂ hcont.continuousOn
        ⟨le_of_lt hr₁, le_of_lt hr₂⟩
      exact ⟨r, by simpa [hr0] using hη⟩
    · obtain ⟨r, hr⟩ := (Metric.tendsto_nhds.mp hσ_top η hη).exists
      exact ⟨r, by simpa [Real.dist_eq] using hr⟩
  · obtain ⟨r, hr⟩ := (Metric.tendsto_nhds.mp hσ_bot η hη).exists
    exact ⟨r, by simpa [Real.dist_eq] using hr⟩

end JLSTMUniversalApproximation

attribute [nolint defsWithUnderscore]
  jlstmEquilibriumCell JordanRNParam.toJordanLSTM

end Papers.arxiv_2502_04518
