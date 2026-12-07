module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junkai Hu, Li Xia, "Policy Optimization and
   Multi-agent Reinforcement Learning for Mean-variance Team Stochastic Games", arXiv:2503.22779
   (v3), https://arxiv.org/abs/2503.22779v3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22779.Model
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Performance Difference, Continuity, and Directional Derivatives for MV-TSGs

This module formalizes the performance difference formulas, continuity of Markov quantities over
the decentralized policy space, supremum Kemeny constant $\kappa^*$, and directional derivative
formulas from Section 3.1 (Lemmas 1–2) of `main.tex`
(`arXiv:2503.22779v3`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_22779.JointPolicy.prodMix_update_eq`,
  `Papers.arxiv_2503_22779.JointPolicy.jointProb_update_mix`:
  identities relating decentralized product mixtures and centralized unilateral action mixtures.
* `Papers.arxiv_2503_22779.TeamStochasticGame.mvPerfOf_difference`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.mvPerf_difference`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.avgRewardOf_difference`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.avgReward_difference`:
  mean-variance and average-reward performance difference formulas.
* `Papers.arxiv_2503_22779.TeamStochasticGame.continuous_stationary`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.continuous_avgReward`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.continuous_longRunVar`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.continuous_mvPerf`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.continuous_fundamentalMatrix`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.continuous_kemenyConstant`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.kemenyMax`:
  continuity of Markov quantities over compact decentralized policy spaces and supremum Kemeny
  constant $\kappa^*$.
* `Papers.arxiv_2503_22779.TeamStochasticGame.mvPerfMix`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.avgRewardMix`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.hasDerivWithinAt_mvPerfMix`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.hasDerivWithinAt_mvPerf_prodMix`:
  exact directional derivatives along centralized joint-action mixtures and decentralized product
  mixtures.

## Source correspondence

`main.tex` (`arXiv:2503.22779v3`):
* Lemma `\label{lemma:J-difference}`: `mvPerfOf_difference`,
  `mvPerf_difference`, `avgRewardOf_difference`, `avgReward_difference`.
* Lemma `\label{lemma:J-derivative}`: `hasDerivWithinAt_mvPerfMix`,
  `hasDerivWithinAt_mvPerf_prodMix`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2503_22779

section PolicyMix

/-- A decentralized product mixture with a unilateral target agrees with the unilateral mixture. -/
theorem JointPolicy.prodMix_update_eq {ι S : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (μ : JointPolicy ι S A) (i : ι) (μi' : AgentPolicy S (A i))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    μ.prodMix (μ.update i μi') hδ0 hδ1 = μ.update i ((μ i).mix μi' hδ0 hδ1) := by
  ext j s a
  by_cases hji : j = i
  · subst hji; simp [JointPolicy.prodMix_apply]
  · change ((μ.prodMix (μ.update i μi') hδ0 hδ1) j) s a = ((μ.update i _) j) s a
    simp only [JointPolicy.prodMix_apply, JointPolicy.update_apply_ne _ hji,
      AgentPolicy.mix_apply]
    ring

/-- The joint action distribution of a unilateral mixture equals
`μ.mixJointAction (μ.update i μi')`. -/
theorem JointPolicy.jointProb_update_mix {ι S : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : JointPolicy ι S A) (i : ι)
    (μi' : AgentPolicy S (A i)) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (μ.update i ((μ i).mix μi' hδ0 hδ1)).jointProb = μ.mixJointAction (μ.update i μi') δ := by
  ext s a
  simp only [JointPolicy.jointProb_apply, JointPolicy.mixJointAction_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest (ν : AgentPolicy S (A i)) :
      ∏ j ∈ Finset.univ.erase i, (μ.update i ν) j s (a j) =
        ∏ j ∈ Finset.univ.erase i, μ j s (a j) :=
    Finset.prod_congr rfl fun j hj ↦
      by rw [JointPolicy.update_apply_ne _ (Finset.ne_of_mem_erase hj)]
  rw [hrest, hrest, JointPolicy.update_apply_same, JointPolicy.update_apply_same,
    AgentPolicy.mix_apply]
  ring

private noncomputable def prodMixTotal {ι S : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (μ μ' : JointPolicy ι S A) (u : ℝ) : JointPolicy ι S A :=
  if h : u ∈ Set.Icc (0 : ℝ) 1 then μ.prodMix μ' h.1 h.2 else μ

private lemma continuousOn_prodMixTotal {ι S : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (μ μ' : JointPolicy ι S A) : ContinuousOn (prodMixTotal μ μ') (Set.Icc (0 : ℝ) 1) := by
  rw [continuousOn_pi]; intro i
  have hind : Topology.IsInducing (fun ν : AgentPolicy S (A i) ↦ (ν : S → A i → ℝ)) := ⟨rfl⟩
  change ContinuousOn (fun u : ℝ ↦ prodMixTotal μ μ' u i) (Set.Icc (0 : ℝ) 1)
  rw [hind.continuousOn_iff, continuousOn_pi]; intro s; rw [continuousOn_pi]; intro a
  have haff : ContinuousOn (fun u : ℝ ↦ (1 - u) * μ i s a + u * μ' i s a) (Set.Icc (0 : ℝ) 1) :=
    ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
      (continuousOn_id.mul continuousOn_const)
  refine haff.congr fun u hu ↦ ?_
  simp only [prodMixTotal, hu, ↓reduceDIte, Function.comp_apply, JointPolicy.prodMix_apply,
    AgentPolicy.mix_apply]

end PolicyMix

section PerformanceDifference

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Nonempty S]
  {A : ι → Type*} [∀ i, Fintype (A i)] (G : TeamStochasticGame ι S A)

private lemma mvPerfOf_eq (β : ℝ) {q : S → (∀ i, A i) → ℝ}
    (hq : ∀ s, IsProbDist (q s)) (hIrr : (G.transitionMatrixOf q).IsIrreducible) :
    G.mvPerfOf β hq hIrr = G.avgRewardOf hq hIrr - β * G.longRunVarOf hq hIrr := rfl

private lemma stationaryOf_eq_unichain_stationary {q : S → (∀ i, A i) → ℝ}
    (hq : ∀ s, IsProbDist (q s)) (hIrr : (G.transitionMatrixOf q).IsIrreducible) :
    G.stationaryOf hq hIrr = (G.isUnichainOf hq hIrr).stationary :=
  (G.isUnichainOf hq hIrr).eq_stationary
    (G.isProbDist_stationaryOf hq hIrr) (G.isStationaryMeasure_stationaryOf hq hIrr)

/-- Mean-variance performance difference formula for an arbitrary irreducible state-conditional
joint action distribution `q`. -/
theorem TeamStochasticGame.mvPerfOf_difference (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) {q : S → (∀ i, A i) → ℝ} (hq : ∀ s, IsProbDist (q s))
    (hIrr : (G.transitionMatrixOf q).IsIrreducible) :
    G.mvPerfOf β hq hIrr - G.mvPerf β hG μ =
      (∑ s : S, G.stationaryOf hq hIrr s * ∑ a : ∀ i, A i, q s a * G.mvAdv β hG μ s a) +
        β * (G.avgRewardOf hq hIrr - G.avgReward hG μ) ^ 2 := by
  have hπ'_sum : ∑ s : S, G.stationaryOf hq hIrr s = 1 :=
    (G.isProbDist_stationaryOf hq hIrr).sum_eq_one
  have hq_sum (s : S) : ∑ a : ∀ i, A i, q s a = 1 := (hq s).sum_eq_one
  have hstat_step :
      ∑ s : S, G.stationaryOf hq hIrr s *
        ∑ a : ∀ i, A i, q s a * ∑ s' : S, G.transition s a s' * G.mvValue β hG μ s' =
        ∑ s' : S, G.stationaryOf hq hIrr s' * G.mvValue β hG μ s' := by
    have htrans (s : S) :
        ∑ a : ∀ i, A i, q s a * ∑ s' : S, G.transition s a s' * G.mvValue β hG μ s' =
          ∑ s' : S, G.transitionMatrixOf q s s' * G.mvValue β hG μ s' := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      simp only [G.transitionMatrixOf_apply, Finset.sum_mul, mul_assoc]
    simp_rw [htrans, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    have hinv := congrFun (G.isStationaryMeasure_stationaryOf hq hIrr) s'
    simp only [Matrix.vecMul, dotProduct] at hinv
    simp_rw [← mul_assoc]; rw [← Finset.sum_mul, hinv]
  have hadv_expand :
      ∑ s : S, G.stationaryOf hq hIrr s * ∑ a : ∀ i, A i, q s a * G.mvAdv β hG μ s a =
        (∑ s : S, G.stationaryOf hq hIrr s *
          ∑ a : ∀ i, A i, q s a * G.surrogateReward β hG μ s a) - G.mvPerf β hG μ := by
    have hsub (s : S) :
        ∑ a : ∀ i, A i, q s a * G.mvAdv β hG μ s a =
          (∑ a : ∀ i, A i, q s a * G.surrogateReward β hG μ s a) - G.mvPerf β hG μ +
            (∑ a : ∀ i, A i, q s a * ∑ s' : S, G.transition s a s' * G.mvValue β hG μ s') -
            G.mvValue β hG μ s := by
      simp only [G.mvAdv_def, G.mvQValue_def, mul_sub, mul_add, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.sum_mul, hq_sum s, one_mul]
    simp only [hsub, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hπ'_sum, one_mul, hstat_step]
    ring
  have hperf' :
      G.mvPerfOf β hq hIrr =
        ∑ s : S, G.stationaryOf hq hIrr s *
          ∑ a : ∀ i, A i, q s a * (G.reward s a - β * (G.reward s a - G.avgRewardOf hq hIrr) ^ 2) :=
    G.mvPerfOf_eq_stationary_surrogate β hq hIrr
  have hη' : ∑ s : S, G.stationaryOf hq hIrr s * ∑ a : ∀ i, A i, q s a * G.reward s a =
      G.avgRewardOf hq hIrr := by rw [G.avgRewardOf_def hq hIrr]; simp_rw [G.expectedRewardOf_def]
  have hdiff_quad :
      (∑ s : S, G.stationaryOf hq hIrr s *
          ∑ a : ∀ i, A i, q s a * (G.reward s a - β * (G.reward s a - G.avgRewardOf hq hIrr) ^ 2)) -
        (∑ s : S, G.stationaryOf hq hIrr s *
          ∑ a : ∀ i, A i, q s a * G.surrogateReward β hG μ s a) =
          β * (G.avgRewardOf hq hIrr - G.avgReward hG μ) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    have hrow (s : S) :
        G.stationaryOf hq hIrr s * ∑ a : ∀ i, A i,
            q s a * (G.reward s a - β * (G.reward s a - G.avgRewardOf hq hIrr) ^ 2) -
          G.stationaryOf hq hIrr s * ∑ a : ∀ i, A i, q s a * G.surrogateReward β hG μ s a =
            β * (G.stationaryOf hq hIrr s * ∑ a : ∀ i, A i, q s a *
              (G.avgReward hG μ ^ 2 - G.avgRewardOf hq hIrr ^ 2 +
                2 * (G.avgRewardOf hq hIrr - G.avgReward hG μ) * G.reward s a)) := by
      simp_rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [G.surrogateReward_def]; ring
    simp_rw [hrow, ← Finset.mul_sum]
    have hconst_sum :
        ∑ s : S, G.stationaryOf hq hIrr s *
            ∑ a : ∀ i, A i, q s a * (G.avgReward hG μ ^ 2 - G.avgRewardOf hq hIrr ^ 2) =
          G.avgReward hG μ ^ 2 - G.avgRewardOf hq hIrr ^ 2 := by
      simp_rw [← Finset.sum_mul, hq_sum, one_mul]
      rw [← Finset.sum_mul, hπ'_sum, one_mul]
    have hlin_sum :
        ∑ s : S, G.stationaryOf hq hIrr s * ∑ a : ∀ i, A i,
            q s a * (2 * (G.avgRewardOf hq hIrr - G.avgReward hG μ) * G.reward s a) =
          2 * (G.avgRewardOf hq hIrr - G.avgReward hG μ) * G.avgRewardOf hq hIrr := by
      have h1 (s : S) (a : ∀ i, A i) :
          q s a * (2 * (G.avgRewardOf hq hIrr - G.avgReward hG μ) * G.reward s a) =
            2 * (G.avgRewardOf hq hIrr - G.avgReward hG μ) * (q s a * G.reward s a) := by ring
      simp_rw [h1, ← Finset.mul_sum]
      have h2 (s : S) :
          G.stationaryOf hq hIrr s * (2 * (G.avgRewardOf hq hIrr - G.avgReward hG μ) *
              ∑ a : ∀ i, A i, q s a * G.reward s a) =
            2 * (G.avgRewardOf hq hIrr - G.avgReward hG μ) *
              (G.stationaryOf hq hIrr s * ∑ a : ∀ i, A i, q s a * G.reward s a) := by ring
      simp_rw [h2, ← Finset.mul_sum, hη']
    have hsplit (s : S) :
        ∑ a : ∀ i, A i, q s a * (G.avgReward hG μ ^ 2 - G.avgRewardOf hq hIrr ^ 2 +
            2 * (G.avgRewardOf hq hIrr - G.avgReward hG μ) * G.reward s a) =
          (∑ a : ∀ i, A i, q s a * (G.avgReward hG μ ^ 2 - G.avgRewardOf hq hIrr ^ 2)) +
            ∑ a : ∀ i, A i, q s a *
              (2 * (G.avgRewardOf hq hIrr - G.avgReward hG μ) * G.reward s a) := by
      simp only [mul_add, Finset.sum_add_distrib]
    simp_rw [hsplit, mul_add, Finset.sum_add_distrib, hconst_sum, hlin_sum]; ring
  linarith [hadv_expand, hperf', hdiff_quad]

/-- Mean-variance performance difference formula for two joint policies `μ` and `μ'`. -/
theorem TeamStochasticGame.mvPerf_difference (β : ℝ) (hG : G.IsErgodic)
    (μ μ' : JointPolicy ι S A) :
    G.mvPerf β hG μ' - G.mvPerf β hG μ =
      (∑ s : S, G.stationary hG μ' s * ∑ a : ∀ i, A i, μ'.jointProb s a * G.mvAdv β hG μ s a) +
        β * (G.avgReward hG μ' - G.avgReward hG μ) ^ 2 :=
  G.mvPerfOf_difference β hG μ μ'.isProbDist_jointProb (hG μ')

/-- Average-reward performance difference formula for a state-conditional action distribution `q`.
-/
theorem TeamStochasticGame.avgRewardOf_difference (hG : G.IsErgodic) (μ : JointPolicy ι S A)
    {q : S → (∀ i, A i) → ℝ} (hq : ∀ s, IsProbDist (q s))
    (hIrr : (G.transitionMatrixOf q).IsIrreducible) :
    G.avgRewardOf hq hIrr - G.avgReward hG μ =
      ∑ s : S, G.stationaryOf hq hIrr s * ∑ a : ∀ i, A i, q s a * G.avgAdv hG μ s a := by
  have h0 := G.mvPerfOf_difference 0 hG μ hq hIrr
  have hm1 : G.mvPerfOf 0 hq hIrr = G.avgRewardOf hq hIrr := by
    rw [mvPerfOf_eq G 0 hq hIrr, zero_mul, sub_zero]
  have hm2 : G.mvPerf 0 hG μ = G.avgReward hG μ := by rw [G.mvPerf_def, zero_mul, sub_zero]
  rw [hm1, hm2, zero_mul, add_zero] at h0; exact h0

/-- Average-reward performance difference formula for two joint policies `μ` and `μ'`. -/
theorem TeamStochasticGame.avgReward_difference (hG : G.IsErgodic) (μ μ' : JointPolicy ι S A) :
    G.avgReward hG μ' - G.avgReward hG μ =
      ∑ s : S, G.stationary hG μ' s * ∑ a : ∀ i, A i, μ'.jointProb s a * G.avgAdv hG μ s a :=
  G.avgRewardOf_difference hG μ μ'.isProbDist_jointProb (hG μ')

end PerformanceDifference

section ContinuityAndKemenyMax

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  {A : ι → Type*} [∀ i, Fintype (A i)]

private lemma continuousOn_matrix_det {α : Type*} [TopologicalSpace α] {s : Set α}
    (M : α → Matrix S S ℝ) (hM : ∀ i j, ContinuousOn (fun x ↦ M x i j) s) :
    ContinuousOn (fun x ↦ (M x).det) s := by
  simp_rw [Matrix.det_apply']
  exact continuousOn_finsetSum Finset.univ fun σ _ ↦ continuousOn_const.mul
    (continuousOn_finsetProd Finset.univ fun i _ ↦ hM (σ i) i)

private lemma continuousOn_matrix_adjugate {α : Type*} [TopologicalSpace α] {s : Set α}
    (M : α → Matrix S S ℝ) (hM : ∀ i j, ContinuousOn (fun x ↦ M x i j) s) (i j : S) :
    ContinuousOn (fun x ↦ (M x).adjugate i j) s := by
  simp_rw [Matrix.adjugate_apply]
  refine continuousOn_matrix_det (fun x ↦ (M x).updateRow j (Pi.single i 1)) fun u v ↦ ?_
  by_cases huj : u = j
  · subst huj; simp only [Matrix.updateRow_self]; exact continuousOn_const
  · simp only [Matrix.updateRow_ne huj]; exact hM u v

private lemma continuousOn_matrix_inv {α : Type*} [TopologicalSpace α] {s : Set α}
    (M : α → Matrix S S ℝ) (hM : ∀ i j, ContinuousOn (fun x ↦ M x i j) s)
    (hU : ∀ x ∈ s, IsUnit (M x)) (i j : S) : ContinuousOn (fun x ↦ (M x)⁻¹ i j) s := by
  have hdet_ne : ∀ x ∈ s, (M x).det ≠ 0 :=
    fun x hx ↦ ((Matrix.isUnit_iff_isUnit_det _).mp (hU x hx)).ne_zero
  have hinveq (x : α) : (M x)⁻¹ i j = ((M x).det)⁻¹ * (M x).adjugate i j := by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  simp_rw [hinveq]
  exact ((continuousOn_matrix_det M hM).inv₀ hdet_ne).mul
    (continuousOn_matrix_adjugate M hM i j)

private lemma continuous_matrix_inv {α : Type*} [TopologicalSpace α] (M : α → Matrix S S ℝ)
    (hM : ∀ i j, Continuous (fun x ↦ M x i j)) (hU : ∀ x, IsUnit (M x)) (i j : S) :
    Continuous (fun x ↦ (M x)⁻¹ i j) :=
  continuousOn_univ.mp <|
    continuousOn_matrix_inv M (fun u v ↦ (hM u v).continuousOn) (fun x _ ↦ hU x) i j

variable [Nonempty S] (G : TeamStochasticGame ι S A)

private noncomputable def onesMatrix : Matrix S S ℝ := Matrix.of fun _ _ ↦ 1

/-- Continuity of the stationary probability `π^μ(s)` in the joint policy `μ`. -/
theorem TeamStochasticGame.continuous_stationary (hG : G.IsErgodic) (s : S) :
    Continuous (fun μ : JointPolicy ι S A ↦ G.stationary hG μ s) := by
  let B : JointPolicy ι S A → Matrix S S ℝ := fun μ ↦ 1 - G.transitionMatrix μ + onesMatrix
  have hB_cont (u v : S) : Continuous (fun μ : JointPolicy ι S A ↦ B μ u v) := by
    simp only [B, Matrix.add_apply, Matrix.sub_apply, onesMatrix, Matrix.of_apply]
    exact (continuous_const.sub (G.continuous_transitionMatrix u v)).add continuous_const
  have hstat_eq (μ : JointPolicy ι S A) : G.stationary hG μ s = ∑ i : S, (B μ)⁻¹ i s := by
    rw [G.stationary_def, stationaryOf_eq_unichain_stationary G μ.isProbDist_jointProb (hG μ)]
    exact ((G.isUnichainOf μ.isProbDist_jointProb (hG μ)).sum_one_sub_add_ones_inv_col s).symm
  simp_rw [hstat_eq]
  exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_matrix_inv B hB_cont
    (fun μ ↦ (G.isUnichainOf μ.isProbDist_jointProb (hG μ)).isUnit_one_sub_add_ones) i s

/-- Continuity of the long-run average reward `η^μ` in `μ`. -/
theorem TeamStochasticGame.continuous_avgReward (hG : G.IsErgodic) :
    Continuous (G.avgReward hG) := by
  have heq : G.avgReward hG = fun μ ↦
      ∑ s : S, G.stationary hG μ s * ∑ a : ∀ i, A i, μ.jointProb s a * G.reward s a := rfl
  rw [heq]
  exact continuous_finsetSum Finset.univ fun s _ ↦ (G.continuous_stationary hG s).mul
    (continuous_finsetSum Finset.univ fun a _ ↦ (JointPolicy.continuous_jointProb s a).mul
      continuous_const)

/-- Continuity of the long-run reward variance `ζ^μ` in `μ`. -/
theorem TeamStochasticGame.continuous_longRunVar (hG : G.IsErgodic) :
    Continuous (G.longRunVar hG) := by
  have heq : G.longRunVar hG = fun μ ↦ ∑ s : S, G.stationary hG μ s *
      ∑ a : ∀ i, A i, μ.jointProb s a * (G.reward s a - G.avgReward hG μ) ^ 2 := rfl
  rw [heq]
  exact continuous_finsetSum Finset.univ fun s _ ↦ (G.continuous_stationary hG s).mul
    (continuous_finsetSum Finset.univ fun a _ ↦ (JointPolicy.continuous_jointProb s a).mul
      ((continuous_const.sub (G.continuous_avgReward hG)).pow 2))

/-- Continuity of the mean-variance performance `J^μ` in `μ`. -/
theorem TeamStochasticGame.continuous_mvPerf (β : ℝ) (hG : G.IsErgodic) :
    Continuous (G.mvPerf β hG) := by
  have heq : G.mvPerf β hG = fun μ ↦ G.avgReward hG μ - β * G.longRunVar hG μ :=
    funext fun μ ↦ G.mvPerf_def β hG μ
  rw [heq]
  exact (G.continuous_avgReward hG).sub (continuous_const.mul (G.continuous_longRunVar hG))

private lemma fundamentalMatrix_eq (hG : G.IsErgodic) (μ : JointPolicy ι S A) :
    G.fundamentalMatrix hG μ =
      (G.isUnichainOf μ.isProbDist_jointProb (hG μ)).fundamentalMatrix := rfl

private lemma deviationMatrix_eq (hG : G.IsErgodic) (μ : JointPolicy ι S A) :
    G.deviationMatrix hG μ =
      (G.isUnichainOf μ.isProbDist_jointProb (hG μ)).deviationMatrix := rfl

/-- Continuity of the fundamental matrix entry `Z^μ(i, j)` in `μ`. -/
theorem TeamStochasticGame.continuous_fundamentalMatrix (hG : G.IsErgodic) (i j : S) :
    Continuous (fun μ : JointPolicy ι S A ↦ G.fundamentalMatrix hG μ i j) := by
  let M : JointPolicy ι S A → Matrix S S ℝ := fun μ ↦
    1 - G.transitionMatrix μ + (G.isUnichainOf μ.isProbDist_jointProb (hG μ)).stationaryMatrix
  have hM_cont (u v : S) : Continuous (fun μ : JointPolicy ι S A ↦ M μ u v) := by
    have heq (μ : JointPolicy ι S A) :
        M μ u v = (1 : Matrix S S ℝ) u v - G.transitionMatrix μ u v + G.stationary hG μ v := by
      simp only [M, Matrix.add_apply, Matrix.sub_apply, Matrix.IsUnichain.stationaryMatrix_apply,
        G.stationary_def, stationaryOf_eq_unichain_stationary G μ.isProbDist_jointProb (hG μ)]
    simp_rw [heq]
    exact (continuous_const.sub (G.continuous_transitionMatrix u v)).add
      (G.continuous_stationary hG v)
  have hZ_eq (μ : JointPolicy ι S A) : G.fundamentalMatrix hG μ i j = (M μ)⁻¹ i j := by
    rw [fundamentalMatrix_eq, Matrix.IsUnichain.fundamentalMatrix_def]; rfl
  simp_rw [hZ_eq]
  exact continuous_matrix_inv M hM_cont
    (fun μ ↦ (G.isUnichainOf μ.isProbDist_jointProb (hG μ)).isUnit_one_sub_add_stationaryMatrix) i j

/-- Continuity of Kemeny's constant `κ^μ` in `μ`. -/
theorem TeamStochasticGame.continuous_kemenyConstant (hG : G.IsErgodic) :
    Continuous (G.kemenyConstant hG) := by
  have heq : G.kemenyConstant hG = fun μ ↦ ∑ s : S, G.fundamentalMatrix hG μ s s := rfl
  rw [heq]; exact continuous_finsetSum Finset.univ fun s _ ↦ G.continuous_fundamentalMatrix hG s s

/-- Continuity of the deviation matrix entry `D^μ(i, j)` in `μ`. -/
theorem TeamStochasticGame.continuous_deviationMatrix (hG : G.IsErgodic) (i j : S) :
    Continuous (fun μ : JointPolicy ι S A ↦ G.deviationMatrix hG μ i j) := by
  have heq (μ : JointPolicy ι S A) :
      G.deviationMatrix hG μ i j = G.fundamentalMatrix hG μ i j - G.stationary hG μ j := by
    rw [deviationMatrix_eq, Matrix.IsUnichain.deviationMatrix_def, Matrix.sub_apply,
      Matrix.IsUnichain.stationaryMatrix_apply, G.stationary_def,
      stationaryOf_eq_unichain_stationary G μ.isProbDist_jointProb (hG μ)]; rfl
  simp_rw [heq]; exact (G.continuous_fundamentalMatrix hG i j).sub (G.continuous_stationary hG j)

/-- Continuity of the surrogate value function `V_f^μ(s)` in `μ`. -/
theorem TeamStochasticGame.continuous_mvValue (β : ℝ) (hG : G.IsErgodic) (s : S) :
    Continuous (fun μ : JointPolicy ι S A ↦ G.mvValue β hG μ s) := by
  have heq (μ : JointPolicy ι S A) :
      G.mvValue β hG μ s = ∑ s' : S, G.deviationMatrix hG μ s s' *
        ∑ a : ∀ i, A i, μ.jointProb s' a * (G.reward s' a - β * (G.reward s' a -
          G.avgReward hG μ) ^ 2) := by
    rw [G.mvValue_def]
    simp only [Matrix.mulVec, dotProduct, G.expectedSurrogateReward_def, G.surrogateReward_def]
  simp_rw [heq]
  exact continuous_finsetSum Finset.univ fun s' _ ↦ (G.continuous_deviationMatrix hG s s').mul
    (continuous_finsetSum Finset.univ fun a _ ↦ (JointPolicy.continuous_jointProb s' a).mul
      (continuous_const.sub (continuous_const.mul
        ((continuous_const.sub (G.continuous_avgReward hG)).pow 2))))

/-- Continuity of the surrogate advantage function `A_f^μ(s, a)` in `μ`. -/
theorem TeamStochasticGame.continuous_mvAdv (β : ℝ) (hG : G.IsErgodic) (s : S)
    (a : ∀ i, A i) : Continuous (fun μ : JointPolicy ι S A ↦ G.mvAdv β hG μ s a) := by
  have heq (μ : JointPolicy ι S A) :
      G.mvAdv β hG μ s a = G.reward s a - β * (G.reward s a - G.avgReward hG μ) ^ 2 -
        G.mvPerf β hG μ + (∑ s' : S, G.transition s a s' * G.mvValue β hG μ s') -
        G.mvValue β hG μ s := by rw [G.mvAdv_def, G.mvQValue_def, G.surrogateReward_def]
  simp_rw [heq]
  exact (((continuous_const.sub (continuous_const.mul
    ((continuous_const.sub (G.continuous_avgReward hG)).pow 2))).sub
      (G.continuous_mvPerf β hG)).add (continuous_finsetSum Finset.univ fun s' _ ↦
        continuous_const.mul (G.continuous_mvValue β hG s'))).sub (G.continuous_mvValue β hG s)

/-- Supremum Kemeny constant $\kappa^* = \sup_{\bm{\mu} \in \mathcal{U}} \kappa^{\bm{\mu}}$. -/
noncomputable def TeamStochasticGame.kemenyMax (hG : G.IsErgodic) : ℝ :=
  sSup (Set.range (G.kemenyConstant hG))

lemma TeamStochasticGame.kemenyMax_def (hG : G.IsErgodic) :
    G.kemenyMax hG = sSup (Set.range (G.kemenyConstant hG)) := rfl

/-- Under nonempty action spaces, `kemenyConstant` attains `kemenyMax` at some joint policy. -/
theorem TeamStochasticGame.exists_kemenyMax (hG : G.IsErgodic) [∀ i, Nonempty (A i)] :
    ∃ μstar : JointPolicy ι S A, G.kemenyConstant hG μstar = G.kemenyMax hG := by
  obtain ⟨μstar, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (G.continuous_kemenyConstant hG).continuousOn
  refine ⟨μstar, ?_⟩; rw [kemenyMax_def]; symm
  exact IsGreatest.csSup_eq ⟨⟨μstar, rfl⟩, by rintro _ ⟨μ, rfl⟩; exact hmax (Set.mem_univ μ)⟩

/-- Every policy's Kemeny constant is bounded above by `kemenyMax`. -/
theorem TeamStochasticGame.kemenyConstant_le_kemenyMax (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) : G.kemenyConstant hG μ ≤ G.kemenyMax hG := by
  have : Nonempty (JointPolicy ι S A) := ⟨μ⟩
  obtain ⟨μstar, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (G.continuous_kemenyConstant hG).continuousOn
  rw [kemenyMax_def]
  exact le_csSup ⟨G.kemenyConstant hG μstar, by rintro _ ⟨ν, rfl⟩; exact hmax (Set.mem_univ ν)⟩
    ⟨μ, rfl⟩

/-- `1 ≤ kemenyMax` whenever action spaces are nonempty. -/
theorem TeamStochasticGame.one_le_kemenyMax (hG : G.IsErgodic) [∀ i, Nonempty (A i)] :
    1 ≤ G.kemenyMax hG := by
  obtain ⟨μstar, hμstar⟩ := G.exists_kemenyMax hG
  rw [← hμstar]; exact G.one_le_kemenyConstant hG μstar

/-- Mean-variance performance along the centralized joint-action mixture `μ.mixJointAction μ' δ`,
totalized outside `[0, 1]`. -/
noncomputable def TeamStochasticGame.mvPerfMix (β : ℝ) (hG : G.IsErgodic)
    (μ μ' : JointPolicy ι S A) (δ : ℝ) : ℝ :=
  if h : δ ∈ Set.Icc (0 : ℝ) 1 then
    G.mvPerfOf β (μ.isProbDist_mixJointAction μ' h.1 h.2)
      (G.isIrreducible_transitionMatrixOf_mixJointAction hG μ μ' h.1 h.2)
  else G.mvPerf β hG μ

lemma TeamStochasticGame.mvPerfMix_def (β : ℝ) (hG : G.IsErgodic)
    (μ μ' : JointPolicy ι S A) (δ : ℝ) :
    G.mvPerfMix β hG μ μ' δ =
      if h : δ ∈ Set.Icc (0 : ℝ) 1 then
        G.mvPerfOf β (μ.isProbDist_mixJointAction μ' h.1 h.2)
          (G.isIrreducible_transitionMatrixOf_mixJointAction hG μ μ' h.1 h.2)
      else G.mvPerf β hG μ := rfl

lemma TeamStochasticGame.mvPerfMix_of_mem (β : ℝ) (hG : G.IsErgodic)
    (μ μ' : JointPolicy ι S A) {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    G.mvPerfMix β hG μ μ' δ = G.mvPerfOf β (μ.isProbDist_mixJointAction μ' hδ.1 hδ.2)
      (G.isIrreducible_transitionMatrixOf_mixJointAction hG μ μ' hδ.1 hδ.2) := by
  simp only [mvPerfMix_def, hδ, ↓reduceDIte]

@[simp]
lemma TeamStochasticGame.mvPerfMix_zero (β : ℝ) (hG : G.IsErgodic) (μ μ' : JointPolicy ι S A) :
    G.mvPerfMix β hG μ μ' 0 = G.mvPerf β hG μ := by
  rw [G.mvPerfMix_of_mem β hG μ μ' ⟨le_rfl, zero_le_one⟩]
  exact G.mvPerfOf_eq_of_eq β _ _ _ _ (by ext s a; simp [JointPolicy.mixJointAction_apply])

@[simp]
lemma TeamStochasticGame.mvPerfMix_one (β : ℝ) (hG : G.IsErgodic) (μ μ' : JointPolicy ι S A) :
    G.mvPerfMix β hG μ μ' 1 = G.mvPerf β hG μ' := by
  rw [G.mvPerfMix_of_mem β hG μ μ' ⟨zero_le_one, le_rfl⟩]
  exact G.mvPerfOf_eq_of_eq β _ _ _ _ (by ext s a; simp [JointPolicy.mixJointAction_apply])

/-- Long-run average reward along the centralized joint-action mixture `μ.mixJointAction μ' δ`,
totalized outside `[0, 1]`. -/
noncomputable def TeamStochasticGame.avgRewardMix (hG : G.IsErgodic)
    (μ μ' : JointPolicy ι S A) (δ : ℝ) : ℝ :=
  if h : δ ∈ Set.Icc (0 : ℝ) 1 then
    G.avgRewardOf (μ.isProbDist_mixJointAction μ' h.1 h.2)
      (G.isIrreducible_transitionMatrixOf_mixJointAction hG μ μ' h.1 h.2)
  else G.avgReward hG μ

lemma TeamStochasticGame.avgRewardMix_def (hG : G.IsErgodic) (μ μ' : JointPolicy ι S A)
    (δ : ℝ) :
    G.avgRewardMix hG μ μ' δ =
      if h : δ ∈ Set.Icc (0 : ℝ) 1 then
        G.avgRewardOf (μ.isProbDist_mixJointAction μ' h.1 h.2)
          (G.isIrreducible_transitionMatrixOf_mixJointAction hG μ μ' h.1 h.2)
      else G.avgReward hG μ := rfl

lemma TeamStochasticGame.avgRewardMix_of_mem (hG : G.IsErgodic) (μ μ' : JointPolicy ι S A)
    {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    G.avgRewardMix hG μ μ' δ = G.avgRewardOf (μ.isProbDist_mixJointAction μ' hδ.1 hδ.2)
      (G.isIrreducible_transitionMatrixOf_mixJointAction hG μ μ' hδ.1 hδ.2) := by
  simp only [avgRewardMix_def, hδ, ↓reduceDIte]

@[simp]
lemma TeamStochasticGame.avgRewardMix_zero (hG : G.IsErgodic) (μ μ' : JointPolicy ι S A) :
    G.avgRewardMix hG μ μ' 0 = G.avgReward hG μ := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [G.avgRewardMix_of_mem hG μ μ' h0]
  have heq : μ.mixJointAction μ' 0 = μ.jointProb := by
    ext s a; simp [JointPolicy.mixJointAction_apply]
  have hstat := G.stationaryOf_eq_of_eq (μ.isProbDist_mixJointAction μ' h0.1 h0.2)
    (G.isIrreducible_transitionMatrixOf_mixJointAction hG μ μ' h0.1 h0.2)
    μ.isProbDist_jointProb (hG μ) heq
  change ∑ s : S, G.stationaryOf _ _ s * G.expectedRewardOf _ s =
    ∑ s : S, G.stationaryOf _ _ s * G.expectedRewardOf _ s
  simp_rw [hstat, G.expectedRewardOf_def, heq]

@[simp]
lemma TeamStochasticGame.avgRewardMix_one (hG : G.IsErgodic) (μ μ' : JointPolicy ι S A) :
    G.avgRewardMix hG μ μ' 1 = G.avgReward hG μ' := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [G.avgRewardMix_of_mem hG μ μ' h1]
  have heq : μ.mixJointAction μ' 1 = μ'.jointProb := by
    ext s a; simp [JointPolicy.mixJointAction_apply]
  have hstat := G.stationaryOf_eq_of_eq (μ.isProbDist_mixJointAction μ' h1.1 h1.2)
    (G.isIrreducible_transitionMatrixOf_mixJointAction hG μ μ' h1.1 h1.2)
    μ'.isProbDist_jointProb (hG μ') heq
  change ∑ s : S, G.stationaryOf _ _ s * G.expectedRewardOf _ s =
    ∑ s : S, G.stationaryOf _ _ s * G.expectedRewardOf _ s
  simp_rw [hstat, G.expectedRewardOf_def, heq]

/-- Continuity on `[0, 1]` of the stationary distribution along `μ.mixJointAction μ' δ`. -/
theorem TeamStochasticGame.continuousOn_stationaryMix (hG : G.IsErgodic)
    (μ μ' : JointPolicy ι S A) (s : S) :
    ContinuousOn
      (fun δ : ℝ ↦ if h : δ ∈ Set.Icc (0 : ℝ) 1 then
        G.stationaryOf (μ.isProbDist_mixJointAction μ' h.1 h.2)
          (G.isIrreducible_transitionMatrixOf_mixJointAction hG μ μ' h.1 h.2) s
      else G.stationary hG μ s)
      (Set.Icc (0 : ℝ) 1) := by
  let B : ℝ → Matrix S S ℝ :=
    fun δ ↦ 1 - G.transitionMatrixOf (μ.mixJointAction μ' δ) + onesMatrix
  have hB_cont (u v : S) : ContinuousOn (fun δ : ℝ ↦ B δ u v) (Set.Icc (0 : ℝ) 1) := by
    have heq (δ : ℝ) : B δ u v = (1 : Matrix S S ℝ) u v -
        ((1 - δ) * G.transitionMatrix μ u v + δ * G.transitionMatrix μ' u v) + 1 := by
      simp only [B, G.transitionMatrixOf_mixJointAction, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, onesMatrix, Matrix.of_apply]
    simp_rw [heq]
    exact (continuousOn_const.sub (((continuousOn_const.sub continuousOn_id).mul
      continuousOn_const).add (continuousOn_id.mul continuousOn_const))).add continuousOn_const
  have hB_unit : ∀ δ ∈ Set.Icc (0 : ℝ) 1, IsUnit (B δ) := fun δ hδ ↦
    (G.isUnichainOf (μ.isProbDist_mixJointAction μ' hδ.1 hδ.2)
      (G.isIrreducible_transitionMatrixOf_mixJointAction hG μ μ' hδ.1 hδ.2)).isUnit_one_sub_add_ones
  have hsum_cont : ContinuousOn (fun δ : ℝ ↦ ∑ i : S, (B δ)⁻¹ i s) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_matrix_inv B hB_cont hB_unit i s
  refine hsum_cont.congr fun δ hδ ↦ ?_
  simp only [hδ, ↓reduceDIte]
  rw [stationaryOf_eq_unichain_stationary G _ _]
  exact ((G.isUnichainOf (μ.isProbDist_mixJointAction μ' hδ.1 hδ.2)
    (G.isIrreducible_transitionMatrixOf_mixJointAction
      hG μ μ' hδ.1 hδ.2)).sum_one_sub_add_ones_inv_col s).symm

/-- Performance derivative formula at `δ = 0` along the centralized joint-action mixture
`μ.mixJointAction μ' δ`. -/
theorem TeamStochasticGame.hasDerivWithinAt_mvPerfMix (β : ℝ) (hG : G.IsErgodic)
    (μ μ' : JointPolicy ι S A) :
    HasDerivWithinAt (G.mvPerfMix β hG μ μ')
      (∑ s : S, G.stationary hG μ s * ∑ a : ∀ i, A i, μ'.jointProb s a * G.mvAdv β hG μ s a)
      (Set.Icc (0 : ℝ) 1) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let statMix : ℝ → S → ℝ := fun δ s ↦
    if h : δ ∈ Set.Icc (0 : ℝ) 1 then
      G.stationaryOf (μ.isProbDist_mixJointAction μ' h.1 h.2)
        (G.isIrreducible_transitionMatrixOf_mixJointAction hG μ μ' h.1 h.2) s
    else G.stationary hG μ s
  have hstat_lim (s : S) :
      Tendsto (fun δ : ℝ ↦ statMix δ s) (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0)
        (𝓝 (G.stationary hG μ s)) := by
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hcont := (G.continuousOn_stationaryMix hG μ μ' s 0 h0).mono
      (Set.sdiff_subset : Set.Icc (0 : ℝ) 1 \ {0} ⊆ Set.Icc 0 1)
    have hval0 : statMix 0 s = G.stationary hG μ s := by
      simp only [statMix, h0, ↓reduceDIte, G.stationary_def]
      refine congrFun (G.stationaryOf_eq_of_eq _ _ _ _ ?_) s
      ext s' a'; simp [JointPolicy.mixJointAction_apply]
    change Tendsto (fun δ : ℝ ↦ statMix δ s) (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0)
      (𝓝 (statMix 0 s)) at hcont
    rwa [hval0] at hcont
  let L1 : ℝ → ℝ := fun δ ↦
    ∑ s : S, statMix δ s * ∑ a : ∀ i, A i, μ'.jointProb s a * G.mvAdv β hG μ s a
  let L0 : ℝ → ℝ := fun δ ↦
    ∑ s : S, statMix δ s * ∑ a : ∀ i, A i, μ'.jointProb s a * G.avgAdv hG μ s a
  have hlim_rhs : Tendsto (fun δ : ℝ ↦ L1 δ + β * δ * (L0 δ) ^ 2)
      (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0)
      (𝓝 (∑ s : S, G.stationary hG μ s *
        ∑ a : ∀ i, A i, μ'.jointProb s a * G.mvAdv β hG μ s a)) := by
    have hL1 : Tendsto L1 (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0)
        (𝓝 (∑ s : S, G.stationary hG μ s *
          ∑ a : ∀ i, A i, μ'.jointProb s a * G.mvAdv β hG μ s a)) :=
      tendsto_finsetSum Finset.univ fun s _ ↦ (hstat_lim s).mul tendsto_const_nhds
    have hL0 : Tendsto L0 (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0)
        (𝓝 (∑ s : S, G.stationary hG μ s *
          ∑ a : ∀ i, A i, μ'.jointProb s a * G.avgAdv hG μ s a)) :=
      tendsto_finsetSum Finset.univ fun s _ ↦ (hstat_lim s).mul tendsto_const_nhds
    have hid : Tendsto (fun δ : ℝ ↦ δ) (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0) (𝓝 0) :=
      continuousWithinAt_id
    simpa using hL1.add (((tendsto_const_nhds (x := β)).mul hid).mul (hL0.pow 2))
  refine hlim_rhs.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with δ hδ
  rcases hδ with ⟨hδIcc, hδne⟩
  have hδne' : δ ≠ 0 := by simpa using hδne
  rw [slope_def_field, G.mvPerfMix_zero, G.mvPerfMix_of_mem β hG μ μ' hδIcc]
  have hdiff := G.mvPerfOf_difference β hG μ (μ.isProbDist_mixJointAction μ' hδIcc.1 hδIcc.2)
    (G.isIrreducible_transitionMatrixOf_mixJointAction hG μ μ' hδIcc.1 hδIcc.2)
  have hadv (s : S) : ∑ a : ∀ i, A i, μ.mixJointAction μ' δ s a * G.mvAdv β hG μ s a =
      δ * ∑ a : ∀ i, A i, μ'.jointProb s a * G.mvAdv β hG μ s a := by
    simp only [JointPolicy.mixJointAction_apply, add_mul, mul_assoc, Finset.sum_add_distrib,
      ← Finset.mul_sum, G.expected_mvAdv_eq_zero β hG μ s, mul_zero, zero_add]
  have havg_diff := G.avgRewardOf_difference hG μ (μ.isProbDist_mixJointAction μ' hδIcc.1 hδIcc.2)
    (G.isIrreducible_transitionMatrixOf_mixJointAction hG μ μ' hδIcc.1 hδIcc.2)
  have havg_adv (s : S) : ∑ a : ∀ i, A i, μ.mixJointAction μ' δ s a * G.avgAdv hG μ s a =
      δ * ∑ a : ∀ i, A i, μ'.jointProb s a * G.avgAdv hG μ s a := by
    simp only [JointPolicy.mixJointAction_apply, add_mul, mul_assoc, Finset.sum_add_distrib,
      ← Finset.mul_sum, G.expected_mvAdv_eq_zero 0 hG μ s, mul_zero, zero_add]
  have hstat_eq (s : S) : G.stationaryOf (μ.isProbDist_mixJointAction μ' hδIcc.1 hδIcc.2)
      (G.isIrreducible_transitionMatrixOf_mixJointAction hG μ μ' hδIcc.1 hδIcc.2) s =
      statMix δ s := by simp only [statMix, hδIcc, ↓reduceDIte]
  simp_rw [hadv, hstat_eq, mul_left_comm (statMix δ _) δ, ← Finset.mul_sum] at hdiff
  simp_rw [havg_adv, hstat_eq, mul_left_comm (statMix δ _) δ, ← Finset.mul_sum] at havg_diff
  change L1 δ + β * δ * (L0 δ) ^ 2 = _
  rw [hdiff, havg_diff]; field_simp [hδne']; ring

/-- Exact `derivWithin` evaluation of `mvPerfMix` at `δ = 0`. -/
@[simp]
theorem TeamStochasticGame.derivWithin_mvPerfMix_zero (β : ℝ) (hG : G.IsErgodic)
    (μ μ' : JointPolicy ι S A) :
    derivWithin (G.mvPerfMix β hG μ μ') (Set.Icc (0 : ℝ) 1) 0 =
      ∑ s : S, G.stationary hG μ s * ∑ a : ∀ i, A i, μ'.jointProb s a * G.mvAdv β hG μ s a :=
  (G.hasDerivWithinAt_mvPerfMix β hG μ μ').derivWithin
    (uniqueDiffOn_Icc_zero_one 0 ⟨le_rfl, zero_le_one⟩)

/-- Along a unilateral policy mixture, `mvPerf` agrees with `mvPerfMix` on `[0, 1]`. -/
theorem TeamStochasticGame.mvPerf_update_mix_eq_mvPerfMix (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) (i : ι) (μi' : AgentPolicy S (A i)) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    G.mvPerf β hG (μ.update i ((μ i).mix μi' hδ0 hδ1)) =
      G.mvPerfMix β hG μ (μ.update i μi') δ := by
  rw [G.mvPerfMix_of_mem β hG μ (μ.update i μi') ⟨hδ0, hδ1⟩, G.mvPerf_def]
  exact G.mvPerfOf_eq_of_eq β _ _ _ _ (JointPolicy.jointProb_update_mix μ i μi' hδ0 hδ1)

/-- Along a unilateral policy mixture, `avgReward` agrees with `avgRewardMix` on `[0, 1]`. -/
theorem TeamStochasticGame.avgReward_update_mix_eq_avgRewardMix (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) (i : ι) (μi' : AgentPolicy S (A i)) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    G.avgReward hG (μ.update i ((μ i).mix μi' hδ0 hδ1)) =
      G.avgRewardMix hG μ (μ.update i μi') δ := by
  have heq := G.mvPerf_update_mix_eq_mvPerfMix 0 hG μ i μi' hδ0 hδ1
  have hm1 : G.mvPerf 0 hG (μ.update i ((μ i).mix μi' hδ0 hδ1)) =
      G.avgReward hG (μ.update i ((μ i).mix μi' hδ0 hδ1)) := by
    rw [G.mvPerf_def, zero_mul, sub_zero]
  have hm2 : G.mvPerfMix 0 hG μ (μ.update i μi') δ = G.avgRewardMix hG μ (μ.update i μi') δ := by
    rw [G.mvPerfMix_of_mem 0 hG μ (μ.update i μi') ⟨hδ0, hδ1⟩,
      G.avgRewardMix_of_mem hG μ (μ.update i μi') ⟨hδ0, hδ1⟩,
      mvPerfOf_eq G 0 _ _, zero_mul, sub_zero]
  linarith

/-- Directional derivative of `mvPerf` along the decentralized product mixture `μ.prodMix μ' u`
at every `t ∈ [0, 1]`. -/
theorem TeamStochasticGame.hasDerivWithinAt_mvPerf_prodMix (β : ℝ) (hG : G.IsErgodic)
    (μ μ' : JointPolicy ι S A) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun u ↦ if h : u ∈ Set.Icc (0 : ℝ) 1 then G.mvPerf β hG (μ.prodMix μ' h.1 h.2) else 0)
      (∑ s : S, G.stationary hG (μ.prodMix μ' ht.1 ht.2) s * ∑ a : ∀ i, A i,
        (∑ i : ι, (μ' i s (a i) - μ i s (a i)) *
          ∏ j ∈ Finset.univ.erase i, (μ.prodMix μ' ht.1 ht.2) j s (a j)) *
          G.mvAdv β hG (μ.prodMix μ' ht.1 ht.2) s a)
      (Set.Icc (0 : ℝ) 1) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let μ_t := μ.prodMix μ' ht.1 ht.2
  let p (s : S) (a : ∀ i, A i) (u : ℝ) : ℝ :=
    ∏ i : ι, ((1 - u) * μ i s (a i) + u * μ' i s (a i))
  have hp_slope (s : S) (a : ∀ i, A i) :
      Tendsto (slope (p s a) t) (𝓝[Set.Icc (0 : ℝ) 1 \ {t}] t)
        (𝓝 (∑ i : ι, (μ' i s (a i) - μ i s (a i)) *
          ∏ j ∈ Finset.univ.erase i, μ_t j s (a j))) := by
    have hp_deriv : HasDerivAt (p s a)
        (∑ i : ι, (∏ j ∈ Finset.univ.erase i, μ_t j s (a j)) * (μ' i s (a i) - μ i s (a i))) t := by
      have hi (i : ι) :
          HasDerivAt (fun u : ℝ ↦ (1 - u) * μ i s (a i) + u * μ' i s (a i))
            (μ' i s (a i) - μ i s (a i)) t := by
        have h1 : HasDerivAt (fun u : ℝ ↦ (1 - u) * μ i s (a i)) (-μ i s (a i)) t := by
          simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (μ i s (a i))
        have h2 : HasDerivAt (fun u : ℝ ↦ u * μ' i s (a i)) (μ' i s (a i)) t := by
          simpa using (hasDerivAt_id t).mul_const (μ' i s (a i))
        simpa [sub_eq_add_neg, add_comm] using h1.fun_add h2
      simpa [p, μ_t, JointPolicy.prodMix_apply, AgentPolicy.mix_apply, smul_eq_mul] using
        (HasDerivAt.fun_finsetProd fun i _ ↦ hi i)
    have h0 := (hasDerivAt_iff_tendsto_slope.mp hp_deriv).mono_left
      (nhdsWithin_mono t fun _ (hx : _ ∈ Set.Icc (0 : ℝ) 1 \ {t}) ↦ hx.2)
    simpa [mul_comm] using h0
  have hstat_lim (s : S) :
      Tendsto (fun u : ℝ ↦ G.stationary hG (prodMixTotal μ μ' u) s)
        (𝓝[Set.Icc (0 : ℝ) 1 \ {t}] t) (𝓝 (G.stationary hG μ_t s)) := by
    have hcont := ((G.continuous_stationary hG s).comp_continuousOn
      (continuousOn_prodMixTotal μ μ') t ht).mono
      (Set.sdiff_subset : Set.Icc (0 : ℝ) 1 \ {t} ⊆ Set.Icc 0 1)
    have hvt : prodMixTotal μ μ' t = μ_t := by simp [prodMixTotal, ht, μ_t]
    change Tendsto (fun u : ℝ ↦ G.stationary hG (prodMixTotal μ μ' u) s)
      (𝓝[Set.Icc (0 : ℝ) 1 \ {t}] t) (𝓝 (G.stationary hG (prodMixTotal μ μ' t) s)) at hcont
    rwa [hvt] at hcont
  have havg_lim :
      Tendsto (fun u : ℝ ↦ G.avgReward hG (prodMixTotal μ μ' u))
        (𝓝[Set.Icc (0 : ℝ) 1 \ {t}] t) (𝓝 (G.avgReward hG μ_t)) := by
    have hcont := ((G.continuous_avgReward hG).comp_continuousOn
      (continuousOn_prodMixTotal μ μ') t ht).mono
      (Set.sdiff_subset : Set.Icc (0 : ℝ) 1 \ {t} ⊆ Set.Icc 0 1)
    have hvt : prodMixTotal μ μ' t = μ_t := by simp [prodMixTotal, ht, μ_t]
    change Tendsto (fun u : ℝ ↦ G.avgReward hG (prodMixTotal μ μ' u))
      (𝓝[Set.Icc (0 : ℝ) 1 \ {t}] t) (𝓝 (G.avgReward hG (prodMixTotal μ μ' t))) at hcont
    rwa [hvt] at hcont
  let T (f : S → (∀ i, A i) → ℝ) (u : ℝ) : ℝ := ∑ s : S,
    G.stationary hG (prodMixTotal μ μ' u) s * ∑ a : ∀ i, A i, slope (p s a) t u * f s a
  have hT_lim (f : S → (∀ i, A i) → ℝ) :
      Tendsto (T f) (𝓝[Set.Icc (0 : ℝ) 1 \ {t}] t)
        (𝓝 (∑ s : S, G.stationary hG μ_t s * ∑ a : ∀ i, A i,
          (∑ i : ι, (μ' i s (a i) - μ i s (a i)) *
            ∏ j ∈ Finset.univ.erase i, μ_t j s (a j)) * f s a)) :=
    tendsto_finsetSum Finset.univ fun s _ ↦ (hstat_lim s).mul
      (tendsto_finsetSum Finset.univ fun a _ ↦ (hp_slope s a).mul tendsto_const_nhds)
  have hquad : Tendsto (fun u : ℝ ↦ β * T (G.avgAdv hG μ_t) u *
      (G.avgReward hG (prodMixTotal μ μ' u) - G.avgReward hG μ_t))
      (𝓝[Set.Icc (0 : ℝ) 1 \ {t}] t) (𝓝 0) := by
    have h0 := ((tendsto_const_nhds (x := β)).mul (hT_lim (G.avgAdv hG μ_t))).mul
      (havg_lim.sub (tendsto_const_nhds (x := G.avgReward hG μ_t)))
    simpa only [sub_self, mul_zero] using h0
  have hsum : Tendsto (fun u : ℝ ↦ T (G.mvAdv β hG μ_t) u + β * T (G.avgAdv hG μ_t) u *
      (G.avgReward hG (prodMixTotal μ μ' u) - G.avgReward hG μ_t))
      (𝓝[Set.Icc (0 : ℝ) 1 \ {t}] t)
      (𝓝 (∑ s : S, G.stationary hG μ_t s * ∑ a : ∀ i, A i,
        (∑ i : ι, (μ' i s (a i) - μ i s (a i)) *
          ∏ j ∈ Finset.univ.erase i, μ_t j s (a j)) * G.mvAdv β hG μ_t s a)) := by
    simpa only [add_zero] using (hT_lim (G.mvAdv β hG μ_t)).add hquad
  refine hsum.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with u hu
  rcases hu with ⟨huIcc, hune⟩
  have hune' : u - t ≠ 0 := sub_ne_zero.mpr (by simpa using hune)
  let μ_u := μ.prodMix μ' huIcc.1 huIcc.2
  have hprod_eq (u' : ℝ) (hu' : u' ∈ Set.Icc (0 : ℝ) 1) (s : S) (a : ∀ i, A i) :
      (μ.prodMix μ' hu'.1 hu'.2).jointProb s a = p s a u' := by
    simp [p, JointPolicy.jointProb_apply, JointPolicy.prodMix_apply, AgentPolicy.mix_apply]
  have hsub (f : S → (∀ i, A i) → ℝ) (hf0 : ∀ s, ∑ a, μ_t.jointProb s a * f s a = 0) :
      (∑ s : S, G.stationary hG μ_u s * ∑ a : ∀ i, A i, μ_u.jointProb s a * f s a) =
        (u - t) * T f u := by
    have hrow (s : S) : ∑ a : ∀ i, A i, μ_u.jointProb s a * f s a =
        (u - t) * ∑ a : ∀ i, A i, slope (p s a) t u * f s a := by
      calc ∑ a : ∀ i, A i, μ_u.jointProb s a * f s a
          = ∑ a : ∀ i, A i, (μ_u.jointProb s a - μ_t.jointProb s a) * f s a := by
            simp_rw [sub_mul, Finset.sum_sub_distrib, hf0 s, sub_zero]
        _ = ∑ a : ∀ i, A i, ((u - t) * slope (p s a) t u) * f s a := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [hprod_eq u huIcc s a, hprod_eq t ht s a, slope_def_field, mul_div_cancel₀ _ hune']
        _ = (u - t) * ∑ a : ∀ i, A i, slope (p s a) t u * f s a := by
            simp_rw [mul_assoc, ← Finset.mul_sum]
    have hpm : prodMixTotal μ μ' u = μ_u := by simp [prodMixTotal, huIcc, μ_u]
    simp_rw [hrow, T, hpm, mul_left_comm (G.stationary hG μ_u _) (u - t), ← Finset.mul_sum]
  have hdiff := G.mvPerf_difference β hG μ_t μ_u
  have havg_diff := G.avgReward_difference hG μ_t μ_u
  rw [hsub (G.mvAdv β hG μ_t) (G.expected_mvAdv_eq_zero β hG μ_t)] at hdiff
  rw [hsub (G.avgAdv hG μ_t) (G.expected_mvAdv_eq_zero 0 hG μ_t)] at havg_diff
  have hpm : prodMixTotal μ μ' u = μ_u := by simp [prodMixTotal, huIcc, μ_u]
  simp only [slope_def_field, huIcc, ht, ↓reduceDIte]
  change _ = (G.mvPerf β hG μ_u - G.mvPerf β hG μ_t) / (u - t)
  rw [hdiff, hpm]
  have hsq : (G.avgReward hG μ_u - G.avgReward hG μ_t) ^ 2 =
      ((u - t) * T (G.avgAdv hG μ_t) u) * (G.avgReward hG μ_u - G.avgReward hG μ_t) := by
    rw [← havg_diff, sq]
  rw [hsq]; field_simp [hune']

end ContinuityAndKemenyMax

end Papers.arxiv_2503_22779
