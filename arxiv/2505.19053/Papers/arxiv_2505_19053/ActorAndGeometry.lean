module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Hoppe, Léo Baty, Louis Bouvier, Axel
   Parmentier, Maximilian Schiffer, "Structured Reinforcement Learning for Combinatorial
   Decision-Making", arXiv:2505.19053 (v2), https://arxiv.org/abs/2505.19053. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2505_19053.Defs

import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.Order.Field

/-!
# Combinatorial MDPs, CO-Layer Normal Fan Geometry, and Target Action Limits (`arXiv:2505.19053v2`)

Formalization of Problem 1, Section 2.1, Figure 2, and Appendix A of *Structured Reinforcement
Learning for Combinatorial Decision-Making* (`arXiv:2505.19053v2`).

## Main declarations

- `Papers.«arxiv-2505.19053».not_isExogenousNoise_iff_isEndogenousNoise`,
  `Papers.«arxiv-2505.19053».singleStageReturn_diracSimplexPolicy`,
  `Papers.«arxiv-2505.19053».bellmanOptimalQOp_mono`,
  `Papers.«arxiv-2505.19053».abs_bellmanOptimalQOp_sub_le`,
  `Papers.«arxiv-2505.19053».eq_of_isBellmanOptimalQ`,
  `Papers.«arxiv-2505.19053».finiteHorizonOptQ`,
  `Papers.«arxiv-2505.19053».finiteHorizonReturn_le_sup'_finiteHorizonOptQ`,
  `Papers.«arxiv-2505.19053».stagedFiniteHorizonReturn_greedyStagePolicy`,
  `Papers.«arxiv-2505.19053».stagedFiniteHorizonReturn_le_greedyStagePolicy`.
- `Papers.«arxiv-2505.19053».isLinearMaxAction_iff_forall_momentPolytope`,
  `Papers.«arxiv-2505.19053».mem_normalCone_momentPolytope_singleton_iff`,
  `Papers.«arxiv-2505.19053».iUnion_normalCone_momentPolytope_eq_univ`,
  `Papers.«arxiv-2505.19053».ae_stdGaussian_hasFDerivAt_coLayer_zero`,
  `Papers.«arxiv-2505.19053».ae_volume_hasFDerivAt_coLayer_zero`.
- `Papers.«arxiv-2505.19053».convexOn_unregularizedFYLoss`,
  `Papers.«arxiv-2505.19053».unregularizedFYLoss_fin2_convex_not_smooth_not_strictConvex`,
  `Papers.«arxiv-2505.19053».softmaxTargetAction_mem_momentPolytope`,
  `Papers.«arxiv-2505.19053».tendsto_softmaxTargetAction_atTop`,
  `Papers.«arxiv-2505.19053».tendsto_softmaxTargetAction_nhdsWithin_zero_right`.

## Source correspondence

Anchored to `neurips_2025.tex` (`arXiv:2505.19053v2`):
`\label{sec:prob_1}`, `\label{subsec:SRL}`, `\label{fig:polytope_action}`,
`\label{eq:target_action}`, `\label{eq:single_stage_mdp}`, and `\label{app:COAML-pipelines}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace NNReal

namespace Papers.arxiv_2505_19053

/-! ### 1. Combinatorial MDP, Noise Dichotomy, Returns, and Bellman Optimality -/

section CMDP

variable {S : Type*} {d : S → ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- Noise is not exogenous if and only if it is endogenous. -/
theorem not_isExogenousNoise_iff_isEndogenousNoise (M : CombinatorialMDP S d Ξ) :
    ¬ IsExogenousNoise M ↔ IsEndogenousNoise M := by
  simp only [isExogenousNoise_iff, isEndogenousNoise_iff]; push Not; rfl

/-- Noise is not endogenous if and only if it is exogenous. -/
theorem not_isEndogenousNoise_iff_isExogenousNoise (M : CombinatorialMDP S d Ξ) :
    ¬ IsEndogenousNoise M ↔ IsExogenousNoise M := by
  rw [← not_isExogenousNoise_iff_isEndogenousNoise, not_not]

/-- Under `IsExogenousNoise M`, `M.noiseKernel s a` agrees across all $a \in \mathcal{A}(s)$. -/
theorem exogenous_noiseKernel_eq {M : CombinatorialMDP S d Ξ} (hM : IsExogenousNoise M) (s : S)
    {a₁ a₂ : EuclideanSpace ℝ (Fin (d s))} (ha₁ : a₁ ∈ M.actions s) (ha₂ : a₂ ∈ M.actions s) :
    M.noiseKernel s a₁ = M.noiseKernel s a₂ :=
  isExogenousNoise_iff.mp hM s a₁ ha₁ a₂ ha₂

/-- Single-stage return under the deterministic CO-layer policy $\pi(s) = \delta_{f(\varphi(s))}$.
-/
theorem singleStageReturn_diracSimplexPolicy (M : CombinatorialMDP S d Ξ)
    (φ : (s : S) → EuclideanSpace ℝ (Fin (d s))) (s : S) :
    singleStageReturn M
        (fun s' ↦ diracSimplexPolicy (M.actions s') (M.actions_nonempty s') (φ s')) s =
      expectedImmediateReward M s (coLayer (M.actions s) (M.actions_nonempty s) (φ s)) := by
  rw [singleStageReturn_def, Fintype.sum_eq_single ⟨coLayer (M.actions s) (M.actions_nonempty s)
    (φ s), coLayer_mem (M.actions s) (M.actions_nonempty s) (φ s)⟩]
  · rw [diracSimplexPolicy_apply_self, one_mul]
  · intro a ha; rw [diracSimplexPolicy_apply_of_ne _ _ _ (fun h ↦ ha (Subtype.ext h)), zero_mul]

/-- Monotonicity of `bellmanOptimalQOp` for $0 \le \gamma$. -/
theorem bellmanOptimalQOp_mono (M : CombinatorialMDP S d Ξ) {γ : ℝ} (hγ : 0 ≤ γ)
    {Q₁ Q₂ : (s : S) → EuclideanSpace ℝ (Fin (d s)) → ℝ}
    (hQ : ∀ s', ∀ a' ∈ M.actions s', Q₁ s' a' ≤ Q₂ s' a') (s : S)
    (a : EuclideanSpace ℝ (Fin (d s)))
    (hint₁ : Integrable (fun ξ ↦ (M.actions (M.nextState s a ξ)).sup' (M.actions_nonempty _)
      (fun a' ↦ Q₁ (M.nextState s a ξ) a')) (M.noiseKernel s a))
    (hint₂ : Integrable (fun ξ ↦ (M.actions (M.nextState s a ξ)).sup' (M.actions_nonempty _)
      (fun a' ↦ Q₂ (M.nextState s a ξ) a')) (M.noiseKernel s a)) :
    bellmanOptimalQOp M γ Q₁ s a ≤ bellmanOptimalQOp M γ Q₂ s a := by
  rw [bellmanOptimalQOp_def, bellmanOptimalQOp_def]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (integral_mono hint₁ hint₂ fun ξ ↦ ?_) hγ) _
  exact Finset.sup'_le _ _ fun a' ha' ↦
    (hQ _ a' ha').trans (Finset.le_sup' (fun b ↦ Q₂ (M.nextState s a ξ) b) ha')

private lemma abs_sup'_sub_sup'_le {α : Type*} {s : Finset α} (hs : s.Nonempty) {f g : α → ℝ}
    {B : ℝ} (hB : ∀ x ∈ s, |f x - g x| ≤ B) : |s.sup' hs f - s.sup' hs g| ≤ B :=
  abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add.mpr (s.sup'_le hs f fun x hx ↦ by
      linarith [(abs_sub_le_iff.mp (hB x hx)).1, s.le_sup' g hx]),
     sub_le_iff_le_add.mpr (s.sup'_le hs g fun x hx ↦ by
      linarith [(abs_sub_le_iff.mp (hB x hx)).2, s.le_sup' f hx])⟩

/-- Supremum-norm $\gamma$-contraction bound for `bellmanOptimalQOp`. -/
theorem abs_bellmanOptimalQOp_sub_le (M : CombinatorialMDP S d Ξ) {γ B : ℝ} (hγ : 0 ≤ γ)
    {Q₁ Q₂ : (s : S) → EuclideanSpace ℝ (Fin (d s)) → ℝ}
    (hQ : ∀ s', ∀ a' ∈ M.actions s', |Q₁ s' a' - Q₂ s' a'| ≤ B) (s : S)
    (a : EuclideanSpace ℝ (Fin (d s)))
    (hint₁ : Integrable (fun ξ ↦ (M.actions (M.nextState s a ξ)).sup' (M.actions_nonempty _)
      (fun a' ↦ Q₁ (M.nextState s a ξ) a')) (M.noiseKernel s a))
    (hint₂ : Integrable (fun ξ ↦ (M.actions (M.nextState s a ξ)).sup' (M.actions_nonempty _)
      (fun a' ↦ Q₂ (M.nextState s a ξ) a')) (M.noiseKernel s a)) :
    |bellmanOptimalQOp M γ Q₁ s a - bellmanOptimalQOp M γ Q₂ s a| ≤ γ * B := by
  rw [bellmanOptimalQOp_def, bellmanOptimalQOp_def, add_sub_add_left_eq_sub, ← mul_sub,
    ← integral_sub hint₁ hint₂, abs_mul, abs_of_nonneg hγ]
  refine mul_le_mul_of_nonneg_left ?_ hγ
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (hint₁.sub hint₂).norm
    (integrable_const B) fun ξ ↦ ?_).trans (by simp))
  rw [Real.norm_eq_abs]
  exact abs_sup'_sub_sup'_le (M.actions_nonempty _) fun a' ha' ↦ hQ _ a' ha'

/-- Uniqueness of bounded solutions to `IsBellmanOptimalQ M γ` when $0 \le \gamma < 1$. -/
theorem eq_of_isBellmanOptimalQ (M : CombinatorialMDP S d Ξ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {Q₁ Q₂ : (s : S) → EuclideanSpace ℝ (Fin (d s)) → ℝ}
    (hQ₁ : IsBellmanOptimalQ M γ Q₁) (hQ₂ : IsBellmanOptimalQ M γ Q₂)
    (hint₁ : ∀ s, ∀ a ∈ M.actions s, Integrable
      (fun ξ ↦ (M.actions (M.nextState s a ξ)).sup' (M.actions_nonempty _)
        (fun a' ↦ Q₁ (M.nextState s a ξ) a')) (M.noiseKernel s a))
    (hint₂ : ∀ s, ∀ a ∈ M.actions s, Integrable
      (fun ξ ↦ (M.actions (M.nextState s a ξ)).sup' (M.actions_nonempty _)
        (fun a' ↦ Q₂ (M.nextState s a ξ) a')) (M.noiseKernel s a))
    (hB : ∃ B : ℝ, ∀ s, ∀ a ∈ M.actions s, |Q₁ s a - Q₂ s a| ≤ B) :
    ∀ s, ∀ a ∈ M.actions s, Q₁ s a = Q₂ s a := by
  obtain ⟨B, hB⟩ := hB
  have hiter : ∀ (k : ℕ) (s : S), ∀ a ∈ M.actions s, |Q₁ s a - Q₂ s a| ≤ γ ^ k * B := by
    intro k; induction k with
    | zero => intro s a ha; simpa using hB s a ha
    | succ k ih =>
      intro s a ha
      rw [isBellmanOptimalQ_iff.mp hQ₁ s a ha, isBellmanOptimalQ_iff.mp hQ₂ s a ha,
        pow_succ', mul_assoc]
      exact abs_bellmanOptimalQOp_sub_le M hγ₀ ih s a (hint₁ s a ha) (hint₂ s a ha)
  intro s a ha
  have htend : Tendsto (fun k : ℕ ↦ γ ^ k * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const B
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds htend
    (Eventually.of_forall fun k ↦ hiter k s a ha)))

/-- Recursive finite-horizon optimal Q-values $Q_T^*(s, a)$ iterating `bellmanOptimalQOp M γ`. -/
noncomputable def finiteHorizonOptQ (M : CombinatorialMDP S d Ξ) (γ : ℝ) :
    ℕ → (s : S) → EuclideanSpace ℝ (Fin (d s)) → ℝ
  | 0 => expectedImmediateReward M
  | T + 1 => bellmanOptimalQOp M γ (finiteHorizonOptQ M γ T)

/-- Stage-`0` evaluation of `finiteHorizonOptQ`. -/
@[simp, grind =]
lemma finiteHorizonOptQ_zero (M : CombinatorialMDP S d Ξ) (γ : ℝ) (s : S)
    (a : EuclideanSpace ℝ (Fin (d s))) :
    finiteHorizonOptQ M γ 0 s a = expectedImmediateReward M s a := by rfl

/-- Stage-`T + 1` Bellman recursion for `finiteHorizonOptQ`. -/
@[simp, grind =]
lemma finiteHorizonOptQ_succ (M : CombinatorialMDP S d Ξ) (γ : ℝ) (T : ℕ) (s : S)
    (a : EuclideanSpace ℝ (Fin (d s))) :
    finiteHorizonOptQ M γ (T + 1) s a = bellmanOptimalQOp M γ (finiteHorizonOptQ M γ T) s a := by
  rfl

/-- Cumulative discounted return over `[0, T]` for a stage-dependent Markov policy `π`. -/
noncomputable def stagedFiniteHorizonReturn (M : CombinatorialMDP S d Ξ) (γ : ℝ)
    (π : ℕ → (s : S) → EuclideanSpace ℝ (M.actions s)) : ℕ → S → ℝ
  | 0, s => singleStageReturn M (π 0) s
  | T + 1, s =>
      ∑ a : M.actions s, π (T + 1) s a *
        (expectedImmediateReward M s (a : EuclideanSpace ℝ (Fin (d s))) +
          γ * ∫ ξ, stagedFiniteHorizonReturn M γ π T (M.nextState s a ξ) ∂(M.noiseKernel s a))

/-- Stage-`0` evaluation of `stagedFiniteHorizonReturn`. -/
@[simp, grind =]
lemma stagedFiniteHorizonReturn_zero (M : CombinatorialMDP S d Ξ) (γ : ℝ)
    (π : ℕ → (s : S) → EuclideanSpace ℝ (M.actions s)) (s : S) :
    stagedFiniteHorizonReturn M γ π 0 s = singleStageReturn M (π 0) s := by rfl

/-- Stage-`T + 1` recursion for `stagedFiniteHorizonReturn`. -/
@[simp, grind =]
lemma stagedFiniteHorizonReturn_succ (M : CombinatorialMDP S d Ξ) (γ : ℝ)
    (π : ℕ → (s : S) → EuclideanSpace ℝ (M.actions s)) (T : ℕ) (s : S) :
    stagedFiniteHorizonReturn M γ π (T + 1) s =
      ∑ a : M.actions s, π (T + 1) s a *
        (expectedImmediateReward M s (a : EuclideanSpace ℝ (Fin (d s))) +
          γ * ∫ ξ, stagedFiniteHorizonReturn M γ π T (M.nextState s a ξ) ∂(M.noiseKernel s a)) :=
  by rfl

/-- On stationary policies, `stagedFiniteHorizonReturn` agrees with `finiteHorizonReturn`. -/
theorem stagedFiniteHorizonReturn_const (M : CombinatorialMDP S d Ξ) (γ : ℝ)
    (π : (s : S) → EuclideanSpace ℝ (M.actions s)) (T : ℕ) (s : S) :
    stagedFiniteHorizonReturn M γ (fun _ ↦ π) T s = finiteHorizonReturn M γ π T s := by
  induction T generalizing s with
  | zero => rw [stagedFiniteHorizonReturn_zero, finiteHorizonReturn_zero]
  | succ T ih => simp only [stagedFiniteHorizonReturn_succ, finiteHorizonReturn_succ, ih]

private lemma sum_probSimplex_mul_le {ι : Type*} [Fintype ι] {q : EuclideanSpace ℝ ι}
    (hq : q ∈ Convex.probSimplex ι) {f : ι → ℝ} {C : ℝ} (hf : ∀ i, f i ≤ C) :
    ∑ i : ι, q i * f i ≤ C := by
  obtain ⟨hq_nn, hq_sum⟩ := Convex.mem_probSimplex_iff.mp hq
  exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hf i) (hq_nn i)).trans
    (by rw [← Finset.sum_mul, hq_sum, one_mul])

/-- Finite-horizon Bellman upper bound for stage-dependent simplex policies. -/
theorem stagedFiniteHorizonReturn_le_sup'_finiteHorizonOptQ (M : CombinatorialMDP S d Ξ)
    {γ : ℝ} (hγ : 0 ≤ γ) {π : ℕ → (s : S) → EuclideanSpace ℝ (M.actions s)}
    (hπ : ∀ t s, π t s ∈ Convex.probSimplex (M.actions s)) (T : ℕ)
    (hintπ : ∀ t < T, ∀ s, ∀ a ∈ M.actions s,
      Integrable (fun ξ ↦ stagedFiniteHorizonReturn M γ π t (M.nextState s a ξ))
        (M.noiseKernel s a))
    (hintOpt : ∀ t < T, ∀ s, ∀ a ∈ M.actions s,
      Integrable (fun ξ ↦ (M.actions (M.nextState s a ξ)).sup' (M.actions_nonempty _)
        (fun a' ↦ finiteHorizonOptQ M γ t (M.nextState s a ξ) a')) (M.noiseKernel s a))
    (s : S) :
    stagedFiniteHorizonReturn M γ π T s ≤
      (M.actions s).sup' (M.actions_nonempty s) (fun a ↦ finiteHorizonOptQ M γ T s a) := by
  induction T generalizing s with
  | zero =>
    rw [stagedFiniteHorizonReturn_zero, singleStageReturn_def]
    exact sum_probSimplex_mul_le (hπ 0 s) fun a ↦
      Finset.le_sup' (fun b ↦ finiteHorizonOptQ M γ 0 s b) a.2
  | succ T ih =>
    rw [stagedFiniteHorizonReturn_succ]
    refine sum_probSimplex_mul_le (hπ (T + 1) s) fun a ↦ ?_
    refine (add_le_add_right (mul_le_mul_of_nonneg_left (integral_mono
      (hintπ T (Nat.lt_succ_self T) s a a.2) (hintOpt T (Nat.lt_succ_self T) s a a.2) fun ξ ↦
        ih (fun t ht ↦ hintπ t (Nat.lt_succ_of_lt ht))
          (fun t ht ↦ hintOpt t (Nat.lt_succ_of_lt ht)) _) hγ) _).trans ?_
    rw [← bellmanOptimalQOp_def, ← finiteHorizonOptQ_succ]
    exact Finset.le_sup' (fun b ↦ finiteHorizonOptQ M γ (T + 1) s b) a.2

/-- Finite-horizon Bellman upper bound for stationary simplex policies `π`. -/
theorem finiteHorizonReturn_le_sup'_finiteHorizonOptQ (M : CombinatorialMDP S d Ξ)
    {γ : ℝ} (hγ : 0 ≤ γ) {π : (s : S) → EuclideanSpace ℝ (M.actions s)}
    (hπ : ∀ s, π s ∈ Convex.probSimplex (M.actions s)) (T : ℕ)
    (hintπ : ∀ t < T, ∀ s, ∀ a ∈ M.actions s,
      Integrable (fun ξ ↦ finiteHorizonReturn M γ π t (M.nextState s a ξ))
        (M.noiseKernel s a))
    (hintOpt : ∀ t < T, ∀ s, ∀ a ∈ M.actions s,
      Integrable (fun ξ ↦ (M.actions (M.nextState s a ξ)).sup' (M.actions_nonempty _)
        (fun a' ↦ finiteHorizonOptQ M γ t (M.nextState s a ξ) a')) (M.noiseKernel s a))
    (s : S) :
    finiteHorizonReturn M γ π T s ≤
      (M.actions s).sup' (M.actions_nonempty s) (fun a ↦ finiteHorizonOptQ M γ T s a) := by
  rw [← stagedFiniteHorizonReturn_const]
  refine stagedFiniteHorizonReturn_le_sup'_finiteHorizonOptQ M hγ (fun _ ↦ hπ) T ?_ hintOpt s
  intro t ht s' a ha; simpa [stagedFiniteHorizonReturn_const] using hintπ t ht s' a ha

private noncomputable def greedyStageAction (M : CombinatorialMDP S d Ξ) (γ : ℝ) (t : ℕ) (s : S) :
    M.actions s :=
  ⟨((M.actions s).exists_mem_eq_sup' (M.actions_nonempty s)
      (fun a ↦ finiteHorizonOptQ M γ t s a)).choose,
    ((M.actions s).exists_mem_eq_sup' (M.actions_nonempty s)
      (fun a ↦ finiteHorizonOptQ M γ t s a)).choose_spec.1⟩

private lemma finiteHorizonOptQ_greedyStageAction (M : CombinatorialMDP S d Ξ) (γ : ℝ) (t : ℕ)
    (s : S) :
    finiteHorizonOptQ M γ t s (greedyStageAction M γ t s) =
      (M.actions s).sup' (M.actions_nonempty s) (fun a ↦ finiteHorizonOptQ M γ t s a) :=
  ((M.actions s).exists_mem_eq_sup' (M.actions_nonempty s)
    (fun a ↦ finiteHorizonOptQ M γ t s a)).choose_spec.2.symm

/-- Deterministic stage-wise greedy Dirac policy maximizing `finiteHorizonOptQ M γ t s`. -/
noncomputable def greedyStagePolicy (M : CombinatorialMDP S d Ξ) (γ : ℝ) (t : ℕ) (s : S) :
    EuclideanSpace ℝ (M.actions s) :=
  by classical exact EuclideanSpace.single (greedyStageAction M γ t s) 1

/-- At every stage `t` and state `s`, `greedyStagePolicy M γ t s` belongs to `probSimplex`. -/
theorem greedyStagePolicy_mem_probSimplex (M : CombinatorialMDP S d Ξ) (γ : ℝ) (t : ℕ) (s : S) :
    greedyStagePolicy M γ t s ∈ Convex.probSimplex (M.actions s) := by
  classical
  rw [Convex.mem_probSimplex_iff]
  refine ⟨fun a ↦ ?_, ?_⟩
  · by_cases ha : a = greedyStageAction M γ t s
    · subst ha; simp [greedyStagePolicy]
    · simp [greedyStagePolicy, ha]
  · rw [Fintype.sum_eq_single (greedyStageAction M γ t s)]
    · simp [greedyStagePolicy]
    · intro a ha; simp [greedyStagePolicy, ha]

/-- Exact Bellman optimality attainment by `greedyStagePolicy M γ` at each stage. -/
theorem stagedFiniteHorizonReturn_greedyStagePolicy (M : CombinatorialMDP S d Ξ) (γ : ℝ)
    (T : ℕ) (s : S) :
    stagedFiniteHorizonReturn M γ (greedyStagePolicy M γ) T s =
      (M.actions s).sup' (M.actions_nonempty s) (fun a ↦ finiteHorizonOptQ M γ T s a) := by
  classical
  induction T generalizing s with
  | zero =>
    rw [stagedFiniteHorizonReturn_zero, singleStageReturn_def,
      Fintype.sum_eq_single (greedyStageAction M γ 0 s)]
    · have h1 : greedyStagePolicy M γ 0 s (greedyStageAction M γ 0 s) = 1 := by
        simp [greedyStagePolicy]
      rw [h1, one_mul, ← finiteHorizonOptQ_zero M γ s, finiteHorizonOptQ_greedyStageAction]
    · intro a ha; simp [greedyStagePolicy, ha]
  | succ T ih =>
    rw [stagedFiniteHorizonReturn_succ, Fintype.sum_eq_single (greedyStageAction M γ (T + 1) s)]
    · have h1 : greedyStagePolicy M γ (T + 1) s (greedyStageAction M γ (T + 1) s) = 1 := by
        simp [greedyStagePolicy]
      rw [h1, one_mul]; simp_rw [ih]
      rw [← bellmanOptimalQOp_def, ← finiteHorizonOptQ_succ]
      exact finiteHorizonOptQ_greedyStageAction M γ (T + 1) s
    · intro a ha; simp [greedyStagePolicy, ha]

/-- Under discounted nonnegativity `0 ≤ γ` and integrability, `greedyStagePolicy M γ` attains
the finite-horizon optimal expected return among all stage-dependent simplex policies `π`. -/
theorem stagedFiniteHorizonReturn_le_greedyStagePolicy (M : CombinatorialMDP S d Ξ) {γ : ℝ}
    (hγ : 0 ≤ γ) {π : ℕ → (s : S) → EuclideanSpace ℝ (M.actions s)}
    (hπ : ∀ t s, π t s ∈ Convex.probSimplex (M.actions s)) (T : ℕ)
    (hintπ : ∀ t < T, ∀ s, ∀ a ∈ M.actions s,
      Integrable (fun ξ ↦ stagedFiniteHorizonReturn M γ π t (M.nextState s a ξ))
        (M.noiseKernel s a))
    (hintOpt : ∀ t < T, ∀ s, ∀ a ∈ M.actions s,
      Integrable (fun ξ ↦ (M.actions (M.nextState s a ξ)).sup' (M.actions_nonempty _)
        (fun a' ↦ finiteHorizonOptQ M γ t (M.nextState s a ξ) a')) (M.noiseKernel s a))
    (s : S) :
    stagedFiniteHorizonReturn M γ π T s ≤
      stagedFiniteHorizonReturn M γ (greedyStagePolicy M γ) T s := by
  rw [stagedFiniteHorizonReturn_greedyStagePolicy]
  exact stagedFiniteHorizonReturn_le_sup'_finiteHorizonOptQ M hγ hπ T hintπ hintOpt s

end CMDP

/-! ### 2. Combinatorial Actor, Moment Polytope, and Normal Fan Geometry -/

section MomentPolytopeAndNormalFan

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every feasible combinatorial action in `𝒜` belongs to `momentPolytope 𝒜`. -/
theorem subset_momentPolytope (𝒜 : Finset E) : (𝒜 : Set E) ⊆ momentPolytope 𝒜 := by
  rw [momentPolytope_def]; exact subset_convexHull ℝ (𝒜 : Set E)

/-- The moment polytope `momentPolytope 𝒜` is convex. -/
theorem convex_momentPolytope (𝒜 : Finset E) : Convex ℝ (momentPolytope 𝒜) := by
  rw [momentPolytope_def]; exact convex_convexHull ℝ (𝒜 : Set E)

/-- The moment polytope `momentPolytope 𝒜` of a finite action set `𝒜` is compact. -/
theorem isCompact_momentPolytope (𝒜 : Finset E) : IsCompact (momentPolytope 𝒜) := by
  rw [momentPolytope_def]; exact 𝒜.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

/-- Whenever `𝒜` is nonempty, `momentPolytope 𝒜` is nonempty. -/
theorem momentPolytope_nonempty {𝒜 : Finset E} (h𝒜 : 𝒜.Nonempty) :
    (momentPolytope 𝒜).Nonempty :=
  ⟨h𝒜.choose, subset_momentPolytope 𝒜 h𝒜.choose_spec⟩

/-- `coLayer 𝒜 h𝒜 θ` maximizes `a ↦ ⟪θ, a⟫_ℝ` over `𝒜`. -/
theorem isLinearMaxAction_coLayer (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (θ : E) :
    IsLinearMaxAction 𝒜 θ (coLayer 𝒜 h𝒜 θ) := by
  rw [isLinearMaxAction_iff]
  exact ⟨coLayer_mem 𝒜 h𝒜 θ, fun b hb ↦
    (inner_coLayer_eq_sup' 𝒜 h𝒜 θ).symm ▸ 𝒜.le_sup' (fun a ↦ ⟪θ, a⟫_ℝ) hb⟩

/-- `diracSimplexPolicy 𝒜 h𝒜 θ` belongs to `Convex.probSimplex 𝒜`. -/
theorem diracSimplexPolicy_mem_probSimplex (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (θ : E) :
    diracSimplexPolicy 𝒜 h𝒜 θ ∈ Convex.probSimplex 𝒜 := by
  rw [Convex.mem_probSimplex_iff]
  let aStar : 𝒜 := ⟨coLayer 𝒜 h𝒜 θ, coLayer_mem 𝒜 h𝒜 θ⟩
  refine ⟨fun a ↦ ?_, ?_⟩
  · by_cases h : (a : E) = coLayer 𝒜 h𝒜 θ
    · have ha : a = aStar := Subtype.ext h
      rw [ha, diracSimplexPolicy_apply_self]; norm_num
    · rw [diracSimplexPolicy_apply_of_ne 𝒜 h𝒜 θ h]
  · rw [Fintype.sum_eq_single aStar]
    · exact diracSimplexPolicy_apply_self 𝒜 h𝒜 θ
    · intro a ha; exact diracSimplexPolicy_apply_of_ne 𝒜 h𝒜 θ fun h ↦ ha (Subtype.ext h)

/-- `actionMatrixOp 𝒜` maps `diracSimplexPolicy 𝒜 h𝒜 θ` to `coLayer 𝒜 h𝒜 θ`. -/
theorem actionMatrixOp_diracSimplexPolicy (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (θ : E) :
    actionMatrixOp 𝒜 (diracSimplexPolicy 𝒜 h𝒜 θ) = coLayer 𝒜 h𝒜 θ := by
  rw [actionMatrixOp_apply, Fintype.sum_eq_single ⟨coLayer 𝒜 h𝒜 θ, coLayer_mem 𝒜 h𝒜 θ⟩]
  · simp
  · intro a ha; rw [diracSimplexPolicy_apply_of_ne 𝒜 h𝒜 θ (fun h ↦ ha (Subtype.ext h)), zero_smul]

/-- Discrete linear optimality over `𝒜` is equivalent to optimality over `momentPolytope 𝒜`. -/
theorem isLinearMaxAction_iff_forall_momentPolytope {𝒜 : Finset E} {θ a : E} (ha : a ∈ 𝒜) :
    IsLinearMaxAction 𝒜 θ a ↔ ∀ μ ∈ momentPolytope 𝒜, ⟪θ, μ⟫_ℝ ≤ ⟪θ, a⟫_ℝ := by
  rw [isLinearMaxAction_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨ha, fun b hb ↦ h b (subset_momentPolytope 𝒜 hb)⟩⟩
  rw [momentPolytope_def]
  have hsub : (𝒜 : Set E) ⊆ {μ : E | ⟪θ, μ⟫_ℝ ≤ ⟪θ, a⟫_ℝ} := fun b hb ↦ h.2 b hb
  refine convexHull_min hsub (fun x hx y hy u v hu hv huv ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h3 : u * ⟪θ, a⟫_ℝ + v * ⟪θ, a⟫_ℝ = ⟪θ, a⟫_ℝ := by rw [← add_mul, huv, one_mul]
  linarith [mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy hv]

/-- On `strictNormalCone 𝒜 a` ($a \in \mathcal{A}$), `coLayer 𝒜 h𝒜` evaluates to `a`. -/
theorem coLayer_eq_of_mem_strictNormalCone {𝒜 : Finset E} (h𝒜 : 𝒜.Nonempty) {a θ : E}
    (ha : a ∈ 𝒜) (hθ : θ ∈ strictNormalCone 𝒜 a) : coLayer 𝒜 h𝒜 θ = a := by
  by_contra hne
  linarith [mem_strictNormalCone_iff.mp hθ (coLayer 𝒜 h𝒜 θ) (coLayer_mem 𝒜 h𝒜 θ) hne,
    (isLinearMaxAction_iff.mp (isLinearMaxAction_coLayer 𝒜 h𝒜 θ)).2 a ha]

/-- For $a \in \mathcal{A}$, `θ ∈ Convex.normalCone (momentPolytope 𝒜) {a}` iff
`IsLinearMaxAction 𝒜 θ a`. -/
theorem mem_normalCone_momentPolytope_singleton_iff {𝒜 : Finset E} {a θ : E} (ha : a ∈ 𝒜) :
    θ ∈ Convex.normalCone (momentPolytope 𝒜) {a} ↔ IsLinearMaxAction 𝒜 θ a := by
  rw [Convex.mem_normalCone_iff_forall (Set.singleton_subset_iff.mpr (subset_momentPolytope 𝒜 ha)),
    isLinearMaxAction_iff_forall_momentPolytope ha]
  simp only [Set.mem_singleton_iff, forall_eq, real_inner_comm _ θ]

/-- Normal fan partition: for nonempty `𝒜`, the normal cones at $a \in \mathcal{A}$ cover `univ`.
-/
theorem iUnion_normalCone_momentPolytope_eq_univ {𝒜 : Finset E} (h𝒜 : 𝒜.Nonempty) :
    (⋃ a ∈ 𝒜, Convex.normalCone (momentPolytope 𝒜) {a}) = Set.univ := by
  ext θ; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨coLayer 𝒜 h𝒜 θ, coLayer_mem 𝒜 h𝒜 θ,
    (mem_normalCone_momentPolytope_singleton_iff (coLayer_mem 𝒜 h𝒜 θ)).mpr
      (isLinearMaxAction_coLayer 𝒜 h𝒜 θ)⟩

/-- For $a \in \mathcal{A}$, `strictNormalCone 𝒜 a ⊆ Convex.normalCone (momentPolytope 𝒜) {a}`. -/
theorem strictNormalCone_subset_normalCone {𝒜 : Finset E} {a : E} (ha : a ∈ 𝒜) :
    strictNormalCone 𝒜 a ⊆ Convex.normalCone (momentPolytope 𝒜) {a} := by
  intro θ hθ; rw [mem_normalCone_momentPolytope_singleton_iff ha, isLinearMaxAction_iff]
  refine ⟨ha, fun b hb ↦ ?_⟩
  by_cases hba : b = a; · rw [hba]
  exact (mem_strictNormalCone_iff.mp hθ b hb hba).le

/-- Every strict normal cone `strictNormalCone 𝒜 a` of a finite action set `𝒜` is open. -/
theorem isOpen_strictNormalCone (𝒜 : Finset E) (a : E) : IsOpen (strictNormalCone 𝒜 a) := by
  have heq : strictNormalCone 𝒜 a = ⋂ b ∈ 𝒜, {θ : E | b ≠ a → ⟪θ, b⟫_ℝ < ⟪θ, a⟫_ℝ} := by
    ext θ; simp [mem_strictNormalCone_iff]
  rw [heq]; refine isOpen_biInter_finset fun b _ ↦ ?_
  by_cases hba : b = a; · simp [hba]
  simp only [hba, ne_eq, not_false_eq_true, forall_true_left]
  exact isOpen_lt (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)

/-- Strict normal cones of distinct actions $a_1, a_2 \in \mathcal{A}$ are disjoint. -/
theorem disjoint_strictNormalCone {𝒜 : Finset E} {a₁ a₂ : E} (ha₁ : a₁ ∈ 𝒜) (ha₂ : a₂ ∈ 𝒜)
    (hne : a₁ ≠ a₂) : Disjoint (strictNormalCone 𝒜 a₁) (strictNormalCone 𝒜 a₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    lt_asymm (mem_strictNormalCone_iff.mp h₁ a₂ ha₂ hne.symm)
      (mem_strictNormalCone_iff.mp h₂ a₁ ha₁ hne)

/-- On `strictNormalCone 𝒜 a` ($a \in \mathcal{A}$), `coLayer 𝒜 h𝒜` has zero Fréchet derivative. -/
theorem hasFDerivAt_coLayer_zero_of_mem_strictNormalCone {𝒜 : Finset E} (h𝒜 : 𝒜.Nonempty)
    {a θ : E} (ha : a ∈ 𝒜) (hθ : θ ∈ strictNormalCone 𝒜 a) :
    HasFDerivAt (coLayer 𝒜 h𝒜) (0 : E →L[ℝ] E) θ :=
  (hasFDerivAt_const a θ).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem ((isOpen_strictNormalCone 𝒜 a).mem_nhds hθ)
      fun _ hθ' ↦ coLayer_eq_of_mem_strictNormalCone h𝒜 ha hθ')

/-- On `strictNormalCone 𝒜 a` ($a \in \mathcal{A}$), `fderiv ℝ (coLayer 𝒜 h𝒜) θ = 0`. -/
theorem fderiv_coLayer_eq_zero_of_mem_strictNormalCone {𝒜 : Finset E} (h𝒜 : 𝒜.Nonempty)
    {a θ : E} (ha : a ∈ 𝒜) (hθ : θ ∈ strictNormalCone 𝒜 a) :
    fderiv ℝ (coLayer 𝒜 h𝒜) θ = 0 :=
  (hasFDerivAt_coLayer_zero_of_mem_strictNormalCone h𝒜 ha hθ).fderiv

private lemma compl_biUnion_strictNormalCone_subset {𝒜 : Finset E} (h𝒜 : 𝒜.Nonempty)
    [DecidableEq E] :
    (⋃ a ∈ 𝒜, strictNormalCone 𝒜 a)ᶜ ⊆
      ⋃ a ∈ 𝒜, ⋃ b ∈ 𝒜.erase a, {θ : E | ⟪θ, a - b⟫_ℝ = 0} := by
  intro θ hθ
  let a := coLayer 𝒜 h𝒜 θ
  have ha : a ∈ 𝒜 := coLayer_mem 𝒜 h𝒜 θ
  have hnot : θ ∉ strictNormalCone 𝒜 a := fun hmem ↦ hθ (Set.mem_biUnion ha hmem)
  rw [mem_strictNormalCone_iff] at hnot; push Not at hnot
  obtain ⟨b, hb, hba, hle⟩ := hnot
  have hge := (isLinearMaxAction_iff.mp (isLinearMaxAction_coLayer 𝒜 h𝒜 θ)).2 b hb
  refine Set.mem_biUnion ha (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hba, hb⟩) ?_)
  rw [Set.mem_ofPred_eq, inner_sub_right]; linarith

private lemma ae_hasFDerivAt_coLayer_zero_of_hyperplane_null [MeasurableSpace E] {μ : Measure E}
    {𝒜 : Finset E} (h𝒜 : 𝒜.Nonempty) (hnull : ∀ v : E, v ≠ 0 → μ {θ : E | ⟪θ, v⟫_ℝ = 0} = 0) :
    ∀ᵐ θ ∂μ, HasFDerivAt (coLayer 𝒜 h𝒜) (0 : E →L[ℝ] E) θ := by
  classical
  rw [ae_iff]
  have hsub : {θ : E | ¬ HasFDerivAt (coLayer 𝒜 h𝒜) (0 : E →L[ℝ] E) θ} ⊆
      ⋃ a ∈ 𝒜, ⋃ b ∈ 𝒜.erase a, {θ : E | ⟪θ, a - b⟫_ℝ = 0} := fun θ hθ ↦
    compl_biUnion_strictNormalCone_subset h𝒜 fun hmem ↦
      let ⟨a, ha, hcone⟩ := Set.mem_iUnion₂.mp hmem
      hθ (hasFDerivAt_coLayer_zero_of_mem_strictNormalCone h𝒜 ha hcone)
  exact measure_mono_null hsub ((measure_biUnion_null_iff 𝒜.finite_toSet.countable).mpr fun a _ ↦
    (measure_biUnion_null_iff (𝒜.erase a).finite_toSet.countable).mpr fun b hb ↦
      hnull (a - b) (sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm))

end MomentPolytopeAndNormalFan

section AlmostEverywhereZeroFDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma stdGaussian_hyperplane_eq_zero {v : E} (hv : v ≠ 0) :
    (stdGaussian E) {θ : E | ⟪θ, v⟫_ℝ = 0} = 0 := by
  let L : StrongDual ℝ E := innerSL ℝ v
  have hpre : {θ : E | ⟪θ, v⟫_ℝ = 0} = L ⁻¹' ({0} : Set ℝ) := by ext θ; simp [L, real_inner_comm]
  have hL_ne : L ≠ 0 := fun h0 ↦ hv (by simpa [L] using DFunLike.congr_fun h0 v)
  have hvar : (‖L‖ ^ 2).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (pow_pos (norm_pos_iff.mpr hL_ne) 2)).ne'
  have hmap : (stdGaussian E).map L = gaussianReal 0 (‖L‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian]
  have : NullSingletonClass (gaussianReal 0 (‖L‖ ^ 2).toNNReal) :=
    nullSingletonClass_gaussianReal hvar
  rw [hpre, ← Measure.map_apply L.continuous.measurable (measurableSet_singleton 0), hmap,
    measure_singleton]

private lemma volume_hyperplane_eq_zero {v : E} (hv : v ≠ 0) :
    (volume : Measure E) {θ : E | ⟪θ, v⟫_ℝ = 0} = 0 := by
  let K : Submodule ℝ E := LinearMap.ker (innerSL ℝ v).toLinearMap
  have hset : {θ : E | ⟪θ, v⟫_ℝ = 0} = (K : Set E) := by ext θ; simp [K, real_inner_comm]
  have hne_top : K ≠ ⊤ := fun htop ↦
    hv (by simpa [K] using (htop ▸ Submodule.mem_top : v ∈ K))
  rw [hset]; exact Measure.addHaar_submodule volume K hne_top

/-- Under `ProbabilityTheory.stdGaussian E`, `coLayer 𝒜 h𝒜` has zero Fréchet derivative a.e. -/
theorem ae_stdGaussian_hasFDerivAt_coLayer_zero {𝒜 : Finset E} (h𝒜 : 𝒜.Nonempty) :
    ∀ᵐ θ ∂(stdGaussian E), HasFDerivAt (coLayer 𝒜 h𝒜) (0 : E →L[ℝ] E) θ :=
  ae_hasFDerivAt_coLayer_zero_of_hyperplane_null h𝒜 fun _ hv ↦ stdGaussian_hyperplane_eq_zero hv

/-- Under Lebesgue `volume` on `E`, `coLayer 𝒜 h𝒜` has zero Fréchet derivative a.e. -/
theorem ae_volume_hasFDerivAt_coLayer_zero {𝒜 : Finset E} (h𝒜 : 𝒜.Nonempty) :
    ∀ᵐ θ ∂(volume : Measure E), HasFDerivAt (coLayer 𝒜 h𝒜) (0 : E →L[ℝ] E) θ :=
  ae_hasFDerivAt_coLayer_zero_of_hyperplane_null h𝒜 fun _ hv ↦ volume_hyperplane_eq_zero hv

end AlmostEverywhereZeroFDeriv

/-! ### 3. Unregularized Loss (Eq. (1)): Convexity, Non-Smoothness, and Non-Strict Convexity -/

section UnregularizedLoss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Global convexity of `θ ↦ unregularizedFYLoss 𝒜 h𝒜 θ aHat` on `Set.univ`. -/
theorem convexOn_unregularizedFYLoss (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (aHat : E) :
    ConvexOn ℝ Set.univ (fun θ ↦ unregularizedFYLoss 𝒜 h𝒜 θ aHat) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ u v hu hv _ ↦ ?_⟩
  simp only [unregularizedFYLoss_def, smul_eq_mul, inner_add_left, real_inner_smul_left]
  have hsup : 𝒜.sup' h𝒜 (fun a ↦ u * ⟪θ₁, a⟫_ℝ + v * ⟪θ₂, a⟫_ℝ) ≤
      u * 𝒜.sup' h𝒜 (fun a ↦ ⟪θ₁, a⟫_ℝ) + v * 𝒜.sup' h𝒜 (fun a ↦ ⟪θ₂, a⟫_ℝ) :=
    𝒜.sup'_le h𝒜 _ fun a ha ↦ add_le_add
      (mul_le_mul_of_nonneg_left (𝒜.le_sup' (fun b ↦ ⟪θ₁, b⟫_ℝ) ha) hu)
      (mul_le_mul_of_nonneg_left (𝒜.le_sup' (fun b ↦ ⟪θ₂, b⟫_ℝ) ha) hv)
  linarith

/-- For `aHat ∈ momentPolytope 𝒜`, `0 ≤ unregularizedFYLoss 𝒜 h𝒜 θ aHat`. -/
theorem unregularizedFYLoss_nonneg_of_mem_momentPolytope {𝒜 : Finset E} (h𝒜 : 𝒜.Nonempty)
    {aHat : E} (haHat : aHat ∈ momentPolytope 𝒜) (θ : E) :
    0 ≤ unregularizedFYLoss 𝒜 h𝒜 θ aHat := by
  rw [unregularizedFYLoss_def, ← inner_coLayer_eq_sup' 𝒜 h𝒜 θ, sub_nonneg]
  exact (isLinearMaxAction_iff_forall_momentPolytope (coLayer_mem 𝒜 h𝒜 θ)).mp
    (isLinearMaxAction_coLayer 𝒜 h𝒜 θ) aHat haHat

/-- At $\theta = 0$, `unregularizedFYLoss` vanishes. -/
theorem unregularizedFYLoss_zero_left (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (aHat : E) :
    unregularizedFYLoss 𝒜 h𝒜 0 aHat = 0 := by simp [unregularizedFYLoss_def]

/-- For `aHat ∈ momentPolytope 𝒜`, $0$ minimizes `unregularizedFYLoss 𝒜 h𝒜 · aHat` on `Set.univ`.
-/
theorem isMinOn_unregularizedFYLoss_zero {𝒜 : Finset E} (h𝒜 : 𝒜.Nonempty) {aHat : E}
    (haHat : aHat ∈ momentPolytope 𝒜) :
    IsMinOn (fun θ ↦ unregularizedFYLoss 𝒜 h𝒜 θ aHat) Set.univ 0 := by
  intro θ _; dsimp only
  rw [unregularizedFYLoss_zero_left]
  exact unregularizedFYLoss_nonneg_of_mem_momentPolytope h𝒜 haHat θ

/-- Concrete `Fin 2` witness ($\mathcal{A} = \{e_0, e_1\}$, $\widehat{a} = \frac{1}{2}(e_0 + e_1)$)
proving that `unregularizedFYLoss` is convex on `Set.univ`, not differentiable at $0$, and not
strictly convex on `Set.univ`. -/
theorem unregularizedFYLoss_fin2_convex_not_smooth_not_strictConvex :
    ∃ (𝒜 : Finset (EuclideanSpace ℝ (Fin 2))) (h𝒜 : 𝒜.Nonempty)
      (aHat : EuclideanSpace ℝ (Fin 2)),
      𝒜.card = 2 ∧ aHat ∈ momentPolytope 𝒜 ∧
      ConvexOn ℝ Set.univ (fun θ ↦ unregularizedFYLoss 𝒜 h𝒜 θ aHat) ∧
      ¬ DifferentiableAt ℝ (fun θ ↦ unregularizedFYLoss 𝒜 h𝒜 θ aHat) 0 ∧
      ¬ StrictConvexOn ℝ Set.univ (fun θ ↦ unregularizedFYLoss 𝒜 h𝒜 θ aHat) := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀₁ : e₀ ≠ e₁ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [e₀, e₁] at h0
  let 𝒜 : Finset (EuclideanSpace ℝ (Fin 2)) := {e₀, e₁}
  have h𝒜 : 𝒜.Nonempty := ⟨e₀, by simp [𝒜]⟩
  let aHat : EuclideanSpace ℝ (Fin 2) := (2⁻¹ : ℝ) • e₀ + (2⁻¹ : ℝ) • e₁
  have haHat : aHat ∈ momentPolytope 𝒜 :=
    (convex_momentPolytope 𝒜) (subset_momentPolytope 𝒜 (by simp [𝒜]))
      (subset_momentPolytope 𝒜 (by simp [𝒜])) (by norm_num) (by norm_num) (by norm_num)
  have heval (θ : EuclideanSpace ℝ (Fin 2)) :
      unregularizedFYLoss 𝒜 h𝒜 θ aHat = max (θ 0) (θ 1) - (2⁻¹ * θ 0 + 2⁻¹ * θ 1) := by
    have hi₀ : ⟪θ, e₀⟫_ℝ = θ 0 := by simp [e₀, PiLp.inner_apply]
    have hi₁ : ⟪θ, e₁⟫_ℝ = θ 1 := by simp [e₁, PiLp.inner_apply]
    rw [unregularizedFYLoss_def, show aHat = (2⁻¹ : ℝ) • e₀ + (2⁻¹ : ℝ) • e₁ from rfl,
      inner_add_right, real_inner_smul_right, real_inner_smul_right, hi₀, hi₁]
    congr 1; simp [𝒜, Finset.sup'_insert, hi₀, hi₁]
  refine ⟨𝒜, h𝒜, aHat, Finset.card_pair he₀₁, haHat, convexOn_unregularizedFYLoss 𝒜 h𝒜 aHat,
    ?_, ?_⟩
  · intro hdiff
    let L := fderiv ℝ (fun θ ↦ unregularizedFYLoss 𝒜 h𝒜 θ aHat) 0
    have hf : HasFDerivAt (fun θ ↦ unregularizedFYLoss 𝒜 h𝒜 θ aHat) L 0 := hdiff.hasFDerivAt
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hf)
        (show (0 : ℝ) < 8⁻¹ by norm_num))
    let t : ℝ := δ / 2
    have ht : 0 < t := half_pos hδ
    have hne₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
    have hn_pos : ‖t • e₀‖ = t := by rw [norm_smul, hne₀, mul_one, Real.norm_of_nonneg ht.le]
    have hn_neg : ‖-(t • e₀)‖ = t := by rw [norm_neg, hn_pos]
    have hb₁ := hball (y := t • e₀) (by rw [dist_zero_right, hn_pos]; exact half_lt_self hδ)
    have hb₂ := hball (y := -(t • e₀)) (by rw [dist_zero_right, hn_neg]; exact half_lt_self hδ)
    have hv₁ : unregularizedFYLoss 𝒜 h𝒜 (t • e₀) aHat = 2⁻¹ * t := by
      rw [heval]; simp only [PiLp.smul_apply, smul_eq_mul, show e₀ 0 = 1 by simp [e₀],
        show e₀ 1 = 0 by simp [e₀], mul_one, mul_zero, max_eq_left ht.le]; ring
    have hv₂ : unregularizedFYLoss 𝒜 h𝒜 (-(t • e₀)) aHat = 2⁻¹ * t := by
      rw [heval]; simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
        show e₀ 0 = 1 by simp [e₀], show e₀ 1 = 0 by simp [e₀], mul_one, mul_zero, neg_zero,
        max_eq_right (neg_nonpos.mpr ht.le)]; ring
    rw [hv₁, unregularizedFYLoss_zero_left] at hb₁; simp_rw [sub_zero] at hb₁
    rw [hn_pos, map_smul, smul_eq_mul, Real.norm_eq_abs] at hb₁
    rw [hv₂, unregularizedFYLoss_zero_left] at hb₂; simp_rw [sub_zero] at hb₂
    rw [hn_neg, map_neg, map_smul, smul_eq_mul, Real.norm_eq_abs] at hb₂
    linarith [le_abs_self (2⁻¹ * t - t * L e₀), le_abs_self (2⁻¹ * t - -(t * L e₀))]
  · intro hstrict
    let v : EuclideanSpace ℝ (Fin 2) := e₀ + e₁
    have hv_ne : (0 : EuclideanSpace ℝ (Fin 2)) ≠ v := fun h ↦ by
      have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h; simp [v, e₀, e₁] at h0
    have hlt := hstrict.2 (mem_univ 0) (mem_univ v) hv_ne
      (show (0 : ℝ) < 2⁻¹ by norm_num) (show (0 : ℝ) < 2⁻¹ by norm_num) (by norm_num)
    have hv0 : v 0 = 1 := by simp [v, e₀, e₁]
    have hv1 : v 1 = 1 := by simp [v, e₀, e₁]
    have hv_val : unregularizedFYLoss 𝒜 h𝒜 v aHat = 0 := by
      rw [heval, hv0, hv1]; norm_num
    have hmid_val : unregularizedFYLoss 𝒜 h𝒜 ((2⁻¹ : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) +
        (2⁻¹ : ℝ) • v) aHat = 0 := by
      rw [heval]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hv0, hv1]
      norm_num
    dsimp only at hlt
    simp only [smul_eq_mul, unregularizedFYLoss_zero_left, hv_val, hmid_val] at hlt
    norm_num at hlt

end UnregularizedLoss

/-! ### 4. Softmax Target Action, Temperature Limits, and Critic Loss -/

section SoftmaxTargetAndCritic

private lemma tendsto_sum_finset {α β E : Type*} [NormedAddCommGroup E] {l : Filter β}
    (s : Finset α) (f : α → β → E) (g : α → E) (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a u)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `m ≠ 0` and `∀ i, samples i ∈ 𝒜`, `softmaxTargetAction samples Q τ ∈ momentPolytope 𝒜`. -/
theorem softmaxTargetAction_mem_momentPolytope {𝒜 : Finset E} {m : ℕ} [NeZero m]
    {samples : Fin m → E} (hsamples : ∀ i : Fin m, samples i ∈ 𝒜) (Q : E → ℝ) (τ : ℝ) :
    softmaxTargetAction samples Q τ ∈ momentPolytope 𝒜 := by
  rw [softmaxTargetAction_def]
  exact (convex_momentPolytope 𝒜).sum_mem (fun i _ ↦ Finset.univ.softmax_nonneg _ i)
    (Finset.sum_softmax Finset.univ_nonempty _) (fun i _ ↦ subset_momentPolytope 𝒜 (hsamples i))

/-- Explicit `Fin 2` witness showing `softmaxTargetAction` lies in `momentPolytope 𝒜` without
needing to belong to `𝒜`. -/
theorem exists_softmaxTargetAction_notMem_actions :
    ∃ (𝒜 : Finset (EuclideanSpace ℝ (Fin 2))) (samples : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (Q : EuclideanSpace ℝ (Fin 2) → ℝ) (τ : ℝ),
      (∀ i : Fin 2, samples i ∈ 𝒜) ∧ 0 < τ ∧
      softmaxTargetAction samples Q τ ∈ momentPolytope 𝒜 ∧
      softmaxTargetAction samples Q τ ∉ 𝒜 := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let 𝒜 : Finset (EuclideanSpace ℝ (Fin 2)) := {e₀, e₁}
  let samples : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, e₁]
  have hsamples : ∀ i : Fin 2, samples i ∈ 𝒜 := fun i ↦ by fin_cases i <;> simp [samples, 𝒜]
  refine ⟨𝒜, samples, fun _ ↦ 0, 1, hsamples, zero_lt_one,
    softmaxTargetAction_mem_momentPolytope hsamples _ 1, ?_⟩
  have h0 : softmaxTargetAction samples (fun _ ↦ 0) 1 0 = 2⁻¹ := by
    rw [softmaxTargetAction_def]
    simp only [zero_div, Finset.softmax_const Finset.univ_nonempty (0 : ℝ), Finset.card_univ,
      Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp [samples, e₀, e₁]
  intro hmem
  rcases Finset.mem_insert.mp hmem with heq | heq
  · rw [heq] at h0; simp [e₀] at h0
  · rw [Finset.mem_singleton.mp heq] at h0; simp [e₁] at h0

/-- High-temperature limit: `softmaxTargetAction samples Q τ → m⁻¹ • ∑ i, samples i` as `τ → +∞`.
-/
theorem tendsto_softmaxTargetAction_atTop {m : ℕ} [NeZero m] (samples : Fin m → E) (Q : E → ℝ) :
    Tendsto (fun τ : ℝ ↦ softmaxTargetAction samples Q τ) atTop
      (𝓝 ((m : ℝ)⁻¹ • ∑ i : Fin m, samples i)) := by
  have hrew (τ : ℝ) : (fun j : Fin m ↦ Q (samples j) / τ) =
      fun j : Fin m ↦ -(τ⁻¹ * (-Q (samples j))) := by ext j; rw [div_eq_mul_inv]; ring
  simp_rw [softmaxTargetAction_def]
  rw [Finset.smul_sum]
  refine tendsto_sum_finset (Finset.univ : Finset (Fin m)) _ _ fun i _ ↦ ?_
  have hw := (Finset.tendsto_softmax_neg_mul_nhds_zero (s := (Finset.univ : Finset (Fin m)))
    Finset.univ_nonempty (fun j ↦ -Q (samples j)) i).comp tendsto_inv_atTop_zero
  simp only [Function.comp_def, ← hrew, Finset.card_univ, Fintype.card_fin] at hw
  exact hw.smul_const (samples i)

private lemma inf'_neg_eq_neg_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    s.inf' hs (fun j ↦ -f j) = -s.sup' hs f := by
  refine le_antisymm ?_ (s.le_inf' hs _ fun j hj ↦ neg_le_neg (s.le_sup' f hj))
  obtain ⟨j₀, hj₀, hmax⟩ := s.exists_mem_eq_sup' hs f
  have hle : s.inf' hs (fun j ↦ -f j) ≤ -f j₀ := s.inf'_le (fun j ↦ -f j) hj₀
  rw [← hmax] at hle; exact hle

/-- Zero-temperature limit: as $\tau \to 0^+$, `softmaxTargetAction samples Q τ` converges to the
uniform average over sampled indices maximizing `j ↦ Q (samples j)`. -/
theorem tendsto_softmaxTargetAction_nhdsWithin_zero_right {m : ℕ} [NeZero m]
    (samples : Fin m → E) (Q : E → ℝ) :
    Tendsto (fun τ : ℝ ↦ softmaxTargetAction samples Q τ) (𝓝[>] (0 : ℝ))
      (𝓝 ((Set.ncard {i : Fin m | Q (samples i) =
          Finset.univ.sup' Finset.univ_nonempty (fun j ↦ Q (samples j))} : ℝ)⁻¹ •
        ∑ i : Fin m, {j : Fin m | Q (samples j) =
          Finset.univ.sup' Finset.univ_nonempty (fun k ↦ Q (samples k))}.indicator samples i)) := by
  let qMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin m ↦ Q (samples j))
  let M : Set (Fin m) := {j : Fin m | Q (samples j) = qMax}
  let H : Fin m → ℝ := fun j ↦ -Q (samples j)
  have hinf : Finset.univ.inf' Finset.univ_nonempty H = -qMax :=
    inf'_neg_eq_neg_sup' Finset.univ_nonempty (fun j ↦ Q (samples j))
  have hset : {j ∈ ((Finset.univ : Finset (Fin m)) : Set (Fin m)) |
      H j = Finset.univ.inf' Finset.univ_nonempty H} = M := by
    ext j; simp only [Finset.mem_coe, Finset.mem_univ, true_and, H, hinf, M, Set.mem_ofPred_eq,
      neg_inj]
  have hrew (τ : ℝ) : (fun j : Fin m ↦ Q (samples j) / τ) = fun j : Fin m ↦ -(τ⁻¹ * H j) := by
    ext j; simp only [H, div_eq_mul_inv]; ring
  change Tendsto _ _ (𝓝 ((Set.ncard M : ℝ)⁻¹ • ∑ i : Fin m, M.indicator samples i))
  simp_rw [softmaxTargetAction_def]
  rw [Finset.smul_sum]
  refine tendsto_sum_finset (Finset.univ : Finset (Fin m)) _ _ fun i _ ↦ ?_
  by_cases hi : i ∈ M
  · have hmin : H i = Finset.univ.inf' Finset.univ_nonempty H := by rw [hinf]; exact neg_inj.mpr hi
    have hw := (Finset.tendsto_softmax_neg_mul_atTop_of_eq_inf'
      (s := (Finset.univ : Finset (Fin m))) Finset.univ_nonempty H hmin).comp
      tendsto_inv_nhdsGT_zero
    simp only [Function.comp_def, ← hrew, hset] at hw
    rw [Set.indicator_of_mem hi]
    exact hw.smul_const (samples i)
  · have hgt : Finset.univ.inf' Finset.univ_nonempty H < H i := by
      rw [hinf]
      exact neg_lt_neg (lt_of_le_of_ne
        (Finset.univ.le_sup' (fun j ↦ Q (samples j)) (Finset.mem_univ i)) hi)
    have hw := (Finset.tendsto_softmax_neg_mul_atTop_of_gt
      (s := (Finset.univ : Finset (Fin m))) Finset.univ_nonempty H hgt).comp
      tendsto_inv_nhdsGT_zero
    simp only [Function.comp_def, ← hrew] at hw
    rw [Set.indicator_of_notMem hi, smul_zero]
    simpa only [zero_smul] using hw.smul_const (samples i)

/-- Zero-temperature greedy limit when all maximizing sample indices evaluate to `aStar`. -/
theorem tendsto_softmaxTargetAction_nhdsWithin_zero_right_of_argmax_eq {m : ℕ} [NeZero m]
    {samples : Fin m → E} {Q : E → ℝ} {aStar : E}
    (hmax : ∀ j : Fin m, Q (samples j) =
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ Q (samples k)) → samples j = aStar) :
    Tendsto (fun τ : ℝ ↦ softmaxTargetAction samples Q τ) (𝓝[>] (0 : ℝ)) (𝓝 aStar) := by
  classical
  let qMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin m ↦ Q (samples k))
  let M : Set (Fin m) := {j : Fin m | Q (samples j) = qMax}
  let Mfin : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ Q (samples j) = qMax)
  have hMcoe : (Mfin : Set (Fin m)) = M := by ext j; simp [Mfin, M]
  obtain ⟨j₀, _, hj₀⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty
    (fun k : Fin m ↦ Q (samples k))
  have hncard_ne : (Set.ncard M : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr ((Set.ncard_pos M.toFinite).mpr ⟨j₀, hj₀.symm⟩).ne'
  have hsum : ∑ i : Fin m, M.indicator samples i = (Set.ncard M : ℝ) • aStar := by
    have hind : ∑ i : Fin m, M.indicator samples i = ∑ _ ∈ Mfin, aStar := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : Q (samples i) = qMax
      · have hiM : i ∈ M := hi
        rw [ite_eq_left_of_eq_true _ _ (eq_true hi), Set.indicator_of_mem hiM, hmax i hi]
      · have hiM : i ∉ M := hi
        rw [ite_eq_right_of_eq_false _ _ (eq_false hi), Set.indicator_of_notMem hiM]
    rw [hind, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, ← hMcoe, Set.ncard_coe_finset]
  simpa only [M, qMax, hsum, inv_smul_smul₀ hncard_ne] using
    tendsto_softmaxTargetAction_nhdsWithin_zero_right samples Q

/-- Zero-temperature greedy limit under a strict unique maximizing sample index `iStar`. -/
theorem tendsto_softmaxTargetAction_nhdsWithin_zero_right_of_unique_max {m : ℕ} [NeZero m]
    {samples : Fin m → E} {Q : E → ℝ} {iStar : Fin m}
    (hmax : ∀ j : Fin m, j ≠ iStar → Q (samples j) < Q (samples iStar)) :
    Tendsto (fun τ : ℝ ↦ softmaxTargetAction samples Q τ) (𝓝[>] (0 : ℝ)) (𝓝 (samples iStar)) := by
  refine tendsto_softmaxTargetAction_nhdsWithin_zero_right_of_argmax_eq fun j hj ↦ ?_
  by_cases hji : j = iStar
  · rw [hji]
  · exfalso
    linarith [hmax j hji, Finset.univ.le_sup' (fun k ↦ Q (samples k)) (Finset.mem_univ iStar)]

/-- Nonnegativity of `tdCriticLoss`. -/
theorem tdCriticLoss_nonneg (qPred y : ℝ) : 0 ≤ tdCriticLoss qPred y := by
  rw [tdCriticLoss_apply]; exact sq_nonneg (qPred - y)

/-- `tdCriticLoss qPred y = 0` iff `qPred = y`. -/
theorem tdCriticLoss_eq_zero_iff {qPred y : ℝ} : tdCriticLoss qPred y = 0 ↔ qPred = y := by
  rw [tdCriticLoss_apply, sq_eq_zero_iff, sub_eq_zero]

end SoftmaxTargetAndCritic

end Papers.arxiv_2505_19053
