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

public import PaperLib.Analysis.Convex.SemiconvexSmooth
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import PaperLib.Optimization.VariationalAnalysis.FenchelYoung
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Data.Set.Card

/-!
# Core Definitions for Structured Reinforcement Learning (`arXiv:2505.19053v2`)

Shared canonical carriers, operators, regularizers, and boundary extensions for
*Structured Reinforcement Learning for Combinatorial Decision-Making* (`arXiv:2505.19053v2`):

1. **Combinatorial Markov Decision Processes**: `CombinatorialMDP`, `IsExogenousNoise`,
   `IsEndogenousNoise`, `expectedImmediateReward`, `finiteHorizonReturn`, `singleStageReturn`,
   `bellmanOptimalQOp`, and `IsBellmanOptimalQ`.
2. **Moment polytope, combinatorial optimization layer, and actor operators**:
   `momentPolytope`, `IsLinearMaxAction`, `coLayer`, `diracSimplexPolicy`, `strictNormalCone`,
   `unregularizedFYLoss`, `softmaxTargetAction`, `tdTarget`, `tdCriticLoss`, and
   `doubleQEstimate`.
3. **Simplex–moment-polytope operators and Fenchel–Young losses**: `actionMatrixOp`,
   `scoreLiftOp`, `momentPolytopeReg`, `fenchelYoungLoss`, `IsDeterministicPrimalDualStep`,
   `simplexNegentropy`, `simplexLogPartition`, and `simplexSoftmax`.
4. **Boundary extensions and sparse perturbation regularizers**: `effectiveActionFinset`,
   `extendedGradNegentropyConj`, `supportActionFinset`, `extendedSubdiffNegentropy`,
   `sparsePerturbPotential`, `sparsePerturbSimplexReg`, `sparsePerturbMomentReg`,
   `empiricalSimplexDist`, `sampleMultiplicity`, and `samplePartitionZ`.

## Main declarations

- `Papers.«arxiv-2505.19053».CombinatorialMDP`,
  `Papers.«arxiv-2505.19053».IsExogenousNoise`,
  `Papers.«arxiv-2505.19053».IsEndogenousNoise`,
  `Papers.«arxiv-2505.19053».finiteHorizonReturn`,
  `Papers.«arxiv-2505.19053».bellmanOptimalQOp`.
- `Papers.«arxiv-2505.19053».momentPolytope`,
  `Papers.«arxiv-2505.19053».coLayer`,
  `Papers.«arxiv-2505.19053».strictNormalCone`,
  `Papers.«arxiv-2505.19053».unregularizedFYLoss`,
  `Papers.«arxiv-2505.19053».softmaxTargetAction`.
- `Papers.«arxiv-2505.19053».actionMatrixOp`,
  `Papers.«arxiv-2505.19053».scoreLiftOp`,
  `Papers.«arxiv-2505.19053».momentPolytopeReg`,
  `Papers.«arxiv-2505.19053».fenchelYoungLoss`,
  `Papers.«arxiv-2505.19053».simplexNegentropy`,
  `Papers.«arxiv-2505.19053».extendedGradNegentropyConj`,
  `Papers.«arxiv-2505.19053».extendedSubdiffNegentropy`.
- `Papers.«arxiv-2505.19053».sparsePerturbPotential`,
  `Papers.«arxiv-2505.19053».sparsePerturbSimplexReg`,
  `Papers.«arxiv-2505.19053».sparsePerturbMomentReg`,
  `Papers.«arxiv-2505.19053».empiricalSimplexDist`,
  `Papers.«arxiv-2505.19053».sampleMultiplicity`.

## Source correspondence

Anchored to `neurips_2025.tex` (`arXiv:2505.19053v2`):
- `\label{sec:prob_1}`, `\label{eq:single_stage_mdp}`: `CombinatorialMDP`, `momentPolytope`,
  `IsExogenousNoise`, `IsEndogenousNoise`, `finiteHorizonReturn`, `singleStageReturn`,
  `bellmanOptimalQOp`.
- `\label{subsec:SRL}`, `\label{alg:SRL}`, `\label{eq:FYloss_def}`, `\label{eq:target_action}`,
  `\label{app:COAML-pipelines}`: `IsLinearMaxAction`, `coLayer`, `diracSimplexPolicy`,
  `strictNormalCone`, `unregularizedFYLoss`, `fenchelYoungLoss`, `softmaxTargetAction`,
  `tdTarget`, `tdCriticLoss`, `doubleQEstimate`.
- `\label{subsec:theory}`, `\label{eq:policy_simplex}`, `\label{eq:primal_dual_theta}`:
  `actionMatrixOp`, `scoreLiftOp`, `momentPolytopeReg`, `IsDeterministicPrimalDualStep`.
- `\label{app:proofs}`, `\label{eq:exponentialFamily}`, `\label{eq:gradient_sparse_pert}`,
  `\label{eq:extension_nabla}`, `\label{eq:extension_partial}`,
  `\label{prop:relation_primal_dual_static}`: `simplexNegentropy`, `simplexLogPartition`,
  `simplexSoftmax`, `effectiveActionFinset`, `extendedGradNegentropyConj`, `supportActionFinset`,
  `extendedSubdiffNegentropy`, `sparsePerturbPotential`, `sparsePerturbSimplexReg`,
  `sparsePerturbMomentReg`, `empiricalSimplexDist`, `sampleMultiplicity`, `samplePartitionZ`.

## Formalization notes

None in definitions; see `ActorAndGeometry.lean` and `README.md#formalization-notes` regarding
convexity of the
unregularized loss in Section 2.1.
-/

public section

open MeasureTheory ProbabilityTheory Set Topology
open TauCeti (fenchelConjugate subdifferential)
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2505_19053

/-! ### 1. Combinatorial Markov Decision Processes -/

/-- A Combinatorial Markov Decision Process (C-MDP) with state space `S`, state-dependent ambient
action dimension `d : S → ℕ`, finite nonempty combinatorial action sets
`actions s ⊆ EuclideanSpace ℝ (Fin (d s))`, latent noise space `Ξ`, conditional probability kernel
`noiseKernel s a` ($p(\xi \mid s, a)$), and deterministic transition maps `nextState` and `reward`
given `(s, a, ξ)`. -/
@[ext]
structure CombinatorialMDP (S : Type*) (d : S → ℕ) (Ξ : Type*) [MeasurableSpace Ξ] where
  /-- Finite set of feasible combinatorial solutions $\mathcal{A}(s) \subset \mathbb{R}^{d(s)}$. -/
  actions : (s : S) → Finset (EuclideanSpace ℝ (Fin (d s)))
  /-- Every state admits at least one feasible combinatorial action. -/
  actions_nonempty : ∀ s : S, (actions s).Nonempty
  /-- Conditional distribution $p(\xi \mid s, a)$ of the latent noise variable $\xi \in \Xi$. -/
  noiseKernel : (s : S) → EuclideanSpace ℝ (Fin (d s)) → Measure Ξ
  /-- Each conditional noise law $p(\cdot \mid s, a)$ is a probability measure. -/
  isProbabilityMeasure_noiseKernel :
    ∀ (s : S) (a : EuclideanSpace ℝ (Fin (d s))), IsProbabilityMeasure (noiseKernel s a)
  /-- Deterministic next-state transition $(s, a, \xi) \mapsto s'$. -/
  nextState : (s : S) → EuclideanSpace ℝ (Fin (d s)) → Ξ → S
  /-- Deterministic scalar reward $(s, a, \xi) \mapsto r$. -/
  reward : (s : S) → EuclideanSpace ℝ (Fin (d s)) → Ξ → ℝ

attribute [instance] CombinatorialMDP.isProbabilityMeasure_noiseKernel

section CMDP

variable {S : Type*} {d : S → ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- Exogenous latent noise: in every state $s$, the distribution $p(\cdot \mid s, a)$ of $\xi$ is
independent of the chosen feasible action $a \in \mathcal{A}(s)$. -/
def IsExogenousNoise (M : CombinatorialMDP S d Ξ) : Prop :=
  ∀ (s : S), ∀ a₁ ∈ M.actions s, ∀ a₂ ∈ M.actions s, M.noiseKernel s a₁ = M.noiseKernel s a₂

lemma isExogenousNoise_def (M : CombinatorialMDP S d Ξ) :
    IsExogenousNoise M =
      (∀ (s : S), ∀ a₁ ∈ M.actions s, ∀ a₂ ∈ M.actions s,
        M.noiseKernel s a₁ = M.noiseKernel s a₂) := by rfl

@[simp, grind =]
lemma isExogenousNoise_iff {M : CombinatorialMDP S d Ξ} :
    IsExogenousNoise M ↔
      ∀ (s : S), ∀ a₁ ∈ M.actions s, ∀ a₂ ∈ M.actions s,
        M.noiseKernel s a₁ = M.noiseKernel s a₂ := by rfl

/-- Endogenous latent noise: there exist a state $s$ and feasible actions
$a_1, a_2 \in \mathcal{A}(s)$ whose conditional noise distributions differ. -/
def IsEndogenousNoise (M : CombinatorialMDP S d Ξ) : Prop :=
  ∃ (s : S), ∃ a₁ ∈ M.actions s, ∃ a₂ ∈ M.actions s, M.noiseKernel s a₁ ≠ M.noiseKernel s a₂

lemma isEndogenousNoise_def (M : CombinatorialMDP S d Ξ) :
    IsEndogenousNoise M =
      (∃ (s : S), ∃ a₁ ∈ M.actions s, ∃ a₂ ∈ M.actions s,
        M.noiseKernel s a₁ ≠ M.noiseKernel s a₂) := by rfl

@[simp, grind =]
lemma isEndogenousNoise_iff {M : CombinatorialMDP S d Ξ} :
    IsEndogenousNoise M ↔
      ∃ (s : S), ∃ a₁ ∈ M.actions s, ∃ a₂ ∈ M.actions s,
        M.noiseKernel s a₁ ≠ M.noiseKernel s a₂ := by rfl

/-- Expected immediate reward $\mathbb{E}_{p(\cdot \mid s, a)}[r(s, a, \xi)]$ at `(s, a)`. -/
noncomputable def expectedImmediateReward (M : CombinatorialMDP S d Ξ) (s : S)
    (a : EuclideanSpace ℝ (Fin (d s))) : ℝ :=
  ∫ ξ, M.reward s a ξ ∂(M.noiseKernel s a)

lemma expectedImmediateReward_def (M : CombinatorialMDP S d Ξ) (s : S)
    (a : EuclideanSpace ℝ (Fin (d s))) :
    expectedImmediateReward M s a = ∫ ξ, M.reward s a ξ ∂(M.noiseKernel s a) := by rfl

@[simp, grind =]
lemma expectedImmediateReward_apply (M : CombinatorialMDP S d Ξ) (s : S)
    (a : EuclideanSpace ℝ (Fin (d s))) :
    expectedImmediateReward M s a = ∫ ξ, M.reward s a ξ ∂(M.noiseKernel s a) := by rfl

/-- Single-stage expected return $\mathbb{E}_{\pi, \mathbb{P}}[r(s, a, \xi)]$ at state `s` under a
simplex policy `π : (s : S) → EuclideanSpace ℝ (M.actions s)`. -/
noncomputable def singleStageReturn (M : CombinatorialMDP S d Ξ)
    (π : (s : S) → EuclideanSpace ℝ (M.actions s)) (s : S) : ℝ :=
  ∑ a : M.actions s, π s a * expectedImmediateReward M s (a : EuclideanSpace ℝ (Fin (d s)))

lemma singleStageReturn_def (M : CombinatorialMDP S d Ξ)
    (π : (s : S) → EuclideanSpace ℝ (M.actions s)) (s : S) :
    singleStageReturn M π s =
      ∑ a : M.actions s, π s a * expectedImmediateReward M s (a : EuclideanSpace ℝ (Fin (d s))) :=
  by rfl

/-- Expected cumulative discounted return $\mathbb{E}_{\pi, \mathbb{P}}[\sum_{t=0}^T \gamma^t r_t]$
over horizon `[0, T]` starting from state `s`, defined recursively on the horizon `T : ℕ`. -/
noncomputable def finiteHorizonReturn (M : CombinatorialMDP S d Ξ) (γ : ℝ)
    (π : (s : S) → EuclideanSpace ℝ (M.actions s)) : ℕ → S → ℝ
  | 0, s => singleStageReturn M π s
  | T + 1, s =>
      ∑ a : M.actions s, π s a *
        (expectedImmediateReward M s (a : EuclideanSpace ℝ (Fin (d s))) +
          γ * ∫ ξ, finiteHorizonReturn M γ π T (M.nextState s a ξ) ∂(M.noiseKernel s a))

@[simp, grind =]
lemma finiteHorizonReturn_zero (M : CombinatorialMDP S d Ξ) (γ : ℝ)
    (π : (s : S) → EuclideanSpace ℝ (M.actions s)) (s : S) :
    finiteHorizonReturn M γ π 0 s = singleStageReturn M π s := by rfl

@[simp, grind =]
lemma finiteHorizonReturn_succ (M : CombinatorialMDP S d Ξ) (γ : ℝ)
    (π : (s : S) → EuclideanSpace ℝ (M.actions s)) (T : ℕ) (s : S) :
    finiteHorizonReturn M γ π (T + 1) s =
      ∑ a : M.actions s, π s a *
        (expectedImmediateReward M s (a : EuclideanSpace ℝ (Fin (d s))) +
          γ * ∫ ξ, finiteHorizonReturn M γ π T (M.nextState s a ξ) ∂(M.noiseKernel s a)) :=
  by rfl

/-- Optimal Bellman action-value operator
$(\mathcal{T} Q)(s, a) = \mathbb{E}[r \mid s, a] +
\gamma \mathbb{E}[\max_{\tilde{a} \in \mathcal{A}(s')} Q(s', \tilde{a}) \mid s, a]$. -/
noncomputable def bellmanOptimalQOp (M : CombinatorialMDP S d Ξ) (γ : ℝ)
    (Q : (s : S) → EuclideanSpace ℝ (Fin (d s)) → ℝ) (s : S)
    (a : EuclideanSpace ℝ (Fin (d s))) : ℝ :=
  expectedImmediateReward M s a +
    γ * ∫ ξ, (M.actions (M.nextState s a ξ)).sup' (M.actions_nonempty _)
      (fun a' ↦ Q (M.nextState s a ξ) a') ∂(M.noiseKernel s a)

lemma bellmanOptimalQOp_def (M : CombinatorialMDP S d Ξ) (γ : ℝ)
    (Q : (s : S) → EuclideanSpace ℝ (Fin (d s)) → ℝ) (s : S)
    (a : EuclideanSpace ℝ (Fin (d s))) :
    bellmanOptimalQOp M γ Q s a =
      expectedImmediateReward M s a +
        γ * ∫ ξ, (M.actions (M.nextState s a ξ)).sup' (M.actions_nonempty _)
          (fun a' ↦ Q (M.nextState s a ξ) a') ∂(M.noiseKernel s a) := by rfl

/-- Predicate stating that `Q` satisfies the Bellman optimality equation on all feasible
state-action pairs `(s, a)` with `a ∈ M.actions s`. -/
def IsBellmanOptimalQ (M : CombinatorialMDP S d Ξ) (γ : ℝ)
    (Q : (s : S) → EuclideanSpace ℝ (Fin (d s)) → ℝ) : Prop :=
  ∀ (s : S), ∀ a ∈ M.actions s, Q s a = bellmanOptimalQOp M γ Q s a

@[simp, grind =]
lemma isBellmanOptimalQ_iff {M : CombinatorialMDP S d Ξ} {γ : ℝ}
    {Q : (s : S) → EuclideanSpace ℝ (Fin (d s)) → ℝ} :
    IsBellmanOptimalQ M γ Q ↔ ∀ (s : S), ∀ a ∈ M.actions s, Q s a = bellmanOptimalQOp M γ Q s a :=
  by rfl

end CMDP

/-! ### 2. Scalar Critic Helpers & Simplex Regularizers on Finite Action Sets -/

/-- Temporal-difference critic target $y_t = r_t + \gamma Q_{\bar{\beta}}(s_{t+1}, a_{t+1})$. -/
def tdTarget (r γ nextQ : ℝ) : ℝ :=
  r + γ * nextQ

@[simp, grind =]
lemma tdTarget_apply (r γ nextQ : ℝ) : tdTarget r γ nextQ = r + γ * nextQ := by rfl

/-- Squared temporal-difference critic objective $(Q_{\psi_\beta}(s, a) - y)^2$. -/
def tdCriticLoss (qPred y : ℝ) : ℝ :=
  (qPred - y) ^ 2

@[simp, grind =]
lemma tdCriticLoss_apply (qPred y : ℝ) : tdCriticLoss qPred y = (qPred - y) ^ 2 := by rfl

/-- Double Q-learning value estimator $\frac{1}{2}(Q_1(s, a) + Q_2(s, a))$ averaging two critics. -/
noncomputable def doubleQEstimate {S A : Type*} (Q₁ Q₂ : S → A → ℝ) (s : S) (a : A) : ℝ :=
  (Q₁ s a + Q₂ s a) / 2

@[simp, grind =]
lemma doubleQEstimate_apply {S A : Type*} (Q₁ Q₂ : S → A → ℝ) (s : S) (a : A) :
    doubleQEstimate Q₁ Q₂ s a = (Q₁ s a + Q₂ s a) / 2 := by rfl

section FiniteActionSimplex

variable {E : Type*}

/-- Extended-real negentropy regularizer $\Omega_\Delta(q) = \sum_{a \in \mathcal{A}} q_a \log q_a
+ \mathbb{I}_{\Delta^{\mathcal{A}}}(q)$ on $\mathbb{R}^{\mathcal{A}}$. -/
noncomputable def simplexNegentropy (𝒜 : Finset E) : EuclideanSpace ℝ 𝒜 → EReal :=
  VariationalAnalysis.extendedIndicatorCost Convex.negEntropy (Convex.probSimplex 𝒜)

lemma simplexNegentropy_def (𝒜 : Finset E) :
    simplexNegentropy 𝒜 =
      VariationalAnalysis.extendedIndicatorCost Convex.negEntropy (Convex.probSimplex 𝒜) := by rfl

/-- Log-partition function $A_\Delta(\gamma) = \log \sum_{a \in \mathcal{A}} \exp(\gamma_a)$. -/
noncomputable def simplexLogPartition (𝒜 : Finset E) (γ : EuclideanSpace ℝ 𝒜) : ℝ :=
  (Finset.univ : Finset 𝒜).logSumExp (fun a ↦ γ a)

lemma simplexLogPartition_def (𝒜 : Finset E) (γ : EuclideanSpace ℝ 𝒜) :
    simplexLogPartition 𝒜 γ = (Finset.univ : Finset 𝒜).logSumExp (fun a ↦ γ a) := by rfl

/-- Exponential-family softmax map $\nabla \Omega_\Delta^*(\gamma) =
(\exp(\gamma_a - A_\Delta(\gamma)))_{a \in \mathcal{A}}$ on $\mathbb{R}^{\mathcal{A}}$. -/
noncomputable def simplexSoftmax (𝒜 : Finset E) (γ : EuclideanSpace ℝ 𝒜) :
    EuclideanSpace ℝ 𝒜 :=
  WithLp.toLp 2 (fun a : 𝒜 ↦ Real.exp (γ a - simplexLogPartition 𝒜 γ))

@[simp, grind =]
lemma simplexSoftmax_apply (𝒜 : Finset E) (γ : EuclideanSpace ℝ 𝒜) (a : 𝒜) :
    simplexSoftmax 𝒜 γ a = Real.exp (γ a - simplexLogPartition 𝒜 γ) := by rfl

/-- Effective action support
$\hat{\mathcal{A}}(\gamma) = \{a \in \mathcal{A} \mid \gamma_a > -\infty\}$
of an extended score vector $\gamma : \mathcal{A} \to \mathrm{EReal}$. -/
noncomputable def effectiveActionFinset (𝒜 : Finset E) (γ : 𝒜 → EReal) : Finset E :=
  (@Finset.filter 𝒜 (fun a ↦ ⊥ < γ a) (Classical.decPred _) Finset.univ).map
    ⟨Subtype.val, Subtype.val_injective⟩

@[simp, grind =]
lemma mem_effectiveActionFinset_iff {𝒜 : Finset E} {γ : 𝒜 → EReal} {x : E} :
    x ∈ effectiveActionFinset 𝒜 γ ↔ ∃ hx : x ∈ 𝒜, ⊥ < γ ⟨x, hx⟩ := by
  simp only [effectiveActionFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨y, hy⟩, hmem, rfl⟩
    exact ⟨hy, (@Finset.mem_filter 𝒜 (fun a ↦ ⊥ < γ a) (Classical.decPred _) _ _).mp hmem |>.2⟩
  · rintro ⟨hx, hlt⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    exact (@Finset.mem_filter 𝒜 (fun a ↦ ⊥ < γ a) (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_univ _, hlt⟩

/-- Restriction $\hat{\gamma} \in \mathbb{R}^{\hat{\mathcal{A}}(\gamma)}$ of an extended score
vector $\gamma$ to its effective support `effectiveActionFinset 𝒜 γ`. -/
noncomputable def restrictScoreToSupport (𝒜 : Finset E) (γ : 𝒜 → EReal) :
    EuclideanSpace ℝ (effectiveActionFinset 𝒜 γ) :=
  WithLp.toLp 2 fun b : effectiveActionFinset 𝒜 γ ↦
    (γ ⟨b.1, (mem_effectiveActionFinset_iff.mp b.2).1⟩).toReal

@[simp, grind =]
lemma restrictScoreToSupport_apply (𝒜 : Finset E) (γ : 𝒜 → EReal)
    (b : effectiveActionFinset 𝒜 γ) :
    restrictScoreToSupport 𝒜 γ b =
      (γ ⟨b.1, (mem_effectiveActionFinset_iff.mp b.2).1⟩).toReal := by rfl

/-- Boundary extension of $\nabla \Omega_\Delta^*$ to extended scores
$\gamma \in (\mathbb{R} \cup \{-\infty\})^{\mathcal{A}}$, assigning `0` outside
$\hat{\mathcal{A}}(\gamma)$ and $\nabla \Omega_{\Delta^{\hat{\mathcal{A}}(\gamma)}}^*(\hat{\gamma})$
on $\hat{\mathcal{A}}(\gamma)$. -/
noncomputable def extendedGradNegentropyConj (𝒜 : Finset E) (γ : 𝒜 → EReal) :
    EuclideanSpace ℝ 𝒜 :=
  WithLp.toLp 2 fun a : 𝒜 ↦
    @dite ℝ ((a : E) ∈ effectiveActionFinset 𝒜 γ) (Classical.propDecidable _)
      (fun h ↦ simplexSoftmax (effectiveActionFinset 𝒜 γ) (restrictScoreToSupport 𝒜 γ) ⟨a.1, h⟩)
      (fun _ ↦ 0)

@[simp, grind =]
lemma extendedGradNegentropyConj_apply_of_mem {𝒜 : Finset E} {γ : 𝒜 → EReal} {a : 𝒜}
    (ha : (a : E) ∈ effectiveActionFinset 𝒜 γ) :
    extendedGradNegentropyConj 𝒜 γ a =
      simplexSoftmax (effectiveActionFinset 𝒜 γ) (restrictScoreToSupport 𝒜 γ) ⟨a.1, ha⟩ := by
  simp only [extendedGradNegentropyConj]
  exact dite_eq_left_of_eq_true (eq_true ha)

@[simp, grind =]
lemma extendedGradNegentropyConj_apply_of_notMem {𝒜 : Finset E} {γ : 𝒜 → EReal} {a : 𝒜}
    (ha : (a : E) ∉ effectiveActionFinset 𝒜 γ) :
    extendedGradNegentropyConj 𝒜 γ a = 0 := by
  simp only [extendedGradNegentropyConj]
  exact dite_eq_right_of_eq_false (eq_false ha)

/-- Support $\hat{\mathcal{A}}(q) = \{a \in \mathcal{A} \mid q_a > 0\}$ of a sparse distribution
$q \in \Delta^{\mathcal{A}}$. -/
noncomputable def supportActionFinset (𝒜 : Finset E) (q : EuclideanSpace ℝ 𝒜) : Finset E :=
  (@Finset.filter 𝒜 (fun a ↦ 0 < q a) (Classical.decPred _) Finset.univ).map
    ⟨Subtype.val, Subtype.val_injective⟩

@[simp, grind =]
lemma mem_supportActionFinset_iff {𝒜 : Finset E} {q : EuclideanSpace ℝ 𝒜} {x : E} :
    x ∈ supportActionFinset 𝒜 q ↔ ∃ hx : x ∈ 𝒜, 0 < q ⟨x, hx⟩ := by
  simp only [supportActionFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨y, hy⟩, hmem, rfl⟩
    exact ⟨hy, (@Finset.mem_filter 𝒜 (fun a ↦ 0 < q a) (Classical.decPred _) _ _).mp hmem |>.2⟩
  · rintro ⟨hx, hpos⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    exact (@Finset.mem_filter 𝒜 (fun a ↦ 0 < q a) (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_univ _, hpos⟩

/-- Restriction $\hat{q} \in \Delta^{\hat{\mathcal{A}}(q)}$ of a sparse distribution `q` to its
positive support `supportActionFinset 𝒜 q`. -/
noncomputable def restrictDistToSupport (𝒜 : Finset E) (q : EuclideanSpace ℝ 𝒜) :
    EuclideanSpace ℝ (supportActionFinset 𝒜 q) :=
  WithLp.toLp 2 fun b : supportActionFinset 𝒜 q ↦
    q ⟨b.1, (mem_supportActionFinset_iff.mp b.2).1⟩

@[simp, grind =]
lemma restrictDistToSupport_apply (𝒜 : Finset E) (q : EuclideanSpace ℝ 𝒜)
    (b : supportActionFinset 𝒜 q) :
    restrictDistToSupport 𝒜 q b = q ⟨b.1, (mem_supportActionFinset_iff.mp b.2).1⟩ := by rfl

/-- Boundary extension of $\partial \Omega_\Delta(q)$ to sparse distributions
$q \in \Delta^{\mathcal{A}}$: $\gamma_a = -\infty$ outside $\hat{\mathcal{A}}(q)$
and $\gamma|_{\hat{\mathcal{A}}(q)} \in \partial \Omega_{\Delta^{\hat{\mathcal{A}}(q)}}(\hat{q})$
on $\hat{\mathcal{A}}(q)$. -/
def extendedSubdiffNegentropy (𝒜 : Finset E) (q : EuclideanSpace ℝ 𝒜) : Set (𝒜 → EReal) :=
  {γ : 𝒜 → EReal |
    (∀ a : 𝒜, (a : E) ∉ supportActionFinset 𝒜 q → γ a = ⊥) ∧
      ∃ γHat ∈ subdifferential (innerₗ (EuclideanSpace ℝ (supportActionFinset 𝒜 q)))
        (simplexNegentropy (supportActionFinset 𝒜 q)) (restrictDistToSupport 𝒜 q),
        ∀ (a : 𝒜) (ha : (a : E) ∈ supportActionFinset 𝒜 q),
          γ a = (γHat ⟨a.1, ha⟩ : EReal)}

lemma mem_extendedSubdiffNegentropy_iff {𝒜 : Finset E} {q : EuclideanSpace ℝ 𝒜}
    {γ : 𝒜 → EReal} :
    γ ∈ extendedSubdiffNegentropy 𝒜 q ↔
      (∀ a : 𝒜, (a : E) ∉ supportActionFinset 𝒜 q → γ a = ⊥) ∧
        ∃ γHat ∈ subdifferential (innerₗ (EuclideanSpace ℝ (supportActionFinset 𝒜 q)))
          (simplexNegentropy (supportActionFinset 𝒜 q)) (restrictDistToSupport 𝒜 q),
          ∀ (a : 𝒜) (ha : (a : E) ∈ supportActionFinset 𝒜 q),
            γ a = (γHat ⟨a.1, ha⟩ : EReal) := by rfl

/-- Sample multiplicity $k_a = |\{i \in [m] \mid a_i = a\}|$ counting occurrences of action `a`
among `samples : Fin m → 𝒜`. -/
noncomputable def sampleMultiplicity {𝒜 : Finset E} {m : ℕ} (samples : Fin m → 𝒜) (a : 𝒜) : ℕ :=
  Set.ncard {i : Fin m | samples i = a}

lemma sampleMultiplicity_def {𝒜 : Finset E} {m : ℕ} (samples : Fin m → 𝒜) (a : 𝒜) :
    sampleMultiplicity samples a = Set.ncard {i : Fin m | samples i = a} := by rfl

/-- Empirical sparse distribution $\hat{q}_m = \frac{1}{m} \sum_{i=1}^m \delta_{a_i}$ on
$\Delta^{\mathcal{A}}$ formed from `m` sampled actions `samples : Fin m → 𝒜`. -/
noncomputable def empiricalSimplexDist {𝒜 : Finset E} {m : ℕ} (samples : Fin m → 𝒜) :
    EuclideanSpace ℝ 𝒜 :=
  by classical exact (m : ℝ)⁻¹ • ∑ i : Fin m, EuclideanSpace.single (samples i) (1 : ℝ)

@[simp, grind =]
lemma empiricalSimplexDist_apply {𝒜 : Finset E} {m : ℕ} (samples : Fin m → 𝒜) (a : 𝒜) :
    empiricalSimplexDist samples a = (m : ℝ)⁻¹ * (sampleMultiplicity samples a : ℝ) := by
  classical
  simp only [empiricalSimplexDist, sampleMultiplicity, PiLp.smul_apply, smul_eq_mul]
  congr 1
  have hsum : (∑ i : Fin m, EuclideanSpace.single (samples i) (1 : ℝ)).ofLp a =
      ∑ i : Fin m, if samples i = a then (1 : ℝ) else 0 := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [EuclideanSpace.single, eq_comm]
  have hset : {i : Fin m | samples i = a} =
      ((Finset.univ.filter (fun i : Fin m ↦ samples i = a)) : Set (Fin m)) := by
    ext i; simp
  rw [hsum, hset, Set.ncard_coe_finset, Finset.sum_boole]

/-- Multiplicity-weighted softmax partition constant
$\mathcal{Z}_{m, \beta} = \sum_{a \in \mathcal{A}} k_a \exp(Q(a) / \tau)$. -/
noncomputable def samplePartitionZ {𝒜 : Finset E} {m : ℕ} (samples : Fin m → 𝒜) (Q : E → ℝ)
    (τ : ℝ) : ℝ :=
  ∑ a : 𝒜, (sampleMultiplicity samples a : ℝ) * Real.exp (Q (a : E) / τ)

lemma samplePartitionZ_def {𝒜 : Finset E} {m : ℕ} (samples : Fin m → 𝒜) (Q : E → ℝ) (τ : ℝ) :
    samplePartitionZ samples Q τ =
      ∑ a : 𝒜, (sampleMultiplicity samples a : ℝ) * Real.exp (Q (a : E) / τ) := by rfl

end FiniteActionSimplex

/-! ### 3. Moment Polytope, Combinatorial Optimization Layer, and Simplex–Moment Operators -/

section InnerProductActionSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The moment polytope $\mathcal{C} := \mathrm{conv}(\mathcal{A})$ of a finite combinatorial
action set $\mathcal{A} \subset E$. -/
def momentPolytope (𝒜 : Finset E) : Set E :=
  convexHull ℝ (𝒜 : Set E)

lemma momentPolytope_def (𝒜 : Finset E) :
    momentPolytope 𝒜 = convexHull ℝ (𝒜 : Set E) := by rfl

/-- `IsLinearMaxAction 𝒜 θ a` states that $a \in \mathcal{A}$ maximizes the linear score
$\tilde{a} \mapsto \langle \theta, \tilde{a} \rangle$ over $\mathcal{A}$. -/
def IsLinearMaxAction (𝒜 : Finset E) (θ a : E) : Prop :=
  a ∈ 𝒜 ∧ ∀ b ∈ 𝒜, ⟪θ, b⟫_ℝ ≤ ⟪θ, a⟫_ℝ

lemma isLinearMaxAction_def (𝒜 : Finset E) (θ a : E) :
    IsLinearMaxAction 𝒜 θ a = (a ∈ 𝒜 ∧ ∀ b ∈ 𝒜, ⟪θ, b⟫_ℝ ≤ ⟪θ, a⟫_ℝ) := by rfl

@[simp, grind =]
lemma isLinearMaxAction_iff {𝒜 : Finset E} {θ a : E} :
    IsLinearMaxAction 𝒜 θ a ↔ a ∈ 𝒜 ∧ ∀ b ∈ 𝒜, ⟪θ, b⟫_ℝ ≤ ⟪θ, a⟫_ℝ := by rfl

/-- Combinatorial optimization (CO) layer $f(\theta) \in \arg\max_{\tilde{a} \in \mathcal{A}}
\langle \theta, \tilde{a} \rangle$ selecting a maximizing feasible action for score vector `θ`. -/
noncomputable def coLayer (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (θ : E) : E :=
  (𝒜.exists_mem_eq_sup' h𝒜 (fun a ↦ ⟪θ, a⟫_ℝ)).choose

lemma coLayer_mem (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (θ : E) :
    coLayer 𝒜 h𝒜 θ ∈ 𝒜 :=
  (𝒜.exists_mem_eq_sup' h𝒜 (fun a ↦ ⟪θ, a⟫_ℝ)).choose_spec.1

lemma inner_coLayer_eq_sup' (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (θ : E) :
    ⟪θ, coLayer 𝒜 h𝒜 θ⟫_ℝ = 𝒜.sup' h𝒜 (fun a ↦ ⟪θ, a⟫_ℝ) :=
  (𝒜.exists_mem_eq_sup' h𝒜 (fun a ↦ ⟪θ, a⟫_ℝ)).choose_spec.2.symm

/-- Deterministic Dirac policy $\delta_{f(\theta)} \in \Delta^{\mathcal{A}}$ induced on the
probability simplex by the combinatorial optimization layer `coLayer`. -/
noncomputable def diracSimplexPolicy (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (θ : E) :
    EuclideanSpace ℝ 𝒜 :=
  by classical exact EuclideanSpace.single ⟨coLayer 𝒜 h𝒜 θ, coLayer_mem 𝒜 h𝒜 θ⟩ 1

@[simp, grind =]
lemma diracSimplexPolicy_apply_self (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (θ : E) :
    diracSimplexPolicy 𝒜 h𝒜 θ ⟨coLayer 𝒜 h𝒜 θ, coLayer_mem 𝒜 h𝒜 θ⟩ = 1 := by
  classical
  simp [diracSimplexPolicy]

lemma diracSimplexPolicy_apply_of_ne (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (θ : E) {a : 𝒜}
    (ha : (a : E) ≠ coLayer 𝒜 h𝒜 θ) :
    diracSimplexPolicy 𝒜 h𝒜 θ a = 0 := by
  classical
  have hne : a ≠ ⟨coLayer 𝒜 h𝒜 θ, coLayer_mem 𝒜 h𝒜 θ⟩ := fun h ↦ ha (congrArg Subtype.val h)
  simp [diracSimplexPolicy, hne]

/-- Open strict normal cone $\{ \theta \in E \mid \forall b \in \mathcal{A} \setminus \{a\},\;
\langle \theta, b \rangle < \langle \theta, a \rangle \}$ on which $a$ is the unique maximizer. -/
def strictNormalCone (𝒜 : Finset E) (a : E) : Set E :=
  {θ : E | ∀ b ∈ 𝒜, b ≠ a → ⟪θ, b⟫_ℝ < ⟪θ, a⟫_ℝ}

lemma strictNormalCone_def (𝒜 : Finset E) (a : E) :
    strictNormalCone 𝒜 a = {θ : E | ∀ b ∈ 𝒜, b ≠ a → ⟪θ, b⟫_ℝ < ⟪θ, a⟫_ℝ} := by rfl

@[simp, grind =]
lemma mem_strictNormalCone_iff {𝒜 : Finset E} {a θ : E} :
    θ ∈ strictNormalCone 𝒜 a ↔ ∀ b ∈ 𝒜, b ≠ a → ⟪θ, b⟫_ℝ < ⟪θ, a⟫_ℝ := by rfl

/-- Unregularized structured loss $\max_{a \in \mathcal{A}} \langle \theta, a \rangle -
\langle \theta, \widehat{a} \rangle$ comparing the maximum score over $\mathcal{A}$ with target
action `aHat`. -/
noncomputable def unregularizedFYLoss (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (θ aHat : E) : ℝ :=
  𝒜.sup' h𝒜 (fun a ↦ ⟪θ, a⟫_ℝ) - ⟪θ, aHat⟫_ℝ

lemma unregularizedFYLoss_def (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (θ aHat : E) :
    unregularizedFYLoss 𝒜 h𝒜 θ aHat = 𝒜.sup' h𝒜 (fun a ↦ ⟪θ, a⟫_ℝ) - ⟪θ, aHat⟫_ℝ := by rfl

/-- Critic-weighted softmax target action
$\widehat{a} = \sum_{i=1}^m \frac{\exp(Q(a'_i) / \tau)}{\sum_{j=1}^m \exp(Q(a'_j) / \tau)} a'_i$
aggregating `m` sampled candidate actions at temperature `τ`. -/
noncomputable def softmaxTargetAction {m : ℕ} (samples : Fin m → E) (Q : E → ℝ) (τ : ℝ) : E :=
  ∑ i : Fin m, (Finset.univ.softmax (fun j : Fin m ↦ Q (samples j) / τ) i) • samples i

lemma softmaxTargetAction_def {m : ℕ} (samples : Fin m → E) (Q : E → ℝ) (τ : ℝ) :
    softmaxTargetAction samples Q τ =
      ∑ i : Fin m, (Finset.univ.softmax (fun j : Fin m ↦ Q (samples j) / τ) i) • samples i :=
  by rfl

/-- Wide action operator $A : \mathbb{R}^{\mathcal{A}} \to E$ mapping a simplex weight vector `q`
to its moment vector $\sum_{a \in \mathcal{A}} q_a a \in E$. -/
noncomputable def actionMatrixOp (𝒜 : Finset E) : EuclideanSpace ℝ 𝒜 →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ ∑ a : 𝒜, q a • (a : E)
      map_add' := fun p q ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c q ↦ by simp [mul_smul, Finset.smul_sum] }

@[simp, grind =]
lemma actionMatrixOp_apply (𝒜 : Finset E) (q : EuclideanSpace ℝ 𝒜) :
    actionMatrixOp 𝒜 q = ∑ a : 𝒜, q a • (a : E) := by rfl

/-- Transpose score-lifting operator $A^\top : E \to \mathbb{R}^{\mathcal{A}}$ mapping a direction
vector $\theta \in E$ to $(\langle \theta, a \rangle)_{a \in \mathcal{A}}$. -/
noncomputable def scoreLiftOp (𝒜 : Finset E) : E →L[ℝ] EuclideanSpace ℝ 𝒜 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : 𝒜 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun a : 𝒜 ↦ innerSL ℝ (a : E))

@[simp, grind =]
lemma scoreLiftOp_apply (𝒜 : Finset E) (θ : E) (a : 𝒜) :
    scoreLiftOp 𝒜 θ a = ⟪θ, (a : E)⟫_ℝ := by
  simp [scoreLiftOp, real_inner_comm]

/-- Induced regularization $\Omega_{\mathcal{C}}(\mu) :=
\inf_{q \in \Delta^{\mathcal{A}} : A q = \mu} \Omega_{\Delta}(q)$ on the moment polytope. -/
noncomputable def momentPolytopeReg (𝒜 : Finset E) (Ω : EuclideanSpace ℝ 𝒜 → EReal) (μ : E) :
    EReal :=
  ⨅ q ∈ {q ∈ Convex.probSimplex 𝒜 | actionMatrixOp 𝒜 q = μ}, Ω q

lemma momentPolytopeReg_def (𝒜 : Finset E) (Ω : EuclideanSpace ℝ 𝒜 → EReal) (μ : E) :
    momentPolytopeReg 𝒜 Ω μ =
      ⨅ q ∈ {q ∈ Convex.probSimplex 𝒜 | actionMatrixOp 𝒜 q = μ}, Ω q := by rfl

/-- Fenchel–Young loss $\mathcal{L}_\Omega(\theta; \widehat{a}) := \Omega^*(\theta) +
\Omega(\widehat{a}) - \langle \theta, \widehat{a} \rangle$, realized via the canonical
`VariationalAnalysis.fenchelYoungGap`. -/
noncomputable def fenchelYoungLoss (Ω : E → EReal) (θ aHat : E) : EReal :=
  VariationalAnalysis.fenchelYoungGap (innerₗ E) Ω aHat θ

lemma fenchelYoungLoss_def (Ω : E → EReal) (θ aHat : E) :
    fenchelYoungLoss Ω θ aHat = VariationalAnalysis.fenchelYoungGap (innerₗ E) Ω aHat θ := by rfl

/-- Deterministic primal-dual update relation $\mu^{(t+1)} = A \nabla \Omega_\Delta^*(A^\top
\theta^{(t)} + \tau^{-1} \gamma_\beta)$ and $\theta^{(t+1)} \in \partial \Omega_{\mathcal{C}}
(\mu^{(t+1)})$. -/
def IsDeterministicPrimalDualStep (𝒜 : Finset E) (Ω : EuclideanSpace ℝ 𝒜 → EReal)
    (γCritic : EuclideanSpace ℝ 𝒜) (τ : ℝ) (θCurr μNext θNext : E) : Prop :=
  μNext = actionMatrixOp 𝒜
      (gradient (fun γ ↦ (fenchelConjugate (innerₗ (EuclideanSpace ℝ 𝒜)) Ω γ).toReal)
        (scoreLiftOp 𝒜 θCurr + τ⁻¹ • γCritic)) ∧
    θNext ∈ subdifferential (innerₗ E) (momentPolytopeReg 𝒜 Ω) μNext

@[simp, grind =]
lemma isDeterministicPrimalDualStep_iff {𝒜 : Finset E} {Ω : EuclideanSpace ℝ 𝒜 → EReal}
    {γCritic : EuclideanSpace ℝ 𝒜} {τ : ℝ} {θCurr μNext θNext : E} :
    IsDeterministicPrimalDualStep 𝒜 Ω γCritic τ θCurr μNext θNext ↔
      μNext = actionMatrixOp 𝒜
          (gradient (fun γ ↦ (fenchelConjugate (innerₗ (EuclideanSpace ℝ 𝒜)) Ω γ).toReal)
            (scoreLiftOp 𝒜 θCurr + τ⁻¹ • γCritic)) ∧
        θNext ∈ subdifferential (innerₗ E) (momentPolytopeReg 𝒜 Ω) μNext := by rfl

end InnerProductActionSpace

/-! ### 4. Sparse Perturbation Regularizers -/

section SparsePerturbation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Sparse perturbation potential $F_{\varepsilon, \Delta}(\gamma) =
\mathbb{E}_Z[\max_{a \in \mathcal{A}} (\gamma_a + \varepsilon \langle Z, a \rangle)]$ under
$Z \sim \mathcal{N}(0, I)$ (`ProbabilityTheory.stdGaussian E`). -/
noncomputable def sparsePerturbPotential (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ)
    (γ : EuclideanSpace ℝ 𝒜) : ℝ :=
  ∫ z, (Finset.univ : Finset 𝒜).sup' (Finset.univ_nonempty_iff.mpr h𝒜.to_subtype)
    (fun a : 𝒜 ↦ γ a + ε * ⟪z, (a : E)⟫_ℝ) ∂(stdGaussian E)

lemma sparsePerturbPotential_def (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ)
    (γ : EuclideanSpace ℝ 𝒜) :
    sparsePerturbPotential 𝒜 h𝒜 ε γ =
      ∫ z, (Finset.univ : Finset 𝒜).sup' (Finset.univ_nonempty_iff.mpr h𝒜.to_subtype)
        (fun a : 𝒜 ↦ γ a + ε * ⟪z, (a : E)⟫_ℝ) ∂(stdGaussian E) := by rfl

/-- Sparse perturbation simplex regularizer
$\Omega_{\varepsilon, \Delta} := F_{\varepsilon, \Delta}^*$ defined as the Fenchel conjugate of
`sparsePerturbPotential`. -/
noncomputable def sparsePerturbSimplexReg (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ) :
    EuclideanSpace ℝ 𝒜 → EReal :=
  fenchelConjugate (innerₗ (EuclideanSpace ℝ 𝒜))
    (fun γ ↦ (sparsePerturbPotential 𝒜 h𝒜 ε γ : EReal))

lemma sparsePerturbSimplexReg_def (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ) :
    sparsePerturbSimplexReg 𝒜 h𝒜 ε =
      fenchelConjugate (innerₗ (EuclideanSpace ℝ 𝒜))
        (fun γ ↦ (sparsePerturbPotential 𝒜 h𝒜 ε γ : EReal)) := by rfl

/-- Induced sparse perturbation regularizer $\Omega_{\varepsilon, \mathcal{C}}(\mu) =
\inf_{q \in \Delta^{\mathcal{A}} : A q = \mu} \Omega_{\varepsilon, \Delta}(q)$ on the moment
polytope $\mathcal{C}$. -/
noncomputable def sparsePerturbMomentReg (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ) :
    E → EReal :=
  momentPolytopeReg 𝒜 (sparsePerturbSimplexReg 𝒜 h𝒜 ε)

lemma sparsePerturbMomentReg_def (𝒜 : Finset E) (h𝒜 : 𝒜.Nonempty) (ε : ℝ) :
    sparsePerturbMomentReg 𝒜 h𝒜 ε = momentPolytopeReg 𝒜 (sparsePerturbSimplexReg 𝒜 h𝒜 ε) := by rfl

end SparsePerturbation

end Papers.arxiv_2505_19053
