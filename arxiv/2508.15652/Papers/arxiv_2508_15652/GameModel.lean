module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ardian Selmonaj, Miroslav Strupl, Oleg
   Szehr, Alessandro Antonucci, "Understanding Action Effects through Instrumental Empowerment
   in Multi-Agent Reinforcement Learning", arXiv:2508.15652 (v2),
   https://arxiv.org/abs/2508.15652. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Markov Games and Sequential Value Markov Games

Formalizes the multi-agent reinforcement learning game models from Sections 3.1 and 4.1 of
Selmonaj, Štrupl, Szehr, and Antonucci (`arXiv:2508.15652v2`):
- Simultaneous-move Markov Games (`MarkovGame`), joint policies via product
  PMFs, discounted state value functions, and game categories
  (`IsCooperativeGame`, `IsCompetitiveGame`, `IsMixedMotiveGame`).
- Sequential Value Markov Games (`SequentialValueMarkovGame`), intermediate
  state trajectories `intermediateState`, sequential step kernels,
  and the Markov Game decomposition predicate (`IsSVMGDecomposition`).

## Main declarations
- `Papers.arxiv_2508_15652.MarkovGame`: Simultaneous-move multi-agent Markov game.
- `Papers.arxiv_2508_15652.MarkovGame.jointPolicy`: Product joint policy distribution.
- `Papers.arxiv_2508_15652.MarkovGame.valueFunction`: Infinite-horizon discounted state value.
- `Papers.arxiv_2508_15652.IsCooperativeGame`, `IsCompetitiveGame`, `IsMixedMotiveGame`.
- `Papers.arxiv_2508_15652.SequentialValueMarkovGame`: Sequential sub-step game model.
- `Papers.arxiv_2508_15652.intermediateState`: Explicit intermediate state update along an order.
- `Papers.arxiv_2508_15652.SequentialValueMarkovGame.IsSVMGDecomposition`: Kernel decomposition.

## Source correspondence
- `main.tex` Assumption 1 (`main.tex:203-206`), Definition 1 (`main.tex:208-216`),
  Definition 2 (`main.tex:224-232`) (Section 3.1).
- `main.tex` Definition 5 (`main.tex:268-273`), Definition 6 (`main.tex:279-282`),
  Eq. (2) (`main.tex:363-370`), Assumption 3 (`main.tex:372-380`), and Assumption 4 / Eq. (3)
  (`main.tex:383-393`) (Section 4.1).

## Formalization Notes
- In `main.tex` Eq. (3), the product over sub-steps is written up to
  $n-1$ rather than $n$, omitting the final player's transition factor
  $P^{\sigma(n)}(s_{t,(n)} \mid s_{t,(n-1)}, a_t^{\sigma(n)})$. `IsSVMGDecomposition` and
  `orderedStepChain` use the complete $n$-step sequential composition over all players in
  `Fin n`.
-/

public section

namespace Papers.arxiv_2508_15652

/-- A simultaneous-move multi-agent Markov Game
$\mathcal{G}_m = (\mathcal{N}, \mathcal{S}, \{\mathcal{A}^i\}, P, \rho, \{R^i\}, \gamma)$. -/
@[ext]
structure MarkovGame (ι S : Type*) (A : ι → Type*) where
  /-- State transition probability kernel $P : \mathcal{S} \times \boldsymbol{\mathcal{A}}
  \to \mathcal{P}(\mathcal{S})$. -/
  transition : S → (∀ i, A i) → PMF S
  /-- Initial state distribution $\rho \in \mathcal{P}(\mathcal{S})$. -/
  initState : PMF S
  /-- Per-agent reward function $R^i : \mathcal{S} \times \boldsymbol{\mathcal{A}} \times
  \mathcal{S} \to \mathbb{R}$. -/
  reward : ι → S → (∀ i, A i) → S → ℝ
  /-- Discount factor $\gamma \in [0, 1)$. -/
  discount : ℝ
  /-- Non-negativity of the discount factor. -/
  discount_nonneg : 0 ≤ discount
  /-- Strict upper bound $\gamma < 1$ ensuring convergence of discounted returns. -/
  discount_lt_one : discount < 1

/-- A decentralized stochastic policy profile assigning each agent $i$ a state-conditional
action distribution $\pi^i(\cdot \mid s) \in \mathcal{P}(\mathcal{A}^i)$. -/
abbrev PolicyProfile (ι S : Type*) (A : ι → Type*) :=
  ∀ i : ι, S → PMF (A i)

namespace MarkovGame

variable {ι S : Type*} {A : ι → Type*}

/-- Joint action distribution $\boldsymbol{\pi}(\cdot \mid s) = \prod_{i \in \mathcal{N}}
\pi^i(\cdot \mid s)$ formed by independent simultaneous action selection. -/
noncomputable def jointPolicy [Fintype ι] (π : PolicyProfile ι S A) (s : S) :
    PMF (∀ i, A i) :=
  PMF.pi fun i ↦ π i s

lemma jointPolicy_def [Fintype ι] (π : PolicyProfile ι S A) (s : S) :
    jointPolicy π s = PMF.pi fun i ↦ π i s := by
  unfold jointPolicy; rfl

@[simp]
theorem jointPolicy_apply [Fintype ι] (π : PolicyProfile ι S A) (s : S) (a : ∀ i, A i) :
    jointPolicy π s a = ∏ i : ι, π i s (a i) := by
  rw [jointPolicy_def]
  exact PMF.pi_apply (fun i ↦ π i s) a

/-- One-step state transition kernel induced by policy profile $\pi$:
$P^\pi(s' \mid s) = \sum_{\boldsymbol{a}} \boldsymbol{\pi}(\boldsymbol{a} \mid s)
P(s' \mid s, \boldsymbol{a})$. -/
@[expose] noncomputable def policyStateKernel [Fintype ι] (G : MarkovGame ι S A)
    (π : PolicyProfile ι S A) (s : S) : PMF S :=
  (jointPolicy π s).bind (G.transition s)

lemma policyStateKernel_def [Fintype ι] (G : MarkovGame ι S A)
    (π : PolicyProfile ι S A) (s : S) :
    policyStateKernel G π s = (jointPolicy π s).bind (G.transition s) := rfl

/-- Distribution of the Markov Game state $S_t$ at time step $t \in \mathbb{N}$ starting from
$S_0 = s_0$ under policy profile $\pi$. -/
@[expose] noncomputable def stateDistAt [Fintype ι] (G : MarkovGame ι S A)
    (π : PolicyProfile ι S A) (s₀ : S) : ℕ → PMF S
  | 0 => PMF.pure s₀
  | t + 1 => (stateDistAt G π s₀ t).bind (policyStateKernel G π)

@[simp]
theorem stateDistAt_zero [Fintype ι] (G : MarkovGame ι S A)
    (π : PolicyProfile ι S A) (s₀ : S) :
    stateDistAt G π s₀ 0 = PMF.pure s₀ := rfl

@[simp]
theorem stateDistAt_succ [Fintype ι] (G : MarkovGame ι S A)
    (π : PolicyProfile ι S A) (s₀ : S) (t : ℕ) :
    stateDistAt G π s₀ (t + 1) = (stateDistAt G π s₀ t).bind (policyStateKernel G π) := rfl

/-- Expected single-step reward of agent $i$ at state $s$ under policy profile $\pi$. -/
@[expose] noncomputable def expectedImmediateReward [DecidableEq ι] [Fintype ι] [Fintype S]
    [∀ i, Fintype (A i)] (G : MarkovGame ι S A) (π : PolicyProfile ι S A)
    (i : ι) (s : S) : ℝ :=
  ∑ a : ∀ j, A j, ∑ s' : S,
    (jointPolicy π s a).toReal * (G.transition s a s').toReal * G.reward i s a s'

lemma expectedImmediateReward_def [DecidableEq ι] [Fintype ι] [Fintype S]
    [∀ i, Fintype (A i)] (G : MarkovGame ι S A) (π : PolicyProfile ι S A)
    (i : ι) (s : S) :
    expectedImmediateReward G π i s =
      ∑ a : ∀ j, A j, ∑ s' : S,
        (jointPolicy π s a).toReal * (G.transition s a s').toReal * G.reward i s a s' := rfl

/-- Expected reward of agent $i$ at step $t$ starting from $S_0 = s_0$. -/
@[expose] noncomputable def expectedStepReward [DecidableEq ι] [Fintype ι] [Fintype S]
    [∀ i, Fintype (A i)] (G : MarkovGame ι S A) (π : PolicyProfile ι S A)
    (i : ι) (s₀ : S) (t : ℕ) : ℝ :=
  ∑ s : S, (stateDistAt G π s₀ t s).toReal * expectedImmediateReward G π i s

lemma expectedStepReward_def [DecidableEq ι] [Fintype ι] [Fintype S]
    [∀ i, Fintype (A i)] (G : MarkovGame ι S A) (π : PolicyProfile ι S A)
    (i : ι) (s₀ : S) (t : ℕ) :
    expectedStepReward G π i s₀ t =
      ∑ s : S, (stateDistAt G π s₀ t s).toReal * expectedImmediateReward G π i s := rfl

/-- Infinite-horizon discounted state value function
$V^i(s) = \mathbb{E}[\sum_{t=0}^\infty \gamma^t R^i(s_t, \boldsymbol{a}_t, s_{t+1}) \mid s_0 = s]$
for agent $i$. -/
@[expose] noncomputable def valueFunction [DecidableEq ι] [Fintype ι] [Fintype S]
    [∀ i, Fintype (A i)] (G : MarkovGame ι S A) (π : PolicyProfile ι S A)
    (i : ι) (s : S) : ℝ :=
  ∑' t : ℕ, G.discount ^ t * expectedStepReward G π i s t

lemma valueFunction_def [DecidableEq ι] [Fintype ι] [Fintype S]
    [∀ i, Fintype (A i)] (G : MarkovGame ι S A) (π : PolicyProfile ι S A)
    (i : ι) (s : S) :
    valueFunction G π i s =
      ∑' t : ℕ, G.discount ^ t * expectedStepReward G π i s t := rfl

private theorem sum_pmf_toReal_eq_one {X : Type*} [Fintype X] (p : PMF X) :
    ∑ x : X, (p x).toReal = 1 := by
  have htsum : (∑' x : X, (p x).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun x ↦ PMF.apply_ne_top p x), PMF.tsum_coe, ENNReal.toReal_one]
  rwa [tsum_fintype] at htsum

private theorem abs_expectedImmediateReward_le [DecidableEq ι] [Fintype ι] [Fintype S]
    [∀ i, Fintype (A i)] (G : MarkovGame ι S A) (π : PolicyProfile ι S A) {B : ℝ}
    (hbound : ∀ i s a s', |G.reward i s a s'| ≤ B) (i : ι) (s : S) :
    |expectedImmediateReward G π i s| ≤ B := by
  rw [expectedImmediateReward_def]
  calc |∑ a : ∀ j, A j, ∑ s' : S,
        (jointPolicy π s a).toReal * (G.transition s a s').toReal * G.reward i s a s'|
      ≤ ∑ a : ∀ j, A j, |∑ s' : S,
          (jointPolicy π s a).toReal * (G.transition s a s').toReal * G.reward i s a s'| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : ∀ j, A j, ∑ s' : S,
          |(jointPolicy π s a).toReal * (G.transition s a s').toReal * G.reward i s a s'| :=
        Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : ∀ j, A j, ∑ s' : S,
          (jointPolicy π s a).toReal * (G.transition s a s').toReal * B := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun s' _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
          abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hbound i s a s')
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    _ = (∑ a : ∀ j, A j, (jointPolicy π s a).toReal *
          ∑ s' : S, (G.transition s a s').toReal) * B := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = B := by
        simp_rw [sum_pmf_toReal_eq_one, mul_one]
        rw [sum_pmf_toReal_eq_one, one_mul]

private theorem abs_expectedStepReward_le [DecidableEq ι] [Fintype ι] [Fintype S]
    [∀ i, Fintype (A i)] (G : MarkovGame ι S A) (π : PolicyProfile ι S A) {B : ℝ}
    (hbound : ∀ i s a s', |G.reward i s a s'| ≤ B) (i : ι) (s₀ : S) (t : ℕ) :
    |expectedStepReward G π i s₀ t| ≤ B := by
  rw [expectedStepReward_def]
  calc |∑ s : S, (stateDistAt G π s₀ t s).toReal * expectedImmediateReward G π i s|
      ≤ ∑ s : S, |(stateDistAt G π s₀ t s).toReal * expectedImmediateReward G π i s| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : S, (stateDistAt G π s₀ t s).toReal * B := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left
          (abs_expectedImmediateReward_le G π hbound i s) ENNReal.toReal_nonneg
    _ = (∑ s : S, (stateDistAt G π s₀ t s).toReal) * B := by rw [Finset.sum_mul]
    _ = B := by rw [sum_pmf_toReal_eq_one, one_mul]

/-- Summability of the discounted expected step rewards defining `valueFunction` whenever
rewards are uniformly bounded. -/
theorem summable_valueFunction_terms [DecidableEq ι] [Fintype ι] [Fintype S]
    [∀ i, Fintype (A i)] (G : MarkovGame ι S A) (π : PolicyProfile ι S A) {B : ℝ}
    (hbound : ∀ i s a s', |G.reward i s a s'| ≤ B) (i : ι) (s : S) :
    Summable fun t : ℕ ↦ G.discount ^ t * expectedStepReward G π i s t := by
  have hgeom : Summable fun t : ℕ ↦ B * G.discount ^ t :=
    (summable_geometric_of_lt_one G.discount_nonneg G.discount_lt_one).mul_left B
  refine Summable.of_norm_bounded hgeom fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg G.discount_nonneg t), mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_expectedStepReward_le G π hbound i s t)
    (pow_nonneg G.discount_nonneg t)

end MarkovGame

/-- A Markov Game is *cooperative* if all agents share an identical reward function. -/
@[expose] def IsCooperativeGame {ι S : Type*} {A : ι → Type*} (G : MarkovGame ι S A) : Prop :=
  ∀ (i j : ι) (s : S) (a : ∀ k, A k) (s' : S), G.reward i s a s' = G.reward j s a s'

lemma isCooperativeGame_def {ι S : Type*} {A : ι → Type*} (G : MarkovGame ι S A) :
    IsCooperativeGame G =
      ∀ (i j : ι) (s : S) (a : ∀ k, A k) (s' : S), G.reward i s a s' = G.reward j s a s' := rfl

/-- A Markov Game is *competitive* (zero-sum) if the rewards across all agents sum to zero on
every transition. -/
@[expose] def IsCompetitiveGame {ι S : Type*} [Fintype ι] {A : ι → Type*} (G : MarkovGame ι S A) :
    Prop :=
  ∀ (s : S) (a : ∀ k, A k) (s' : S), ∑ i : ι, G.reward i s a s' = 0

lemma isCompetitiveGame_def {ι S : Type*} [Fintype ι] {A : ι → Type*} (G : MarkovGame ι S A) :
    IsCompetitiveGame G =
      ∀ (s : S) (a : ∀ k, A k) (s' : S), ∑ i : ι, G.reward i s a s' = 0 := rfl

/-- A Markov Game is *mixed-motive* if it is neither purely cooperative nor strictly zero-sum. -/
@[expose] def IsMixedMotiveGame {ι S : Type*} [Fintype ι] {A : ι → Type*} (G : MarkovGame ι S A) :
    Prop :=
  ¬ IsCooperativeGame G ∧ ¬ IsCompetitiveGame G

lemma isMixedMotiveGame_def {ι S : Type*} [Fintype ι] {A : ι → Type*} (G : MarkovGame ι S A) :
    IsMixedMotiveGame G = (¬ IsCooperativeGame G ∧ ¬ IsCompetitiveGame G) := rfl

/-- In a cooperative game, all agents share identical value functions under any policy
profile. -/
theorem MarkovGame.valueFunction_eq_of_isCooperativeGame {ι S : Type*} [DecidableEq ι]
    [Fintype ι] [Fintype S] {A : ι → Type*} [∀ i, Fintype (A i)]
    {G : MarkovGame ι S A} (hcoop : IsCooperativeGame G)
    (π : PolicyProfile ι S A) (i j : ι) (s : S) :
    G.valueFunction π i s = G.valueFunction π j s := by
  simp only [valueFunction_def, expectedStepReward_def, expectedImmediateReward_def, hcoop i j]

/-- Sequential Value Markov Game (SVMG)
$\mathcal{G}_s = (\mathcal{N}, \mathcal{S}, \{\mathcal{A}^i\}, \{P^i\}, \mathcal{D}, \rho)$
over decomposed global states $\mathcal{S} = \prod_{i \in \mathcal{N}} \mathcal{S}_i$. Each
single-agent kernel $P^i$ updates only component $i$ and leaves all other components fixed. -/
@[ext]
structure SequentialValueMarkovGame (ι : Type*) [Fintype ι]
    (S : ι → Type*) (A : ι → Type*) where
  /-- Single-agent sub-step transition kernel $P^i : \mathcal{S} \times \mathcal{A}^i \to
  \mathcal{P}(\mathcal{S})$. -/
  stepTransition : ∀ i : ι, (∀ j, S j) → A i → PMF (∀ j, S j)
  /-- Locality condition: $P^i(s' \mid s, a^i) = 0$ whenever $s'^j \neq s^j$ for $j \neq i$. -/
  local_update : ∀ (i : ι) (s : ∀ j, S j) (a : A i) (s' : ∀ j, S j),
    stepTransition i s a s' ≠ 0 → ∀ j : ι, j ≠ i → s' j = s j
  /-- Distribution $\mathcal{D} \in \mathcal{P}(\Sigma)$ over execution permutations. -/
  orderDist : PMF (Equiv.Perm ι)
  /-- Initial state distribution $\rho \in \mathcal{P}(\mathcal{S})$. -/
  initState : PMF (∀ j, S j)

/-- Explicit intermediate state $s_{t,(k)}$ at sub-step $k \in \{0, \dots, n\}$ along an
ordering $\sigma \in \Sigma$ transitioning from $s_0 = s_t$ to $s_1 = s_{t+1}$:
$s_{t,(k)}^i = s_1^i$ if $\sigma^{-1}(i) < k$, and $s_0^i$ otherwise. -/
def intermediateState {n : ℕ} {S : Fin n → Type*} (σ : Equiv.Perm (Fin n))
    (s₀ s₁ : ∀ i, S i) (k : Fin (n + 1)) (i : Fin n) : S i :=
  if (σ.symm i).val < k.val then s₁ i else s₀ i

lemma intermediateState_def {n : ℕ} {S : Fin n → Type*} (σ : Equiv.Perm (Fin n))
    (s₀ s₁ : ∀ i, S i) (k : Fin (n + 1)) (i : Fin n) :
    intermediateState σ s₀ s₁ k i = if (σ.symm i).val < k.val then s₁ i else s₀ i := by
  unfold intermediateState; rfl

@[simp]
theorem intermediateState_zero {n : ℕ} {S : Fin n → Type*} (σ : Equiv.Perm (Fin n))
    (s₀ s₁ : ∀ i, S i) :
    intermediateState σ s₀ s₁ 0 = s₀ := by
  ext i
  simp [intermediateState_def]

@[simp]
theorem intermediateState_last {n : ℕ} {S : Fin n → Type*} (σ : Equiv.Perm (Fin n))
    (s₀ s₁ : ∀ i, S i) :
    intermediateState σ s₀ s₁ (Fin.last n) = s₁ := by
  ext i
  simp [intermediateState_def, (σ.symm i).isLt]

/-- At sub-step $k$, only the acting player $\sigma(k)$ updates its local state component from
$s_0^{\sigma(k)}$ to $s_1^{\sigma(k)}$. -/
@[simp]
theorem intermediateState_succ_acting {n : ℕ} {S : Fin n → Type*} (σ : Equiv.Perm (Fin n))
    (s₀ s₁ : ∀ i, S i) (k : Fin n) :
    intermediateState σ s₀ s₁ k.succ (σ k) = s₁ (σ k) := by
  simp [intermediateState_def]

/-- Before sub-step $k+1$, the acting player $\sigma(k)$ still holds its initial component
$s_0^{\sigma(k)}$. -/
@[simp]
theorem intermediateState_castSucc_acting {n : ℕ} {S : Fin n → Type*} (σ : Equiv.Perm (Fin n))
    (s₀ s₁ : ∀ i, S i) (k : Fin n) :
    intermediateState σ s₀ s₁ k.castSucc (σ k) = s₀ (σ k) := by
  simp [intermediateState_def]

/-- Every non-acting player $j \neq \sigma(k)$ keeps its state component unchanged across
sub-step $k$. -/
theorem intermediateState_succ_of_ne {n : ℕ} {S : Fin n → Type*} (σ : Equiv.Perm (Fin n))
    (s₀ s₁ : ∀ i, S i) (k : Fin n) {j : Fin n} (hj : j ≠ σ k) :
    intermediateState σ s₀ s₁ k.succ j = intermediateState σ s₀ s₁ k.castSucc j := by
  have hne : (σ.symm j).val ≠ k.val := by
    intro h
    apply hj
    have h1 : σ.symm j = k := Fin.ext h
    simpa using congrArg σ h1
  simp only [intermediateState_def, Fin.val_succ, Fin.val_castSucc]
  by_cases hlt : (σ.symm j).val < k.val
  · simp [hlt, Nat.lt_succ_of_lt hlt]
  · have hgt : k.val < (σ.symm j).val := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm hne)
    have hnot : ¬ (σ.symm j).val < k.val + 1 := Nat.not_lt.mpr hgt
    simp [hlt, hnot]

namespace SequentialValueMarkovGame

variable {n : ℕ} {S : Fin n → Type*} {A : Fin n → Type*}

/-- Sequential transition kernel executing the first $m \le n$ actions of joint action
$\boldsymbol{a}$ along ordering $\sigma$ starting from state $s_0$. -/
noncomputable def orderedPrefixChain (G : SequentialValueMarkovGame (Fin n) S A)
    (σ : Equiv.Perm (Fin n)) (s₀ : ∀ j, S j) (a : ∀ j, A j) : ℕ → PMF (∀ j, S j)
  | 0 => PMF.pure s₀
  | m + 1 =>
    if h : m < n then
      (orderedPrefixChain G σ s₀ a m).bind fun s ↦ G.stepTransition (σ ⟨m, h⟩) s (a (σ ⟨m, h⟩))
    else
      orderedPrefixChain G σ s₀ a m

/-- Full $n$-step sequential transition distribution along ordering $\sigma$:
$P^{\sigma}(s_{t+1} \mid s_t, \boldsymbol{a}_t)$. -/
@[expose] noncomputable def orderedStepChain (G : SequentialValueMarkovGame (Fin n) S A)
    (σ : Equiv.Perm (Fin n)) (s₀ : ∀ j, S j) (a : ∀ j, A j) : PMF (∀ j, S j) :=
  orderedPrefixChain G σ s₀ a n

lemma orderedStepChain_def (G : SequentialValueMarkovGame (Fin n) S A)
    (σ : Equiv.Perm (Fin n)) (s₀ : ∀ j, S j) (a : ∀ j, A j) :
    orderedStepChain G σ s₀ a = orderedPrefixChain G σ s₀ a n := rfl

/-- Marginalized transition kernel $P_{\mathcal{G}_s}(s_{t+1} \mid s_t, \boldsymbol{a}_t) =
\mathbb{E}_{\sigma \sim \mathcal{D}}[P^\sigma(s_{t+1} \mid s_t, \boldsymbol{a}_t)]$. -/
@[expose] noncomputable def inducedKernel (G : SequentialValueMarkovGame (Fin n) S A)
    (s₀ : ∀ j, S j) (a : ∀ j, A j) : PMF (∀ j, S j) :=
  G.orderDist.bind fun σ ↦ orderedStepChain G σ s₀ a

lemma inducedKernel_def (G : SequentialValueMarkovGame (Fin n) S A)
    (s₀ : ∀ j, S j) (a : ∀ j, A j) :
    inducedKernel G s₀ a = G.orderDist.bind fun σ ↦ orderedStepChain G σ s₀ a := rfl

/-- Condition that a simultaneous-move Markov Game $\mathcal{G}_m$
on product state space $\mathcal{S} = \prod_{i=1}^n \mathcal{S}_i$ decomposes into the SVMG
$\mathcal{G}_s$. -/
@[expose] def IsSVMGDecomposition (G_m : MarkovGame (Fin n) (∀ j, S j) A)
    (G_s : SequentialValueMarkovGame (Fin n) S A) : Prop :=
  G_m.transition = G_s.inducedKernel ∧ G_m.initState = G_s.initState

lemma isSVMGDecomposition_def (G_m : MarkovGame (Fin n) (∀ j, S j) A)
    (G_s : SequentialValueMarkovGame (Fin n) S A) :
    IsSVMGDecomposition G_m G_s =
      (G_m.transition = G_s.inducedKernel ∧ G_m.initState = G_s.initState) := rfl

private theorem exists_ne_zero_of_ennreal_tsum_ne_zero {α : Type*} {f : α → ENNReal}
    (hf : (∑' x : α, f x) ≠ 0) : ∃ x : α, f x ≠ 0 := by
  by_contra hall
  push Not at hall
  simp [hall] at hf

private theorem orderedPrefixChain_support_fixed
    (G : SequentialValueMarkovGame (Fin n) S A) (σ : Equiv.Perm (Fin n))
    (s₀ : ∀ j, S j) (a : ∀ j, A j) :
    ∀ (m : ℕ) (x : ∀ j, S j),
      orderedPrefixChain G σ s₀ a m x ≠ 0 →
      ∀ j : Fin n, m ≤ (σ.symm j).val → x j = s₀ j
  | 0, x, hx, j, _ => by
    simp only [orderedPrefixChain, PMF.pure_apply] at hx
    split_ifs at hx with hxs
    · exact congrFun hxs j
    · exact absurd rfl hx
  | m + 1, x, hx, j, hj => by
    by_cases hmn : m < n
    · simp only [orderedPrefixChain, dite_eq_left hmn, PMF.bind_apply] at hx
      obtain ⟨y, hy⟩ := exists_ne_zero_of_ennreal_tsum_ne_zero hx
      have hy1 : orderedPrefixChain G σ s₀ a m y ≠ 0 := left_ne_zero_of_mul hy
      have hy2 : G.stepTransition (σ ⟨m, hmn⟩) y (a (σ ⟨m, hmn⟩)) x ≠ 0 :=
        right_ne_zero_of_mul hy
      have hjne : j ≠ σ ⟨m, hmn⟩ := by
        intro hjeq
        have : (σ.symm j).val = m := by simp [hjeq]
        omega
      rw [G.local_update (σ ⟨m, hmn⟩) y (a (σ ⟨m, hmn⟩)) x hy2 j hjne]
      exact orderedPrefixChain_support_fixed G σ s₀ a m y hy1 j (Nat.le_of_succ_le hj)
    · simp only [orderedPrefixChain, dite_eq_right hmn] at hx
      exact orderedPrefixChain_support_fixed G σ s₀ a m x hx j (Nat.le_of_succ_le hj)

private theorem orderedPrefixChain_apply_eq_prod
    (G : SequentialValueMarkovGame (Fin n) S A) (σ : Equiv.Perm (Fin n))
    (s₀ : ∀ j, S j) (a : ∀ j, A j) :
    ∀ (m : ℕ) (hm : m ≤ n) (s : ∀ j, S j),
      (∀ j : Fin n, m ≤ (σ.symm j).val → s j = s₀ j) →
      orderedPrefixChain G σ s₀ a m s =
        ∏ k : Fin m,
          let k' : Fin n := ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩
          let stPrev := fun j : Fin n ↦ if (σ.symm j).val < k.val then s j else s₀ j
          let stNext := fun j : Fin n ↦ if (σ.symm j).val < k.val + 1 then s j else s₀ j
          G.stepTransition (σ k') stPrev (a (σ k')) stNext
  | 0, _, s, hs => by
    simp only [orderedPrefixChain, PMF.pure_apply, Finset.univ_eq_empty, Finset.prod_empty]
    have heq : s = s₀ := funext fun j ↦ hs j (Nat.zero_le _)
    simp [heq]
  | m + 1, hm, s, hs => by
    have hmn : m < n := Nat.lt_of_succ_le hm
    simp only [orderedPrefixChain, dite_eq_left hmn, PMF.bind_apply]
    let k₀ : Fin n := ⟨m, hmn⟩
    let sPrev : ∀ j, S j := fun j ↦ if (σ.symm j).val < m then s j else s₀ j
    have hsPrev : ∀ j : Fin n, m ≤ (σ.symm j).val → sPrev j = s₀ j := by
      intro j hj
      simp [sPrev, Nat.not_lt.mpr hj]
    have htsum :
        (∑' x : ∀ j, S j,
          orderedPrefixChain G σ s₀ a m x * G.stepTransition (σ k₀) x (a (σ k₀)) s) =
        orderedPrefixChain G σ s₀ a m sPrev * G.stepTransition (σ k₀) sPrev (a (σ k₀)) s := by
      refine tsum_eq_single sPrev fun x hx ↦ ?_
      by_contra hmul
      apply hx
      have h1 : orderedPrefixChain G σ s₀ a m x ≠ 0 := left_ne_zero_of_mul hmul
      have h2 : G.stepTransition (σ k₀) x (a (σ k₀)) s ≠ 0 := right_ne_zero_of_mul hmul
      ext j
      by_cases hlt : (σ.symm j).val < m
      · have hjne : j ≠ σ k₀ := by
          intro hjeq
          have : (σ.symm j).val = m := by simp [hjeq, k₀]
          omega
        simp only [sPrev, ite_eq_left hlt]
        exact (G.local_update (σ k₀) x (a (σ k₀)) s h2 j hjne).symm
      · simp only [sPrev, ite_eq_right hlt]
        exact orderedPrefixChain_support_fixed G σ s₀ a m x h1 j (Nat.not_lt.mp hlt)
    rw [htsum, orderedPrefixChain_apply_eq_prod G σ s₀ a m (Nat.le_of_lt hmn) sPrev hsPrev,
      Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hk_le : k.val + 1 ≤ m := k.isLt
      have hprev_eq : (fun j : Fin n ↦ if (σ.symm j).val < k.val then sPrev j else s₀ j) =
          (fun j : Fin n ↦ if (σ.symm j).val < k.val then s j else s₀ j) := by
        ext j
        by_cases hjk : (σ.symm j).val < k.val
        · simp [sPrev, hjk, Nat.lt_trans hjk (Nat.lt_of_succ_le hk_le)]
        · simp [hjk]
      have hnext_eq : (fun j : Fin n ↦ if (σ.symm j).val < k.val + 1 then sPrev j else s₀ j) =
          (fun j : Fin n ↦ if (σ.symm j).val < k.val + 1 then s j else s₀ j) := by
        ext j
        by_cases hjk : (σ.symm j).val < k.val + 1
        · simp [sPrev, hjk, Nat.lt_of_lt_of_le hjk hk_le]
        · simp [hjk]
      simp only [Fin.val_castSucc, hprev_eq, hnext_eq]
    · have hlast_next : (fun j : Fin n ↦ if (σ.symm j).val < m + 1 then s j else s₀ j) = s := by
        ext j
        by_cases hjm : (σ.symm j).val < m + 1
        · simp [hjm]
        · simp [hjm, hs j (Nat.not_lt.mp hjm)]
      simp only [Fin.val_last, hlast_next, sPrev, k₀]

/-- When single-agent kernels $P^i$ update player $i$'s component locally along an ordering
$\sigma$, the full sequential chain probability equals the $n$-fold product of sub-step
transition probabilities along `intermediateState`. -/
theorem orderedStepChain_apply_eq_prod
    (G : SequentialValueMarkovGame (Fin n) S A) (σ : Equiv.Perm (Fin n))
    (s₀ s₁ : ∀ j, S j) (a : ∀ j, A j) :
    orderedStepChain G σ s₀ a s₁ =
      ∏ k : Fin n,
        G.stepTransition (σ k) (intermediateState σ s₀ s₁ k.castSucc) (a (σ k))
          (intermediateState σ s₀ s₁ k.succ) := by
  rw [orderedStepChain_def,
    orderedPrefixChain_apply_eq_prod G σ s₀ a n (le_refl n) s₁ (fun j hj ↦ by
      exfalso; exact Nat.not_lt.mpr hj (σ.symm j).isLt)]
  rfl

end SequentialValueMarkovGame

end Papers.arxiv_2508_15652
