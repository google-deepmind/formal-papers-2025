module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Weber, John Paul Strachan, Christian
   Ebenbauer, "A Poisson Jump-driven SDE Approach to Distributed Gradient Descent with Sparse
   Communication", arXiv:2511.06379 (v1), https://arxiv.org/abs/2511.06379v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Probability.StochasticDifferentialEquation.PoissonJump
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Graph-Theoretic Notation and Communication Channel Dynamics

This module formalizes the directed communication graph notation (via `Digraph` and
`PaperLib.Combinatorics.Digraph.Basic`) and the Poisson jump-driven stochastic differential
equation (SDE) channel models—together with the Ideal Sample-and-Hold and Leaky Integrator
channel realizations—from Weber, Strachan, and Ebenbauer (`arXiv:2511.06379v1`).

## Main declarations

- `Papers.arxiv_2511_06379.completeCommDigraph`, `mem_arcSet_completeCommDigraph_iff`,
  `inNeighborSet_completeCommDigraph`, `commEdgeFinset`, `inNeighborFinset`,
  `arcCount_completeCommDigraph`, and `inDegree_completeCommDigraph`: specialization of
  `Digraph V`, `Digraph.arcSet`, `Digraph.inNeighborSet`, `Digraph.inDegree`, and
  `Digraph.arcCount` to the complete loopless communication topology
  `(⊤ : Digraph V).loopless` with edges $\{(j, i) \mid j \ne i\}$.
- `Papers.arxiv_2511_06379.generalChannelPostJumpState`, `generalChannelFlowOn`,
  `generalChannelFlow`, `generalChannelOutput`, `euclideanChannelProcess`, and
  `euclideanChannelOutputProcess`: piecewise continuous ODE evolution via `timeDepODEFlow`
  interrupted by discrete jumps $z \mapsto z + g(x_j(t^-), z)$ at Poisson arrival instants of
  $N_{(j,i)}$, with channel output $y_{(j,i)} = h(z_{(j,i)})$.
- `Papers.arxiv_2511_06379.idealSampleAndHoldDrift`, `idealSampleAndHoldJump`,
  `idealSampleAndHoldOutput`, `timeDepODEFlow_idealSampleAndHoldDrift`,
  `add_idealSampleAndHoldJump`, and `idealSampleAndHoldPath`: zero-drift sample-and-hold channel
  holding the sender's sampled state $x_j(\tau_k)$ between jumps and resetting to $x_j(t)$ at
  every arrival.
- `Papers.arxiv_2511_06379.leakyIntegratorDrift`, `leakyIntegratorJump`,
  `leakyIntegratorOutput`, `timeDepODEFlow_leakyIntegratorDrift`, `add_leakyIntegratorJump`,
  and `leakyIntegratorPath`: linear-drift leaky integrator channel evolving as
  $\exp(a(t - \tau_k)) x_j(\tau_k)$ between jumps and resetting to $x_j(t)$ at every arrival.

## Source correspondence

`src/02-preliminaries.tex` and
`src/03-main-results.tex` (`arXiv:2511.06379v1`):
- Graph-theoretic notation (`src/02-preliminaries.tex`, lines 5–10): `Digraph.arcSet`,
  `Digraph.inNeighborSet`, `completeCommDigraph`, `commEdgeFinset`, `inNeighborFinset`,
  `arcCount_completeCommDigraph`, and `inDegree_completeCommDigraph`.
- General communication channel SDE:
  `generalChannelPostJumpState`, `generalChannelFlowOn`, `generalChannelFlow`,
  `generalChannelOutput`, `euclideanChannelProcess`, and `euclideanChannelOutputProcess`.
- Ideal sample-and-hold channel:
  `idealSampleAndHoldDrift`, `idealSampleAndHoldJump`, `idealSampleAndHoldOutput`,
  `timeDepODEFlow_idealSampleAndHoldDrift`, `add_idealSampleAndHoldJump`, and
  `idealSampleAndHoldPath`.
- Leaky integrator channel:
  `leakyIntegratorDrift`, `leakyIntegratorJump`, `leakyIntegratorOutput`,
  `timeDepODEFlow_leakyIntegratorDrift`, `add_leakyIntegratorJump`, and `leakyIntegratorPath`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset Function
open scoped ENNReal Nat NNReal Topology

namespace Papers.arxiv_2511_06379

/-! ### Graph-Theoretic Notation -/

section GraphNotation

/-- Complete loopless directed communication graph on vertex type `V`, with directed edges
$\mathcal{E} = \{(j, i) \mid j \ne i\}$, realized via `Digraph.loopless (⊤ : Digraph V)`. -/
def completeCommDigraph (V : Type*) : Digraph V :=
  (⊤ : Digraph V).loopless

/-- Definitional equation for `completeCommDigraph`. -/
theorem completeCommDigraph_def (V : Type*) :
    completeCommDigraph V = (⊤ : Digraph V).loopless := by
  unfold completeCommDigraph
  rfl

/-- Adjacency characterization for `completeCommDigraph V`: a directed link `(j, i)` exists if
and only if `j ≠ i`. -/
@[simp]
theorem completeCommDigraph_adj {V : Type*} (j i : V) :
    (completeCommDigraph V).Adj j i ↔ j ≠ i := by
  rw [completeCommDigraph_def, Digraph.loopless_adj, and_iff_right (Digraph.top_adj j i)]

/-- `completeCommDigraph V` is loopless. -/
theorem isLoopless_completeCommDigraph (V : Type*) :
    (completeCommDigraph V).IsLoopless := by
  rw [completeCommDigraph_def]
  exact Digraph.isLoopless_loopless ⊤

/-- Directed arc membership in `completeCommDigraph V` is equivalent to `e.1 ≠ e.2`. -/
theorem mem_arcSet_completeCommDigraph_iff {V : Type*} (e : V × V) :
    e ∈ (completeCommDigraph V).arcSet ↔ e.1 ≠ e.2 := by
  rw [Digraph.mem_arcSet_iff, completeCommDigraph_adj]

/-- In-neighbours $\mathcal{N}_i = \{j \in \mathcal{V} \mid (j, i) \in \mathcal{E}\}$ in
`completeCommDigraph V` are all nodes distinct from `i`. -/
@[simp]
theorem inNeighborSet_completeCommDigraph {V : Type*} (i : V) :
    (completeCommDigraph V).inNeighborSet i = {j | j ≠ i} := by
  ext j
  rw [Digraph.mem_inNeighborSet_iff, completeCommDigraph_adj]
  rfl

/-- Finite directed edge set $\mathcal{E}$ of a digraph `G` on a finite vertex type with
decidable adjacency. -/
def commEdgeFinset {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] :
    Finset (V × V) :=
  Finset.univ.filter fun e ↦ G.Adj e.1 e.2

/-- Membership characterization for `commEdgeFinset`. -/
@[simp]
theorem mem_commEdgeFinset_iff {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (e : V × V) :
    e ∈ commEdgeFinset G ↔ e ∈ G.arcSet := by
  simp [commEdgeFinset, Digraph.mem_arcSet_iff]

/-- Finite in-neighbour set $\mathcal{N}_i$ of node `i` in a finite digraph `G`. -/
def inNeighborFinset {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (i : V) :
    Finset V :=
  Finset.univ.filter fun j ↦ G.Adj j i

/-- Membership characterization for `inNeighborFinset`. -/
@[simp]
theorem mem_inNeighborFinset_iff {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (i j : V) :
    j ∈ inNeighborFinset G i ↔ j ∈ G.inNeighborSet i := by
  simp [inNeighborFinset, Digraph.mem_inNeighborSet_iff]

/-- Cardinality of `commEdgeFinset G` equals `G.arcCount`. -/
theorem card_commEdgeFinset {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] :
    (commEdgeFinset G).card = G.arcCount := by
  rw [Digraph.arcCount_eq_card_filter]
  rfl

/-- Cardinality of `inNeighborFinset G i` equals `G.inDegree i`. -/
theorem card_inNeighborFinset {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (i : V) :
    (inNeighborFinset G i).card = G.inDegree i := by
  rw [Digraph.inDegree_eq_card_filter]
  rfl

/-- On a finite vertex set of cardinality $n$, `completeCommDigraph V` has $n(n - 1)$ directed
edges. -/
theorem arcCount_completeCommDigraph {V : Type*} [Fintype V] :
    (completeCommDigraph V).arcCount = Fintype.card V * (Fintype.card V - 1) := by
  classical
  rw [← card_commEdgeFinset (completeCommDigraph V)]
  have heq : commEdgeFinset (completeCommDigraph V) = Finset.offDiag Finset.univ := by
    ext ⟨j, i⟩
    simp
  rw [heq, Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_one]

/-- On a finite vertex set of cardinality $n$, each node in `completeCommDigraph V` has
in-degree $n - 1$. -/
theorem inDegree_completeCommDigraph {V : Type*} [Fintype V] (i : V) :
    (completeCommDigraph V).inDegree i = Fintype.card V - 1 := by
  classical
  rw [← card_inNeighborFinset (completeCommDigraph V) i]
  have heq : inNeighborFinset (completeCommDigraph V) i = Finset.univ.erase i := by
    ext j
    simp [and_comm]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

end GraphNotation

/-! ### General Communication Channel SDE Dynamics -/

section GeneralChannel

private lemma jumpTimeSeq_eq_of_le_count {M : ℝ≥0 → ℕ} {t₀ t T : ℝ≥0}
    (ht₀t : t₀ ≤ t) (htT : t ≤ T) {j : ℕ} (hj : M t₀ + j ≤ M t) :
    jumpTimeSeq M t₀ T j = jumpTimeSeq M t₀ t j := by
  rw [jumpTimeSeq_def, jumpTimeSeq_def]
  have ht_mem_t : t ∈ {s ∈ Set.Icc t₀ t | M t₀ + j ≤ M s} ∪ {t} := Or.inr rfl
  have ht_mem_T : t ∈ {s ∈ Set.Icc t₀ T | M t₀ + j ≤ M s} ∪ {T} := Or.inl ⟨⟨ht₀t, htT⟩, hj⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨t, ht_mem_t⟩ ?_
    rintro s (⟨⟨hs0, hst⟩, hsM⟩ | rfl)
    · exact csInf_le ⟨0, fun _ _ ↦ bot_le⟩ (Or.inl ⟨⟨hs0, le_trans hst htT⟩, hsM⟩)
    · exact csInf_le ⟨0, fun _ _ ↦ bot_le⟩ ht_mem_T
  · refine le_csInf ⟨t, ht_mem_T⟩ ?_
    rintro s (⟨⟨hs0, _⟩, hsM⟩ | rfl)
    · by_cases hst : s ≤ t
      · exact csInf_le ⟨0, fun _ _ ↦ bot_le⟩ (Or.inl ⟨⟨hs0, hst⟩, hsM⟩)
      · exact le_trans (csInf_le ⟨0, fun _ _ ↦ bot_le⟩ ht_mem_t) (le_of_not_ge hst)
    · exact le_trans (csInf_le ⟨0, fun _ _ ↦ bot_le⟩ ht_mem_t) htT

/-- Recursive post-jump channel states $z_k$ at hitting times $\tau_k = \mathrm{jumpTimeSeq}\,M\,
t_0\,T\,k$ on $[t_0, T]$, flowing via `timeDepODEFlow (fun _ z ↦ f z)` between jumps and
applying $z^- \mapsto z^- + g(x_j^-(\tau_{k+1}), z^-)$ at each arrival. -/
def generalChannelPostJumpState {E_j E_ji : Type*} [NormedAddCommGroup E_ji]
    [NormedSpace ℝ E_ji] [CompleteSpace E_ji]
    (f : E_ji → E_ji) (g : E_j → E_ji → E_ji)
    (x_j_left : ℝ → E_j) (M : ℝ≥0 → ℕ) (t₀ T : ℝ≥0) (z₀ : E_ji) : ℕ → E_ji
  | 0 => z₀
  | k + 1 =>
    let zPrev := generalChannelPostJumpState f g x_j_left M t₀ T z₀ k
    let τPrev : ℝ := (jumpTimeSeq M t₀ T k : ℝ)
    let τNext : ℝ := (jumpTimeSeq M t₀ T (k + 1) : ℝ)
    let zMinus := timeDepODEFlow (fun _ z ↦ f z) τPrev zPrev τNext
    zMinus + g (x_j_left τNext) zMinus

/-- Base case of `generalChannelPostJumpState` at $k = 0$. -/
@[simp]
theorem generalChannelPostJumpState_zero {E_j E_ji : Type*} [NormedAddCommGroup E_ji]
    [NormedSpace ℝ E_ji] [CompleteSpace E_ji]
    (f : E_ji → E_ji) (g : E_j → E_ji → E_ji)
    (x_j_left : ℝ → E_j) (M : ℝ≥0 → ℕ) (t₀ T : ℝ≥0) (z₀ : E_ji) :
    generalChannelPostJumpState f g x_j_left M t₀ T z₀ 0 = z₀ := by
  unfold generalChannelPostJumpState; rfl

/-- Step recurrence of `generalChannelPostJumpState` from $k$ to $k + 1$. -/
theorem generalChannelPostJumpState_succ {E_j E_ji : Type*} [NormedAddCommGroup E_ji]
    [NormedSpace ℝ E_ji] [CompleteSpace E_ji]
    (f : E_ji → E_ji) (g : E_j → E_ji → E_ji)
    (x_j_left : ℝ → E_j) (M : ℝ≥0 → ℕ) (t₀ T : ℝ≥0) (z₀ : E_ji) (k : ℕ) :
    generalChannelPostJumpState f g x_j_left M t₀ T z₀ (k + 1) =
      let zPrev := generalChannelPostJumpState f g x_j_left M t₀ T z₀ k
      let τPrev : ℝ := (jumpTimeSeq M t₀ T k : ℝ)
      let τNext : ℝ := (jumpTimeSeq M t₀ T (k + 1) : ℝ)
      let zMinus := timeDepODEFlow (fun _ z ↦ f z) τPrev zPrev τNext
      zMinus + g (x_j_left τNext) zMinus := by
  conv_lhs => unfold generalChannelPostJumpState

private lemma generalChannelPostJumpState_congr_horizon {E_j E_ji : Type*} [NormedAddCommGroup E_ji]
    [NormedSpace ℝ E_ji] [CompleteSpace E_ji]
    (f : E_ji → E_ji) (g : E_j → E_ji → E_ji)
    (x_j_left : ℝ → E_j) {M : ℝ≥0 → ℕ} {t₀ t T : ℝ≥0}
    (ht₀t : t₀ ≤ t) (htT : t ≤ T) :
    ∀ {k : ℕ} (z₀ : E_ji), M t₀ + k ≤ M t →
      generalChannelPostJumpState f g x_j_left M t₀ T z₀ k =
        generalChannelPostJumpState f g x_j_left M t₀ t z₀ k
  | 0, _, _ => rfl
  | k + 1, z₀, hk => by
    have hk' : M t₀ + k ≤ M t := by omega
    rw [generalChannelPostJumpState_succ, generalChannelPostJumpState_succ]
    dsimp only
    rw [generalChannelPostJumpState_congr_horizon f g x_j_left ht₀t htT z₀ hk',
      jumpTimeSeq_eq_of_le_count ht₀t htT hk',
      jumpTimeSeq_eq_of_le_count ht₀t htT hk]

/-- Fixed-horizon sample-path solution $z_{(j,i)}(t)$ on $[t_0, T]$ to the general channel SDE
$\mathrm{d}z_{(j,i)} = f(z_{(j,i)})\,\mathrm{d}t + g(x_j(t^-), z_{(j,i)}(t^-))\,\mathrm{d}N_{(j,i)}$
starting from $z_{(j,i)}(t_0) = z_0$. -/
def generalChannelFlowOn {E_j E_ji : Type*} [NormedAddCommGroup E_ji]
    [NormedSpace ℝ E_ji] [CompleteSpace E_ji]
    (f : E_ji → E_ji) (g : E_j → E_ji → E_ji)
    (x_j_left : ℝ → E_j) (M : ℝ≥0 → ℕ) (t₀ T : ℝ≥0) (z₀ : E_ji) (t : ℝ≥0) : E_ji :=
  let k := M t - M t₀
  let zk := generalChannelPostJumpState f g x_j_left M t₀ T z₀ k
  let τk : ℝ := (jumpTimeSeq M t₀ T k : ℝ)
  timeDepODEFlow (fun _ z ↦ f z) τk zk (t : ℝ)

/-- At $t = t_0 \le T$, `generalChannelFlowOn` equals $z_0$. -/
@[simp]
theorem generalChannelFlowOn_self {E_j E_ji : Type*} [NormedAddCommGroup E_ji]
    [NormedSpace ℝ E_ji] [CompleteSpace E_ji]
    (f : E_ji → E_ji) (g : E_j → E_ji → E_ji)
    (x_j_left : ℝ → E_j) (M : ℝ≥0 → ℕ) {t₀ T : ℝ≥0} (ht : t₀ ≤ T) (z₀ : E_ji) :
    generalChannelFlowOn f g x_j_left M t₀ T z₀ t₀ = z₀ := by
  dsimp only [generalChannelFlowOn]
  simp [jumpTimeSeq_zero M ht]

/-- Sample-path solution $z_{(j,i)}(t)$ ($t \ge t_0$) to the general communication channel SDE
$\mathrm{d}z_{(j,i)} = f(z_{(j,i)})\,\mathrm{d}t + g(x_j(t^-), z_{(j,i)}(t^-))\,\mathrm{d}N_{(j,i)}$
driven by counting path `M` from initial state $z_0$ at $t_0$. -/
def generalChannelFlow {E_j E_ji : Type*} [NormedAddCommGroup E_ji]
    [NormedSpace ℝ E_ji] [CompleteSpace E_ji]
    (f : E_ji → E_ji) (g : E_j → E_ji → E_ji)
    (x_j_left : ℝ → E_j) (M : ℝ≥0 → ℕ) (t₀ : ℝ≥0) (z₀ : E_ji) (t : ℝ≥0) : E_ji :=
  generalChannelFlowOn f g x_j_left M t₀ t z₀ t

/-- At the initial time $t = t_0$, `generalChannelFlow` equals $z_0$. -/
@[simp]
theorem generalChannelFlow_self {E_j E_ji : Type*} [NormedAddCommGroup E_ji]
    [NormedSpace ℝ E_ji] [CompleteSpace E_ji]
    (f : E_ji → E_ji) (g : E_j → E_ji → E_ji)
    (x_j_left : ℝ → E_j) (M : ℝ≥0 → ℕ) (t₀ : ℝ≥0) (z₀ : E_ji) :
    generalChannelFlow f g x_j_left M t₀ z₀ t₀ = z₀ :=
  generalChannelFlowOn_self f g x_j_left M le_rfl z₀

/-- Horizon independence of `generalChannelFlowOn` for nondecreasing `M` and $t_0 \le t \le T$. -/
theorem generalChannelFlowOn_eq_generalChannelFlow {E_j E_ji : Type*} [NormedAddCommGroup E_ji]
    [NormedSpace ℝ E_ji] [CompleteSpace E_ji]
    (f : E_ji → E_ji) (g : E_j → E_ji → E_ji)
    (x_j_left : ℝ → E_j) {M : ℝ≥0 → ℕ} (hmono : Monotone M) {t₀ t T : ℝ≥0}
    (ht₀t : t₀ ≤ t) (htT : t ≤ T) (z₀ : E_ji) :
    generalChannelFlowOn f g x_j_left M t₀ T z₀ t =
      generalChannelFlow f g x_j_left M t₀ z₀ t := by
  have hk : M t₀ + (M t - M t₀) ≤ M t := by have hm := hmono ht₀t; omega
  dsimp only [generalChannelFlow, generalChannelFlowOn]
  rw [generalChannelPostJumpState_congr_horizon f g x_j_left ht₀t htT z₀ hk,
    jumpTimeSeq_eq_of_le_count ht₀t htT hk]

/-- At a simple jump time $\tau_k$ with $M(\tau_k) = M(t_0) + k$, `generalChannelFlowOn` equals
the post-jump state $z_k$. -/
theorem generalChannelFlowOn_at_jumpTime {E_j E_ji : Type*} [NormedAddCommGroup E_ji]
    [NormedSpace ℝ E_ji] [CompleteSpace E_ji]
    (f : E_ji → E_ji) (g : E_j → E_ji → E_ji)
    (x_j_left : ℝ → E_j) (M : ℝ≥0 → ℕ) (t₀ T : ℝ≥0) (z₀ : E_ji) {k : ℕ}
    (hjump : M (jumpTimeSeq M t₀ T k) = M t₀ + k) :
    generalChannelFlowOn f g x_j_left M t₀ T z₀ (jumpTimeSeq M t₀ T k) =
      generalChannelPostJumpState f g x_j_left M t₀ T z₀ k := by
  dsimp only [generalChannelFlowOn]
  have hk : M (jumpTimeSeq M t₀ T k) - M t₀ = k := by omega
  simp [hk]

/-- On an inter-jump interval where $M(t) = M(t_0) + k$, `generalChannelFlowOn` evolves from
$(\tau_k, z_k)$ via `timeDepODEFlow (fun _ z ↦ f z)`. -/
theorem generalChannelFlowOn_of_count_eq {E_j E_ji : Type*} [NormedAddCommGroup E_ji]
    [NormedSpace ℝ E_ji] [CompleteSpace E_ji]
    (f : E_ji → E_ji) (g : E_j → E_ji → E_ji)
    (x_j_left : ℝ → E_j) (M : ℝ≥0 → ℕ) (t₀ T : ℝ≥0) (z₀ : E_ji) {t : ℝ≥0} {k : ℕ}
    (hcount : M t = M t₀ + k) :
    generalChannelFlowOn f g x_j_left M t₀ T z₀ t =
      timeDepODEFlow (fun _ z ↦ f z) (jumpTimeSeq M t₀ T k : ℝ)
        (generalChannelPostJumpState f g x_j_left M t₀ T z₀ k) (t : ℝ) := by
  dsimp only [generalChannelFlowOn]
  have hk : M t - M t₀ = k := by omega
  rw [hk]

/-- On $[t_0, T]$, for $0 \le k \le M(T) - M(t_0)$ with $M(\tau_k) = M(t_0) + k$ and $t \in
[\tau_k, T]$ strictly preceding $\tau_{k+1}$ when $k < M(T) - M(t_0)$, `generalChannelFlow`
follows `timeDepODEFlow (fun _ z ↦ f z)` from $(\tau_k, z_k)$. -/
theorem generalChannelFlow_inter_jump {E_j E_ji : Type*} [NormedAddCommGroup E_ji]
    [NormedSpace ℝ E_ji] [CompleteSpace E_ji]
    (f : E_ji → E_ji) (g : E_j → E_ji → E_ji)
    (x_j_left : ℝ → E_j) {M : ℝ≥0 → ℕ} (hmono : Monotone M) {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T)
    (z₀ : E_ji) {k : ℕ} (hk_le : k ≤ M T - M t₀)
    (hjump : M (jumpTimeSeq M t₀ T k) = M t₀ + k) {t : ℝ≥0}
    (ht_ge : jumpTimeSeq M t₀ T k ≤ t) (ht_le : t ≤ T)
    (ht_lt : k < M T - M t₀ → t < jumpTimeSeq M t₀ T (k + 1)) :
    generalChannelFlow f g x_j_left M t₀ z₀ t =
      timeDepODEFlow (fun _ z ↦ f z) (jumpTimeSeq M t₀ T k : ℝ)
        (generalChannelPostJumpState f g x_j_left M t₀ T z₀ k) (t : ℝ) := by
  have ht₀t : t₀ ≤ t := le_trans (jumpTimeSeq_mem_Icc M ht₀T k).1 ht_ge
  have hcount_ge : M t₀ + k ≤ M t := hjump ▸ hmono ht_ge
  have hcount_le : M t ≤ M t₀ + k := by
    by_cases hlt_k : k < M T - M t₀
    · exact apply_le_of_lt_jumpTimeSeq ht₀t (ht_lt hlt_k)
    · have hk_eq : k = M T - M t₀ := Nat.le_antisymm hk_le (Nat.not_lt.mp hlt_k)
      have hMT : M t ≤ M T := hmono ht_le
      have h0T : M t₀ ≤ M T := hmono ht₀T
      omega
  rw [← generalChannelFlowOn_eq_generalChannelFlow f g x_j_left hmono ht₀t ht_le z₀,
    generalChannelFlowOn_of_count_eq f g x_j_left M t₀ T z₀ (Nat.le_antisymm hcount_le hcount_ge)]

/-- Channel output map $y_{(j,i)} = h(z_{(j,i)})$ available to the receiving agent $\nu_i$. -/
def generalChannelOutput {E_ji Y_ji : Type*} (h : E_ji → Y_ji) (z : E_ji) : Y_ji :=
  h z

/-- Evaluation of `generalChannelOutput`. -/
@[simp]
theorem generalChannelOutput_apply {E_ji Y_ji : Type*} (h : E_ji → Y_ji) (z : E_ji) :
    generalChannelOutput h z = h z := by
  unfold generalChannelOutput; rfl

/-- Stochastic channel state process $z_{(j,i)}(t, \omega) \in \mathbb{R}^{d_{(j,i)}}$ on
`EuclideanSpace` driven by an $\{\mathcal{F}_t\}$-Poisson process $N_{(j,i)}$ of rate
$\lambda_{(j,i)}$ and sender trajectory $x_j(t^-, \omega) \in \mathbb{R}^{d_j}$. -/
def euclideanChannelProcess {Ω : Type*} {d_j d_ji : ℕ}
    (f : EuclideanSpace ℝ (Fin d_ji) → EuclideanSpace ℝ (Fin d_ji))
    (g : EuclideanSpace ℝ (Fin d_j) → EuclideanSpace ℝ (Fin d_ji) → EuclideanSpace ℝ (Fin d_ji))
    (x_j_left : ℝ → Ω → EuclideanSpace ℝ (Fin d_j))
    (N_ji : ℝ≥0 → Ω → ℕ) (t₀ : ℝ≥0)
    (z₀ : Ω → EuclideanSpace ℝ (Fin d_ji)) (t : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin d_ji) :=
  generalChannelFlow f g (fun s ↦ x_j_left s ω) (fun s ↦ N_ji s ω) t₀ (z₀ ω) t

/-- Stochastic channel output process $y_{(j,i)}(t, \omega) = h(z_{(j,i)}(t, \omega))$ on
`EuclideanSpace`. -/
def euclideanChannelOutputProcess {Ω : Type*} {d_ji m_ji : ℕ}
    (h : EuclideanSpace ℝ (Fin d_ji) → EuclideanSpace ℝ (Fin m_ji))
    (z_ji : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d_ji)) (t : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin m_ji) :=
  generalChannelOutput h (z_ji t ω)

/-- Almost every sample path of an $\{\mathcal{F}_t\}$-Poisson counting process $N_{(j,i)}$ of
rate $\lambda_{(j,i)}$ is monotone nondecreasing and right-continuous. -/
theorem ae_monotone_rightContinuous_of_isFilteredPoissonProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {N_ji : ℝ≥0 → Ω → ℕ} {lam_ji : ℝ≥0}
    (hN : IsFilteredPoissonProcess ℱ P N_ji lam_ji) :
    ∀ᵐ ω ∂P, Monotone (fun t ↦ N_ji t ω) ∧ IsRightContinuous (fun t ↦ N_ji t ω) :=
  hN.mono_ae.and hN.rightContinuous_ae

end GeneralChannel

/-! ### Example 1: Ideal Sample-and-Hold Channel -/

section IdealSampleAndHold

/-- Zero continuous inter-jump drift $f(z) = 0$ for the ideal sample-and-hold channel. -/
def idealSampleAndHoldDrift {E : Type*} [Zero E] : ℝ → E → E :=
  fun _ _ ↦ 0

/-- Evaluation of `idealSampleAndHoldDrift`. -/
@[simp]
theorem idealSampleAndHoldDrift_apply {E : Type*} [Zero E] (t : ℝ) (z : E) :
    idealSampleAndHoldDrift t z = 0 := by
  unfold idealSampleAndHoldDrift; rfl

/-- Jump update map $g(x_j(t^-), z) = x_j(t^-) - z$ for the ideal sample-and-hold channel. -/
def idealSampleAndHoldJump {E : Type*} [Sub E] (x_j : ℝ → E) (t : ℝ) (z : E) : E :=
  x_j t - z

/-- Evaluation of `idealSampleAndHoldJump`. -/
@[simp]
theorem idealSampleAndHoldJump_apply {E : Type*} [Sub E] (x_j : ℝ → E) (t : ℝ) (z : E) :
    idealSampleAndHoldJump x_j t z = x_j t - z := by
  unfold idealSampleAndHoldJump; rfl

/-- Identity output map $h(z) = z$ for the ideal sample-and-hold channel. -/
def idealSampleAndHoldOutput {E : Type*} : E → E :=
  id

/-- Evaluation of `idealSampleAndHoldOutput`. -/
@[simp]
theorem idealSampleAndHoldOutput_apply {E : Type*} (z : E) :
    idealSampleAndHoldOutput z = z := by
  unfold idealSampleAndHoldOutput; rfl

/-- Joint continuity of `idealSampleAndHoldDrift`. -/
theorem continuous_idealSampleAndHoldDrift {E : Type*} [Zero E] [TopologicalSpace E] :
    Continuous (Function.uncurry (idealSampleAndHoldDrift (E := E))) :=
  continuous_const

/-- Global spatial Lipschitz bound ($L = 0$) for `idealSampleAndHoldDrift`. -/
theorem lipschitz_idealSampleAndHoldDrift {E : Type*} [NormedAddCommGroup E]
    (t : ℝ) (x y : E) :
    ‖idealSampleAndHoldDrift t x - idealSampleAndHoldDrift t y‖ ≤ (0 : ℝ≥0) * ‖x - y‖ := by
  simp

/-- Uniform baseline drift bound ($B = 0$) for `idealSampleAndHoldDrift`. -/
theorem zero_bound_idealSampleAndHoldDrift {E : Type*} [NormedAddCommGroup E] (t : ℝ) :
    ‖idealSampleAndHoldDrift t (0 : E)‖ ≤ (0 : ℝ≥0) := by
  simp

/-- Between communication events, `timeDepODEFlow idealSampleAndHoldDrift` holds the initial
state $z_0$ constantly: $\Phi(t_0, t, z_0) = z_0$. -/
theorem timeDepODEFlow_idealSampleAndHoldDrift {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (t₀ : ℝ) (z₀ : E) (t : ℝ) :
    timeDepODEFlow idealSampleAndHoldDrift t₀ z₀ t = z₀ := by
  have heq : (fun _ : ℝ ↦ z₀) = timeDepODEFlow idealSampleAndHoldDrift t₀ z₀ :=
    timeDepODEFlow_unique continuous_idealSampleAndHoldDrift
      lipschitz_idealSampleAndHoldDrift (zero_bound_idealSampleAndHoldDrift (E := E))
      rfl (fun s ↦ hasDerivAt_const s z₀)
  exact congrFun heq.symm t

/-- At any jump instant $t$, the ideal sample-and-hold jump resets $z^-$ to $x_j(t)$:
$z^- + (x_j(t) - z^-) = x_j(t)$. -/
theorem add_idealSampleAndHoldJump {E : Type*} [AddCommGroup E] (x_j : ℝ → E) (t : ℝ) (z : E) :
    z + idealSampleAndHoldJump x_j t z = x_j t :=
  add_sub_cancel z (x_j t)

/-- Complete pathwise sample-path trajectory of the ideal sample-and-hold channel driven by
counting path `M` from initial state $z_0$ at $t_0$. -/
def idealSampleAndHoldPath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (x_j : ℝ → E) (M : ℝ≥0 → ℕ) (t₀ : ℝ≥0) (z₀ : E) (t : ℝ≥0) : E :=
  generalChannelFlow (fun _ ↦ (0 : E)) (fun x z ↦ x - z) x_j M t₀ z₀ t

/-- At the initial time $t = t_0$, `idealSampleAndHoldPath` equals $z_0$. -/
@[simp]
theorem idealSampleAndHoldPath_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (x_j : ℝ → E) (M : ℝ≥0 → ℕ) (t₀ : ℝ≥0) (z₀ : E) :
    idealSampleAndHoldPath x_j M t₀ z₀ t₀ = z₀ :=
  generalChannelFlow_self _ _ x_j M t₀ z₀

/-- For $k \ge 1$, the $k$-th post-jump state of the ideal sample-and-hold channel equals
$x_j(\tau_k)$. -/
theorem idealSampleAndHoldPostJumpState_succ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (x_j : ℝ → E) (M : ℝ≥0 → ℕ) (t₀ T : ℝ≥0)
    (z₀ : E) (k : ℕ) :
    generalChannelPostJumpState (fun _ ↦ (0 : E)) (fun x z ↦ x - z) x_j M t₀ T z₀ (k + 1) =
      x_j (jumpTimeSeq M t₀ T (k + 1) : ℝ) := by
  rw [generalChannelPostJumpState_succ]
  dsimp only
  exact add_sub_cancel _ _

/-- Closed-form sample-path formula for `idealSampleAndHoldPath`: it equals $z_0$ while
$M(t) \le M(t_0)$ and holds $x_j(\tau_{M(t) - M(t_0)})$ after at least one jump. -/
theorem idealSampleAndHoldPath_eq_ite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (x_j : ℝ → E) (M : ℝ≥0 → ℕ) (t₀ : ℝ≥0) (z₀ : E) (t : ℝ≥0) :
    idealSampleAndHoldPath x_j M t₀ z₀ t =
      if M t ≤ M t₀ then z₀ else x_j (jumpTimeSeq M t₀ t (M t - M t₀) : ℝ) := by
  dsimp only [idealSampleAndHoldPath, generalChannelFlow, generalChannelFlowOn]
  change timeDepODEFlow idealSampleAndHoldDrift _ _ _ = _
  rw [timeDepODEFlow_idealSampleAndHoldDrift]
  split_ifs with h0
  · rw [Nat.sub_eq_zero_of_le h0, generalChannelPostJumpState_zero]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_iff_lt.mpr (Nat.not_le.mp h0))
    rw [hk]
    exact idealSampleAndHoldPostJumpState_succ x_j M t₀ t z₀ k

/-- Before the first communication event $t \in [t_0, \tau_1)$, `idealSampleAndHoldPath` holds
the initial channel state $z_0$ constantly. -/
theorem idealSampleAndHoldPath_before_first_jump {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (x_j : ℝ → E)
    {t₀ T : ℝ≥0} (z₀ : E) (M : ℝ≥0 → ℕ) {t : ℝ≥0}
    (ht : t ∈ Set.Ico t₀ (jumpTimeSeq M t₀ T 1)) :
    idealSampleAndHoldPath x_j M t₀ z₀ t = z₀ := by
  have hle : M t ≤ M t₀ := by simpa using apply_le_of_lt_jumpTimeSeq ht.1 ht.2
  rw [idealSampleAndHoldPath_eq_ite, ite_eq_left_iff]
  exact fun hnot ↦ absurd hle hnot

/-- At the $k$-th jump instant $\tau_k$ ($k \ge 1$) with $M(\tau_k) = M(t_0) + k$,
`idealSampleAndHoldPath` resets to $x_j(\tau_k)$. -/
theorem idealSampleAndHoldPath_at_jumpTime {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (x_j : ℝ → E) {M : ℝ≥0 → ℕ} (hmono : Monotone M)
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) (z₀ : E) {k : ℕ} (hk_pos : 1 ≤ k)
    (hjump : M (jumpTimeSeq M t₀ T k) = M t₀ + k) :
    idealSampleAndHoldPath x_j M t₀ z₀ (jumpTimeSeq M t₀ T k) =
      x_j (jumpTimeSeq M t₀ T k : ℝ) := by
  have hmem := jumpTimeSeq_mem_Icc M ht₀T k
  dsimp only [idealSampleAndHoldPath]
  rw [← generalChannelFlowOn_eq_generalChannelFlow _ _ x_j hmono hmem.1 hmem.2 z₀,
    generalChannelFlowOn_at_jumpTime _ _ x_j M t₀ T z₀ hjump]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos)
  exact idealSampleAndHoldPostJumpState_succ x_j M t₀ T z₀ m

/-- On the $k$-th inter-jump interval ($1 \le k \le M(T) - M(t_0)$), `idealSampleAndHoldPath`
holds the sampled sender state $x_j(\tau_k)$ constantly. -/
theorem idealSampleAndHoldPath_inter_jump {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (x_j : ℝ → E) {M : ℝ≥0 → ℕ} (hmono : Monotone M)
    {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) (z₀ : E) {k : ℕ}
    (hk_pos : 1 ≤ k) (hk_le : k ≤ M T - M t₀)
    (hjump : M (jumpTimeSeq M t₀ T k) = M t₀ + k) {t : ℝ≥0}
    (ht_ge : jumpTimeSeq M t₀ T k ≤ t) (ht_le : t ≤ T)
    (ht_lt : k < M T - M t₀ → t < jumpTimeSeq M t₀ T (k + 1)) :
    idealSampleAndHoldPath x_j M t₀ z₀ t = x_j (jumpTimeSeq M t₀ T k : ℝ) := by
  dsimp only [idealSampleAndHoldPath]
  rw [generalChannelFlow_inter_jump _ _ x_j hmono ht₀T z₀ hk_le hjump ht_ge ht_le ht_lt]
  change timeDepODEFlow idealSampleAndHoldDrift _ _ _ = _
  rw [timeDepODEFlow_idealSampleAndHoldDrift]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos)
  exact idealSampleAndHoldPostJumpState_succ x_j M t₀ T z₀ m

end IdealSampleAndHold

/-! ### Example 2: Leaky Integrator Channel -/

section LeakyIntegrator

/-- Linear inter-jump drift $f(z) = a z$ ($a \in \mathbb{R}$) for the leaky integrator channel,
modeling passive discharge ($a < 0$, e.g. $a = -1/(RC)$) or error amplification ($a > 0$). -/
def leakyIntegratorDrift {E : Type*} [SMul ℝ E] (a : ℝ) : ℝ → E → E :=
  fun _ z ↦ a • z

/-- Evaluation of `leakyIntegratorDrift`. -/
@[simp]
theorem leakyIntegratorDrift_apply {E : Type*} [SMul ℝ E] (a t : ℝ) (z : E) :
    leakyIntegratorDrift a t z = a • z := by
  unfold leakyIntegratorDrift; rfl

/-- Jump update map $g(x_j(t^-), z) = x_j(t^-) - z$ for the leaky integrator channel. -/
def leakyIntegratorJump {E : Type*} [Sub E] (x_j : ℝ → E) (t : ℝ) (z : E) : E :=
  x_j t - z

/-- Evaluation of `leakyIntegratorJump`. -/
@[simp]
theorem leakyIntegratorJump_apply {E : Type*} [Sub E] (x_j : ℝ → E) (t : ℝ) (z : E) :
    leakyIntegratorJump x_j t z = x_j t - z := by
  unfold leakyIntegratorJump; rfl

/-- Identity output map $h(z) = z$ for the leaky integrator channel. -/
def leakyIntegratorOutput {E : Type*} : E → E :=
  id

/-- Evaluation of `leakyIntegratorOutput`. -/
@[simp]
theorem leakyIntegratorOutput_apply {E : Type*} (z : E) :
    leakyIntegratorOutput z = z := by
  unfold leakyIntegratorOutput; rfl

/-- Joint continuity of `leakyIntegratorDrift a`. -/
theorem continuous_leakyIntegratorDrift {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] (a : ℝ) :
    Continuous (Function.uncurry (leakyIntegratorDrift (E := E) a)) :=
  continuous_const.smul continuous_snd

/-- Global spatial Lipschitz bound ($L = |a|$) for `leakyIntegratorDrift a`. -/
theorem lipschitz_leakyIntegratorDrift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a t : ℝ) (x y : E) :
    ‖leakyIntegratorDrift a t x - leakyIntegratorDrift a t y‖ ≤
      Real.toNNReal |a| * ‖x - y‖ := by
  rw [leakyIntegratorDrift_apply, leakyIntegratorDrift_apply, ← smul_sub, norm_smul,
    Real.norm_eq_abs, Real.coe_toNNReal _ (abs_nonneg a)]

/-- Uniform baseline drift bound ($B = 0$) for `leakyIntegratorDrift a`. -/
theorem zero_bound_leakyIntegratorDrift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a t : ℝ) :
    ‖leakyIntegratorDrift a t (0 : E)‖ ≤ (0 : ℝ≥0) := by
  simp

/-- Time derivative of the exponential trajectory $t \mapsto \exp(a(t - t_0)) z_0$. -/
theorem hasDerivAt_exp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a t₀ : ℝ) (z₀ : E) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (a * (s - t₀)) • z₀)
      (leakyIntegratorDrift a t (Real.exp (a * (t - t₀)) • z₀)) t := by
  have hd := (((hasDerivAt_id t).sub_const t₀).const_mul a).exp.smul_const z₀
  simpa [leakyIntegratorDrift_apply, mul_comm, mul_smul] using hd

/-- Closed-form inter-jump evolution of the leaky integrator channel:
`timeDepODEFlow (leakyIntegratorDrift a) t₀ z₀ t = Real.exp (a * (t - t₀)) • z₀`. -/
theorem timeDepODEFlow_leakyIntegratorDrift {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (a t₀ : ℝ) (z₀ : E) (t : ℝ) :
    timeDepODEFlow (leakyIntegratorDrift a) t₀ z₀ t = Real.exp (a * (t - t₀)) • z₀ := by
  have hinit : Real.exp (a * (t₀ - t₀)) • z₀ = z₀ := by simp
  have heq : (fun s : ℝ ↦ Real.exp (a * (s - t₀)) • z₀) =
      timeDepODEFlow (leakyIntegratorDrift a) t₀ z₀ :=
    timeDepODEFlow_unique (continuous_leakyIntegratorDrift a)
      (lipschitz_leakyIntegratorDrift a) (zero_bound_leakyIntegratorDrift (E := E) a)
      hinit (hasDerivAt_exp_smul a t₀ z₀)
  exact congrFun heq.symm t

/-- At any jump instant $t$, the leaky integrator jump resets $z^-$ to $x_j(t)$:
$z^- + (x_j(t) - z^-) = x_j(t)$. -/
theorem add_leakyIntegratorJump {E : Type*} [AddCommGroup E] (x_j : ℝ → E) (t : ℝ) (z : E) :
    z + leakyIntegratorJump x_j t z = x_j t :=
  add_sub_cancel z (x_j t)

/-- Complete pathwise sample-path trajectory of the leaky integrator channel with rate $a \in
\mathbb{R}$ driven by counting path `M` from initial state $z_0$ at $t_0$. -/
def leakyIntegratorPath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a : ℝ) (x_j : ℝ → E) (M : ℝ≥0 → ℕ) (t₀ : ℝ≥0) (z₀ : E) (t : ℝ≥0) : E :=
  generalChannelFlow (fun z ↦ a • z) (fun x z ↦ x - z) x_j M t₀ z₀ t

/-- At the initial time $t = t_0$, `leakyIntegratorPath` equals $z_0$. -/
@[simp]
theorem leakyIntegratorPath_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a : ℝ) (x_j : ℝ → E) (M : ℝ≥0 → ℕ) (t₀ : ℝ≥0) (z₀ : E) :
    leakyIntegratorPath a x_j M t₀ z₀ t₀ = z₀ :=
  generalChannelFlow_self _ _ x_j M t₀ z₀

/-- For $k \ge 1$, the $k$-th post-jump state of the leaky integrator channel equals
$x_j(\tau_k)$. -/
theorem leakyIntegratorPostJumpState_succ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (a : ℝ) (x_j : ℝ → E) (M : ℝ≥0 → ℕ) (t₀ T : ℝ≥0)
    (z₀ : E) (k : ℕ) :
    generalChannelPostJumpState (fun z ↦ a • z) (fun x z ↦ x - z) x_j M t₀ T z₀ (k + 1) =
      x_j (jumpTimeSeq M t₀ T (k + 1) : ℝ) := by
  rw [generalChannelPostJumpState_succ]
  dsimp only
  exact add_sub_cancel _ _

/-- Closed-form sample-path formula for `leakyIntegratorPath` at $t \ge t_0$: while
$M(t) \le M(t_0)$ it evolves as $\exp(a(t - t_0)) z_0$, and after $k = M(t) - M(t_0) \ge 1$ jumps
it evolves as $\exp(a(t - \tau_k)) x_j(\tau_k)$. -/
theorem leakyIntegratorPath_eq_ite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a : ℝ) (x_j : ℝ → E) (M : ℝ≥0 → ℕ) {t₀ : ℝ≥0} (z₀ : E) {t : ℝ≥0}
    (ht₀t : t₀ ≤ t) :
    leakyIntegratorPath a x_j M t₀ z₀ t =
      if M t ≤ M t₀ then
        Real.exp (a * ((t : ℝ) - (t₀ : ℝ))) • z₀
      else
        let k := M t - M t₀
        Real.exp (a * ((t : ℝ) - (jumpTimeSeq M t₀ t k : ℝ))) •
          x_j (jumpTimeSeq M t₀ t k : ℝ) := by
  dsimp only [leakyIntegratorPath, generalChannelFlow, generalChannelFlowOn]
  change timeDepODEFlow (leakyIntegratorDrift a) _ _ _ = _
  rw [timeDepODEFlow_leakyIntegratorDrift]
  split_ifs with h0
  · rw [Nat.sub_eq_zero_of_le h0, generalChannelPostJumpState_zero, jumpTimeSeq_zero M ht₀t]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_iff_lt.mpr (Nat.not_le.mp h0))
    rw [hm, leakyIntegratorPostJumpState_succ]

/-- Before the first communication event $t \in [t_0, \tau_1)$, `leakyIntegratorPath` follows
the exponential flow $\exp(a(t - t_0)) z_0$. -/
theorem leakyIntegratorPath_before_first_jump {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (a : ℝ) (x_j : ℝ → E)
    {t₀ T : ℝ≥0} (z₀ : E) (M : ℝ≥0 → ℕ) {t : ℝ≥0}
    (ht : t ∈ Set.Ico t₀ (jumpTimeSeq M t₀ T 1)) :
    leakyIntegratorPath a x_j M t₀ z₀ t = Real.exp (a * ((t : ℝ) - (t₀ : ℝ))) • z₀ := by
  have hle : M t ≤ M t₀ := by simpa using apply_le_of_lt_jumpTimeSeq ht.1 ht.2
  rw [leakyIntegratorPath_eq_ite a x_j M z₀ ht.1, ite_eq_left_iff]
  exact fun hnot ↦ absurd hle hnot

/-- At the $k$-th jump instant $\tau_k$ ($k \ge 1$) with $M(\tau_k) = M(t_0) + k$,
`leakyIntegratorPath` resets to $x_j(\tau_k)$. -/
theorem leakyIntegratorPath_at_jumpTime {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (a : ℝ) (x_j : ℝ → E) {M : ℝ≥0 → ℕ}
    (hmono : Monotone M) {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) (z₀ : E) {k : ℕ} (hk_pos : 1 ≤ k)
    (hjump : M (jumpTimeSeq M t₀ T k) = M t₀ + k) :
    leakyIntegratorPath a x_j M t₀ z₀ (jumpTimeSeq M t₀ T k) =
      x_j (jumpTimeSeq M t₀ T k : ℝ) := by
  have hmem := jumpTimeSeq_mem_Icc M ht₀T k
  dsimp only [leakyIntegratorPath]
  rw [← generalChannelFlowOn_eq_generalChannelFlow _ _ x_j hmono hmem.1 hmem.2 z₀,
    generalChannelFlowOn_at_jumpTime _ _ x_j M t₀ T z₀ hjump]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos)
  exact leakyIntegratorPostJumpState_succ a x_j M t₀ T z₀ m

/-- On the $k$-th inter-jump interval ($1 \le k \le M(T) - M(t_0)$), `leakyIntegratorPath`
exhibits piecewise exponential evolution $\exp(a(t - \tau_k)) x_j(\tau_k)$. -/
theorem leakyIntegratorPath_inter_jump {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (a : ℝ) (x_j : ℝ → E) {M : ℝ≥0 → ℕ}
    (hmono : Monotone M) {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) (z₀ : E) {k : ℕ}
    (hk_pos : 1 ≤ k) (hk_le : k ≤ M T - M t₀)
    (hjump : M (jumpTimeSeq M t₀ T k) = M t₀ + k) {t : ℝ≥0}
    (ht_ge : jumpTimeSeq M t₀ T k ≤ t) (ht_le : t ≤ T)
    (ht_lt : k < M T - M t₀ → t < jumpTimeSeq M t₀ T (k + 1)) :
    leakyIntegratorPath a x_j M t₀ z₀ t =
      Real.exp (a * ((t : ℝ) - (jumpTimeSeq M t₀ T k : ℝ))) •
        x_j (jumpTimeSeq M t₀ T k : ℝ) := by
  dsimp only [leakyIntegratorPath]
  rw [generalChannelFlow_inter_jump _ _ x_j hmono ht₀T z₀ hk_le hjump ht_ge ht_le ht_lt]
  change timeDepODEFlow (leakyIntegratorDrift a) _ _ _ = _
  rw [timeDepODEFlow_leakyIntegratorDrift]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos)
  rw [leakyIntegratorPostJumpState_succ]

/-- When $a \le 0$, on the $k$-th inter-jump interval ($1 \le k \le M(T) - M(t_0)$), the leaky
integrator channel state contracts in norm relative to the sampled state $x_j(\tau_k)$:
$\|z_{(j,i)}(t)\| \le \|x_j(\tau_k)\|$. -/
theorem norm_leakyIntegratorPath_inter_jump_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a : ℝ} (ha : a ≤ 0) (x_j : ℝ → E) {M : ℝ≥0 → ℕ}
    (hmono : Monotone M) {t₀ T : ℝ≥0} (ht₀T : t₀ ≤ T) (z₀ : E) {k : ℕ}
    (hk_pos : 1 ≤ k) (hk_le : k ≤ M T - M t₀)
    (hjump : M (jumpTimeSeq M t₀ T k) = M t₀ + k) {t : ℝ≥0}
    (ht_ge : jumpTimeSeq M t₀ T k ≤ t) (ht_le : t ≤ T)
    (ht_lt : k < M T - M t₀ → t < jumpTimeSeq M t₀ T (k + 1)) :
    ‖leakyIntegratorPath a x_j M t₀ z₀ t‖ ≤ ‖x_j (jumpTimeSeq M t₀ T k : ℝ)‖ := by
  rw [leakyIntegratorPath_inter_jump a x_j hmono ht₀T z₀ hk_pos hk_le hjump ht_ge ht_le ht_lt,
    norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hτt : (jumpTimeSeq M t₀ T k : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr ht_ge
  have hexp : Real.exp (a * ((t : ℝ) - (jumpTimeSeq M t₀ T k : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ha (sub_nonneg.mpr hτt))
  exact mul_le_of_le_one_left (norm_nonneg _) hexp

/-- At zero drift rate $a = 0$ and $t \ge t_0$, `leakyIntegratorPath` reduces identically to
`idealSampleAndHoldPath`. -/
theorem leakyIntegratorPath_zero_eq_idealSampleAndHoldPath {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (x_j : ℝ → E) (M : ℝ≥0 → ℕ) {t₀ : ℝ≥0} (z₀ : E)
    {t : ℝ≥0} (ht₀t : t₀ ≤ t) :
    leakyIntegratorPath 0 x_j M t₀ z₀ t = idealSampleAndHoldPath x_j M t₀ z₀ t := by
  rw [leakyIntegratorPath_eq_ite 0 x_j M z₀ ht₀t, idealSampleAndHoldPath_eq_ite]
  simp

end LeakyIntegrator

end Papers.arxiv_2511_06379
