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

public import Papers.arxiv_2503_22779.PolicyIteration

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Modified MV-MAPI, Pruned Policy Spaces, and Local Optimality

This module builds on `Papers.arxiv_2503_22779.PolicyIteration` to formalize Algorithm 2
(Modified MV-MAPI), valid pruned deterministic policy spaces, strict local Nash equilibrium and
strict local optimality on the product of pruned individual mixed policy spaces, global strict
local optimality when the tie set is empty, and the simultaneous-deviation counterexample from
Section 3.3 of `main.tex` (`arXiv:2503.22779v3`) under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2503_22779.TeamStochasticGame.tieAgentPolicies`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.tieJointPolicies`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.prunedDetSpace`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.IsValidPrunedSpace`:
  unilateral tie deviation sets $\mathcal{D}_i^{\tilde{\bm{\mu}}}$ and
  $\mathcal{D}^{\tilde{\bm{\mu}}}$, pruned deterministic joint policy space
  $\widetilde{\mathcal{D}} = \mathcal{D} \setminus \mathcal{D}^{\tilde{\bm{\mu}}}$, and valid
  pruned policy space predicate.
* `Papers.arxiv_2503_22779.TeamStochasticGame.IsModMvMapiFixedPoint`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.modMvMapiStep`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.modMvMapiIter`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.modMvMapi_convergence`:
  Modified MV-MAPI outer restart loop and finite-step monotonic convergence.
* `Papers.arxiv_2503_22779.TeamStochasticGame.mvPerf_eq_on_tieJointPolicies`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.isValidPrunedSpace_prunedDetSpace`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.prunedAgentMixedSpace`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.isStrictLocalNE_prunedMixedSpace`:
  performance invariance on $\mathcal{D}^{\tilde{\bm{\mu}}}$, validity of $\widetilde{\mathcal{D}}$,
  and strict local NE in the pruned mixed policy space.
* `Papers.arxiv_2503_22779.TeamStochasticGame.isStrictLocalMax_on_prunedProductMixedSpace`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.isStrictLocalMax_of_tieJointPolicies_empty`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.isStrictLocalNE_of_tieJointPolicies_empty`,
  `Papers.arxiv_2503_22779.corollary_local_optimal_counterexample`:
  repaired strict local optimality over $\prod_i \mathrm{conv}(\mathcal{D}_i \setminus
  \mathcal{D}_i^{\tilde{\bm{\mu}}})$, unconditional strict local optimality when
  $\mathcal{D}^{\tilde{\bm{\mu}}} = \emptyset$, and counterexample on $\widetilde{\mathcal{D}}$.

## Source correspondence

`main.tex` (`arXiv:2503.22779v3`):
* Algorithm `\label{alg:mod_MVMAPI}`: `IsModMvMapiFixedPoint`, `modMvMapiStep`, `modMvMapiIter`,
  `modMvMapi_convergence`.
* Definition 3 (Section 3.3, L391–393): `IsValidPrunedSpace`.
* Theorem `\label{threm:pruned_space}`: `mvPerf_eq_on_tieJointPolicies`,
  `isValidPrunedSpace_prunedDetSpace`, `isStrictLocalNE_prunedMixedSpace`.
* Remark `\label{remark:2}`: `isStrictLocalNE_of_tieJointPolicies_empty`,
  `isStrictLocalMax_of_tieJointPolicies_empty`.
* Corollary `\label{corollary:local optimal}` & Figure `\label{fig:divide_space}`:
  `isStrictLocalMax_on_prunedProductMixedSpace`, `corollary_local_optimal_counterexample`.

## Formalization Notes

* Corollary `\label{corollary:local optimal}` states that at a fixed point $\tilde{\bm{\mu}}$ of
  Algorithm `\label{alg:mod_MVMAPI}`, there exists $\bar{\delta} \in (0, 1]$ such that
  $J(\tilde{\bm{\mu}}) > J(\delta_{\tilde{\bm{\mu}}}^{\bm{\mu}})$ for all $\delta \in (0,
  \bar{\delta}]$ and all $\bm{\mu} \in \widetilde{\mathcal{D}} = \mathcal{D} \setminus
  \mathcal{D}^{\tilde{\bm{\mu}}}$. When $N \ge 2$ and $\mathcal{D}^{\tilde{\bm{\mu}}} \neq
  \emptyset$, $\mathcal{D}^{\tilde{\bm{\mu}}}$ removes only unilateral tie deviations
  $(\mu_i, \tilde{\bm{\mu}}_{-i})$ while simultaneous combinations $(\mu_1, \mu_2)$ with
  $\mu_i \in \mathcal{D}_i^{\tilde{\bm{\mu}}}$ remain in $\widetilde{\mathcal{D}}$; see
  `corollary_local_optimal_counterexample`, where $J$ strictly increases along both decentralized
  (`prodMix`) and centralized (`mvPerfMix`) mixtures toward $d_1 \in \widetilde{\mathcal{D}}$ for
  every $\delta \in (0, 1]$. Replacing $\widetilde{\mathcal{D}}$ by the product of pruned
  per-agent mixed spaces $\prod_i \mathrm{conv}(\mathcal{D}_i \setminus
  \mathcal{D}_i^{\tilde{\bm{\mu}}})$ yields the exact strict local maximum
  `isStrictLocalMax_on_prunedProductMixedSpace` (and over all of $\mathcal{U}$ when
  $\mathcal{D}^{\tilde{\bm{\mu}}} = \emptyset$, `isStrictLocalMax_of_tieJointPolicies_empty`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2503_22779

section Algorithm2AndPrunedSpace

private lemma not_forall_lt_card_lt {α : Type*} [Fintype α] (seq : ℕ → α) (f : α → ℝ)
    (hstep : ∀ k < Fintype.card α, f (seq k) < f (seq (k + 1))) : False := by
  let N := Fintype.card α
  have hstrict : ∀ {a b : ℕ}, a < b → b ≤ N → f (seq a) < f (seq b) := fun {a b} hab hbN ↦ by
    induction b with
    | zero => omega
    | succ m ih =>
      have hm_lt : m < N := lt_of_lt_of_le (Nat.lt_succ_self m) hbN
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | ham
      · exact hstep a hm_lt
      · exact (ih ham hm_lt.le).trans (hstep m hm_lt)
  have hinj : Function.Injective (fun m : Fin (N + 1) ↦ seq m.1) := fun m₁ m₂ heq ↦ by
    dsimp only at heq; by_contra hmne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hmne) with hlt | hlt
    · exact lt_irrefl _ (heq ▸ hstrict hlt (Nat.lt_succ_iff.mp m₂.2))
    · exact lt_irrefl _ (heq ▸ hstrict hlt (Nat.lt_succ_iff.mp m₁.2))
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin] at hcard; exact Nat.not_succ_le_self N hcard

private lemma l1_pos_of_jointPolicy_ne {ι S : Type*} [Fintype ι] [Fintype S]
    {A : ι → Type*} [∀ i, Fintype (A i)] {μ ν : JointPolicy ι S A} (hne : μ ≠ ν) :
    0 < ∑ i : ι, ∑ s : S, ∑ b : A i, |μ i s b - ν i s b| := by
  have hex : ∃ (i : ι) (s : S) (b : A i), μ i s b ≠ ν i s b := by
    by_contra hall; push Not at hall; exact hne (by ext i s b; exact hall i s b)
  obtain ⟨i₀, s₀, b₀, hne₀⟩ := hex
  refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun s _ ↦
    Finset.sum_nonneg fun b _ ↦ abs_nonneg _) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  refine Finset.sum_pos' (fun s _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg _)
    ⟨s₀, Finset.mem_univ s₀, ?_⟩
  exact Finset.sum_pos' (fun b _ ↦ abs_nonneg _)
    ⟨b₀, Finset.mem_univ b₀, abs_pos.mpr (sub_ne_zero.mpr hne₀)⟩

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Nonempty S]
  {A : ι → Type*} [∀ i, Fintype (A i)] (G : TeamStochasticGame ι S A)

/-- Set $\mathcal{D}_i^{\bm{d}}$ of deterministic policies for agent `i` distinct from `d i` that
achieve the maximum unilateral expected surrogate advantage at every state. -/
noncomputable def TeamStochasticGame.tieAgentPolicies (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (d : DetJointPolicy ι S A) (i : ι) : Finset (S → A i) :=
  let _ := Classical.decPred (fun di : S → A i ↦ di ≠ d i ∧ ∀ (s : S) (ai : A i),
    G.agentExpMvAdv β hG d.toJointPolicy i s ai ≤ G.agentExpMvAdv β hG d.toJointPolicy i s (di s))
  Finset.univ.filter fun di : S → A i ↦ di ≠ d i ∧ ∀ (s : S) (ai : A i),
    G.agentExpMvAdv β hG d.toJointPolicy i s ai ≤ G.agentExpMvAdv β hG d.toJointPolicy i s (di s)

@[simp, grind =] lemma TeamStochasticGame.mem_tieAgentPolicies_iff (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (d : DetJointPolicy ι S A) (i : ι) (di : S → A i) :
    di ∈ G.tieAgentPolicies β hG d i ↔ di ≠ d i ∧ ∀ (s : S) (ai : A i),
      G.agentExpMvAdv β hG d.toJointPolicy i s ai ≤
        G.agentExpMvAdv β hG d.toJointPolicy i s (di s) := by
  classical
  simp [tieAgentPolicies]

/-- At a first-order stationary deterministic policy `d`, a tie deviation `di ∈ tieAgentPolicies`
has zero unilateral expected surrogate advantage at every state. -/
lemma TeamStochasticGame.agentExpMvAdv_eq_zero_of_mem_tieAgentPolicies (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] {d : DetJointPolicy ι S A}
    (hstat : G.IsFirstOrderStationary β hG d.toJointPolicy) {i : ι} {di : S → A i}
    (hdi : di ∈ G.tieAgentPolicies β hG d i) (s : S) :
    G.agentExpMvAdv β hG d.toJointPolicy i s (di s) = 0 := by
  have hmax := ((G.mem_tieAgentPolicies_iff β hG d i di).mp hdi).2 s (d i s)
  rw [G.agentExpMvAdv_det_self] at hmax
  exact le_antisymm
    ((G.isFirstOrderStationary_iff_agentExpMvAdv_nonpos β hG d.toJointPolicy).mp hstat i s (di s))
    hmax

lemma TeamStochasticGame.derivWithin_eq_zero_of_mem_tieAgentPolicies (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] {d : DetJointPolicy ι S A}
    (hstat : G.IsFirstOrderStationary β hG d.toJointPolicy) {i : ι} {di : S → A i}
    (hdi : di ∈ G.tieAgentPolicies β hG d i) :
    derivWithin
      (G.mvPerfMix β hG d.toJointPolicy (DetJointPolicy.toJointPolicy (Function.update d i di)))
      (Set.Icc (0 : ℝ) 1) 0 = 0 := by
  rw [G.derivWithin_mvPerfMix_zero, DetJointPolicy.toJointPolicy_update]
  simp_rw [G.sum_agentExpMvAdv_eq β hG d.toJointPolicy i (AgentPolicy.det di),
    G.sum_det_mul_agentExpMvAdv, G.agentExpMvAdv_eq_zero_of_mem_tieAgentPolicies β hG hstat hdi]
  simp

/-- Set $\mathcal{D}^{\bm{d}}$ of unilateral deterministic tie deviations around `d`. -/
noncomputable def TeamStochasticGame.tieJointPolicies (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (d : DetJointPolicy ι S A) : Finset (DetJointPolicy ι S A) :=
  let _ := Classical.decPred (fun d' : DetJointPolicy ι S A ↦
    ∃ i di, di ∈ G.tieAgentPolicies β hG d i ∧ d' = Function.update d i di)
  Finset.univ.filter fun d' : DetJointPolicy ι S A ↦
    ∃ i di, di ∈ G.tieAgentPolicies β hG d i ∧ d' = Function.update d i di

@[simp, grind =] lemma TeamStochasticGame.mem_tieJointPolicies_iff (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (d d' : DetJointPolicy ι S A) :
    d' ∈ G.tieJointPolicies β hG d ↔
      ∃ i di, di ∈ G.tieAgentPolicies β hG d i ∧ d' = Function.update d i di := by
  classical
  simp [tieJointPolicies]

/-- A deterministic joint policy `d` never lies in its own unilateral tie deviation set. -/
lemma TeamStochasticGame.notMem_tieJointPolicies_self (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (d : DetJointPolicy ι S A) :
    d ∉ G.tieJointPolicies β hG d := by
  rw [G.mem_tieJointPolicies_iff]; rintro ⟨i, di, hdi, heq⟩
  exact ((G.mem_tieAgentPolicies_iff β hG d i di).mp hdi).1
    (by simpa [Function.update_self] using (congrFun heq i).symm)

/-- Pruned deterministic joint policy space $\widetilde{\mathcal{D}} = \mathcal{D} \setminus
\mathcal{D}^{\tilde{\bm{\mu}}}$. -/
noncomputable def TeamStochasticGame.prunedDetSpace (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (d : DetJointPolicy ι S A) : Finset (DetJointPolicy ι S A) :=
  Finset.univ \ G.tieJointPolicies β hG d

lemma TeamStochasticGame.prunedDetSpace_def (β : ℝ) (hG : G.IsErgodic) [∀ i, DecidableEq (A i)]
    (d : DetJointPolicy ι S A) :
    G.prunedDetSpace β hG d = Finset.univ \ G.tieJointPolicies β hG d := rfl

@[simp, grind =] lemma TeamStochasticGame.mem_prunedDetSpace_iff (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (d d' : DetJointPolicy ι S A) :
    d' ∈ G.prunedDetSpace β hG d ↔ d' ∉ G.tieJointPolicies β hG d := by simp [prunedDetSpace]

lemma TeamStochasticGame.mem_prunedDetSpace_self (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (d : DetJointPolicy ι S A) :
    d ∈ G.prunedDetSpace β hG d :=
  (G.mem_prunedDetSpace_iff β hG d d).mpr (G.notMem_tieJointPolicies_self β hG d)

/-- A subset `Dtilde` of deterministic joint policies is a valid pruned policy space if it contains
a globally optimal policy for the MV-TSG. -/
def TeamStochasticGame.IsValidPrunedSpace (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (Dtilde : Set (DetJointPolicy ι S A)) : Prop :=
  ∃ dstar ∈ Dtilde, ∀ μ : JointPolicy ι S A, G.mvPerf β hG μ ≤ G.mvPerf β hG dstar.toJointPolicy

lemma TeamStochasticGame.isValidPrunedSpace_def (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (Dtilde : Set (DetJointPolicy ι S A)) :
    G.IsValidPrunedSpace β hG Dtilde = (∃ dstar ∈ Dtilde,
      ∀ μ : JointPolicy ι S A, G.mvPerf β hG μ ≤ G.mvPerf β hG dstar.toJointPolicy) := rfl

@[simp, grind =] lemma TeamStochasticGame.isValidPrunedSpace_iff (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (Dtilde : Set (DetJointPolicy ι S A)) :
    G.IsValidPrunedSpace β hG Dtilde ↔ (∃ dstar ∈ Dtilde,
      ∀ μ : JointPolicy ι S A, G.mvPerf β hG μ ≤ G.mvPerf β hG dstar.toJointPolicy) := Iff.rfl

/-- Fixed-point characterization of Modified MV-MAPI: `dtilde` is first-order stationary and every
unilateral deterministic tie deviation preserves the long-run average reward `η`. -/
def TeamStochasticGame.IsModMvMapiFixedPoint (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (dtilde : DetJointPolicy ι S A) : Prop :=
  G.IsFirstOrderStationary β hG dtilde.toJointPolicy ∧
    ∀ (i : ι), ∀ di ∈ G.tieAgentPolicies β hG dtilde i,
      G.avgReward hG (DetJointPolicy.toJointPolicy (Function.update dtilde i di)) =
        G.avgReward hG dtilde.toJointPolicy

lemma TeamStochasticGame.isModMvMapiFixedPoint_def (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (dtilde : DetJointPolicy ι S A) :
    G.IsModMvMapiFixedPoint β hG dtilde =
      (G.IsFirstOrderStationary β hG dtilde.toJointPolicy ∧
        ∀ (i : ι), ∀ di ∈ G.tieAgentPolicies β hG dtilde i,
          G.avgReward hG (DetJointPolicy.toJointPolicy (Function.update dtilde i di)) =
            G.avgReward hG dtilde.toJointPolicy) := rfl

@[simp, grind =] lemma TeamStochasticGame.isModMvMapiFixedPoint_iff (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (dtilde : DetJointPolicy ι S A) :
    G.IsModMvMapiFixedPoint β hG dtilde ↔
      (G.IsFirstOrderStationary β hG dtilde.toJointPolicy ∧
        ∀ (i : ι), ∀ di ∈ G.tieAgentPolicies β hG dtilde i,
          G.avgReward hG (DetJointPolicy.toJointPolicy (Function.update dtilde i di)) =
            G.avgReward hG dtilde.toJointPolicy) := Iff.rfl

/-- Stationary joint policy returned by running MV-MAPI for `|𝒟|` outer sweeps from `d`. -/
noncomputable def TeamStochasticGame.mvMapiFixed (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (orders : ℕ → List ι) (d : DetJointPolicy ι S A) :
    DetJointPolicy ι S A :=
  G.mvMapiIter β hG orders d (Fintype.card (DetJointPolicy ι S A))

lemma TeamStochasticGame.mvMapiFixed_def (β : ℝ) (hG : G.IsErgodic) [∀ i, DecidableEq (A i)]
    (orders : ℕ → List ι) (d : DetJointPolicy ι S A) :
    G.mvMapiFixed β hG orders d =
      G.mvMapiIter β hG orders d (Fintype.card (DetJointPolicy ι S A)) := rfl

private lemma mvMapiFixed_spec (β : ℝ) (hG : G.IsErgodic) [∀ i, DecidableEq (A i)]
    (hβ : 0 ≤ β) (orders : ℕ → List ι) (hord : ∀ k (i : ι), i ∈ orders k)
    (d : DetJointPolicy ι S A) :
    G.mvPerf β hG d.toJointPolicy ≤ G.mvPerf β hG (G.mvMapiFixed β hG orders d).toJointPolicy ∧
      G.IsFirstOrderStationary β hG (G.mvMapiFixed β hG orders d).toJointPolicy := by
  obtain ⟨_, _, K, hKN, hstay, hstat⟩ := G.mvMapi_convergence β hG hβ orders hord d
  have hmono := G.monotone_mvPerf_mvMapiIter β hG hβ orders d
    (Nat.zero_le (Fintype.card (DetJointPolicy ι S A)))
  have heq : G.mvMapiFixed β hG orders d = G.mvMapiIter β hG orders d K :=
    hstay (Fintype.card (DetJointPolicy ι S A)) hKN
  rw [G.mvMapiFixed_def] at heq ⊢; rw [heq]; refine ⟨?_, hstat⟩; rw [← heq]; exact hmono

private lemma mvMapiFixed_eq_self_of_isFirstOrderStationary (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (orders : ℕ → List ι) {d : DetJointPolicy ι S A}
    (hstat : G.IsFirstOrderStationary β hG d.toJointPolicy) :
    G.mvMapiFixed β hG orders d = d := by
  have hnonpos := (G.isFirstOrderStationary_iff_agentExpMvAdv_nonpos β hG d.toJointPolicy).mp hstat
  have hupd (i : ι) : G.mvMapiAgentUpdate β hG d i = d :=
    (G.mvMapiAgentUpdate_eq_iff β hG d i).mpr (hnonpos i)
  have hiter (k : ℕ) : G.mvMapiIter β hG orders d k = d := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [G.mvMapiIter_succ, ih]
      exact G.mvMapiSweep_eq_self_of_forall_update_eq β hG d hupd _
  exact hiter _

/-- One outer restart round of Modified MV-MAPI: runs MV-MAPI to a stationary point `dtilde`, and
restarts from a tie deviation with different average reward if one exists. -/
noncomputable def TeamStochasticGame.modMvMapiStep (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (orders : ℕ → List ι) (d : DetJointPolicy ι S A) :
    DetJointPolicy ι S A :=
  let dtilde := G.mvMapiFixed β hG orders d
  let Restart := ∃ p : Σ i : ι, S → A i, p.2 ∈ G.tieAgentPolicies β hG dtilde p.1 ∧
    G.avgReward hG (DetJointPolicy.toJointPolicy (Function.update dtilde p.1 p.2)) ≠
      G.avgReward hG dtilde.toJointPolicy
  let _ : Decidable Restart := Classical.propDecidable _
  if h : Restart then Function.update dtilde h.choose.1 h.choose.2 else dtilde

lemma TeamStochasticGame.modMvMapiStep_def (β : ℝ) (hG : G.IsErgodic) [∀ i, DecidableEq (A i)]
    (orders : ℕ → List ι) (d : DetJointPolicy ι S A) :
    G.modMvMapiStep β hG orders d =
      let dtilde := G.mvMapiFixed β hG orders d
      let Restart := ∃ p : Σ i : ι, S → A i, p.2 ∈ G.tieAgentPolicies β hG dtilde p.1 ∧
        G.avgReward hG (DetJointPolicy.toJointPolicy (Function.update dtilde p.1 p.2)) ≠
          G.avgReward hG dtilde.toJointPolicy
      let _ : Decidable Restart := Classical.propDecidable _
      if h : Restart then Function.update dtilde h.choose.1 h.choose.2 else dtilde := rfl

/-- Sequence of outer restart iterates produced by Modified MV-MAPI starting from `d₀`. -/
noncomputable def TeamStochasticGame.modMvMapiIter (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (orders : ℕ → List ι) (d₀ : DetJointPolicy ι S A)
    (m : ℕ) : DetJointPolicy ι S A :=
  Nat.rec d₀ (fun _ curr ↦ G.modMvMapiStep β hG orders curr) m

@[simp] lemma TeamStochasticGame.modMvMapiIter_zero (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (orders : ℕ → List ι) (d₀ : DetJointPolicy ι S A) :
    G.modMvMapiIter β hG orders d₀ 0 = d₀ := rfl

@[simp] lemma TeamStochasticGame.modMvMapiIter_succ (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (orders : ℕ → List ι) (d₀ : DetJointPolicy ι S A) (m : ℕ) :
    G.modMvMapiIter β hG orders d₀ (m + 1) =
      G.modMvMapiStep β hG orders (G.modMvMapiIter β hG orders d₀ m) := rfl

private lemma modMvMapiStep_lt_of_not_isModMvMapiFixedPoint (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (hβ : 0 ≤ β) (orders : ℕ → List ι)
    (hord : ∀ k (i : ι), i ∈ orders k) (d : DetJointPolicy ι S A)
    (hnot : ¬ G.IsModMvMapiFixedPoint β hG (G.mvMapiFixed β hG orders d)) :
    G.mvPerf β hG (G.mvMapiFixed β hG orders d).toJointPolicy <
      G.mvPerf β hG (G.modMvMapiStep β hG orders d).toJointPolicy := by
  let dtilde := G.mvMapiFixed β hG orders d
  have hstat := (mvMapiFixed_spec G β hG hβ orders hord d).2
  have hex : ∃ p : Σ i : ι, S → A i, p.2 ∈ G.tieAgentPolicies β hG dtilde p.1 ∧
      G.avgReward hG (DetJointPolicy.toJointPolicy (Function.update dtilde p.1 p.2)) ≠
        G.avgReward hG dtilde.toJointPolicy := by
    by_contra hnone; apply hnot; refine ⟨hstat, fun i di hdi ↦ ?_⟩
    by_contra hne; exact hnone ⟨⟨i, di⟩, hdi, hne⟩
  have hstep :
      G.modMvMapiStep β hG orders d = Function.update dtilde hex.choose.1 hex.choose.2 := by
    rw [G.modMvMapiStep_def]; dsimp only; split_ifs with h
    · rfl
    · exact (h hex).elim
  change G.mvPerf β hG dtilde.toJointPolicy <
    G.mvPerf β hG (DetJointPolicy.toJointPolicy (G.modMvMapiStep β hG orders d))
  rw [hstep, DetJointPolicy.toJointPolicy_update]
  obtain ⟨hmem, _⟩ := hex.choose_spec
  have hderiv : derivWithin (G.mvPerfMix β hG dtilde.toJointPolicy
      (dtilde.toJointPolicy.update hex.choose.1 (AgentPolicy.det hex.choose.2)))
      (Set.Icc (0 : ℝ) 1) 0 = 0 := by
    rw [← DetJointPolicy.toJointPolicy_update]
    exact G.derivWithin_eq_zero_of_mem_tieAgentPolicies β hG hstat hmem
  have havg' : G.avgReward hG (dtilde.toJointPolicy.update hex.choose.1
      (AgentPolicy.det hex.choose.2)) ≠ G.avgReward hG dtilde.toJointPolicy := by
    rwa [← DetJointPolicy.toJointPolicy_update]
  exact G.mvPerf_lt_of_avgReward_ne_of_deriv_eq_zero β hG dtilde.toJointPolicy hβ hstat
    hex.choose.1 (AgentPolicy.det hex.choose.2) hderiv havg'

private lemma modMvMapiStep_eq_mvMapiFixed_of_isModMvMapiFixedPoint (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (orders : ℕ → List ι) (d : DetJointPolicy ι S A)
    (hfp : G.IsModMvMapiFixedPoint β hG (G.mvMapiFixed β hG orders d)) :
    G.modMvMapiStep β hG orders d = G.mvMapiFixed β hG orders d := by
  rw [G.modMvMapiStep_def]; dsimp only; split_ifs with h
  · exfalso; obtain ⟨p, hmem, havg⟩ := h; exact havg (hfp.2 p.1 p.2 hmem)
  · rfl

private lemma modMvMapiStep_eq_of_isModMvMapiFixedPoint (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (orders : ℕ → List ι) {dtilde : DetJointPolicy ι S A}
    (hfp : G.IsModMvMapiFixedPoint β hG dtilde) :
    G.modMvMapiStep β hG orders dtilde = dtilde := by
  have hfixed := mvMapiFixed_eq_self_of_isFirstOrderStationary G β hG orders hfp.1
  have hfp' : G.IsModMvMapiFixedPoint β hG (G.mvMapiFixed β hG orders dtilde) := by rwa [hfixed]
  rw [modMvMapiStep_eq_mvMapiFixed_of_isModMvMapiFixedPoint G β hG orders dtilde hfp', hfixed]

/-- Finite-step monotonic convergence of Modified MV-MAPI: every restart strictly improves
`mvPerf` beyond the current stationary policy, and the outer loop terminates in at most `|𝒟|`
restarts at a deterministic fixed point satisfying `IsModMvMapiFixedPoint`. -/
theorem TeamStochasticGame.modMvMapi_convergence (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (hβ : 0 ≤ β) (orders : ℕ → List ι)
    (hord : ∀ k (i : ι), i ∈ orders k) (d₀ : DetJointPolicy ι S A) :
    (∀ m : ℕ, G.mvPerf β hG (G.modMvMapiIter β hG orders d₀ m).toJointPolicy ≤
      G.mvPerf β hG (G.modMvMapiIter β hG orders d₀ (m + 1)).toJointPolicy) ∧
    (∀ m : ℕ, ¬ G.IsModMvMapiFixedPoint β hG
        (G.mvMapiFixed β hG orders (G.modMvMapiIter β hG orders d₀ m)) →
      G.mvPerf β hG
        (G.mvMapiFixed β hG orders (G.modMvMapiIter β hG orders d₀ m)).toJointPolicy <
        G.mvPerf β hG (G.modMvMapiIter β hG orders d₀ (m + 1)).toJointPolicy) ∧
    ∃ K ≤ Fintype.card (DetJointPolicy ι S A),
      (∀ m ≥ K, G.modMvMapiIter β hG orders d₀ m = G.modMvMapiIter β hG orders d₀ K) ∧
      G.IsModMvMapiFixedPoint β hG (G.modMvMapiIter β hG orders d₀ K) := by
  have hstep_le (d : DetJointPolicy ι S A) : G.mvPerf β hG d.toJointPolicy ≤
      G.mvPerf β hG (G.modMvMapiStep β hG orders d).toJointPolicy := by
    have hfixed := (mvMapiFixed_spec G β hG hβ orders hord d).1
    by_cases hfp : G.IsModMvMapiFixedPoint β hG (G.mvMapiFixed β hG orders d)
    · rw [modMvMapiStep_eq_mvMapiFixed_of_isModMvMapiFixedPoint G β hG orders d hfp]; exact hfixed
    · exact hfixed.trans
        (modMvMapiStep_lt_of_not_isModMvMapiFixedPoint G β hG hβ orders hord d hfp).le
  refine ⟨fun m ↦ by rw [G.modMvMapiIter_succ]; exact hstep_le _,
    fun m hnot ↦ by
      rw [G.modMvMapiIter_succ]
      exact modMvMapiStep_lt_of_not_isModMvMapiFixedPoint G β hG hβ orders hord _ hnot, ?_⟩
  let seq := G.modMvMapiIter β hG orders d₀
  have hex : ∃ R < Fintype.card (DetJointPolicy ι S A),
      G.IsModMvMapiFixedPoint β hG (G.mvMapiFixed β hG orders (seq R)) := by
    by_contra hnone; push Not at hnone
    refine not_forall_lt_card_lt seq (fun d ↦ G.mvPerf β hG d.toJointPolicy) fun m hm ↦ ?_
    change G.mvPerf β hG (seq m).toJointPolicy <
      G.mvPerf β hG (G.modMvMapiStep β hG orders (seq m)).toJointPolicy
    exact lt_of_le_of_lt (mvMapiFixed_spec G β hG hβ orders hord (seq m)).1
      (modMvMapiStep_lt_of_not_isModMvMapiFixedPoint G β hG hβ orders hord (seq m) (hnone m hm))
  obtain ⟨R, hRN, hfpR⟩ := hex
  have hnext : seq (R + 1) = G.mvMapiFixed β hG orders (seq R) :=
    modMvMapiStep_eq_mvMapiFixed_of_isModMvMapiFixedPoint G β hG orders (seq R) hfpR
  have hfp_next : G.IsModMvMapiFixedPoint β hG (seq (R + 1)) := by rwa [hnext]
  have hstay (k : ℕ) : seq (R + 1 + k) = seq (R + 1) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← add_assoc]; change G.modMvMapiStep β hG orders (seq (R + 1 + k)) = seq (R + 1)
      rw [ih]; exact modMvMapiStep_eq_of_isModMvMapiFixedPoint G β hG orders hfp_next
  exact ⟨R + 1, hRN, fun m hm ↦ by rw [← Nat.add_sub_of_le hm]; exact hstay (m - (R + 1)),
    hfp_next⟩

/-- At a fixed point `dtilde` of Modified MV-MAPI, all unilateral tie deviations in
`tieJointPolicies` attain the exact same mean-variance performance as `dtilde`. -/
theorem TeamStochasticGame.mvPerf_eq_on_tieJointPolicies (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] {dtilde : DetJointPolicy ι S A}
    (hfp : G.IsModMvMapiFixedPoint β hG dtilde) :
    ∀ d ∈ G.tieJointPolicies β hG dtilde,
      G.mvPerf β hG dtilde.toJointPolicy = G.mvPerf β hG d.toJointPolicy := by
  intro d hd; rw [G.mem_tieJointPolicies_iff] at hd; obtain ⟨i, di, hdi, rfl⟩ := hd
  have hdiff := G.mvPerf_difference β hG dtilde.toJointPolicy
    (DetJointPolicy.toJointPolicy (Function.update dtilde i di))
  have hrow (s : S) : ∑ a : ∀ j, A j, (DetJointPolicy.toJointPolicy
      (Function.update dtilde i di)).jointProb s a * G.mvAdv β hG dtilde.toJointPolicy s a = 0 := by
    rw [DetJointPolicy.toJointPolicy_update, G.sum_agentExpMvAdv_eq, G.sum_det_mul_agentExpMvAdv,
      G.agentExpMvAdv_eq_zero_of_mem_tieAgentPolicies β hG hfp.1 hdi s]
  simp_rw [hrow, mul_zero, Finset.sum_const_zero, zero_add] at hdiff
  rw [hfp.2 i di hdi, sub_self, sq, mul_zero, mul_zero] at hdiff; linarith

/-- For `0 ≤ β` and any fixed point `dtilde` of Modified MV-MAPI, `prunedDetSpace`
($\mathcal{D} \setminus \mathcal{D}^{\tilde{\bm{\mu}}}$) is a valid pruned policy space. -/
theorem TeamStochasticGame.isValidPrunedSpace_prunedDetSpace (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (hβ : 0 ≤ β) {dtilde : DetJointPolicy ι S A}
    (hfp : G.IsModMvMapiFixedPoint β hG dtilde) :
    G.IsValidPrunedSpace β hG (G.prunedDetSpace β hG dtilde : Set (DetJointPolicy ι S A)) := by
  have _ : ∀ i : ι, Nonempty (A i) := fun i ↦ ⟨dtilde i (Classical.arbitrary S)⟩
  obtain ⟨dopt, hopt, -⟩ := G.exists_det_isOptimal_and_isNE β hG hβ
  by_cases hmem : dopt ∈ G.prunedDetSpace β hG dtilde
  · exact ⟨dopt, hmem, hopt⟩
  · refine ⟨dtilde, by simp, fun μ ↦ ?_⟩
    rw [G.mvPerf_eq_on_tieJointPolicies β hG hfp dopt
      (not_not.mp ((G.mem_prunedDetSpace_iff β hG dtilde dopt).not.mp hmem))]; exact hopt μ

/-- Mixed individual policy space generated by deterministic policies in
$\mathcal{D}_i \setminus \mathcal{D}_i^{\tilde{\bm{\mu}}}$. -/
noncomputable def TeamStochasticGame.prunedAgentMixedSpace (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (dtilde : DetJointPolicy ι S A) (i : ι) :
    Set (AgentPolicy S (A i)) :=
  {μi | ∃ w : (S → A i) → ℝ, (∀ di, 0 ≤ w di) ∧ (∑ di : S → A i, w di = 1) ∧
    (∀ di ∈ G.tieAgentPolicies β hG dtilde i, w di = 0) ∧
    ∀ (s : S) (ai : A i), μi s ai = ∑ di : S → A i, w di * if ai = di s then 1 else 0}

lemma TeamStochasticGame.prunedAgentMixedSpace_def (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (dtilde : DetJointPolicy ι S A) (i : ι) :
    G.prunedAgentMixedSpace β hG dtilde i =
      {μi | ∃ w : (S → A i) → ℝ, (∀ di, 0 ≤ w di) ∧ (∑ di : S → A i, w di = 1) ∧
        (∀ di ∈ G.tieAgentPolicies β hG dtilde i, w di = 0) ∧
        ∀ (s : S) (ai : A i), μi s ai = ∑ di : S → A i, w di * if ai = di s then 1 else 0} := rfl

@[simp, grind =] lemma TeamStochasticGame.mem_prunedAgentMixedSpace_iff (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (dtilde : DetJointPolicy ι S A) (i : ι) (μi : AgentPolicy S (A i)) :
    μi ∈ G.prunedAgentMixedSpace β hG dtilde i ↔
      ∃ w : (S → A i) → ℝ, (∀ di, 0 ≤ w di) ∧ (∑ di : S → A i, w di = 1) ∧
        (∀ di ∈ G.tieAgentPolicies β hG dtilde i, w di = 0) ∧
        ∀ (s : S) (ai : A i), μi s ai = ∑ di : S → A i, w di * if ai = di s then 1 else 0 :=
  Iff.rfl

/-- Any deterministic policy outside `tieAgentPolicies` belongs to `prunedAgentMixedSpace`. -/
lemma TeamStochasticGame.det_mem_prunedAgentMixedSpace (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (dtilde : DetJointPolicy ι S A) (i : ι) {di₀ : S → A i}
    (hnot : di₀ ∉ G.tieAgentPolicies β hG dtilde i) :
    AgentPolicy.det di₀ ∈ G.prunedAgentMixedSpace β hG dtilde i := by
  classical
  refine ⟨fun di ↦ if di = di₀ then 1 else 0, fun _ ↦ by dsimp only; split_ifs <;> norm_num,
    by simp [Finset.sum_ite_eq'], fun di hdi ↦ by
      have hne : di ≠ di₀ := fun heq ↦ hnot (heq ▸ hdi); simp [hne], fun s ai ↦ ?_⟩
  rw [AgentPolicy.det_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Agent `i`'s component `dtilde.toJointPolicy i` always lies in `prunedAgentMixedSpace`. -/
lemma TeamStochasticGame.det_self_mem_prunedAgentMixedSpace (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (dtilde : DetJointPolicy ι S A) (i : ι) :
    dtilde.toJointPolicy i ∈ G.prunedAgentMixedSpace β hG dtilde i :=
  G.det_mem_prunedAgentMixedSpace β hG dtilde i fun hmem ↦
    ((G.mem_tieAgentPolicies_iff β hG dtilde i (dtilde i)).mp hmem).1 rfl

/-- `prunedAgentMixedSpace` is closed under convex mixtures `AgentPolicy.mix`. -/
lemma TeamStochasticGame.mix_mem_prunedAgentMixedSpace (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (dtilde : DetJointPolicy ι S A) (i : ι)
    {μi₁ μi₂ : AgentPolicy S (A i)} (h₁ : μi₁ ∈ G.prunedAgentMixedSpace β hG dtilde i)
    (h₂ : μi₂ ∈ G.prunedAgentMixedSpace β hG dtilde i) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    μi₁.mix μi₂ hδ0 hδ1 ∈ G.prunedAgentMixedSpace β hG dtilde i := by
  obtain ⟨w₁, hw₁_nn, hw₁_sum, hw₁_tie, hw₁_eq⟩ := h₁
  obtain ⟨w₂, hw₂_nn, hw₂_sum, hw₂_tie, hw₂_eq⟩ := h₂
  refine ⟨fun di ↦ (1 - δ) * w₁ di + δ * w₂ di,
    fun di ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr hδ1) (hw₁_nn di)) (mul_nonneg hδ0 (hw₂_nn di)),
    by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁_sum, hw₂_sum]; ring,
    fun di hdi ↦ by dsimp only; rw [hw₁_tie di hdi, hw₂_tie di hdi, mul_zero, mul_zero, add_zero],
    fun s ai ↦ ?_⟩
  simp only [AgentPolicy.mix_apply, hw₁_eq s ai, hw₂_eq s ai, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun di _ ↦ by ring

/-- When `tieAgentPolicies` is empty, every `AgentPolicy` lies in `prunedAgentMixedSpace`. -/
lemma TeamStochasticGame.mem_prunedAgentMixedSpace_of_tieAgentPolicies_eq_empty (β : ℝ)
    (hG : G.IsErgodic) [∀ i, DecidableEq (A i)] (dtilde : DetJointPolicy ι S A) (i : ι)
    (hempty : G.tieAgentPolicies β hG dtilde i = ∅) (μi : AgentPolicy S (A i)) :
    μi ∈ G.prunedAgentMixedSpace β hG dtilde i := by
  refine ⟨fun di ↦ ∏ s : S, μi s (di s),
    fun di ↦ Finset.prod_nonneg fun s _ ↦ μi.nonneg s (di s), ?_,
    fun di hdi ↦ by simp [hempty] at hdi, fun s₀ a₀ ↦ ?_⟩
  · rw [← Fintype.prod_sum (fun s a ↦ μi s a)]; simp [μi.sum_eq_one]
  · let f : S → A i → ℝ := fun s a ↦ if s = s₀ then (if a₀ = a then μi s a else 0) else μi s a
    have hterm (s : S) : (∑ a : A i, f s a) = if s = s₀ then μi s₀ a₀ else 1 := by
      by_cases hs : s = s₀
      · subst hs; simp only [f, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
      · simp only [f, hs, ↓reduceIte, μi.sum_eq_one]
    have hprod : (∏ s : S, ∑ a : A i, f s a) = μi s₀ a₀ := by
      simp_rw [hterm]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
        Finset.prod_eq_one (fun s hs ↦ by simp [Finset.ne_of_mem_erase hs])]; simp
    rw [← hprod, Fintype.prod_sum f]
    refine Finset.sum_congr rfl fun di _ ↦ ?_
    by_cases ha : a₀ = di s₀
    · simp only [ha, ↓reduceIte, mul_one]
      exact Finset.prod_congr rfl fun s _ ↦ by by_cases hs : s = s₀ <;> simp [f, hs, ha]
    · simp only [ha, ↓reduceIte, mul_zero]
      have hzero : f s₀ (di s₀) = 0 := by simp [f, ha]
      exact Finset.prod_eq_zero (f := fun s ↦ f s (di s)) (Finset.mem_univ s₀) hzero

private noncomputable def agentAdvWeight (β : ℝ) (hG : G.IsErgodic) (ν : JointPolicy ι S A)
    (i : ι) (s : S) (ai : A i) : ℝ :=
  G.stationary hG ν s * G.agentExpMvAdv β hG ν i s ai

private lemma continuous_agentAdvWeight (β : ℝ) (hG : G.IsErgodic) (i : ι) (s : S)
    (ai : A i) : Continuous (fun ν : JointPolicy ι S A ↦ agentAdvWeight G β hG ν i s ai) :=
  (G.continuous_stationary hG s).mul (G.continuous_agentExpMvAdv β hG i s ai)

private lemma prodMix_deriv_eq_sum_agentAdvWeight (β : ℝ) (hG : G.IsErgodic)
    (α γ ν : JointPolicy ι S A) :
    (∑ s : S, G.stationary hG ν s * ∑ a : ∀ k, A k,
      (∑ i : ι, (γ i s (a i) - α i s (a i)) *
        ∏ j ∈ Finset.univ.erase i, ν j s (a j)) * G.mvAdv β hG ν s a) =
      ∑ i : ι, ∑ s : S, ∑ ai : A i, (γ i s ai - α i s ai) * agentAdvWeight G β hG ν i s ai := by
  classical
  have h1 (s : S) : G.stationary hG ν s * ∑ a : ∀ k, A k,
      (∑ i : ι, (γ i s (a i) - α i s (a i)) * ∏ j ∈ Finset.univ.erase i, ν j s (a j)) *
        G.mvAdv β hG ν s a =
      ∑ i : ι, ∑ ai : A i, (γ i s ai - α i s ai) * agentAdvWeight G β hG ν i s ai := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [agentAdvWeight, G.agentExpMvAdv_eq_sum β hG ν i s,
      mul_left_comm (_ - _) (G.stationary hG ν s), Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hterm (ai : A i) : G.stationary hG ν s * ((γ i s ai - α i s ai) *
        ((if a i = ai then ∏ j ∈ Finset.univ.erase i, ν j s (a j) else 0) * G.mvAdv β hG ν s a)) =
        if ai = a i then G.stationary hG ν s * (((γ i s (a i) - α i s (a i)) *
          ∏ j ∈ Finset.univ.erase i, ν j s (a j)) * G.mvAdv β hG ν s a) else 0 := by
      by_cases hEq : ai = a i
      · subst hEq; simp only [ite_true]; ring
      · simp [hEq, Ne.symm hEq]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [h1]; exact Finset.sum_comm

private lemma exists_ball_jointPolicy_agentAdvWeight (β : ℝ) (hG : G.IsErgodic)
    (μstar : JointPolicy ι S A) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ ν : JointPolicy ι S A,
      (∀ (j : ι) (s : S) (b : A j), |ν j s b - μstar j s b| < r) →
      ∀ (i : ι) (s : S) (ai : A i),
        |agentAdvWeight G β hG ν i s ai - agentAdvWeight G β hG μstar i s ai| < ε := by
  let U : Set (JointPolicy ι S A) := ⋂ (i : ι) (s : S) (ai : A i),
    (fun ν ↦ agentAdvWeight G β hG ν i s ai) ⁻¹'
      Metric.ball (agentAdvWeight G β hG μstar i s ai) ε
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
    isOpen_iInter_of_finite fun _ ↦
      Metric.isOpen_ball.preimage (continuous_agentAdvWeight G β hG _ _ _)
  have hU_nhds : U ∈ 𝓝 μstar := hU_open.mem_nhds (by simp [U, hε])
  rw [nhds_pi, Filter.mem_pi] at hU_nhds; obtain ⟨_, _, t, ht_nhds, ht_sub⟩ := hU_nhds
  have hcoord (j : ι) : ∃ rj : ℝ, 0 < rj ∧
      ∀ μj : AgentPolicy S (A j), (∀ s b, |μj s b - μstar j s b| < rj) → μj ∈ t j := by
    have hmem : t j ∈ @nhds _ (TopologicalSpace.induced
        (fun μj : AgentPolicy S (A j) ↦ (μj : S → A j → ℝ)) inferInstance) (μstar j) := ht_nhds j
    rw [nhds_induced, Filter.mem_comap] at hmem; obtain ⟨W, hW_nhds, hW_sub⟩ := hmem
    rw [nhds_pi, Filter.mem_pi] at hW_nhds; obtain ⟨_, _, u, hu_nhds, hu_sub⟩ := hW_nhds
    have hsu (s : S) : ∃ rs : ℝ, 0 < rs ∧
        ∀ g : A j → ℝ, (∀ b, |g b - μstar j s b| < rs) → g ∈ u s := by
      have hus := hu_nhds s; rw [nhds_pi, Filter.mem_pi] at hus
      obtain ⟨_, _, v, hv_nhds, hv_sub⟩ := hus
      have hba (b : A j) : ∃ rb : ℝ, 0 < rb ∧ ∀ x : ℝ, |x - μstar j s b| < rb → x ∈ v b := by
        obtain ⟨rb, hrb, hball⟩ := Metric.mem_nhds_iff.mp (hv_nhds b)
        exact ⟨rb, hrb, fun x hx ↦ hball (by simpa [Real.dist_eq] using hx)⟩
      choose rbs hrbs_pos hrbs_mem using hba
      by_cases hne : (Finset.univ : Finset (A j)).Nonempty
      · exact ⟨Finset.univ.inf' hne rbs, (Finset.lt_inf'_iff hne).mpr fun b _ ↦ hrbs_pos b,
          fun g hg ↦ hv_sub fun b _ ↦ hrbs_mem b (g b)
            ((hg b).trans_le (Finset.inf'_le rbs (Finset.mem_univ b)))⟩
      · exact ⟨1, zero_lt_one, fun _ _ ↦ hv_sub fun b _ ↦ (hne ⟨b, Finset.mem_univ b⟩).elim⟩
    choose rss hrss_pos hrss_mem using hsu
    exact ⟨Finset.univ.inf' Finset.univ_nonempty rss,
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun s _ ↦ hrss_pos s, fun μj hμj ↦
      hW_sub (hu_sub fun s _ ↦ hrss_mem s (μj s) fun b ↦
        (hμj s b).trans_le (Finset.inf'_le rss (Finset.mem_univ s)))⟩
  choose rjs hrjs_pos hrjs_mem using hcoord
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · refine ⟨Finset.univ.inf' hne rjs,
      (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hrjs_pos j, fun ν hν i s ai ↦ ?_⟩
    have hνU : ν ∈ U := ht_sub fun j _ ↦ hrjs_mem j (ν j) fun s b ↦
      (hν j s b).trans_le (Finset.inf'_le rjs (Finset.mem_univ j))
    simp only [U, Set.mem_iInter, Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hνU
    exact hνU i s ai
  · exact ⟨1, zero_lt_one, fun _ _ i _ _ ↦ (hne ⟨i, Finset.mem_univ i⟩).elim⟩

private lemma prodMix_deriv_pert_le (β : ℝ) (hG : G.IsErgodic) (μstar α γ ν : JointPolicy ι S A)
    {c₀ : ℝ}
    (hpert : ∀ (j : ι) (s : S) (b : A j),
      |agentAdvWeight G β hG ν j s b - agentAdvWeight G β hG μstar j s b| < c₀ / 4)
    (hbase : ∑ j : ι, ∑ s : S, ∑ b : A j, (γ j s b - α j s b) *
      agentAdvWeight G β hG μstar j s b ≤
      -(c₀ / 2) * ∑ j : ι, ∑ s : S, ∑ b : A j, |γ j s b - α j s b|) :
    ∑ j : ι, ∑ s : S, ∑ b : A j, (γ j s b - α j s b) * agentAdvWeight G β hG ν j s b ≤
      -(c₀ / 4) * ∑ j : ι, ∑ s : S, ∑ b : A j, |γ j s b - α j s b| := by
  have hdiff_bound : (∑ j : ι, ∑ s : S, ∑ b : A j, (γ j s b - α j s b) *
      (agentAdvWeight G β hG ν j s b - agentAdvWeight G β hG μstar j s b)) ≤
      (c₀ / 4) * ∑ j : ι, ∑ s : S, ∑ b : A j, |γ j s b - α j s b| := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
    calc (γ j s b - α j s b) *
          (agentAdvWeight G β hG ν j s b - agentAdvWeight G β hG μstar j s b)
        ≤ |γ j s b - α j s b| *
          |agentAdvWeight G β hG ν j s b - agentAdvWeight G β hG μstar j s b| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ (c₀ / 4) * |γ j s b - α j s b| := by
          rw [mul_comm (c₀ / 4)]
          exact mul_le_mul_of_nonneg_left (hpert j s b).le (abs_nonneg _)
  have hsplit : (∑ j : ι, ∑ s : S, ∑ b : A j, (γ j s b - α j s b) *
      agentAdvWeight G β hG ν j s b) = (∑ j : ι, ∑ s : S, ∑ b : A j, (γ j s b - α j s b) *
      agentAdvWeight G β hG μstar j s b) + (∑ j : ι, ∑ s : S, ∑ b : A j, (γ j s b - α j s b) *
      (agentAdvWeight G β hG ν j s b - agentAdvWeight G β hG μstar j s b)) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦
      Finset.sum_congr rfl fun b _ ↦ by ring
  linarith

private lemma prunedProductMixedSpace_base_bound (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (dtilde : DetJointPolicy ι S A) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hbad_le : ∀ (i : ι) (di : S → A i), di ≠ dtilde i →
      di ∉ G.tieAgentPolicies β hG dtilde i →
      ∑ s : S, agentAdvWeight G β hG dtilde.toJointPolicy i s (di s) ≤ -c₁)
    (μ : JointPolicy ι S A) (hμ : ∀ i : ι, μ i ∈ G.prunedAgentMixedSpace β hG dtilde i) :
    ∑ i : ι, ∑ s : S, ∑ b : A i, (μ i s b - dtilde.toJointPolicy i s b) *
      agentAdvWeight G β hG dtilde.toJointPolicy i s b ≤
    -((c₁ / (Fintype.card S : ℝ)) / 2) *
      ∑ i : ι, ∑ s : S, ∑ b : A i, |μ i s b - dtilde.toJointPolicy i s b| := by
  classical
  choose w hw_nn hw_sum hw_tie hw_eq using hμ
  let W : ℝ := ∑ i : ι, ∑ di ∈ Finset.univ.erase (dtilde i), w i di
  have hderiv_le : (∑ i : ι, ∑ s : S, ∑ b : A i, (μ i s b - dtilde.toJointPolicy i s b) *
      agentAdvWeight G β hG dtilde.toJointPolicy i s b) ≤ -c₁ * W := by
    have hagent (i : ι) : (∑ s : S, ∑ b : A i, (μ i s b - dtilde.toJointPolicy i s b) *
        agentAdvWeight G β hG dtilde.toJointPolicy i s b) ≤
        -c₁ * ∑ di ∈ Finset.univ.erase (dtilde i), w i di := by
      have hrow_diff (s : S) : (∑ b : A i, (μ i s b - dtilde.toJointPolicy i s b) *
          agentAdvWeight G β hG dtilde.toJointPolicy i s b) =
          ∑ di : S → A i, w i di * agentAdvWeight G β hG dtilde.toJointPolicy i s (di s) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, hw_eq i s, Finset.sum_mul]
        have hself : ∑ b : A i, dtilde.toJointPolicy i s b *
            agentAdvWeight G β hG dtilde.toJointPolicy i s b = 0 := by
          simp [DetJointPolicy.toJointPolicy_apply, ite_mul, Finset.sum_ite_eq', agentAdvWeight]
        rw [hself, sub_zero, Finset.sum_comm]
        refine Finset.sum_congr rfl fun di _ ↦ ?_
        simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1; simp [ite_mul, Finset.sum_ite_eq']
      have hcalc : (∑ s : S, ∑ b : A i, (μ i s b - dtilde.toJointPolicy i s b) *
          agentAdvWeight G β hG dtilde.toJointPolicy i s b) =
          ∑ di ∈ Finset.univ.erase (dtilde i), w i di *
            ∑ s : S, agentAdvWeight G β hG dtilde.toJointPolicy i s (di s) := by
        simp_rw [hrow_diff]; rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _
          (Finset.mem_univ (dtilde i))]
        simp only [agentAdvWeight, G.agentExpMvAdv_det_self, mul_zero, Finset.sum_const_zero,
          zero_add]
        exact Finset.sum_congr rfl fun di _ ↦ by rw [Finset.mul_sum]
      rw [hcalc, Finset.mul_sum]; refine Finset.sum_le_sum fun di hdi ↦ ?_
      by_cases htie : di ∈ G.tieAgentPolicies β hG dtilde i
      · rw [hw_tie i di htie, zero_mul, mul_zero]
      · rw [mul_comm (-c₁)]
        exact mul_le_mul_of_nonneg_left
          (hbad_le i di (Finset.ne_of_mem_erase hdi) htie) (hw_nn i di)
    calc _ ≤ ∑ i : ι, -c₁ * ∑ di ∈ Finset.univ.erase (dtilde i), w i di :=
          Finset.sum_le_sum fun i _ ↦ hagent i
      _ = -c₁ * W := by rw [← Finset.mul_sum]
  have hl1_le : (∑ i : ι, ∑ s : S, ∑ b : A i, |μ i s b - dtilde.toJointPolicy i s b|) ≤
      (2 * (Fintype.card S : ℝ)) * W := by
    have hstate (i : ι) (s : S) : (∑ b : A i, |μ i s b - dtilde.toJointPolicy i s b|) ≤
        2 * ∑ di ∈ Finset.univ.erase (dtilde i), w i di := by
      have hdiff_eq (b : A i) : μ i s b - dtilde.toJointPolicy i s b =
          ∑ di ∈ Finset.univ.erase (dtilde i), w i di *
            ((if b = di s then (1 : ℝ) else 0) - (if b = dtilde i s then (1 : ℝ) else 0)) := by
        have h1 : (if b = dtilde i s then (1 : ℝ) else 0) =
            ∑ di : S → A i, w i di * (if b = dtilde i s then (1 : ℝ) else 0) := by
          rw [← Finset.sum_mul, hw_sum i, one_mul]
        rw [hw_eq i s b, DetJointPolicy.toJointPolicy_apply]; conv_lhs => rhs; rw [h1]
        rw [← Finset.sum_sub_distrib,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (dtilde i)), sub_self, zero_add]
        exact Finset.sum_congr rfl fun di _ ↦ by ring
      calc ∑ b : A i, |μ i s b - dtilde.toJointPolicy i s b|
          ≤ ∑ b : A i, ∑ di ∈ Finset.univ.erase (dtilde i), w i di *
              |(if b = di s then (1 : ℝ) else 0) - (if b = dtilde i s then (1 : ℝ) else 0)| :=
            Finset.sum_le_sum fun b _ ↦ by
              rw [hdiff_eq b]
              exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun di _ ↦ by
                rw [abs_mul, abs_of_nonneg (hw_nn i di)])
        _ ≤ ∑ di ∈ Finset.univ.erase (dtilde i), w i di * 2 := by
            rw [Finset.sum_comm]; refine Finset.sum_le_sum fun di _ ↦ ?_
            rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (hw_nn i di)
            calc ∑ b : A i, |(if b = di s then (1 : ℝ) else 0) -
                    (if b = dtilde i s then (1 : ℝ) else 0)|
                ≤ ∑ b : A i, ((if b = di s then (1 : ℝ) else 0) +
                    (if b = dtilde i s then (1 : ℝ) else 0)) :=
                  Finset.sum_le_sum fun b _ ↦ by split_ifs <;> norm_num
              _ = 2 := by simp [Finset.sum_add_distrib]; norm_num
        _ = 2 * ∑ di ∈ Finset.univ.erase (dtilde i), w i di := by rw [← Finset.sum_mul, mul_comm]
    calc _ ≤ ∑ i : ι, ∑ _s : S, 2 * ∑ di ∈ Finset.univ.erase (dtilde i), w i di :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun s _ ↦ hstate i s
      _ = (2 * (Fintype.card S : ℝ)) * W := by
          dsimp only [W]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hcardS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcoeff : -c₁ = -((c₁ / (Fintype.card S : ℝ)) / 2) * (2 * (Fintype.card S : ℝ)) := by
    field_simp [hcardS_pos.ne']
  calc _ ≤ -c₁ * W := hderiv_le
    _ = -((c₁ / (Fintype.card S : ℝ)) / 2) * ((2 * (Fintype.card S : ℝ)) * W) := by
        rw [hcoeff]; ring
    _ ≤ -((c₁ / (Fintype.card S : ℝ)) / 2) * _ :=
        mul_le_mul_of_nonpos_left hl1_le (by linarith [div_pos hc₁ hcardS_pos])

private lemma isStrictLocalMax_on_prunedProductMixedSpace_aux (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (dtilde : DetJointPolicy ι S A)
    (hstat : G.IsFirstOrderStationary β hG dtilde.toJointPolicy) :
    ∃ δbar ∈ Set.Ioc (0 : ℝ) 1, ∀ δ ∈ Set.Ioc (0 : ℝ) δbar,
      ∀ (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (μ : JointPolicy ι S A),
        (∀ i : ι, μ i ∈ G.prunedAgentMixedSpace β hG dtilde i) →
        μ ≠ dtilde.toJointPolicy →
        G.mvPerf β hG (dtilde.toJointPolicy.prodMix μ hδ0 hδ1) <
          G.mvPerf β hG dtilde.toJointPolicy := by
  classical
  let P := Σ i : ι, S → A i
  let Bad : Finset P :=
    Finset.univ.filter fun p ↦ p.2 ≠ dtilde p.1 ∧ p.2 ∉ G.tieAgentPolicies β hG dtilde p.1
  by_cases hBne : Bad.Nonempty
  · have hbad_neg : ∀ p ∈ Bad,
        ∑ s : S, agentAdvWeight G β hG dtilde.toJointPolicy p.1 s (p.2 s) < 0 := fun p hp ↦ by
      obtain ⟨hp_ne, hp_nmem⟩ := (Finset.mem_filter.mp hp).2
      have hex : ∃ s₀ : S, ∃ a₀ : A p.1,
          G.agentExpMvAdv β hG dtilde.toJointPolicy p.1 s₀ (p.2 s₀) <
            G.agentExpMvAdv β hG dtilde.toJointPolicy p.1 s₀ a₀ := by
        by_contra hnone; push Not at hnone
        exact hp_nmem ((G.mem_tieAgentPolicies_iff β hG dtilde p.1 p.2).mpr ⟨hp_ne, hnone⟩)
      obtain ⟨s₀, a₀, hs₀⟩ := hex
      have hnonpos :=
        (G.isFirstOrderStationary_iff_agentExpMvAdv_nonpos β hG dtilde.toJointPolicy).mp hstat
      simpa [agentAdvWeight] using Finset.sum_lt_sum (fun s _ ↦ mul_nonpos_of_nonneg_of_nonpos
        (G.stationary_nonneg hG dtilde.toJointPolicy s) (hnonpos p.1 s (p.2 s)))
        ⟨s₀, Finset.mem_univ s₀, mul_neg_of_pos_of_neg
          (G.stationary_pos hG dtilde.toJointPolicy s₀) (lt_of_lt_of_le hs₀ (hnonpos p.1 s₀ a₀))⟩
    let c₁ : ℝ := Bad.inf' hBne fun p ↦
      -∑ s : S, agentAdvWeight G β hG dtilde.toJointPolicy p.1 s (p.2 s)
    have hc₁ : 0 < c₁ := (Finset.lt_inf'_iff hBne).mpr fun p hp ↦ neg_pos.mpr (hbad_neg p hp)
    have hbad_le : ∀ (i : ι) (di : S → A i), di ≠ dtilde i →
        di ∉ G.tieAgentPolicies β hG dtilde i →
        ∑ s : S, agentAdvWeight G β hG dtilde.toJointPolicy i s (di s) ≤ -c₁ :=
      fun i di hne hnot ↦ by
        have hp : (⟨i, di⟩ : P) ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hnot⟩
        linarith [Finset.inf'_le
          (fun p : P ↦ -∑ s : S, agentAdvWeight G β hG dtilde.toJointPolicy p.1 s (p.2 s)) hp]
    obtain ⟨r, hr_pos, hr_ball⟩ := exists_ball_jointPolicy_agentAdvWeight G β hG
      dtilde.toJointPolicy (by positivity : 0 < (c₁ / (Fintype.card S : ℝ)) / 4)
    refine ⟨min 1 (r / 2), ⟨lt_min zero_lt_one (half_pos hr_pos), min_le_left _ _⟩, ?_⟩
    intro δ hδ hδ0 hδ1 μ hμ hμne
    have hbase_bound := prunedProductMixedSpace_base_bound G β hG dtilde hc₁ hbad_le μ hμ
    have hL1_pos := l1_pos_of_jointPolicy_ne hμne
    let φ : ℝ → ℝ := fun u ↦ if h : u ∈ Set.Icc (0 : ℝ) 1 then
      G.mvPerf β hG (dtilde.toJointPolicy.prodMix μ h.1 h.2) else 0
    let Dφ : ℝ → ℝ := fun u ↦ if h : u ∈ Set.Icc (0 : ℝ) 1 then
      ∑ i : ι, ∑ s : S, ∑ b : A i, (μ i s b - dtilde.toJointPolicy i s b) *
        agentAdvWeight G β hG (dtilde.toJointPolicy.prodMix μ h.1 h.2) i s b else 0
    have hderiv_all (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) δ) :
        HasDerivWithinAt φ (Dφ t) (Set.Icc (0 : ℝ) δ) t := by
      have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (hδ.2.trans (min_le_left _ _))⟩
      have hbase := G.hasDerivWithinAt_mvPerf_prodMix β hG dtilde.toJointPolicy μ ht1
      rw [prodMix_deriv_eq_sum_agentAdvWeight] at hbase
      have hDeq : Dφ t = ∑ i : ι, ∑ s : S, ∑ ai : A i, (μ i s ai - dtilde.toJointPolicy i s ai) *
          agentAdvWeight G β hG (dtilde.toJointPolicy.prodMix μ ht1.1 ht1.2) i s ai := by
        simp only [Dφ, ht1, ↓reduceDIte]
      rw [← hDeq] at hbase
      exact hbase.mono (Set.Icc_subset_Icc_right (hδ.2.trans (min_le_left _ _)))
    have hD_neg (t : ℝ) (ht : t ∈ interior (Set.Icc (0 : ℝ) δ)) : Dφ t < 0 := by
      rw [interior_Icc] at ht
      have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans (hδ.2.trans (min_le_left _ _))⟩
      have hclose (j : ι) (s : S) (b : A j) : |(dtilde.toJointPolicy.prodMix μ ht1.1 ht1.2) j s b -
          dtilde.toJointPolicy j s b| < r := by
        rw [JointPolicy.prodMix_apply, AgentPolicy.mix_apply]
        have heq : (1 - t) * dtilde.toJointPolicy j s b + t * μ j s b -
            dtilde.toJointPolicy j s b = t * (μ j s b - dtilde.toJointPolicy j s b) := by ring
        rw [heq, abs_mul, abs_of_nonneg ht1.1]
        have habs_le : |μ j s b - dtilde.toJointPolicy j s b| ≤ 1 := abs_sub_le_iff.mpr
          ⟨by linarith [(μ j).le_one s b, (dtilde.toJointPolicy j).nonneg s b],
           by linarith [(μ j).nonneg s b, (dtilde.toJointPolicy j).le_one s b]⟩
        calc t * |μ j s b - dtilde.toJointPolicy j s b| ≤ t * 1 :=
              mul_le_mul_of_nonneg_left habs_le ht1.1
          _ < r := by linarith [ht.2, hδ.2.trans (min_le_right _ _), half_lt_self hr_pos]
      have hbound := prodMix_deriv_pert_le G β hG dtilde.toJointPolicy dtilde.toJointPolicy μ
        (dtilde.toJointPolicy.prodMix μ ht1.1 ht1.2)
        (hr_ball (dtilde.toJointPolicy.prodMix μ ht1.1 ht1.2) hclose) hbase_bound
      simp only [Dφ, ht1, ↓reduceDIte]
      have hcpos : 0 < (c₁ / (Fintype.card S : ℝ)) / 4 := by
        have : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos; positivity
      exact lt_of_le_of_lt hbound (mul_neg_of_neg_of_pos (neg_neg_iff_pos.mpr hcpos) hL1_pos)
    have hlt := (strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc (0 : ℝ) δ)
      (fun t ht ↦ (hderiv_all t ht).continuousWithinAt)
      (fun t ht ↦ (hderiv_all t (interior_subset ht)).mono interior_subset) hD_neg)
      ⟨le_rfl, hδ.1.le⟩ ⟨hδ.1.le, le_rfl⟩ hδ.1
    have h0 : φ 0 = G.mvPerf β hG dtilde.toJointPolicy := by
      have h0Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      simp only [φ, h0Icc, ↓reduceDIte]; congr 1; ext i s a
      change (dtilde.toJointPolicy.prodMix μ h0Icc.1 h0Icc.2 i) s a = (dtilde.toJointPolicy i) s a
      simp [JointPolicy.prodMix_apply]
    have hδeq : φ δ = G.mvPerf β hG (dtilde.toJointPolicy.prodMix μ hδ0 hδ1) := by
      simp [φ, hδ0, hδ1]
    rwa [h0, hδeq] at hlt
  · refine ⟨1, ⟨zero_lt_one, le_rfl⟩, fun _ _ _ _ μ hμ hμne ↦ ?_⟩
    exfalso; apply hμne; ext i s b; obtain ⟨w, _, hw_sum, hw_tie, hw_eq⟩ := hμ i
    have hw_zero : ∀ di : S → A i, di ≠ dtilde i → w di = 0 := fun di hne ↦ by
      by_cases htie : di ∈ G.tieAgentPolicies β hG dtilde i
      · exact hw_tie di htie
      · exact (hBne ⟨⟨i, di⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, htie⟩⟩).elim
    have hw_self : w (dtilde i) = 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (dtilde i)),
        Finset.sum_eq_zero (fun di hdi ↦ hw_zero di (Finset.ne_of_mem_erase hdi)),
        add_zero] at hw_sum
      exact hw_sum
    change μ i s b = dtilde.toJointPolicy i s b
    rw [hw_eq s b, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (dtilde i)), hw_self,
      one_mul, Finset.sum_eq_zero (fun di hdi ↦ by
        rw [hw_zero di (Finset.ne_of_mem_erase hdi), zero_mul]), add_zero,
      DetJointPolicy.toJointPolicy_apply]

/-- Repaired strict local optimality on the pruned product mixed space: at any fixed point `dtilde`
of Modified MV-MAPI, `dtilde` is a strict local maximum of `J` over the product
$\prod_i \mathrm{conv}(\mathcal{D}_i \setminus \mathcal{D}_i^{\tilde{\bm{\mu}}})$ with a uniform
mixing radius $\bar{\delta} \in (0, 1]$. -/
theorem TeamStochasticGame.isStrictLocalMax_on_prunedProductMixedSpace (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (dtilde : DetJointPolicy ι S A)
    (hfp : G.IsModMvMapiFixedPoint β hG dtilde) :
    ∃ δbar ∈ Set.Ioc (0 : ℝ) 1, ∀ δ ∈ Set.Ioc (0 : ℝ) δbar,
      ∀ (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (μ : JointPolicy ι S A),
        (∀ i : ι, μ i ∈ G.prunedAgentMixedSpace β hG dtilde i) →
        μ ≠ dtilde.toJointPolicy →
        G.mvPerf β hG (dtilde.toJointPolicy.prodMix μ hδ0 hδ1) <
          G.mvPerf β hG dtilde.toJointPolicy :=
  isStrictLocalMax_on_prunedProductMixedSpace_aux G β hG dtilde hfp.1

/-- A fixed point `dtilde` of Modified MV-MAPI is a strict local Nash equilibrium within the pruned
individual mixed policy spaces `prunedAgentMixedSpace`. -/
theorem TeamStochasticGame.isStrictLocalNE_prunedMixedSpace (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (dtilde : DetJointPolicy ι S A)
    (hfp : G.IsModMvMapiFixedPoint β hG dtilde) :
    ∃ δbar ∈ Set.Ioc (0 : ℝ) 1, ∀ δ ∈ Set.Ioc (0 : ℝ) δbar,
      ∀ (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : ι) (μi : AgentPolicy S (A i)),
        μi ∈ G.prunedAgentMixedSpace β hG dtilde i → μi ≠ dtilde.toJointPolicy i →
        G.mvPerf β hG (dtilde.toJointPolicy.update i ((dtilde.toJointPolicy i).mix μi hδ0 hδ1)) <
          G.mvPerf β hG dtilde.toJointPolicy := by
  obtain ⟨δbar, hδbar, hmax⟩ := G.isStrictLocalMax_on_prunedProductMixedSpace β hG dtilde hfp
  refine ⟨δbar, hδbar, fun δ hδ hδ0 hδ1 i μi hmem hne ↦ ?_⟩
  let μ := dtilde.toJointPolicy.update i μi
  have hμ_mem : ∀ j : ι, μ j ∈ G.prunedAgentMixedSpace β hG dtilde j := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa [μ, JointPolicy.update_apply_same] using hmem
    · simp only [μ, JointPolicy.update_apply_ne _ hji]
      exact G.det_self_mem_prunedAgentMixedSpace β hG dtilde j
  rw [← JointPolicy.prodMix_update_eq dtilde.toJointPolicy i μi hδ0 hδ1]
  exact hmax δ hδ hδ0 hδ1 μ hμ_mem
    (fun heq ↦ hne (by simpa [μ, JointPolicy.update_apply_same] using congrFun heq i))

/-- When no unilateral tie deviations remain ($\mathcal{D}^{\tilde{\bm{\mu}}} = \emptyset$), a
fixed point `dtilde` of Modified MV-MAPI is a strict local maximum of `J` over the entire mixed
joint policy space $\mathcal{U}$. -/
theorem TeamStochasticGame.isStrictLocalMax_of_tieJointPolicies_empty (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (dtilde : DetJointPolicy ι S A)
    (hfp : G.IsModMvMapiFixedPoint β hG dtilde)
    (hempty : G.tieJointPolicies β hG dtilde = ∅) :
    G.IsStrictLocalMax β hG dtilde.toJointPolicy := by
  have hempty_i (i : ι) : G.tieAgentPolicies β hG dtilde i = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun di hdi ↦ by
      have hmem : Function.update dtilde i di ∈ G.tieJointPolicies β hG dtilde :=
        (G.mem_tieJointPolicies_iff β hG dtilde _).mpr ⟨i, di, hdi, rfl⟩
      rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
  obtain ⟨δbar, hδbar, hmax⟩ := G.isStrictLocalMax_on_prunedProductMixedSpace β hG dtilde hfp
  exact ⟨δbar, hδbar, fun δ hδ hδ0 hδ1 μ hμne ↦ hmax δ hδ hδ0 hδ1 μ
    (fun i ↦ G.mem_prunedAgentMixedSpace_of_tieAgentPolicies_eq_empty β hG dtilde i
      (hempty_i i) (μ i)) hμne⟩

/-- When no unilateral tie deviations remain ($\mathcal{D}^{\tilde{\bm{\mu}}} = \emptyset$), a
fixed point `dtilde` of Modified MV-MAPI is a strict local Nash equilibrium over the entire mixed
joint policy space $\mathcal{U}$. -/
theorem TeamStochasticGame.isStrictLocalNE_of_tieJointPolicies_empty (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (dtilde : DetJointPolicy ι S A)
    (hfp : G.IsModMvMapiFixedPoint β hG dtilde)
    (hempty : G.tieJointPolicies β hG dtilde = ∅) :
    G.IsStrictLocalNE β hG dtilde.toJointPolicy := by
  obtain ⟨δbar, hδbar, hlt⟩ :=
    G.isStrictLocalMax_of_tieJointPolicies_empty β hG dtilde hfp hempty
  refine ⟨δbar, hδbar, fun δ hδ hδ0 hδ1 i μi hne ↦ ?_⟩
  have hupd_ne : dtilde.toJointPolicy.update i μi ≠ dtilde.toJointPolicy := fun hEq ↦
    hne (by simpa [JointPolicy.update_apply_same] using congrFun hEq i)
  rw [← JointPolicy.prodMix_update_eq dtilde.toJointPolicy i μi hδ0 hδ1]
  exact hlt δ hδ hδ0 hδ1 (dtilde.toJointPolicy.update i μi) hupd_ne

end Algorithm2AndPrunedSpace

section LocalOptimumErratumCounterexample

private noncomputable def erratumGame : TeamStochasticGame (Fin 2) (Fin 2) (fun _ ↦ Bool) where
  transition _ _ _ := 1 / 2
  isProbDist_transition _ _ :=
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp⟩
  reward _ a := if a 0 && a 1 then 2 else 1

private lemma erratumGame_isErgodic : erratumGame.IsErgodic := fun μ ↦ by
  have hnn := (erratumGame.isStochasticMatrix_transitionMatrix μ).nonneg
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
  intro s s'
  refine ⟨1, Nat.zero_lt_one, ?_⟩
  rw [pow_one, TeamStochasticGame.transitionMatrix_apply]
  change 0 < ∑ a : Fin 2 → Bool, μ.jointProb s a * (1 / 2 : ℝ)
  rw [← Finset.sum_mul, μ.sum_jointProb_eq_one s, one_mul]
  norm_num

private lemma erratumGame_reward_eq (s : Fin 2) (a : Fin 2 → Bool) :
    erratumGame.reward s a = 1 + if a = (fun _ ↦ true) then 1 else 0 := by
  change (if a 0 && a 1 then (2 : ℝ) else 1) = _
  by_cases ha : a = fun _ ↦ true
  · subst ha; norm_num
  · have hnot : ¬ (a 0 = true ∧ a 1 = true) := fun ⟨h0, h1⟩ ↦ ha <| funext fun ⟨k, hk⟩ ↦ by
      match k, hk with | 0, _ => exact h0 | 1, _ => exact h1
    simp [ha, hnot]

private lemma erratumGame_avgRewardOf_eq
    {q : Fin 2 → (Fin 2 → Bool) → ℝ} (hq : ∀ s, IsProbDist (q s))
    (hIrr : (erratumGame.transitionMatrixOf q).IsIrreducible) {p : ℝ}
    (hp : ∀ s : Fin 2, q s (fun _ ↦ true) = p) :
    erratumGame.avgRewardOf hq hIrr = 1 + p := by
  have hexp (s : Fin 2) : erratumGame.expectedRewardOf q s = 1 + p := by
    rw [TeamStochasticGame.expectedRewardOf_def]
    simp only [erratumGame_reward_eq, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, (hq s).sum_eq_one, hp s]
  change ∑ s : Fin 2, erratumGame.stationaryOf hq hIrr s *
    erratumGame.expectedRewardOf q s = 1 + p
  simp_rw [hexp, ← Finset.sum_mul, (erratumGame.isProbDist_stationaryOf hq hIrr).sum_eq_one,
    one_mul]

private lemma erratumGame_avgReward_of_prod_eq
    (μ : JointPolicy (Fin 2) (Fin 2) (fun _ ↦ Bool)) {p : ℝ}
    (hp : ∀ s : Fin 2, μ 0 s true * μ 1 s true = p) :
    erratumGame.avgReward erratumGame_isErgodic μ = 1 + p :=
  erratumGame_avgRewardOf_eq μ.isProbDist_jointProb (erratumGame_isErgodic μ) fun s ↦ by
    rw [JointPolicy.jointProb_apply, Fin.prod_univ_two, hp s]

/-- Counterexample to simultaneous-deviation strict local optimality on `prunedDetSpace` for two
agents when `tieJointPolicies` is nonempty: at a fixed point `dtilde` of Modified MV-MAPI with
`β = 1`, there exists `d₁ ∈ prunedDetSpace 1 hG dtilde` such that `mvPerf` strictly increases along
both decentralized (`prodMix`) and centralized (`mvPerfMix`) mixtures toward `d₁` for every mixing
weight `δ ∈ (0, 1]`. -/
theorem corollary_local_optimal_counterexample :
    ∃ (G : TeamStochasticGame (Fin 2) (Fin 2) (fun _ ↦ Bool)) (hG : G.IsErgodic)
      (dtilde d₁ : DetJointPolicy (Fin 2) (Fin 2) (fun _ ↦ Bool)),
      G.IsModMvMapiFixedPoint 1 hG dtilde ∧ d₁ ∈ G.prunedDetSpace 1 hG dtilde ∧
      ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1),
        G.mvPerf 1 hG dtilde.toJointPolicy <
          G.mvPerf 1 hG (dtilde.toJointPolicy.prodMix d₁.toJointPolicy hδ0 hδ1) ∧
        G.mvPerf 1 hG dtilde.toJointPolicy <
          G.mvPerfMix 1 hG dtilde.toJointPolicy d₁.toJointPolicy δ := by
  let dtilde : DetJointPolicy (Fin 2) (Fin 2) (fun _ ↦ Bool) := fun _ _ ↦ false
  let d₁ : DetJointPolicy (Fin 2) (Fin 2) (fun _ ↦ Bool) := fun _ _ ↦ true
  have havg_upd (i : Fin 2) (di : Fin 2 → Bool) : erratumGame.avgReward erratumGame_isErgodic
      (DetJointPolicy.toJointPolicy (Function.update dtilde i di)) = 1 := by
    simpa using erratumGame_avgReward_of_prod_eq
      (DetJointPolicy.toJointPolicy (Function.update dtilde i di)) (p := 0) fun s ↦ by
        rcases i with ⟨k, hk⟩; match k, hk with
        | 0, _ => simp [DetJointPolicy.toJointPolicy_apply, dtilde]
        | 1, _ => simp [DetJointPolicy.toJointPolicy_apply, dtilde]
  have havg0 : erratumGame.avgReward erratumGame_isErgodic dtilde.toJointPolicy = 1 := by
    simpa using havg_upd 0 (dtilde 0)
  have hsurr (s : Fin 2) (a : Fin 2 → Bool) :
      erratumGame.surrogateReward 1 erratumGame_isErgodic dtilde.toJointPolicy s a = 1 := by
    rw [TeamStochasticGame.surrogateReward_def, havg0, erratumGame_reward_eq]
    split_ifs <;> ring
  have hexp_surr :
      erratumGame.expectedSurrogateReward 1 erratumGame_isErgodic dtilde.toJointPolicy =
        (1 : Fin 2 → ℝ) := by
    ext s; rw [TeamStochasticGame.expectedSurrogateReward_def]
    simp_rw [hsurr, mul_one]; exact dtilde.toJointPolicy.sum_jointProb_eq_one s
  have hperf0 : erratumGame.mvPerf 1 erratumGame_isErgodic dtilde.toJointPolicy = 1 := by
    rw [erratumGame.mvPerf_eq_stationary_surrogate 1 erratumGame_isErgodic dtilde.toJointPolicy,
      hexp_surr]
    simp
  have hval (s : Fin 2) :
      erratumGame.mvValue 1 erratumGame_isErgodic dtilde.toJointPolicy s = 0 := by
    have hv : erratumGame.mvValue 1 erratumGame_isErgodic dtilde.toJointPolicy = 0 := by
      rw [TeamStochasticGame.mvValue_def, hexp_surr]
      exact (erratumGame.isUnichainOf dtilde.toJointPolicy.isProbDist_jointProb
        (erratumGame_isErgodic dtilde.toJointPolicy)).deviationMatrix_mulVec_one
    exact congrFun hv s
  have hadv0 (s : Fin 2) (a : Fin 2 → Bool) :
      erratumGame.mvAdv 1 erratumGame_isErgodic dtilde.toJointPolicy s a = 0 := by
    rw [TeamStochasticGame.mvAdv_def, TeamStochasticGame.mvQValue_def, hsurr, hperf0, hval]
    simp [hval]
  refine ⟨erratumGame, erratumGame_isErgodic, dtilde, d₁, ⟨?_, fun i di _ ↦ ?_⟩, ?_, ?_⟩
  · refine (erratumGame.isFirstOrderStationary_iff_agentExpMvAdv_nonpos 1 erratumGame_isErgodic
      dtilde.toJointPolicy).mpr fun i s ai ↦ ?_
    rw [erratumGame.agentExpMvAdv_eq_sum 1 erratumGame_isErgodic dtilde.toJointPolicy i s ai]
    simp [hadv0]
  · rw [havg_upd i di, havg0]
  · rw [erratumGame.mem_prunedDetSpace_iff, erratumGame.mem_tieJointPolicies_iff]
    rintro ⟨i, di, _, heq⟩; rcases i with ⟨k, hk⟩; match k, hk with
    | 0, _ => simpa [d₁, dtilde] using congrFun (congrFun heq 1) 0
    | 1, _ => simpa [d₁, dtilde] using congrFun (congrFun heq 0) 0
  · intro δ hδ hδ0 hδ1
    constructor
    · let ν := dtilde.toJointPolicy.prodMix d₁.toJointPolicy hδ0 hδ1
      have hdiff := erratumGame.mvPerf_difference 1 erratumGame_isErgodic dtilde.toJointPolicy ν
      simp only [hadv0, mul_zero, Finset.sum_const_zero, zero_add] at hdiff
      have havg_ν : erratumGame.avgReward erratumGame_isErgodic ν = 1 + δ ^ 2 :=
        erratumGame_avgReward_of_prod_eq ν fun s ↦ by
          simp [ν, JointPolicy.prodMix_apply, AgentPolicy.mix_apply,
            DetJointPolicy.toJointPolicy_apply, dtilde, d₁]; ring
      change erratumGame.mvPerf 1 erratumGame_isErgodic dtilde.toJointPolicy <
        erratumGame.mvPerf 1 erratumGame_isErgodic ν
      rw [havg_ν, havg0] at hdiff
      nlinarith [pow_pos hδ.1 4]
    · have hIcc : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ0, hδ1⟩
      rw [erratumGame.mvPerfMix_of_mem 1 erratumGame_isErgodic dtilde.toJointPolicy
        d₁.toJointPolicy hIcc]
      have hdiff := erratumGame.mvPerfOf_difference 1 erratumGame_isErgodic dtilde.toJointPolicy
        (dtilde.toJointPolicy.isProbDist_mixJointAction d₁.toJointPolicy hIcc.1 hIcc.2)
        (erratumGame.isIrreducible_transitionMatrixOf_mixJointAction erratumGame_isErgodic
          dtilde.toJointPolicy d₁.toJointPolicy hIcc.1 hIcc.2)
      simp only [hadv0, mul_zero, Finset.sum_const_zero, zero_add] at hdiff
      have havg_mix : erratumGame.avgRewardOf
          (dtilde.toJointPolicy.isProbDist_mixJointAction d₁.toJointPolicy hIcc.1 hIcc.2)
          (erratumGame.isIrreducible_transitionMatrixOf_mixJointAction erratumGame_isErgodic
            dtilde.toJointPolicy d₁.toJointPolicy hIcc.1 hIcc.2) = 1 + δ :=
        erratumGame_avgRewardOf_eq _ _ fun s ↦ by
          simp [JointPolicy.mixJointAction_apply, JointPolicy.jointProb_apply,
            DetJointPolicy.toJointPolicy_apply, dtilde, d₁]
      rw [havg_mix, havg0] at hdiff
      nlinarith [pow_pos hδ.1 2]

end LocalOptimumErratumCounterexample

end Papers.arxiv_2503_22779
