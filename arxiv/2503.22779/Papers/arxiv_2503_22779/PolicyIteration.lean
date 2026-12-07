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

public import Papers.arxiv_2503_22779.Sensitivity

/-!
# Multi-Agent Policy Iteration and Saddle-Point Escape in MV-TSGs

This module builds on `Papers.arxiv_2503_22779.Sensitivity` to formalize unilateral expected
surrogate advantages, Algorithm 1 (MV-MAPI), finite-step monotonic convergence to a deterministic
first-order stationary point, Nash equilibrium convergence under policy-invariant long-run average
reward, and a concrete saddle-point witness from Sections 3.2–3.3 of
`main.tex` (`arXiv:2503.22779v3`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_22779.TeamStochasticGame.agentExpMvAdv`: unilateral expected surrogate
  advantage $\mathbb{E}_{\bm{a}_{-i} \sim \bm{\mu}_{-i}}[A_f^{\bm{\mu}}(s, a_i, \bm{a}_{-i})]$.
* `Papers.arxiv_2503_22779.TeamStochasticGame.isFirstOrderStationary_iff_agentExpMvAdv_nonpos`:
  characterization of first-order stationarity via nonpositivity of `agentExpMvAdv`.
* `Papers.arxiv_2503_22779.TeamStochasticGame.mvMapiAgentAction`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.mvMapiAgentUpdate`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.mvMapiSweep`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.mvMapiIter`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.mvMapi_convergence`:
  sequential MV-MAPI policy iteration, strict monotonicity before fixed points, and finite-step
  convergence to a deterministic first-order stationary point.
* `TeamStochasticGame.isNashEquilibrium_of_isFirstOrderStationary_of_avgReward_const`,
  `TeamStochasticGame.mvMapi_converges_to_NE_of_avgReward_const`:
  convergence of MV-MAPI to a deterministic Nash equilibrium when $\eta^{\bm{\mu}}$ is constant.
* `Papers.arxiv_2503_22779.exists_stationary_not_isLocalNE_and_saddle_escape`:
  concrete two-agent, two-state ergodic MV-TSG witnessing a deterministic first-order stationary
  fixed point of MV-MAPI that is not a local Nash equilibrium and admits strict improvement via a
  zero-derivative unilateral update with distinct average reward.

## Source correspondence

`main.tex` (`arXiv:2503.22779v3`):
* Algorithm `\label{alg:MVMAPI}` & Equation `\label{eq:max}`: `mvMapiAgentAction`,
  `mvMapiAgentUpdate`, `mvMapiSweep`, `mvMapiIter`.
* Theorem `\label{threm:MAPI_convergence}`: `mvMapi_convergence`.
* Remark (Section 3.2) & Corollary `\label{coro:escape_saddle}`:
  `exists_stationary_not_isLocalNE_and_saddle_escape`.
* Corollary `\label{coro:eq_eta_NE}`:
  `isNashEquilibrium_of_isFirstOrderStationary_of_avgReward_const`,
  `mvMapi_converges_to_NE_of_avgReward_const`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2503_22779

section AgentExpectedAdvantage

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Nonempty S]
  {A : ι → Type*} [∀ i, Fintype (A i)] (G : TeamStochasticGame ι S A)

/-- Unilateral expected surrogate advantage
$\mathbb{E}_{\bm{a}_{-i} \sim \bm{\mu}_{-i}}[A_f^{\bm{\mu}}(s, a_i, \bm{a}_{-i})]$ for agent `i`,
state `s`, and action `ai`. -/
noncomputable def TeamStochasticGame.agentExpMvAdv (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) (i : ι) (s : S) (ai : A i) : ℝ :=
  let _ := Classical.decEq (A i)
  ∑ a : ∀ j, A j,
    (if a i = ai then ∏ j ∈ Finset.univ.erase i, μ j s (a j) else 0) * G.mvAdv β hG μ s a

lemma TeamStochasticGame.agentExpMvAdv_def (β : ℝ) (hG : G.IsErgodic) (μ : JointPolicy ι S A)
    (i : ι) (s : S) (ai : A i) :
    G.agentExpMvAdv β hG μ i s ai = let _ := Classical.decEq (A i)
      ∑ a : ∀ j, A j, (if a i = ai then ∏ j ∈ Finset.univ.erase i, μ j s (a j) else 0) *
        G.mvAdv β hG μ s a := rfl

lemma TeamStochasticGame.agentExpMvAdv_eq_sum (β : ℝ) (hG : G.IsErgodic) (μ : JointPolicy ι S A)
    (i : ι) [DecidableEq (A i)] (s : S) (ai : A i) :
    G.agentExpMvAdv β hG μ i s ai =
      ∑ a : ∀ j, A j,
        (if a i = ai then ∏ j ∈ Finset.univ.erase i, μ j s (a j) else 0) * G.mvAdv β hG μ s a := by
  rw [agentExpMvAdv_def]; exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> rfl

/-- Continuity of `agentExpMvAdv` in the joint policy `μ`. -/
theorem TeamStochasticGame.continuous_agentExpMvAdv (β : ℝ) (hG : G.IsErgodic) (i : ι) (s : S)
    (ai : A i) : Continuous (fun μ : JointPolicy ι S A ↦ G.agentExpMvAdv β hG μ i s ai) := by
  classical
  simp_rw [G.agentExpMvAdv_eq_sum β hG _ i s ai]
  refine continuous_finsetSum Finset.univ fun a _ ↦ Continuous.mul ?_ (G.continuous_mvAdv β hG s a)
  by_cases hai : a i = ai
  · simp only [hai, ↓reduceIte]
    exact continuous_finsetProd _ fun j _ ↦
      (AgentPolicy.continuous_apply s (a j)).comp (continuous_apply j)
  · simp only [hai, ↓reduceIte]; exact continuous_const

/-- Unilateral update decomposition of expected surrogate advantage at state `s`. -/
theorem TeamStochasticGame.sum_agentExpMvAdv_eq (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) (i : ι) (νi : AgentPolicy S (A i)) (s : S) :
    ∑ a : ∀ j, A j, (μ.update i νi).jointProb s a * G.mvAdv β hG μ s a =
      ∑ ai : A i, νi s ai * G.agentExpMvAdv β hG μ i s ai := by
  classical
  symm
  have hsplit : ∑ ai : A i, νi s ai * G.agentExpMvAdv β hG μ i s ai =
      ∑ a : ∀ j, A j, ∑ ai : A i, if a i = ai then
        (νi s ai * ∏ j ∈ Finset.univ.erase i, μ j s (a j)) * G.mvAdv β hG μ s a else 0 := by
    simp_rw [G.agentExpMvAdv_eq_sum β hG μ i s, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun ai _ ↦ by split_ifs <;> ring
  rw [hsplit]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, JointPolicy.jointProb_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), JointPolicy.update_apply_same]
  congr 2; exact (Finset.prod_congr rfl fun j hj ↦
    by rw [JointPolicy.update_apply_ne _ (Finset.ne_of_mem_erase hj)]).symm

/-- Evaluating the weighted sum of `agentExpMvAdv` against a deterministic agent policy `di`. -/
lemma TeamStochasticGame.sum_det_mul_agentExpMvAdv (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) (i : ι) [DecidableEq (A i)] (di : S → A i) (s : S) :
    ∑ ai : A i, AgentPolicy.det di s ai * G.agentExpMvAdv β hG μ i s ai =
      G.agentExpMvAdv β hG μ i s (di s) := by
  simp only [AgentPolicy.det_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- The expected unilateral surrogate advantage under `μ i` itself vanishes at every state. -/
theorem TeamStochasticGame.expected_agentExpMvAdv_eq_zero (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) (i : ι) (s : S) :
    ∑ ai : A i, μ i s ai * G.agentExpMvAdv β hG μ i s ai = 0 := by
  rw [← G.sum_agentExpMvAdv_eq β hG μ i (μ i) s, JointPolicy.update_self, G.expected_mvAdv_eq_zero]

/-- For a deterministic joint policy `d`, the unilateral expected surrogate advantage at its own
action `d i s` is zero. -/
@[simp] theorem TeamStochasticGame.agentExpMvAdv_det_self (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (d : DetJointPolicy ι S A) (i : ι) (s : S) :
    G.agentExpMvAdv β hG d.toJointPolicy i s (d i s) = 0 := by
  have h0 := G.expected_agentExpMvAdv_eq_zero β hG d.toJointPolicy i s
  change ∑ ai : A i, AgentPolicy.det (d i) s ai * G.agentExpMvAdv β hG d.toJointPolicy i s ai = 0
    at h0
  rwa [G.sum_det_mul_agentExpMvAdv] at h0

/-- First-order stationarity is equivalent to nonpositivity of every agent's unilateral expected
surrogate advantage across all states and actions. -/
theorem TeamStochasticGame.isFirstOrderStationary_iff_agentExpMvAdv_nonpos (β : ℝ)
    (hG : G.IsErgodic) (μ : JointPolicy ι S A) :
    G.IsFirstOrderStationary β hG μ ↔
      ∀ (i : ι) (s : S) (ai : A i), G.agentExpMvAdv β hG μ i s ai ≤ 0 := by
  classical
  rw [G.isFirstOrderStationary_iff]
  constructor
  · intro hstat i s ai
    let νi : AgentPolicy S (A i) :=
      { toFun t b := if t = s then (Pi.single ai (1 : ℝ) : A i → ℝ) b else μ i t b
        isProbDist t := by
          by_cases ht : t = s
          · subst ht; simpa using isProbDist_pi_single ai
          · have hfun : (fun b ↦ if t = s then (Pi.single ai (1 : ℝ) : A i → ℝ) b else μ i t b) =
                μ i t := funext fun b ↦ by simp [ht]
            rw [hfun]; exact (μ i).isProbDist t }
    have hle := hstat i νi; simp_rw [G.sum_agentExpMvAdv_eq β hG μ i νi] at hle
    have hrow (t : S) : G.stationary hG μ t * ∑ b : A i, νi t b * G.agentExpMvAdv β hG μ i t b =
        if t = s then G.stationary hG μ s * G.agentExpMvAdv β hG μ i s ai else 0 := by
      by_cases ht : t = s
      · subst ht
        have hν (b : A i) : νi t b = if b = ai then 1 else 0 := by
          change (if t = t then (Pi.single ai (1 : ℝ) : A i → ℝ) b else μ i t b) = _
          simp [Pi.single_apply]
        simp [hν, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
      · have hν (b : A i) : νi t b = μ i t b := by
          change (if t = s then (Pi.single ai (1 : ℝ) : A i → ℝ) b else μ i t b) = _; simp [ht]
        simp only [ht, ↓reduceIte]; simp_rw [hν]; rw [G.expected_agentExpMvAdv_eq_zero, mul_zero]
    simp_rw [hrow] at hle; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hle
    exact nonpos_of_mul_nonpos_right hle (G.stationary_pos hG μ s)
  · intro hle i μi; simp_rw [G.sum_agentExpMvAdv_eq β hG μ i μi]
    exact Finset.sum_nonpos fun s _ ↦ mul_nonpos_of_nonneg_of_nonpos (G.stationary_nonneg hG μ s)
      (Finset.sum_nonpos fun ai _ ↦ mul_nonpos_of_nonneg_of_nonpos (μi.nonneg s ai) (hle i s ai))

end AgentExpectedAdvantage

section DetUpdateLemma

/-- Embedding a unilateral deterministic policy update commutes with `DetJointPolicy.toJointPolicy`.
-/
@[simp, grind =] lemma DetJointPolicy.toJointPolicy_update {ι S : Type*} [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (d : DetJointPolicy ι S A)
    (i : ι) (di : S → A i) :
    DetJointPolicy.toJointPolicy (Function.update d i di) =
      d.toJointPolicy.update i (AgentPolicy.det di) := by
  ext j s a
  by_cases hji : j = i
  · subst hji
    change DetJointPolicy.toJointPolicy (Function.update d j di) j s a =
      (d.toJointPolicy.update j (AgentPolicy.det di) j) s a
    simp [DetJointPolicy.toJointPolicy_apply]
  · change DetJointPolicy.toJointPolicy (Function.update d i di) j s a =
      (d.toJointPolicy.update i (AgentPolicy.det di) j) s a
    simp [DetJointPolicy.toJointPolicy_apply, hji]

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

end DetUpdateLemma

section Algorithm1MvMapi

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Nonempty S]
  {A : ι → Type*} [∀ i, Fintype (A i)] (G : TeamStochasticGame ι S A)

/-- Deterministic action chosen by agent `i` at state `s` in one MV-MAPI policy improvement step:
keeps `d i s` on ties, otherwise chooses an action maximizing `G.agentExpMvAdv`. -/
noncomputable def TeamStochasticGame.mvMapiAgentAction (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (d : DetJointPolicy ι S A) (i : ι) (s : S) : A i :=
  let _ := Classical.decEq ℝ
  let hne : (Finset.univ : Finset (A i)).Nonempty := ⟨d i s, Finset.mem_univ _⟩
  let M : ℝ := Finset.univ.sup' hne (G.agentExpMvAdv β hG d.toJointPolicy i s)
  if G.agentExpMvAdv β hG d.toJointPolicy i s (d i s) = M then d i s
  else (Finset.exists_max_image (Finset.univ : Finset (A i))
    (G.agentExpMvAdv β hG d.toJointPolicy i s) hne).choose

lemma TeamStochasticGame.mvMapiAgentAction_def (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (d : DetJointPolicy ι S A) (i : ι) (s : S) :
    G.mvMapiAgentAction β hG d i s =
      let _ := Classical.decEq ℝ
      let hne : (Finset.univ : Finset (A i)).Nonempty := ⟨d i s, Finset.mem_univ _⟩
      let M : ℝ := Finset.univ.sup' hne (G.agentExpMvAdv β hG d.toJointPolicy i s)
      if G.agentExpMvAdv β hG d.toJointPolicy i s (d i s) = M then d i s
      else (Finset.exists_max_image (Finset.univ : Finset (A i))
        (G.agentExpMvAdv β hG d.toJointPolicy i s) hne).choose := rfl

private lemma mvMapiAgentAction_eq_ite (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (d : DetJointPolicy ι S A) (i : ι) (s : S) :
    let hne : (Finset.univ : Finset (A i)).Nonempty := ⟨d i s, Finset.mem_univ _⟩
    let M : ℝ := Finset.univ.sup' hne (G.agentExpMvAdv β hG d.toJointPolicy i s)
    G.mvMapiAgentAction β hG d i s =
      if G.agentExpMvAdv β hG d.toJointPolicy i s (d i s) = M then d i s
      else (Finset.exists_max_image (Finset.univ : Finset (A i))
        (G.agentExpMvAdv β hG d.toJointPolicy i s) hne).choose := by
  classical
  simp only [TeamStochasticGame.mvMapiAgentAction_def]

/-- `mvMapiAgentAction` achieves the maximum unilateral expected surrogate advantage at state `s`.
-/
lemma TeamStochasticGame.mvMapiAgentAction_max (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (d : DetJointPolicy ι S A) (i : ι) (s : S) (ai : A i) :
    G.agentExpMvAdv β hG d.toJointPolicy i s ai ≤
      G.agentExpMvAdv β hG d.toJointPolicy i s (G.mvMapiAgentAction β hG d i s) := by
  classical
  rw [mvMapiAgentAction_eq_ite G β hG d i s]; split_ifs with htie
  · rw [htie]; exact Finset.le_sup' (G.agentExpMvAdv β hG d.toJointPolicy i s) (Finset.mem_univ ai)
  · exact (Finset.exists_max_image (Finset.univ : Finset (A i))
      (G.agentExpMvAdv β hG d.toJointPolicy i s)
      ⟨d i s, Finset.mem_univ _⟩).choose_spec.2 ai (Finset.mem_univ ai)

/-- `mvMapiAgentAction` has nonnegative unilateral expected surrogate advantage at every state. -/
lemma TeamStochasticGame.agentExpMvAdv_mvMapiAgentAction_nonneg (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (d : DetJointPolicy ι S A) (i : ι) (s : S) :
    0 ≤ G.agentExpMvAdv β hG d.toJointPolicy i s (G.mvMapiAgentAction β hG d i s) := by
  simpa [G.agentExpMvAdv_det_self] using G.mvMapiAgentAction_max β hG d i s (d i s)

/-- At state `s`, `mvMapiAgentAction` keeps `d i s` iff no action has strictly positive unilateral
expected surrogate advantage. -/
lemma TeamStochasticGame.mvMapiAgentAction_eq_self_iff (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (d : DetJointPolicy ι S A) (i : ι) (s : S) :
    G.mvMapiAgentAction β hG d i s = d i s ↔
      ∀ ai : A i, G.agentExpMvAdv β hG d.toJointPolicy i s ai ≤ 0 := by
  classical
  constructor
  · intro heq ai; have hmax := G.mvMapiAgentAction_max β hG d i s ai
    rwa [heq, G.agentExpMvAdv_det_self] at hmax
  · intro hle
    let hne : (Finset.univ : Finset (A i)).Nonempty := ⟨d i s, Finset.mem_univ _⟩
    let M : ℝ := Finset.univ.sup' hne (G.agentExpMvAdv β hG d.toJointPolicy i s)
    have hM_le : M ≤ 0 := Finset.sup'_le hne _ fun ai _ ↦ hle ai
    have hM_ge : 0 ≤ M := by
      simpa [G.agentExpMvAdv_det_self] using
        Finset.le_sup' (G.agentExpMvAdv β hG d.toJointPolicy i s) (Finset.mem_univ (d i s))
    have htie : G.agentExpMvAdv β hG d.toJointPolicy i s (d i s) = M := by
      rw [G.agentExpMvAdv_det_self]; exact (le_antisymm hM_le hM_ge).symm
    rw [mvMapiAgentAction_eq_ite G β hG d i s, ite_eq_left_iff]
    exact fun hne_tie ↦ (hne_tie htie).elim

/-- Whenever `mvMapiAgentAction` changes agent `i`'s action at state `s`, the chosen action yields
strictly positive unilateral expected surrogate advantage. -/
lemma TeamStochasticGame.agentExpMvAdv_mvMapiAgentAction_pos_of_ne (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (d : DetJointPolicy ι S A) (i : ι) (s : S)
    (hne : G.mvMapiAgentAction β hG d i s ≠ d i s) :
    0 < G.agentExpMvAdv β hG d.toJointPolicy i s (G.mvMapiAgentAction β hG d i s) := by
  have hnot := mt (G.mvMapiAgentAction_eq_self_iff β hG d i s).mpr hne
  push Not at hnot; obtain ⟨ai, hai⟩ := hnot
  exact lt_of_lt_of_le hai (G.mvMapiAgentAction_max β hG d i s ai)

/-- One single-agent MV-MAPI policy improvement update replacing agent `i`'s deterministic policy
by `G.mvMapiAgentAction β hG d i`. -/
noncomputable def TeamStochasticGame.mvMapiAgentUpdate (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (d : DetJointPolicy ι S A) (i : ι) : DetJointPolicy ι S A :=
  Function.update d i (G.mvMapiAgentAction β hG d i)

lemma TeamStochasticGame.mvMapiAgentUpdate_def (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (d : DetJointPolicy ι S A) (i : ι) :
    G.mvMapiAgentUpdate β hG d i = Function.update d i (G.mvMapiAgentAction β hG d i) := rfl

@[simp, grind =] lemma TeamStochasticGame.mvMapiAgentUpdate_apply_same (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (d : DetJointPolicy ι S A) (i : ι) :
    G.mvMapiAgentUpdate β hG d i i = G.mvMapiAgentAction β hG d i := by
  rw [mvMapiAgentUpdate_def, Function.update_self]

@[simp, grind =] lemma TeamStochasticGame.mvMapiAgentUpdate_apply_ne (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (d : DetJointPolicy ι S A) {i j : ι} (hji : j ≠ i) :
    G.mvMapiAgentUpdate β hG d i j = d j := by
  rw [mvMapiAgentUpdate_def, Function.update_of_ne hji]

/-- A single-agent MV-MAPI update leaves `d` unchanged iff agent `i` has nonpositive unilateral
expected surrogate advantage at all states and actions. -/
theorem TeamStochasticGame.mvMapiAgentUpdate_eq_iff (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (d : DetJointPolicy ι S A) (i : ι) :
    G.mvMapiAgentUpdate β hG d i = d ↔
      ∀ (s : S) (ai : A i), G.agentExpMvAdv β hG d.toJointPolicy i s ai ≤ 0 := by
  constructor
  · intro heq s ai
    have hs : G.mvMapiAgentAction β hG d i s = d i s := by
      simpa [mvMapiAgentUpdate_apply_same] using congrFun (congrFun heq i) s
    exact (G.mvMapiAgentAction_eq_self_iff β hG d i s).mp hs ai
  · intro hle; ext j s; by_cases hji : j = i
    · subst hji; rw [mvMapiAgentUpdate_apply_same]
      exact (G.mvMapiAgentAction_eq_self_iff β hG d j s).mpr (hle s)
    · rw [mvMapiAgentUpdate_apply_ne G β hG d hji]

private lemma mvMapiAgentUpdate_row_adv (β : ℝ) (hG : G.IsErgodic) [∀ i, DecidableEq (A i)]
    (d : DetJointPolicy ι S A) (i : ι) (s : S) :
    ∑ a : ∀ j, A j, (G.mvMapiAgentUpdate β hG d i).toJointPolicy.jointProb s a *
        G.mvAdv β hG d.toJointPolicy s a =
      G.agentExpMvAdv β hG d.toJointPolicy i s (G.mvMapiAgentAction β hG d i s) := by
  change ∑ a : ∀ j, A j, (DetJointPolicy.toJointPolicy (Function.update d i
    (G.mvMapiAgentAction β hG d i))).jointProb s a * G.mvAdv β hG d.toJointPolicy s a = _
  rw [DetJointPolicy.toJointPolicy_update, G.sum_agentExpMvAdv_eq, G.sum_det_mul_agentExpMvAdv]

/-- Each single-agent MV-MAPI update monotonically improves `mvPerf` when `0 ≤ β`. -/
theorem TeamStochasticGame.mvPerf_le_mvMapiAgentUpdate (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (hβ : 0 ≤ β) (d : DetJointPolicy ι S A) (i : ι) :
    G.mvPerf β hG d.toJointPolicy ≤ G.mvPerf β hG (G.mvMapiAgentUpdate β hG d i).toJointPolicy := by
  let d' := G.mvMapiAgentUpdate β hG d i
  have hdiff := G.mvPerf_difference β hG d.toJointPolicy d'.toJointPolicy
  dsimp only [d'] at hdiff; simp_rw [mvMapiAgentUpdate_row_adv G β hG d i] at hdiff
  have h1 : 0 ≤ ∑ s : S, G.stationary hG d'.toJointPolicy s *
      G.agentExpMvAdv β hG d.toJointPolicy i s (G.mvMapiAgentAction β hG d i s) :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (G.stationary_nonneg hG d'.toJointPolicy s)
      (G.agentExpMvAdv_mvMapiAgentAction_nonneg β hG d i s)
  linarith [mul_nonneg hβ
    (sq_nonneg (G.avgReward hG d'.toJointPolicy - G.avgReward hG d.toJointPolicy))]

/-- If a single-agent MV-MAPI update changes `d`, it strictly increases `mvPerf` when `0 ≤ β`. -/
theorem TeamStochasticGame.mvPerf_lt_mvMapiAgentUpdate_of_ne (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (hβ : 0 ≤ β) (d : DetJointPolicy ι S A) (i : ι)
    (hne : G.mvMapiAgentUpdate β hG d i ≠ d) :
    G.mvPerf β hG d.toJointPolicy < G.mvPerf β hG (G.mvMapiAgentUpdate β hG d i).toJointPolicy := by
  let d' := G.mvMapiAgentUpdate β hG d i
  have hnot := mt (G.mvMapiAgentUpdate_eq_iff β hG d i).mpr hne
  push Not at hnot; obtain ⟨s₀, ai₀, _⟩ := hnot
  have hs₀_ne : G.mvMapiAgentAction β hG d i s₀ ≠ d i s₀ := fun heq ↦ by
    linarith [(G.mvMapiAgentAction_eq_self_iff β hG d i s₀).mp heq ai₀]
  have hdiff := G.mvPerf_difference β hG d.toJointPolicy d'.toJointPolicy
  dsimp only [d'] at hdiff; simp_rw [mvMapiAgentUpdate_row_adv G β hG d i] at hdiff
  have hpos_s₀ : 0 < G.stationary hG d'.toJointPolicy s₀ *
      G.agentExpMvAdv β hG d.toJointPolicy i s₀ (G.mvMapiAgentAction β hG d i s₀) :=
    mul_pos (G.stationary_pos hG d'.toJointPolicy s₀)
      (G.agentExpMvAdv_mvMapiAgentAction_pos_of_ne β hG d i s₀ hs₀_ne)
  have h1 : 0 < ∑ s : S, G.stationary hG d'.toJointPolicy s *
      G.agentExpMvAdv β hG d.toJointPolicy i s (G.mvMapiAgentAction β hG d i s) :=
    lt_of_lt_of_le hpos_s₀ (Finset.single_le_sum (fun s _ ↦
      mul_nonneg (G.stationary_nonneg hG d'.toJointPolicy s)
        (G.agentExpMvAdv_mvMapiAgentAction_nonneg β hG d i s)) (Finset.mem_univ s₀))
  linarith [mul_nonneg hβ
    (sq_nonneg (G.avgReward hG d'.toJointPolicy - G.avgReward hG d.toJointPolicy))]

/-- One sequential sweep of MV-MAPI updates along agent list `order`. -/
noncomputable def TeamStochasticGame.mvMapiSweep (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (order : List ι) (d : DetJointPolicy ι S A) :
    DetJointPolicy ι S A :=
  order.foldl (fun curr i ↦ G.mvMapiAgentUpdate β hG curr i) d

lemma TeamStochasticGame.mvMapiSweep_def (β : ℝ) (hG : G.IsErgodic) [∀ i, DecidableEq (A i)]
    (order : List ι) (d : DetJointPolicy ι S A) :
    G.mvMapiSweep β hG order d =
      order.foldl (fun curr i ↦ G.mvMapiAgentUpdate β hG curr i) d := rfl

@[simp] lemma TeamStochasticGame.mvMapiSweep_nil (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (d : DetJointPolicy ι S A) : G.mvMapiSweep β hG [] d = d := rfl

@[simp] lemma TeamStochasticGame.mvMapiSweep_cons (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (i : ι) (rest : List ι) (d : DetJointPolicy ι S A) :
    G.mvMapiSweep β hG (i :: rest) d =
      G.mvMapiSweep β hG rest (G.mvMapiAgentUpdate β hG d i) := rfl

/-- An MV-MAPI sweep monotonically improves `mvPerf` when `0 ≤ β`. -/
theorem TeamStochasticGame.mvPerf_le_mvMapiSweep (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (hβ : 0 ≤ β) (order : List ι) (d : DetJointPolicy ι S A) :
    G.mvPerf β hG d.toJointPolicy ≤ G.mvPerf β hG (G.mvMapiSweep β hG order d).toJointPolicy := by
  induction order generalizing d with
  | nil => simp
  | cons i _ ih => exact (G.mvPerf_le_mvMapiAgentUpdate β hG hβ d i).trans (ih _)

/-- If an MV-MAPI sweep changes `d`, then `mvPerf` strictly increases when `0 ≤ β`. -/
theorem TeamStochasticGame.mvPerf_lt_mvMapiSweep_of_ne (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (hβ : 0 ≤ β) (order : List ι) (d : DetJointPolicy ι S A)
    (hne : G.mvMapiSweep β hG order d ≠ d) :
    G.mvPerf β hG d.toJointPolicy < G.mvPerf β hG (G.mvMapiSweep β hG order d).toJointPolicy := by
  induction order generalizing d with
  | nil => exact (hne rfl).elim
  | cons i rest ih =>
    by_cases h1 : G.mvMapiAgentUpdate β hG d i = d
    · rw [mvMapiSweep_cons, h1] at hne ⊢; exact ih d hne
    · exact (G.mvPerf_lt_mvMapiAgentUpdate_of_ne β hG hβ d i h1).trans_le
        (G.mvPerf_le_mvMapiSweep β hG hβ rest _)

/-- If an MV-MAPI sweep fixes `d`, then every individual agent in `order` is already fixed at `d`.
-/
lemma TeamStochasticGame.mvMapiAgentUpdate_eq_of_mvMapiSweep_eq (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (hβ : 0 ≤ β) (order : List ι) (d : DetJointPolicy ι S A)
    (heq : G.mvMapiSweep β hG order d = d) {i : ι} (hi : i ∈ order) :
    G.mvMapiAgentUpdate β hG d i = d := by
  induction order generalizing d with
  | nil => simp at hi
  | cons j rest ih =>
    have hhead : G.mvMapiAgentUpdate β hG d j = d := by
      by_contra hne
      have hlt := G.mvPerf_lt_mvMapiAgentUpdate_of_ne β hG hβ d j hne
      have hle := G.mvPerf_le_mvMapiSweep β hG hβ rest (G.mvMapiAgentUpdate β hG d j)
      rw [← mvMapiSweep_cons, heq] at hle; linarith
    rcases List.mem_cons.mp hi with rfl | hrest
    · exact hhead
    · rw [mvMapiSweep_cons, hhead] at heq; exact ih d heq hrest

/-- If an MV-MAPI sweep over any exhaustive agent list `order` fixes `d`, then `d.toJointPolicy`
is first-order stationary. -/
theorem TeamStochasticGame.isFirstOrderStationary_of_mvMapiSweep_eq (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (hβ : 0 ≤ β) (order : List ι) (hord : ∀ i : ι, i ∈ order)
    (d : DetJointPolicy ι S A) (heq : G.mvMapiSweep β hG order d = d) :
    G.IsFirstOrderStationary β hG d.toJointPolicy := by
  rw [G.isFirstOrderStationary_iff_agentExpMvAdv_nonpos]
  exact fun i s ai ↦ (G.mvMapiAgentUpdate_eq_iff β hG d i).mp
    (G.mvMapiAgentUpdate_eq_of_mvMapiSweep_eq β hG hβ order d heq (hord i)) s ai

/-- If every single-agent MV-MAPI update fixes `d`, then every sweep fixes `d`. -/
lemma TeamStochasticGame.mvMapiSweep_eq_self_of_forall_update_eq (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (d : DetJointPolicy ι S A)
    (hfix : ∀ i : ι, G.mvMapiAgentUpdate β hG d i = d) (order : List ι) :
    G.mvMapiSweep β hG order d = d := by
  induction order with | nil => rfl | cons j _ ih => rw [G.mvMapiSweep_cons, hfix j, ih]

/-- Infinite sequence of MV-MAPI iterates starting from `d₀` under outer agent-order schedule
`orders`. -/
noncomputable def TeamStochasticGame.mvMapiIter (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (orders : ℕ → List ι) (d₀ : DetJointPolicy ι S A)
    (k : ℕ) : DetJointPolicy ι S A :=
  Nat.rec d₀ (fun m curr ↦ G.mvMapiSweep β hG (orders m) curr) k

@[simp] lemma TeamStochasticGame.mvMapiIter_zero (β : ℝ) (hG : G.IsErgodic) [∀ i, DecidableEq (A i)]
    (orders : ℕ → List ι) (d₀ : DetJointPolicy ι S A) :
    G.mvMapiIter β hG orders d₀ 0 = d₀ := rfl

@[simp] lemma TeamStochasticGame.mvMapiIter_succ (β : ℝ) (hG : G.IsErgodic) [∀ i, DecidableEq (A i)]
    (orders : ℕ → List ι) (d₀ : DetJointPolicy ι S A) (k : ℕ) :
    G.mvMapiIter β hG orders d₀ (k + 1) =
      G.mvMapiSweep β hG (orders k) (G.mvMapiIter β hG orders d₀ k) := rfl

/-- `mvPerf` is nondecreasing at every outer iteration of MV-MAPI when `0 ≤ β`. -/
lemma TeamStochasticGame.mvPerf_le_mvMapiIter_succ (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (hβ : 0 ≤ β) (orders : ℕ → List ι) (d₀ : DetJointPolicy ι S A)
    (k : ℕ) : G.mvPerf β hG (G.mvMapiIter β hG orders d₀ k).toJointPolicy ≤
      G.mvPerf β hG (G.mvMapiIter β hG orders d₀ (k + 1)).toJointPolicy :=
  G.mvPerf_le_mvMapiSweep β hG hβ (orders k) _

/-- `mvPerf` strictly increases at every non-stationary MV-MAPI step when `0 ≤ β`. -/
lemma TeamStochasticGame.mvPerf_lt_mvMapiIter_succ_of_ne (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (hβ : 0 ≤ β) (orders : ℕ → List ι) (d₀ : DetJointPolicy ι S A)
    {k : ℕ} (hne : G.mvMapiIter β hG orders d₀ (k + 1) ≠ G.mvMapiIter β hG orders d₀ k) :
    G.mvPerf β hG (G.mvMapiIter β hG orders d₀ k).toJointPolicy <
      G.mvPerf β hG (G.mvMapiIter β hG orders d₀ (k + 1)).toJointPolicy :=
  G.mvPerf_lt_mvMapiSweep_of_ne β hG hβ (orders k) _ hne

/-- `mvPerf` along `mvMapiIter` is monotone when `0 ≤ β`. -/
theorem TeamStochasticGame.monotone_mvPerf_mvMapiIter (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (hβ : 0 ≤ β) (orders : ℕ → List ι) (d₀ : DetJointPolicy ι S A) :
    Monotone (fun k ↦ G.mvPerf β hG (G.mvMapiIter β hG orders d₀ k).toJointPolicy) :=
  monotone_nat_of_le_succ (G.mvPerf_le_mvMapiIter_succ β hG hβ orders d₀)

/-- Finite-step monotonic convergence of MV-MAPI: for `0 ≤ β` and any exhaustive agent schedule,
MV-MAPI monotonically increases `mvPerf` (strictly before stabilization) and reaches a
deterministic first-order stationary fixed point in at most `|𝒟|` outer sweeps. -/
theorem TeamStochasticGame.mvMapi_convergence (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (hβ : 0 ≤ β) (orders : ℕ → List ι)
    (hord : ∀ k (i : ι), i ∈ orders k) (d₀ : DetJointPolicy ι S A) :
    (∀ k : ℕ, G.mvPerf β hG (G.mvMapiIter β hG orders d₀ k).toJointPolicy ≤
      G.mvPerf β hG (G.mvMapiIter β hG orders d₀ (k + 1)).toJointPolicy) ∧
    (∀ k : ℕ, G.mvMapiIter β hG orders d₀ (k + 1) ≠ G.mvMapiIter β hG orders d₀ k →
      G.mvPerf β hG (G.mvMapiIter β hG orders d₀ k).toJointPolicy <
        G.mvPerf β hG (G.mvMapiIter β hG orders d₀ (k + 1)).toJointPolicy) ∧
    ∃ K ≤ Fintype.card (DetJointPolicy ι S A),
      (∀ k ≥ K, G.mvMapiIter β hG orders d₀ k = G.mvMapiIter β hG orders d₀ K) ∧
      G.IsFirstOrderStationary β hG (G.mvMapiIter β hG orders d₀ K).toJointPolicy := by
  refine ⟨G.mvPerf_le_mvMapiIter_succ β hG hβ orders d₀,
    fun _ hne ↦ G.mvPerf_lt_mvMapiIter_succ_of_ne β hG hβ orders d₀ hne, ?_⟩
  let seq := G.mvMapiIter β hG orders d₀
  have hex : ∃ K < Fintype.card (DetJointPolicy ι S A), seq (K + 1) = seq K := by
    by_contra hnone; push Not at hnone
    exact not_forall_lt_card_lt seq (fun d ↦ G.mvPerf β hG d.toJointPolicy)
      fun k hk ↦ G.mvPerf_lt_mvMapiIter_succ_of_ne β hG hβ orders d₀ (hnone k hk)
  obtain ⟨K, hKN, hfix⟩ := hex
  have hfix_sweep : G.mvMapiSweep β hG (orders K) (seq K) = seq K := hfix
  have hstat := G.isFirstOrderStationary_of_mvMapiSweep_eq β hG hβ (orders K) (hord K) _ hfix_sweep
  have hupd (i : ι) := G.mvMapiAgentUpdate_eq_of_mvMapiSweep_eq β hG hβ (orders K) _
    hfix_sweep (hord K i)
  have hstay (m : ℕ) : seq (K + m) = seq K := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← add_assoc]; change G.mvMapiSweep β hG (orders (K + m)) (seq (K + m)) = seq K
      rw [ih]; exact mvMapiSweep_eq_self_of_forall_update_eq G β hG (seq K) hupd _
  exact ⟨K, hKN.le, fun k hk ↦ by rw [← Nat.add_sub_of_le hk]; exact hstay (k - K), hstat⟩

end Algorithm1MvMapi

section ConstantAverageReward

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Nonempty S]
  {A : ι → Type*} [∀ i, Fintype (A i)] (G : TeamStochasticGame ι S A)

/-- If a joint policy `μstar` is first-order stationary and all joint policies share the same
long-run average reward, then `μstar` is a Nash equilibrium (for any `β : ℝ`). -/
theorem TeamStochasticGame.isNashEquilibrium_of_isFirstOrderStationary_of_avgReward_const
    (β : ℝ) (hG : G.IsErgodic) (μstar : JointPolicy ι S A)
    (hstat : G.IsFirstOrderStationary β hG μstar)
    (havg : ∀ μ : JointPolicy ι S A, G.avgReward hG μ = G.avgReward hG μstar) :
    G.IsNashEquilibrium β hG μstar := by
  intro i μi
  have hdiff := G.mvPerf_difference β hG μstar (μstar.update i μi)
  rw [havg (μstar.update i μi), sub_self, sq, mul_zero, mul_zero, add_zero] at hdiff
  have hnonpos := (G.isFirstOrderStationary_iff_agentExpMvAdv_nonpos β hG μstar).mp hstat
  have hle : ∑ s : S, G.stationary hG (μstar.update i μi) s *
      ∑ a : ∀ j, A j, (μstar.update i μi).jointProb s a * G.mvAdv β hG μstar s a ≤ 0 := by
    simp_rw [G.sum_agentExpMvAdv_eq β hG μstar i μi]
    exact Finset.sum_nonpos fun s _ ↦ mul_nonpos_of_nonneg_of_nonpos
      (G.stationary_nonneg hG (μstar.update i μi) s) (Finset.sum_nonpos fun ai _ ↦
        mul_nonpos_of_nonneg_of_nonpos (μi.nonneg s ai) (hnonpos i s ai))
  linarith

/-- When `0 ≤ β` and the long-run average reward `η` is constant across all joint policies,
MV-MAPI converges in at most `|𝒟|` outer sweeps to a deterministic Nash equilibrium. -/
theorem TeamStochasticGame.mvMapi_converges_to_NE_of_avgReward_const (β : ℝ) (hG : G.IsErgodic)
    [∀ i, DecidableEq (A i)] (hβ : 0 ≤ β)
    (havg : ∀ μ₁ μ₂ : JointPolicy ι S A, G.avgReward hG μ₁ = G.avgReward hG μ₂)
    (orders : ℕ → List ι) (hord : ∀ k (i : ι), i ∈ orders k) (d₀ : DetJointPolicy ι S A) :
    ∃ K ≤ Fintype.card (DetJointPolicy ι S A),
      (∀ k ≥ K, G.mvMapiIter β hG orders d₀ k = G.mvMapiIter β hG orders d₀ K) ∧
      G.IsNashEquilibrium β hG (G.mvMapiIter β hG orders d₀ K).toJointPolicy := by
  obtain ⟨_, _, K, hK, hfix, hstat⟩ := G.mvMapi_convergence β hG hβ orders hord d₀
  exact ⟨K, hK, hfix,
    G.isNashEquilibrium_of_isFirstOrderStationary_of_avgReward_const β hG _ hstat fun μ ↦ havg μ _⟩

end ConstantAverageReward

section SaddlePointEscapeWitness

private noncomputable def saddleGame : TeamStochasticGame (Fin 2) (Fin 2) (fun _ ↦ Bool) where
  transition _ _ _ := 1 / 2
  isProbDist_transition _ _ := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp⟩
  reward _ a := if a 0 then 2 else 1

private lemma saddleGame_isErgodic : saddleGame.IsErgodic := fun μ ↦ by
  have hnn := (saddleGame.isStochasticMatrix_transitionMatrix μ).nonneg
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
  intro s s'
  refine ⟨1, Nat.zero_lt_one, ?_⟩
  rw [pow_one, TeamStochasticGame.transitionMatrix_apply]
  change 0 < ∑ a : Fin 2 → Bool, μ.jointProb s a * (1 / 2 : ℝ)
  rw [← Finset.sum_mul, μ.sum_jointProb_eq_one s, one_mul]
  norm_num

private lemma saddleGame_reward_eq (s : Fin 2) (a : Fin 2 → Bool) :
    saddleGame.reward s a = 1 + if a 0 = true then 1 else 0 := by
  change (if a 0 then (2 : ℝ) else 1) = _
  cases a 0 <;> norm_num

private lemma saddleGame_avgReward_of_const
    (μ : JointPolicy (Fin 2) (Fin 2) (fun _ ↦ Bool)) {p : ℝ}
    (hp : ∀ s : Fin 2, μ 0 s true = p) :
    saddleGame.avgReward saddleGame_isErgodic μ = 1 + p := by
  have hexp (s : Fin 2) : saddleGame.expectedReward μ s = 1 + p := by
    have hsum_true : ∑ a : Fin 2 → Bool,
        μ.jointProb s a * (if a 0 = true then (1 : ℝ) else 0) = p := by
      have hfac (a : Fin 2 → Bool) :
          μ.jointProb s a * (if a 0 = true then (1 : ℝ) else 0) =
            (μ 0 s (a 0) * if a 0 = true then (1 : ℝ) else 0) * μ 1 s (a 1) := by
        rw [JointPolicy.jointProb_apply, Fin.prod_univ_two]; ring
      simp_rw [hfac]
      let g : Fin 2 → Bool → ℝ := fun i b ↦
        if i = 0 then μ 0 s b * (if b = true then 1 else 0) else μ 1 s b
      have hg (a : Fin 2 → Bool) :
          (μ 0 s (a 0) * if a 0 = true then (1 : ℝ) else 0) * μ 1 s (a 1) =
            ∏ i : Fin 2, g i (a i) := by
        rw [Fin.prod_univ_two]; simp [g]
      simp_rw [hg, ← Fintype.prod_sum, Fin.prod_univ_two]
      have h1 : ∑ b : Bool, g 1 b = 1 := by simpa [g] using (μ 1).sum_eq_one s
      rw [h1, mul_one]; simp [g, hp s]
    rw [TeamStochasticGame.expectedReward_apply]
    simp_rw [saddleGame_reward_eq, mul_add, mul_one, Finset.sum_add_distrib,
      μ.sum_jointProb_eq_one s, hsum_true]
  change ∑ s : Fin 2, saddleGame.stationary saddleGame_isErgodic μ s *
    saddleGame.expectedReward μ s = 1 + p
  simp_rw [hexp, ← Finset.sum_mul, saddleGame.sum_stationary_eq_one, one_mul]

/-- Concrete two-agent, two-state ergodic MV-TSG (`β = 1`) exhibiting a deterministic joint policy
`d₀` that is a fixed point of MV-MAPI and first-order stationary, yet fails to be a local Nash
equilibrium and satisfies all hypotheses of saddle-point escaping (`derivWithin = 0` and distinct
average reward, yielding strict improvement in `mvPerf`). -/
theorem exists_stationary_not_isLocalNE_and_saddle_escape :
    ∃ (G : TeamStochasticGame (Fin 2) (Fin 2) (fun _ ↦ Bool)) (hG : G.IsErgodic)
      (d₀ : DetJointPolicy (Fin 2) (Fin 2) (fun _ ↦ Bool)) (μ₀' : AgentPolicy (Fin 2) Bool),
      G.mvMapiSweep 1 hG [0, 1] d₀ = d₀ ∧
      G.IsFirstOrderStationary 1 hG d₀.toJointPolicy ∧
      ¬ G.IsLocalNE 1 hG d₀.toJointPolicy ∧
      derivWithin (G.mvPerfMix 1 hG d₀.toJointPolicy (d₀.toJointPolicy.update 0 μ₀'))
        (Set.Icc (0 : ℝ) 1) 0 = 0 ∧
      G.avgReward hG (d₀.toJointPolicy.update 0 μ₀') ≠ G.avgReward hG d₀.toJointPolicy ∧
      G.mvPerf 1 hG d₀.toJointPolicy < G.mvPerf 1 hG (d₀.toJointPolicy.update 0 μ₀') := by
  let d₀ : DetJointPolicy (Fin 2) (Fin 2) (fun _ ↦ Bool) := fun _ _ ↦ false
  let μ₀' : AgentPolicy (Fin 2) Bool := AgentPolicy.det (fun _ ↦ true)
  have havg0 : saddleGame.avgReward saddleGame_isErgodic d₀.toJointPolicy = 1 := by
    simpa using saddleGame_avgReward_of_const d₀.toJointPolicy (p := 0) fun s ↦ by
      simp [DetJointPolicy.toJointPolicy_apply, d₀]
  have havg1 : saddleGame.avgReward saddleGame_isErgodic (d₀.toJointPolicy.update 0 μ₀') = 2 := by
    have h1 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [← h1]
    exact saddleGame_avgReward_of_const (d₀.toJointPolicy.update 0 μ₀') (p := 1) fun s ↦ by
      simp [JointPolicy.update_apply_same, μ₀', AgentPolicy.det_apply]
  have havg_ne : saddleGame.avgReward saddleGame_isErgodic (d₀.toJointPolicy.update 0 μ₀') ≠
      saddleGame.avgReward saddleGame_isErgodic d₀.toJointPolicy := by
    rw [havg1, havg0]; norm_num
  have hsurr (s : Fin 2) (a : Fin 2 → Bool) :
      saddleGame.surrogateReward 1 saddleGame_isErgodic d₀.toJointPolicy s a = 1 := by
    rw [TeamStochasticGame.surrogateReward_def, havg0, saddleGame_reward_eq]
    split_ifs <;> ring
  have hexp_surr :
      saddleGame.expectedSurrogateReward 1 saddleGame_isErgodic d₀.toJointPolicy =
        (1 : Fin 2 → ℝ) := by
    ext s; rw [TeamStochasticGame.expectedSurrogateReward_def]
    simp_rw [hsurr, mul_one]; exact d₀.toJointPolicy.sum_jointProb_eq_one s
  have hperf0 : saddleGame.mvPerf 1 saddleGame_isErgodic d₀.toJointPolicy = 1 := by
    rw [saddleGame.mvPerf_eq_stationary_surrogate 1 saddleGame_isErgodic d₀.toJointPolicy,
      hexp_surr]
    simp
  have hval (s : Fin 2) :
      saddleGame.mvValue 1 saddleGame_isErgodic d₀.toJointPolicy s = 0 := by
    have hv : saddleGame.mvValue 1 saddleGame_isErgodic d₀.toJointPolicy = 0 := by
      rw [TeamStochasticGame.mvValue_def, hexp_surr]
      exact (saddleGame.isUnichainOf d₀.toJointPolicy.isProbDist_jointProb
        (saddleGame_isErgodic d₀.toJointPolicy)).deviationMatrix_mulVec_one
    exact congrFun hv s
  have hadv0 (s : Fin 2) (a : Fin 2 → Bool) :
      saddleGame.mvAdv 1 saddleGame_isErgodic d₀.toJointPolicy s a = 0 := by
    rw [TeamStochasticGame.mvAdv_def, TeamStochasticGame.mvQValue_def, hsurr, hperf0, hval]
    simp [hval]
  have haexp0 (i : Fin 2) (s : Fin 2) (ai : Bool) :
      saddleGame.agentExpMvAdv 1 saddleGame_isErgodic d₀.toJointPolicy i s ai = 0 := by
    rw [saddleGame.agentExpMvAdv_eq_sum 1 saddleGame_isErgodic d₀.toJointPolicy i s ai]
    simp [hadv0]
  have hstat : saddleGame.IsFirstOrderStationary 1 saddleGame_isErgodic d₀.toJointPolicy :=
    (saddleGame.isFirstOrderStationary_iff_agentExpMvAdv_nonpos 1 saddleGame_isErgodic
      d₀.toJointPolicy).mpr fun i s ai ↦ (haexp0 i s ai).le
  have hderiv : derivWithin (saddleGame.mvPerfMix 1 saddleGame_isErgodic d₀.toJointPolicy
      (d₀.toJointPolicy.update 0 μ₀')) (Set.Icc (0 : ℝ) 1) 0 = 0 := by
    rw [saddleGame.derivWithin_mvPerfMix_zero]
    simp [hadv0]
  refine ⟨saddleGame, saddleGame_isErgodic, d₀, μ₀', ?_, hstat, ?_, hderiv, havg_ne,
    saddleGame.mvPerf_lt_of_avgReward_ne_of_deriv_eq_zero 1 saddleGame_isErgodic
      d₀.toJointPolicy zero_le_one hstat 0 μ₀' hderiv havg_ne⟩
  · refine saddleGame.mvMapiSweep_eq_self_of_forall_update_eq 1 saddleGame_isErgodic d₀
      (fun i ↦ ?_) [0, 1]
    exact (saddleGame.mvMapiAgentUpdate_eq_iff 1 saddleGame_isErgodic d₀ i).mpr
      fun s ai ↦ (haexp0 i s ai).le
  · intro hLNE
    obtain ⟨δbar, hδbar, hconst⟩ :=
      (saddleGame.isLocalNE_iff_avgReward_const_on_zero_deriv 1 saddleGame_isErgodic
        d₀.toJointPolicy zero_le_one hstat).mp hLNE 0 μ₀' hderiv
    have hδ0 : 0 ≤ δbar := hδbar.1.le
    have hδ1 : δbar ≤ 1 := hδbar.2
    have heq := hconst δbar ⟨hδbar.1, le_rfl⟩ hδ0 hδ1
    have havgδ : saddleGame.avgReward saddleGame_isErgodic
        (d₀.toJointPolicy.update 0 ((d₀.toJointPolicy 0).mix μ₀' hδ0 hδ1)) = 1 + δbar :=
      saddleGame_avgReward_of_const _ (p := δbar) fun s ↦ by
        simp [JointPolicy.update_apply_same, AgentPolicy.mix_apply,
          DetJointPolicy.toJointPolicy_apply, d₀, μ₀', AgentPolicy.det_apply]
    linarith [hδbar.1]

end SaddlePointEscapeWitness

end Papers.arxiv_2503_22779
