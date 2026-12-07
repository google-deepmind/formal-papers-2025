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

public import PaperLib.Probability.MarkovChain.FundamentalMatrix
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Order.Compact

import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Basic

/-!
# Mean-Variance Team Stochastic Games: Problem Setting and Value Theory

This module formalizes the infinite-horizon discrete-time mean-variance team stochastic game
(MV-TSG) model, stationary policy spaces, induced Markov chains, Cesàro long-run mean, variance,
and mean-variance performance metrics, as well as the average-reward Poisson potential (`mvValue`),
action-value (`mvQValue`), and advantage (`mvAdv`) functions under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_22779.AgentPolicy`, `Papers.arxiv_2503_22779.JointPolicy`,
  `Papers.arxiv_2503_22779.DetJointPolicy`: stationary and deterministic decentralized policy
  spaces, with compact product topology (`instCompactSpaceAgentPolicy`) and simplex mixing
  (`AgentPolicy.mix`, `JointPolicy.prodMix`, `JointPolicy.mixJointAction`).
* `Papers.arxiv_2503_22779.TeamStochasticGame`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.IsErgodic`: five-tuple TSG carrier
  $\langle \mathcal{N}, \mathcal{S}, \mathcal{A}, P, r \rangle$, induced stochastic transition
  matrices, and uniform irreducibility assumption.
* `Papers.arxiv_2503_22779.TeamStochasticGame.avgReward`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.longRunVar`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.mvPerf`: steady-state and Cesàro long-run
  mean, variance, and mean-variance performance.
* `Papers.arxiv_2503_22779.TeamStochasticGame.mvValue`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.mvQValue`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.mvAdv`: mean-zero deviation-matrix value function,
  Poisson equation, fundamental-matrix identity, and Cesàro / aperiodic series representations.

## Source correspondence

`main.tex` (`arXiv:2503.22779v3`):
* Section `\label{sec:preliminary}`: `TeamStochasticGame`, `AgentPolicy`, `JointPolicy`,
  `DetJointPolicy`, `TeamStochasticGame.IsErgodic`, `avgReward`, `longRunVar`, `mvPerf`,
  `surrogateReward`, `mvPerf_eq_stationary_surrogate`, `mvValue`,
  `mvQValue`, `mvAdv`,
  `poisson_eq_mvValue`, `mvValue_eq_fundamentalMatrix_sub`.

## Formalization Notes

* Equation `\label{eq:fund_matrix}` writes `Z *ᵥ f^μ` for `V_f^μ`, whereas `V_f^μ = D *ᵥ f^μ`
  defined by the infinite-horizon bias series satisfies `Z *ᵥ f^μ = V_f^μ + J^μ • 1`
  (`fundamentalMatrix_mulVec_surrogate_eq`, witnessed unequal whenever `J^μ ≠ 0` by
  `fundamentalMatrix_mulVec_ne_mvValue_counterexample`). Subtracting `J^μ • 1` gives the exact
  matrix formula `mvValue_eq_fundamentalMatrix_sub`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2503_22779

/-! ### Part 1: Individual and Joint Policy Spaces -/

section Policies

/-- Stationary policy $\mu_i : \mathcal{S} \to \Delta(\mathcal{A}_i)$ for an agent with action
space `A` on state space `S`. -/
@[ext]
structure AgentPolicy (S A : Type*) [Fintype A] where
  /-- Action probability mass function at each state. -/
  toFun : S → A → ℝ
  /-- At every state, action probabilities form a finite probability distribution. -/
  isProbDist : ∀ s : S, IsProbDist (toFun s)

/-- Coercion of a stationary `AgentPolicy` to its state-indexed action probability mass function. -/
instance (S A : Type*) [Fintype A] : FunLike (AgentPolicy S A) S (A → ℝ) where
  coe := AgentPolicy.toFun
  coe_injective := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ h
    congr 1

@[simp, grind =]
lemma AgentPolicy.coe_mk {S A : Type*} [Fintype A] (f : S → A → ℝ)
    (hf : ∀ s : S, IsProbDist (f s)) : ((⟨f, hf⟩ : AgentPolicy S A) : S → A → ℝ) = f :=
  rfl

/-- Every coordinate of an `AgentPolicy` is nonnegative. -/
lemma AgentPolicy.nonneg {S A : Type*} [Fintype A] (μ : AgentPolicy S A) (s : S) (a : A) :
    0 ≤ μ s a :=
  (μ.isProbDist s).nonneg a

/-- Every coordinate of an `AgentPolicy` is at most `1`. -/
lemma AgentPolicy.le_one {S A : Type*} [Fintype A] (μ : AgentPolicy S A) (s : S) (a : A) :
    μ s a ≤ 1 :=
  (μ.isProbDist s).le_one a

/-- At each state, the action probabilities of an `AgentPolicy` sum to `1`. -/
@[simp]
lemma AgentPolicy.sum_eq_one {S A : Type*} [Fintype A] (μ : AgentPolicy S A) (s : S) :
    ∑ a : A, μ s a = 1 :=
  (μ.isProbDist s).sum_eq_one

/-- Deterministic policy `d : S → A` embedded as an `AgentPolicy`. -/
def AgentPolicy.det {S A : Type*} [Fintype A] [DecidableEq A] (d : S → A) :
    AgentPolicy S A where
  toFun s := (Pi.single (d s) (1 : ℝ) : A → ℝ)
  isProbDist s := isProbDist_pi_single (d s)

@[simp, grind =]
lemma AgentPolicy.det_apply {S A : Type*} [Fintype A] [DecidableEq A] (d : S → A) (s : S)
    (a : A) : AgentPolicy.det d s a = if a = d s then 1 else 0 := by
  change (Pi.single (d s) (1 : ℝ) : A → ℝ) a = _
  simp [Pi.single_apply]

/-- Convex mixture `(1 - δ) μ + δ μ'` of two `AgentPolicy` elements for `δ ∈ [0, 1]`. -/
def AgentPolicy.mix {S A : Type*} [Fintype A] (μ μ' : AgentPolicy S A) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : AgentPolicy S A where
  toFun s a := (1 - δ) * μ s a + δ * μ' s a
  isProbDist s := by
    refine isProbDist_iff.mpr ⟨fun a ↦ ?_, ?_⟩
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hδ1) (μ.nonneg s a))
        (mul_nonneg hδ0 (μ'.nonneg s a))
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, μ.sum_eq_one, μ'.sum_eq_one]
      ring

@[simp, grind =]
lemma AgentPolicy.mix_apply {S A : Type*} [Fintype A] (μ μ' : AgentPolicy S A) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (s : S) (a : A) :
    μ.mix μ' hδ0 hδ1 s a = (1 - δ) * μ s a + δ * μ' s a :=
  rfl

/-- Product-subspace topology on `AgentPolicy S A` induced by coordinate evaluation `S → A → ℝ`. -/
instance {S A : Type*} [Fintype A] : TopologicalSpace (AgentPolicy S A) :=
  TopologicalSpace.induced (fun μ : AgentPolicy S A ↦ (μ : S → A → ℝ)) inferInstance

/-- Hausdorff separation on `AgentPolicy S A` inherited from `S → A → ℝ`. -/
instance {S A : Type*} [Fintype A] : T2Space (AgentPolicy S A) :=
  (Topology.IsEmbedding.mk ⟨rfl⟩ DFunLike.coe_injective).t2Space

lemma AgentPolicy.continuous_coe {S A : Type*} [Fintype A] :
    Continuous (fun μ : AgentPolicy S A ↦ (μ : S → A → ℝ)) :=
  continuous_induced_dom

lemma AgentPolicy.continuous_apply {S A : Type*} [Fintype A] (s : S) (a : A) :
    Continuous (fun μ : AgentPolicy S A ↦ μ s a) :=
  (_root_.continuous_apply (A := fun _ : A ↦ ℝ) a).comp
    ((_root_.continuous_apply (A := fun _ : S ↦ A → ℝ) s).comp AgentPolicy.continuous_coe)

/-- Compactness of `AgentPolicy S A` for finite state and action spaces as a product of simplices.
-/
instance {S A : Type*} [Finite S] [Fintype A] : CompactSpace (AgentPolicy S A) := by
  let _ : Fintype S := Fintype.ofFinite S
  let K : Set (S → A → ℝ) :=
    Set.pi Set.univ fun _ : S ↦ Set.pi Set.univ fun _ : A ↦ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont (s : S) (a : A) : Continuous (fun f : S → A → ℝ ↦ f s a) :=
    (_root_.continuous_apply (A := fun _ : A ↦ ℝ) a).comp
      (_root_.continuous_apply (A := fun _ : S ↦ A → ℝ) s)
  have hC1 : IsClosed {f : S → A → ℝ | ∀ s a, 0 ≤ f s a} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun s ↦ isClosed_iInter fun a ↦
      isClosed_le continuous_const (hcont s a)
  have hC2 : IsClosed {f : S → A → ℝ | ∀ s, ∑ a : A, f s a = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun s ↦
      isClosed_eq (continuous_finsetSum (Finset.univ : Finset A) fun a _ ↦ hcont s a)
        continuous_const
  have hC : IsClosed ({f : S → A → ℝ | ∀ s a, 0 ≤ f s a} ∩
      {f : S → A → ℝ | ∀ s, ∑ a : A, f s a = 1}) :=
    hC1.inter hC2
  let P : Set (S → A → ℝ) := {f | ∀ s, IsProbDist (f s)}
  have himg : Subtype.val '' (Set.univ : Set ↥P) =
      K ∩ ({f : S → A → ℝ | ∀ s a, 0 ≤ f s a} ∩
        {f : S → A → ℝ | ∀ s, ∑ a : A, f s a = 1}) := by
    ext f
    simp only [Set.image_univ, Subtype.range_coe_subtype, Set.mem_ofPred_eq, isProbDist_iff,
      Set.mem_inter_iff, K, Set.mem_univ_pi, Set.mem_Icc, P]
    refine ⟨fun h ↦ ⟨fun s a ↦ ⟨(h s).1 a, ?_⟩, fun s ↦ (h s).1, fun s ↦ (h s).2⟩,
      fun ⟨_, h1, h2⟩ s ↦ ⟨h1 s, h2 s⟩⟩
    rw [← (h s).2]
    exact Finset.single_le_sum (fun b _ ↦ (h s).1 b) (Finset.mem_univ a)
  let e : AgentPolicy S A ≃ₜ ↥P :=
    { toFun := fun μ ↦ ⟨μ, μ.isProbDist⟩
      invFun := fun f ↦ ⟨f.1, f.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_induced_rng.mpr continuous_induced_dom
      continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val }
  have hcompact : IsCompact (Set.univ : Set ↥P) :=
    (Topology.IsInducing.subtypeVal (t := P)).isCompact_iff.mpr
      (by rw [himg]; exact hK.inter_right hC)
  have : CompactSpace ↥P := ⟨hcompact⟩
  exact e.symm.compactSpace

/-- Nonemptiness of `AgentPolicy S A` when `A` is nonempty. -/
instance {S A : Type*} [Fintype A] [Nonempty A] : Nonempty (AgentPolicy S A) :=
  let ⟨a₀⟩ := ‹Nonempty A›
  ⟨let _ := Classical.decEq A; AgentPolicy.det (fun _ ↦ a₀)⟩

/-- Decentralized stationary joint policy $\bm{\mu} = (\mu_1, \dots, \mu_N) \in \mathcal{U}$. -/
abbrev JointPolicy (ι S : Type*) (A : ι → Type*) [∀ i, Fintype (A i)] : Type _ :=
  ∀ i : ι, AgentPolicy S (A i)

/-- Deterministic decentralized joint policy $\bm{d} = (d_1, \dots, d_N) \in \mathcal{D}$. -/
abbrev DetJointPolicy (ι S : Type*) (A : ι → Type*) : Type _ :=
  ∀ i : ι, S → A i

/-- Embedding of a deterministic joint policy into `JointPolicy`. -/
def DetJointPolicy.toJointPolicy {ι S : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (d : DetJointPolicy ι S A) :
    JointPolicy ι S A :=
  fun i ↦ AgentPolicy.det (d i)

@[simp, grind =]
lemma DetJointPolicy.toJointPolicy_apply {ι S : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (d : DetJointPolicy ι S A) (i : ι) (s : S)
    (a : A i) : d.toJointPolicy i s a = if a = d i s then 1 else 0 :=
  AgentPolicy.det_apply (d i) s a

/-- `DetJointPolicy.toJointPolicy` is injective. -/
lemma DetJointPolicy.toJointPolicy_injective {ι S : Type*} {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] :
    Function.Injective (DetJointPolicy.toJointPolicy (ι := ι) (S := S) (A := A)) := by
  intro d₁ d₂ h
  ext i s
  have h1 := DFunLike.congr_fun (congrFun h i) s
  have hval := congrFun h1 (d₁ i s)
  simp only [DetJointPolicy.toJointPolicy_apply, ↓reduceIte] at hval
  by_contra hne
  simp [hne] at hval

/-- Joint action probability
$\bm{\mu}(\bm{a} \mid s) = \prod_{i \in \mathcal{N}} \mu_i(a_i \mid s)$. -/
def JointPolicy.jointProb {ι S : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (μ : JointPolicy ι S A) (s : S) (a : ∀ i, A i) : ℝ :=
  ∏ i : ι, μ i s (a i)

lemma JointPolicy.jointProb_def {ι S : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (μ : JointPolicy ι S A) : JointPolicy.jointProb μ = fun s a ↦ ∏ i : ι, μ i s (a i) :=
  rfl

@[simp, grind =]
lemma JointPolicy.jointProb_apply {ι S : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (μ : JointPolicy ι S A) (s : S) (a : ∀ i, A i) :
    μ.jointProb s a = ∏ i : ι, μ i s (a i) :=
  rfl

/-- Unilateral update $(\mu'_i, \bm{\mu}_{-i})$ replacing agent `i`'s policy with `μi`. -/
def JointPolicy.update {ι S : Type*} [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (μ : JointPolicy ι S A) (i : ι) (μi : AgentPolicy S (A i)) : JointPolicy ι S A :=
  Function.update μ i μi

@[simp, grind =]
lemma JointPolicy.update_apply_same {ι S : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (μ : JointPolicy ι S A) (i : ι) (μi : AgentPolicy S (A i)) :
    μ.update i μi i = μi := by
  dsimp only [update]
  exact Function.update_self i μi μ

@[simp, grind =]
lemma JointPolicy.update_apply_ne {ι S : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (μ : JointPolicy ι S A) {i j : ι} (hij : j ≠ i)
    (μi : AgentPolicy S (A i)) : μ.update i μi j = μ j := by
  dsimp only [update]
  exact Function.update_of_ne hij μi μ

@[simp]
lemma JointPolicy.update_self {ι S : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (μ : JointPolicy ι S A) (i : ι) : μ.update i (μ i) = μ :=
  Function.update_eq_self i μ

/-- Componentwise product mixture `(δ_{\mu_1}^{\mu'_1}, ..., δ_{\mu_N}^{\mu'_N})`. -/
def JointPolicy.prodMix {ι S : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (μ μ' : JointPolicy ι S A) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : JointPolicy ι S A :=
  fun i ↦ (μ i).mix (μ' i) hδ0 hδ1

@[simp, grind =]
lemma JointPolicy.prodMix_apply {ι S : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    (μ μ' : JointPolicy ι S A) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : ι) :
    μ.prodMix μ' hδ0 hδ1 i = (μ i).mix (μ' i) hδ0 hδ1 :=
  rfl

/-- Centralized mixture `(1 - δ) \bm{\mu}(\bm{a} \mid s) + δ \bm{\mu}'(\bm{a} \mid s)`. -/
def JointPolicy.mixJointAction {ι S : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (μ μ' : JointPolicy ι S A) (δ : ℝ) (s : S) (a : ∀ i, A i) : ℝ :=
  (1 - δ) * μ.jointProb s a + δ * μ'.jointProb s a

lemma JointPolicy.mixJointAction_def {ι S : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (μ μ' : JointPolicy ι S A) (δ : ℝ) :
    μ.mixJointAction μ' δ = fun s a ↦ (1 - δ) * μ.jointProb s a + δ * μ'.jointProb s a :=
  rfl

@[simp, grind =]
lemma JointPolicy.mixJointAction_apply {ι S : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (μ μ' : JointPolicy ι S A) (δ : ℝ) (s : S) (a : ∀ i, A i) :
    μ.mixJointAction μ' δ s a = (1 - δ) * μ.jointProb s a + δ * μ'.jointProb s a :=
  rfl

lemma JointPolicy.jointProb_nonneg {ι S : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (μ : JointPolicy ι S A) (s : S) (a : ∀ i, A i) :
    0 ≤ μ.jointProb s a :=
  Finset.prod_nonneg fun i _ ↦ (μ i).nonneg s (a i)

lemma JointPolicy.sum_jointProb_eq_one {ι S : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ : JointPolicy ι S A) (s : S) :
    ∑ a : ∀ i, A i, μ.jointProb s a = 1 := by
  simp only [jointProb_apply, ← Fintype.prod_sum (fun i a ↦ μ i s a), AgentPolicy.sum_eq_one,
    Finset.prod_const_one]

/-- For every state `s`, `μ.jointProb s` is a finite probability distribution on joint actions. -/
lemma JointPolicy.isProbDist_jointProb {ι S : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (μ : JointPolicy ι S A) (s : S) : IsProbDist (μ.jointProb s) :=
  isProbDist_iff.mpr ⟨μ.jointProb_nonneg s, μ.sum_jointProb_eq_one s⟩

lemma JointPolicy.isProbDist_mixJointAction {ι S : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (μ μ' : JointPolicy ι S A) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (s : S) : IsProbDist (μ.mixJointAction μ' δ s) := by
  refine isProbDist_iff.mpr ⟨fun a ↦ ?_, ?_⟩
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hδ1) (μ.jointProb_nonneg s a))
      (mul_nonneg hδ0 (μ'.jointProb_nonneg s a))
  · simp only [mixJointAction_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      μ.sum_jointProb_eq_one, μ'.sum_jointProb_eq_one]
    ring

lemma JointPolicy.jointProb_toJointPolicy {ι S : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (d : DetJointPolicy ι S A)
    (s : S) (a : ∀ i, A i) :
    d.toJointPolicy.jointProb s a = if a = (fun i ↦ d i s) then 1 else 0 := by
  classical
  rw [jointProb_apply]
  simp_rw [DetJointPolicy.toJointPolicy_apply, Finset.prod_boole, Finset.mem_univ, forall_true_left]
  simp [funext_iff]

lemma JointPolicy.continuous_jointProb {ι S : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (s : S) (a : ∀ i, A i) :
    Continuous (fun μ : JointPolicy ι S A ↦ μ.jointProb s a) := by
  simp only [jointProb_def]
  exact continuous_finsetProd Finset.univ fun i _ ↦
    (AgentPolicy.continuous_apply s (a i)).comp (continuous_apply i)

end Policies

/-! ### Part 2: Team Stochastic Games, Induced Markov Chains, and Value Functions -/

section GameModel

/-- Infinite-horizon discrete-time team stochastic game $\langle \mathcal{N}, \mathcal{S},
\mathcal{A}, P, r \rangle$. -/
@[ext]
structure TeamStochasticGame (ι S : Type*) (A : ι → Type*) [Fintype S] where
  /-- State transition probabilities $P(s' \mid s, \bm{a})$. -/
  transition : S → (∀ i, A i) → S → ℝ
  /-- For every state and joint action, `transition s a` is a finite probability distribution. -/
  isProbDist_transition : ∀ s : S, ∀ a : ∀ i, A i, IsProbDist (transition s a)
  /-- Common reward function $r(s, \bm{a})$ shared by all agents. -/
  reward : S → (∀ i, A i) → ℝ

/-- Every convex combination `(1 - δ) • P₁ + δ • P₂` (`δ ∈ [0, 1]`) of irreducible matrices is
irreducible. -/
lemma isIrreducible_convex_combo {S : Type*} [Finite S] {P₁ P₂ : Matrix S S ℝ}
    (h₁ : P₁.IsIrreducible) (h₂ : P₂.IsIrreducible) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ((1 - δ) • P₁ + δ • P₂).IsIrreducible := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have hnn : ∀ s s', 0 ≤ ((1 - δ) • P₁ + δ • P₂) s s' := fun s s' ↦
    add_nonneg (mul_nonneg (sub_nonneg.mpr hδ1) (h₁.nonneg s s')) (mul_nonneg hδ0 (h₂.nonneg s s'))
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
  intro i j
  rcases eq_or_lt_of_le hδ1 with rfl | hδlt
  · rw [sub_self, zero_smul, zero_add, one_smul]
    exact (Matrix.isIrreducible_iff_exists_pow_pos h₂.nonneg).mp h₂ i j
  · obtain ⟨k, hk0, hkpos⟩ := (Matrix.isIrreducible_iff_exists_pow_pos h₁.nonneg).mp h₁ i j
    refine ⟨k, hk0, ?_⟩
    have hentry_le (s s' : S) : (1 - δ) * P₁ s s' ≤ ((1 - δ) • P₁ + δ • P₂) s s' :=
      le_add_of_nonneg_right (mul_nonneg hδ0 (h₂.nonneg s s'))
    have hpow_le : ∀ m : ℕ, ∀ s s' : S,
        ((1 - δ) ^ m) * (P₁ ^ m) s s' ≤ (((1 - δ) • P₁ + δ • P₂) ^ m) s s' := by
      intro m
      induction m with
      | zero =>
        intro s s'
        simp [pow_zero]
      | succ m ih =>
        intro s s'
        simp only [pow_succ, Matrix.mul_apply]
        calc (1 - δ) ^ (m + 1) * ∑ t : S, (P₁ ^ m) s t * P₁ t s'
            = ∑ t : S, ((1 - δ) ^ m * (P₁ ^ m) s t) * ((1 - δ) * P₁ t s') := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [pow_succ]; ring
          _ ≤ ∑ t : S, (((1 - δ) • P₁ + δ • P₂) ^ m) s t * ((1 - δ) • P₁ + δ • P₂) t s' :=
              Finset.sum_le_sum fun t _ ↦
                mul_le_mul (ih s t) (hentry_le t s')
                  (mul_nonneg (sub_nonneg.mpr hδ1) (h₁.nonneg t s'))
                  (Matrix.pow_apply_nonneg hnn m s t)
    exact lt_of_lt_of_le (mul_pos (pow_pos (sub_pos.mpr hδlt) k) hkpos) (hpow_le k i j)

section WithFintypes

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] {A : ι → Type*}
  [∀ i, Fintype (A i)] (G : TeamStochasticGame ι S A)

/-- Transition matrix induced by an arbitrary state-conditional joint action distribution `q`. -/
def TeamStochasticGame.transitionMatrixOf (q : S → (∀ i, A i) → ℝ) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ ∑ a : ∀ i, A i, q s a * G.transition s a s'

lemma TeamStochasticGame.transitionMatrixOf_def (q : S → (∀ i, A i) → ℝ) :
    G.transitionMatrixOf q = Matrix.of fun s s' ↦ ∑ a : ∀ i, A i, q s a * G.transition s a s' :=
  rfl

@[simp, grind =]
lemma TeamStochasticGame.transitionMatrixOf_apply (q : S → (∀ i, A i) → ℝ) (s s' : S) :
    G.transitionMatrixOf q s s' = ∑ a : ∀ i, A i, q s a * G.transition s a s' :=
  rfl

/-- Markov transition matrix $P^{\bm{\mu}}(s' \mid s)$ induced by joint policy `μ`. -/
def TeamStochasticGame.transitionMatrix (μ : JointPolicy ι S A) : Matrix S S ℝ :=
  G.transitionMatrixOf μ.jointProb

lemma TeamStochasticGame.transitionMatrix_def (μ : JointPolicy ι S A) :
    G.transitionMatrix μ = G.transitionMatrixOf μ.jointProb :=
  rfl

@[simp, grind =]
lemma TeamStochasticGame.transitionMatrix_apply (μ : JointPolicy ι S A) (s s' : S) :
    G.transitionMatrix μ s s' = ∑ a : ∀ i, A i, μ.jointProb s a * G.transition s a s' :=
  rfl

/-- `G.transitionMatrixOf q` is row-stochastic whenever `q s` is a probability distribution for
every state `s`. -/
lemma TeamStochasticGame.isStochasticMatrix_transitionMatrixOf {q : S → (∀ i, A i) → ℝ}
    (hq : ∀ s, IsProbDist (q s)) : IsStochasticMatrix (G.transitionMatrixOf q) := by
  refine ⟨fun s s' ↦ Finset.sum_nonneg fun a _ ↦
    mul_nonneg ((hq s).nonneg a) ((G.isProbDist_transition s a).nonneg s'), fun s ↦ ?_⟩
  simp only [transitionMatrixOf_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, (G.isProbDist_transition s _).sum_eq_one, mul_one,
    (hq s).sum_eq_one]

/-- `G.transitionMatrix μ` is row-stochastic for every joint policy `μ`. -/
lemma TeamStochasticGame.isStochasticMatrix_transitionMatrix (μ : JointPolicy ι S A) :
    IsStochasticMatrix (G.transitionMatrix μ) :=
  G.isStochasticMatrix_transitionMatrixOf μ.isProbDist_jointProb

lemma TeamStochasticGame.transitionMatrixOf_mixJointAction (μ μ' : JointPolicy ι S A) (δ : ℝ) :
    G.transitionMatrixOf (μ.mixJointAction μ' δ) =
      (1 - δ) • G.transitionMatrix μ + δ • G.transitionMatrix μ' := by
  ext s s'
  simp only [transitionMatrixOf_apply, JointPolicy.mixJointAction_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, transitionMatrix_apply, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]

lemma TeamStochasticGame.continuous_transitionMatrix (s s' : S) :
    Continuous (fun μ : JointPolicy ι S A ↦ G.transitionMatrix μ s s') := by
  simp only [transitionMatrix_apply]
  exact continuous_finsetSum Finset.univ fun a _ ↦
    (JointPolicy.continuous_jointProb s a).mul continuous_const

/-- Expected immediate reward $r^q(s) = \sum_{\bm{a}} q(\bm{a} \mid s) r(s, \bm{a})$ at state `s`.
-/
def TeamStochasticGame.expectedRewardOf (q : S → (∀ i, A i) → ℝ) (s : S) : ℝ :=
  ∑ a : ∀ i, A i, q s a * G.reward s a

lemma TeamStochasticGame.expectedRewardOf_def (q : S → (∀ i, A i) → ℝ) :
    G.expectedRewardOf q = fun s ↦ ∑ a : ∀ i, A i, q s a * G.reward s a :=
  rfl

/-- Expected immediate reward $r^{\bm{\mu}}(s)$ under joint policy `μ`. -/
def TeamStochasticGame.expectedReward (μ : JointPolicy ι S A) (s : S) : ℝ :=
  G.expectedRewardOf μ.jointProb s

lemma TeamStochasticGame.expectedReward_def (μ : JointPolicy ι S A) :
    G.expectedReward μ = G.expectedRewardOf μ.jointProb :=
  rfl

@[simp, grind =]
lemma TeamStochasticGame.expectedReward_apply (μ : JointPolicy ι S A) (s : S) :
    G.expectedReward μ s = ∑ a : ∀ i, A i, μ.jointProb s a * G.reward s a :=
  rfl

/-- Uniform ergodicity assumption: every joint policy $\bm{\mu} \in \mathcal{U}$ induces an
irreducible finite-state Markov chain. -/
def TeamStochasticGame.IsErgodic : Prop :=
  ∀ μ : JointPolicy ι S A, (G.transitionMatrix μ).IsIrreducible

lemma TeamStochasticGame.isErgodic_def :
    G.IsErgodic = ∀ μ : JointPolicy ι S A, (G.transitionMatrix μ).IsIrreducible :=
  rfl

@[simp, grind =]
lemma TeamStochasticGame.isErgodic_iff :
    G.IsErgodic ↔ ∀ μ : JointPolicy ι S A, (G.transitionMatrix μ).IsIrreducible :=
  Iff.rfl

/-- Convex mixture of two joint policies preserves irreducibility under ergodicity. -/
lemma TeamStochasticGame.isIrreducible_transitionMatrixOf_mixJointAction
    (hG : G.IsErgodic) (μ μ' : JointPolicy ι S A) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (G.transitionMatrixOf (μ.mixJointAction μ' δ)).IsIrreducible := by
  rw [G.transitionMatrixOf_mixJointAction]
  exact isIrreducible_convex_combo (hG μ) (hG μ') hδ0 hδ1

end WithFintypes

/-! ### Part 3: Steady-State Distribution, Long-Run Metrics, and Value Functions -/

section MetricsAndValues

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Nonempty S]
  {A : ι → Type*} [∀ i, Fintype (A i)] (G : TeamStochasticGame ι S A)

/-- Unichain witness for a state-conditional action distribution inducing an irreducible chain. -/
lemma TeamStochasticGame.isUnichainOf {q : S → (∀ i, A i) → ℝ}
    (hq : ∀ s, IsProbDist (q s)) (hIrr : (G.transitionMatrixOf q).IsIrreducible) :
    (G.transitionMatrixOf q).IsUnichain :=
  hIrr.isUnichain (G.isStochasticMatrix_transitionMatrixOf hq)

/-- Unique stationary distribution $\pi^q$ associated with an irreducible state-conditional action
distribution `q`. -/
noncomputable def TeamStochasticGame.stationaryOf {q : S → (∀ i, A i) → ℝ}
    (hq : ∀ s, IsProbDist (q s)) (hIrr : (G.transitionMatrixOf q).IsIrreducible) : S → ℝ :=
  (G.isUnichainOf hq hIrr).stationary

lemma TeamStochasticGame.stationaryOf_pos {q : S → (∀ i, A i) → ℝ} (hq : ∀ s, IsProbDist (q s))
    (hIrr : (G.transitionMatrixOf q).IsIrreducible) (s : S) : 0 < G.stationaryOf hq hIrr s := by
  rw [stationaryOf, (G.isUnichainOf hq hIrr).stationary_pos_iff_mem_uniqueClosedClass,
    hIrr.uniqueClosedClass_eq_univ]
  trivial

lemma TeamStochasticGame.isProbDist_stationaryOf {q : S → (∀ i, A i) → ℝ}
    (hq : ∀ s, IsProbDist (q s)) (hIrr : (G.transitionMatrixOf q).IsIrreducible) :
    IsProbDist (G.stationaryOf hq hIrr) :=
  (G.isUnichainOf hq hIrr).isProbDist_stationary

lemma TeamStochasticGame.isStationaryMeasure_stationaryOf {q : S → (∀ i, A i) → ℝ}
    (hq : ∀ s, IsProbDist (q s)) (hIrr : (G.transitionMatrixOf q).IsIrreducible) :
    IsStationaryMeasure (G.transitionMatrixOf q) (G.stationaryOf hq hIrr) :=
  (G.isUnichainOf hq hIrr).isStationaryMeasure_stationary

/-- Unique stationary distribution $\pi^{\bm{\mu}}$ of joint policy `μ` under ergodicity. -/
noncomputable def TeamStochasticGame.stationary (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) : S → ℝ :=
  G.stationaryOf μ.isProbDist_jointProb (hG μ)

lemma TeamStochasticGame.stationary_def (hG : G.IsErgodic) (μ : JointPolicy ι S A) :
    G.stationary hG μ = G.stationaryOf μ.isProbDist_jointProb (hG μ) :=
  rfl

lemma TeamStochasticGame.stationary_pos (hG : G.IsErgodic) (μ : JointPolicy ι S A) (s : S) :
    0 < G.stationary hG μ s :=
  G.stationaryOf_pos μ.isProbDist_jointProb (hG μ) s

lemma TeamStochasticGame.stationary_nonneg (hG : G.IsErgodic) (μ : JointPolicy ι S A) (s : S) :
    0 ≤ G.stationary hG μ s :=
  (G.stationary_pos hG μ s).le

lemma TeamStochasticGame.isProbDist_stationary (hG : G.IsErgodic) (μ : JointPolicy ι S A) :
    IsProbDist (G.stationary hG μ) :=
  G.isProbDist_stationaryOf μ.isProbDist_jointProb (hG μ)

@[simp]
lemma TeamStochasticGame.sum_stationary_eq_one (hG : G.IsErgodic) (μ : JointPolicy ι S A) :
    ∑ s : S, G.stationary hG μ s = 1 :=
  (G.isProbDist_stationary hG μ).sum_eq_one

lemma TeamStochasticGame.isStationaryMeasure_stationary (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) : IsStationaryMeasure (G.transitionMatrix μ) (G.stationary hG μ) :=
  G.isStationaryMeasure_stationaryOf μ.isProbDist_jointProb (hG μ)

lemma TeamStochasticGame.stationaryOf_eq_of_eq {q₁ q₂ : S → (∀ i, A i) → ℝ}
    (hq₁ : ∀ s, IsProbDist (q₁ s)) (hIrr₁ : (G.transitionMatrixOf q₁).IsIrreducible)
    (hq₂ : ∀ s, IsProbDist (q₂ s)) (hIrr₂ : (G.transitionMatrixOf q₂).IsIrreducible)
    (heq : q₁ = q₂) : G.stationaryOf hq₁ hIrr₁ = G.stationaryOf hq₂ hIrr₂ := by
  subst heq; rfl

/-- Long-run average reward $\eta^q = \sum_{s, \bm{a}} \pi^q(s) q(\bm{a} \mid s) r(s, \bm{a})$. -/
noncomputable def TeamStochasticGame.avgRewardOf {q : S → (∀ i, A i) → ℝ}
    (hq : ∀ s, IsProbDist (q s)) (hIrr : (G.transitionMatrixOf q).IsIrreducible) : ℝ :=
  ∑ s : S, G.stationaryOf hq hIrr s * G.expectedRewardOf q s

lemma TeamStochasticGame.avgRewardOf_def {q : S → (∀ i, A i) → ℝ}
    (hq : ∀ s, IsProbDist (q s)) (hIrr : (G.transitionMatrixOf q).IsIrreducible) :
    G.avgRewardOf hq hIrr = ∑ s : S, G.stationaryOf hq hIrr s * G.expectedRewardOf q s :=
  rfl

/-- Long-run average reward $\eta^{\bm{\mu}}$ of joint policy `μ`. -/
noncomputable def TeamStochasticGame.avgReward (hG : G.IsErgodic) (μ : JointPolicy ι S A) : ℝ :=
  G.avgRewardOf μ.isProbDist_jointProb (hG μ)

lemma TeamStochasticGame.avgReward_def (hG : G.IsErgodic) (μ : JointPolicy ι S A) :
    G.avgReward hG μ = G.avgRewardOf μ.isProbDist_jointProb (hG μ) :=
  rfl

/-- Long-run reward variance $\zeta^q = \mathbb{E}_{s \sim \pi^q, \bm{a} \sim q}[(r(s, \bm{a}) -
\eta^q)^2]$. -/
noncomputable def TeamStochasticGame.longRunVarOf {q : S → (∀ i, A i) → ℝ}
    (hq : ∀ s, IsProbDist (q s)) (hIrr : (G.transitionMatrixOf q).IsIrreducible) : ℝ :=
  ∑ s : S, G.stationaryOf hq hIrr s *
    ∑ a : ∀ i, A i, q s a * (G.reward s a - G.avgRewardOf hq hIrr) ^ 2

/-- Long-run reward variance $\zeta^{\bm{\mu}}$ under joint policy `μ`. -/
noncomputable def TeamStochasticGame.longRunVar (hG : G.IsErgodic) (μ : JointPolicy ι S A) : ℝ :=
  G.longRunVarOf μ.isProbDist_jointProb (hG μ)

lemma TeamStochasticGame.longRunVar_def (hG : G.IsErgodic) (μ : JointPolicy ι S A) :
    G.longRunVar hG μ = G.longRunVarOf μ.isProbDist_jointProb (hG μ) :=
  rfl

lemma TeamStochasticGame.longRunVarOf_nonneg {q : S → (∀ i, A i) → ℝ}
    (hq : ∀ s, IsProbDist (q s)) (hIrr : (G.transitionMatrixOf q).IsIrreducible) :
    0 ≤ G.longRunVarOf hq hIrr :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg (G.stationaryOf_pos hq hIrr s).le
    (Finset.sum_nonneg fun a _ ↦ mul_nonneg ((hq s).nonneg a) (sq_nonneg _))

lemma TeamStochasticGame.longRunVar_nonneg (hG : G.IsErgodic) (μ : JointPolicy ι S A) :
    0 ≤ G.longRunVar hG μ :=
  G.longRunVarOf_nonneg μ.isProbDist_jointProb (hG μ)

/-- Mean-variance performance $J^q = \eta^q - \beta \zeta^q$ for trade-off `β : ℝ`. -/
noncomputable def TeamStochasticGame.mvPerfOf (β : ℝ) {q : S → (∀ i, A i) → ℝ}
    (hq : ∀ s, IsProbDist (q s)) (hIrr : (G.transitionMatrixOf q).IsIrreducible) : ℝ :=
  G.avgRewardOf hq hIrr - β * G.longRunVarOf hq hIrr

/-- Mean-variance performance $J^{\bm{\mu}} = \eta^{\bm{\mu}} - \beta \zeta^{\bm{\mu}}$. -/
noncomputable def TeamStochasticGame.mvPerf (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) : ℝ :=
  G.mvPerfOf β μ.isProbDist_jointProb (hG μ)

lemma TeamStochasticGame.mvPerf_def (β : ℝ) (hG : G.IsErgodic) (μ : JointPolicy ι S A) :
    G.mvPerf β hG μ = G.avgReward hG μ - β * G.longRunVar hG μ :=
  rfl

lemma TeamStochasticGame.mvPerfOf_eq_of_eq (β : ℝ) {q₁ q₂ : S → (∀ i, A i) → ℝ}
    (hq₁ : ∀ s, IsProbDist (q₁ s)) (hIrr₁ : (G.transitionMatrixOf q₁).IsIrreducible)
    (hq₂ : ∀ s, IsProbDist (q₂ s)) (hIrr₂ : (G.transitionMatrixOf q₂).IsIrreducible)
    (heq : q₁ = q₂) : G.mvPerfOf β hq₁ hIrr₁ = G.mvPerfOf β hq₂ hIrr₂ := by
  subst heq; rfl

/-- Surrogate reward function $f^q(s, \bm{a}) = r(s, \bm{a}) - \beta (r(s, \bm{a}) - \eta^q)^2$. -/
noncomputable def TeamStochasticGame.surrogateRewardOf (β : ℝ) {q : S → (∀ i, A i) → ℝ}
    (hq : ∀ s, IsProbDist (q s)) (hIrr : (G.transitionMatrixOf q).IsIrreducible)
    (s : S) (a : ∀ i, A i) : ℝ :=
  G.reward s a - β * (G.reward s a - G.avgRewardOf hq hIrr) ^ 2

/-- Surrogate reward function $f^{\bm{\mu}}(s, \bm{a})$ under joint policy `μ`. -/
noncomputable def TeamStochasticGame.surrogateReward (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) (s : S) (a : ∀ i, A i) : ℝ :=
  G.surrogateRewardOf β μ.isProbDist_jointProb (hG μ) s a

lemma TeamStochasticGame.surrogateReward_def (β : ℝ) (hG : G.IsErgodic) (μ : JointPolicy ι S A)
    (s : S) (a : ∀ i, A i) :
    G.surrogateReward β hG μ s a =
      G.reward s a - β * (G.reward s a - G.avgReward hG μ) ^ 2 :=
  rfl

/-- State-expected surrogate reward $f^q(s) = \sum_{\bm{a}} q(\bm{a} \mid s) f^q(s, \bm{a})$. -/
noncomputable def TeamStochasticGame.expectedSurrogateRewardOf (β : ℝ) {q : S → (∀ i, A i) → ℝ}
    (hq : ∀ s, IsProbDist (q s)) (hIrr : (G.transitionMatrixOf q).IsIrreducible) (s : S) : ℝ :=
  ∑ a : ∀ i, A i, q s a * G.surrogateRewardOf β hq hIrr s a

/-- State-expected surrogate reward $f^{\bm{\mu}}(s)$ under joint policy `μ`. -/
noncomputable def TeamStochasticGame.expectedSurrogateReward (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) (s : S) : ℝ :=
  G.expectedSurrogateRewardOf β μ.isProbDist_jointProb (hG μ) s

lemma TeamStochasticGame.expectedSurrogateReward_def (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) (s : S) :
    G.expectedSurrogateReward β hG μ s =
      ∑ a : ∀ i, A i, μ.jointProb s a * G.surrogateReward β hG μ s a :=
  rfl

/-- `J^q` equals the stationary expectation of the surrogate reward `f^q`. -/
theorem TeamStochasticGame.mvPerfOf_eq_stationary_surrogate (β : ℝ) {q : S → (∀ i, A i) → ℝ}
    (hq : ∀ s, IsProbDist (q s)) (hIrr : (G.transitionMatrixOf q).IsIrreducible) :
    G.mvPerfOf β hq hIrr =
      ∑ s : S, G.stationaryOf hq hIrr s * G.expectedSurrogateRewardOf β hq hIrr s := by
  simp only [mvPerfOf, avgRewardOf, longRunVarOf, expectedSurrogateRewardOf, surrogateRewardOf,
    expectedRewardOf, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- `J^μ` equals the stationary expectation of the surrogate reward `f^μ`. -/
theorem TeamStochasticGame.mvPerf_eq_stationary_surrogate (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) :
    G.mvPerf β hG μ = ∑ s : S, G.stationary hG μ s * G.expectedSurrogateReward β hG μ s :=
  G.mvPerfOf_eq_stationary_surrogate β μ.isProbDist_jointProb (hG μ)

/-- Cesàro limit identity for an arbitrary state payoff vector `g : S → ℝ`. -/
lemma TeamStochasticGame.tendsto_cesaro_mulVec_of {q : S → (∀ i, A i) → ℝ}
    (hq : ∀ s, IsProbDist (q s)) (hIrr : (G.transitionMatrixOf q).IsIrreducible)
    (g : S → ℝ) (s₀ : S) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      (((G.transitionMatrixOf q) ^ t) *ᵥ g) s₀) atTop
      (𝓝 (∑ s : S, G.stationaryOf hq hIrr s * g s)) := by
  have hid (T : ℕ) : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      (((G.transitionMatrixOf q) ^ t) *ᵥ g) s₀ =
      ∑ s : S, ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ((G.transitionMatrixOf q) ^ t) s₀ s) * g s := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  simp_rw [hid]
  exact tendsto_finsetSum Finset.univ fun s _ ↦
    ((G.isUnichainOf hq hIrr).tendsto_cesaro_pow s₀ s).mul (tendsto_const_nhds (x := g s))

/-- Cesàro limit characterization of long-run average reward $\eta^{\bm{\mu}}$. -/
theorem TeamStochasticGame.tendsto_cesaro_avgReward (hG : G.IsErgodic) (μ : JointPolicy ι S A)
    (s₀ : S) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      (((G.transitionMatrix μ) ^ t) *ᵥ G.expectedReward μ) s₀) atTop (𝓝 (G.avgReward hG μ)) :=
  G.tendsto_cesaro_mulVec_of μ.isProbDist_jointProb (hG μ) (G.expectedReward μ) s₀

/-- Cesàro limit characterization of long-run reward variance $\zeta^{\bm{\mu}}$. -/
theorem TeamStochasticGame.tendsto_cesaro_longRunVar (hG : G.IsErgodic) (μ : JointPolicy ι S A)
    (s₀ : S) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      (((G.transitionMatrix μ) ^ t) *ᵥ (fun s ↦
        ∑ a : ∀ i, A i, μ.jointProb s a * (G.reward s a - G.avgReward hG μ) ^ 2)) s₀)
      atTop (𝓝 (G.longRunVar hG μ)) :=
  G.tendsto_cesaro_mulVec_of μ.isProbDist_jointProb (hG μ) _ s₀

/-- Cesàro limit characterization of mean-variance performance $J^{\bm{\mu}}$. -/
theorem TeamStochasticGame.tendsto_cesaro_mvPerf (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) (s₀ : S) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      (((G.transitionMatrix μ) ^ t) *ᵥ G.expectedSurrogateReward β hG μ) s₀)
      atTop (𝓝 (G.mvPerf β hG μ)) := by
  rw [G.mvPerf_eq_stationary_surrogate β hG μ]
  exact G.tendsto_cesaro_mulVec_of μ.isProbDist_jointProb (hG μ)
    (G.expectedSurrogateReward β hG μ) s₀

/-- Deviation matrix $D^{\bm{\mu}}$ of the Markov chain induced by `μ`. -/
noncomputable def TeamStochasticGame.deviationMatrix (hG : G.IsErgodic) (μ : JointPolicy ι S A) :
    Matrix S S ℝ :=
  (G.isUnichainOf μ.isProbDist_jointProb (hG μ)).deviationMatrix

/-- Fundamental matrix $Z^{\bm{\mu}} = (I - P^{\bm{\mu}} + \Pi^{\bm{\mu}})^{-1}$ of `μ`. -/
noncomputable def TeamStochasticGame.fundamentalMatrix (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) : Matrix S S ℝ :=
  (G.isUnichainOf μ.isProbDist_jointProb (hG μ)).fundamentalMatrix

/-- Kemeny's constant $\kappa^{\bm{\mu}} = \mathrm{tr}(Z^{\bm{\mu}}) = \mathrm{tr}(D^{\bm{\mu}}) + 1
\ge 1$ under the Kemeny–Snell normalization. -/
noncomputable def TeamStochasticGame.kemenyConstant (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) : ℝ :=
  Matrix.trace (G.fundamentalMatrix hG μ)

lemma TeamStochasticGame.kemenyConstant_sub_one_eq (hG : G.IsErgodic) (μ : JointPolicy ι S A) :
    G.kemenyConstant hG μ - 1 =
      (G.isUnichainOf μ.isProbDist_jointProb (hG μ)).kemenyConstant := by
  rw [kemenyConstant, fundamentalMatrix]
  exact (G.isUnichainOf μ.isProbDist_jointProb
    (hG μ)).kemenyConstant_eq_trace_fundamentalMatrix_sub_one.symm

lemma TeamStochasticGame.one_le_kemenyConstant (hG : G.IsErgodic) (μ : JointPolicy ι S A) :
    1 ≤ G.kemenyConstant hG μ := by
  have hnn :=
    (G.isUnichainOf μ.isProbDist_jointProb (hG μ)).kemenyConstant_nonneg_of_isIrreducible (hG μ)
  linarith [G.kemenyConstant_sub_one_eq hG μ]

/-- Mean-zero surrogate value function $V_f^{\bm{\mu}} = D^{\bm{\mu}} *ᵥ f^{\bm{\mu}}$. -/
noncomputable def TeamStochasticGame.mvValue (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) (s : S) : ℝ :=
  (G.deviationMatrix hG μ *ᵥ G.expectedSurrogateReward β hG μ) s

lemma TeamStochasticGame.mvValue_def (β : ℝ) (hG : G.IsErgodic) (μ : JointPolicy ι S A) :
    G.mvValue β hG μ = G.deviationMatrix hG μ *ᵥ G.expectedSurrogateReward β hG μ :=
  rfl

/-- Stationary mean of `V_f^μ` under `π^μ` is zero. -/
@[simp]
theorem TeamStochasticGame.stationary_dot_mvValue (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) :
    ∑ s : S, G.stationary hG μ s * G.mvValue β hG μ s = 0 := by
  let hU := G.isUnichainOf μ.isProbDist_jointProb (hG μ)
  change hU.stationary ⬝ᵥ (hU.deviationMatrix *ᵥ G.expectedSurrogateReward β hG μ) = 0
  rw [Matrix.dotProduct_mulVec, hU.stationary_vecMul_deviationMatrix, zero_dotProduct]

/-- Poisson equation for `V_f^μ`:
`V_f^μ(s) = f^μ(s) - J^μ + ∑ s', P^μ(s' | s) * V_f^μ(s')`. -/
theorem TeamStochasticGame.poisson_eq_mvValue (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) (s : S) :
    G.mvValue β hG μ s = G.expectedSurrogateReward β hG μ s - G.mvPerf β hG μ +
      ∑ s' : S, G.transitionMatrix μ s s' * G.mvValue β hG μ s' := by
  have hpois := (G.isUnichainOf μ.isProbDist_jointProb (hG μ)).one_sub_mulVec_deviationMatrix_mulVec
    (G.expectedSurrogateReward β hG μ)
  have hs := congrFun hpois s
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.one_apply, mul_one] at hs
  change G.mvValue β hG μ s - (G.transitionMatrix μ *ᵥ G.mvValue β hG μ) s =
    G.expectedSurrogateReward β hG μ s -
      (G.stationary hG μ ⬝ᵥ G.expectedSurrogateReward β hG μ) at hs
  have hdot : G.stationary hG μ ⬝ᵥ G.expectedSurrogateReward β hG μ = G.mvPerf β hG μ :=
    (G.mvPerf_eq_stationary_surrogate β hG μ).symm
  rw [hdot] at hs
  simp only [Matrix.mulVec, dotProduct] at hs
  linarith

/-- Matrix inversion formula for `V_f^μ`:
`(1 - P^μ + Π^μ)⁻¹ *ᵥ (f^μ - J^μ • 1) = V_f^μ`. -/
theorem TeamStochasticGame.mvValue_eq_fundamentalMatrix_sub (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) :
    G.fundamentalMatrix hG μ *ᵥ
        (G.expectedSurrogateReward β hG μ - G.mvPerf β hG μ • (1 : S → ℝ)) =
      G.mvValue β hG μ := by
  let hU := G.isUnichainOf μ.isProbDist_jointProb (hG μ)
  have hdot : hU.stationary ⬝ᵥ G.expectedSurrogateReward β hG μ = G.mvPerf β hG μ :=
    (G.mvPerf_eq_stationary_surrogate β hG μ).symm
  change hU.fundamentalMatrix *ᵥ
      (G.expectedSurrogateReward β hG μ - G.mvPerf β hG μ • (1 : S → ℝ)) =
    hU.deviationMatrix *ᵥ G.expectedSurrogateReward β hG μ
  rw [hU.deviationMatrix_def, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
    hU.fundamentalMatrix_mulVec_one]
  have hstat_vec : hU.stationaryMatrix *ᵥ G.expectedSurrogateReward β hG μ =
      G.mvPerf β hG μ • (1 : S → ℝ) := by
    ext s
    simp only [Matrix.mulVec, dotProduct, Matrix.IsUnichain.stationaryMatrix_apply,
      Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact hdot
  rw [hstat_vec]

/-- Exact relationship between `(1 - P^μ + Π^μ)⁻¹ *ᵥ f^μ` and `V_f^μ`: they differ by
`J^μ • 1`. -/
theorem TeamStochasticGame.fundamentalMatrix_mulVec_surrogate_eq (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) (s : S) :
    (G.fundamentalMatrix hG μ *ᵥ G.expectedSurrogateReward β hG μ) s =
      G.mvValue β hG μ s + G.mvPerf β hG μ := by
  let hU := G.isUnichainOf μ.isProbDist_jointProb (hG μ)
  have hdot : hU.stationary ⬝ᵥ G.expectedSurrogateReward β hG μ = G.mvPerf β hG μ :=
    (G.mvPerf_eq_stationary_surrogate β hG μ).symm
  change (hU.fundamentalMatrix *ᵥ G.expectedSurrogateReward β hG μ) s =
    (hU.deviationMatrix *ᵥ G.expectedSurrogateReward β hG μ) s + G.mvPerf β hG μ
  rw [hU.deviationMatrix_def, Matrix.sub_mulVec, Pi.sub_apply]
  have hstat : (hU.stationaryMatrix *ᵥ G.expectedSurrogateReward β hG μ) s = G.mvPerf β hG μ := by
    simp only [Matrix.mulVec, dotProduct, Matrix.IsUnichain.stationaryMatrix_apply]
    exact hdot
  rw [hstat]; ring

/-- Cesàro partial-sum limit for `V_f^μ`:
`(1 / N) • ∑ n < N, ∑ t < n, ((P^μ)^t *ᵥ (f^μ - J^μ • 1)) → V_f^μ`. -/
theorem TeamStochasticGame.tendsto_cesaro_mvValue (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) (s₀ : S) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, ∑ t ∈ Finset.range n,
      (((G.transitionMatrix μ) ^ t) *ᵥ
        (G.expectedSurrogateReward β hG μ - G.mvPerf β hG μ • (1 : S → ℝ))) s₀)
      atTop (𝓝 (G.mvValue β hG μ s₀)) := by
  let hU := G.isUnichainOf μ.isProbDist_jointProb (hG μ)
  let g := G.expectedSurrogateReward β hG μ
  have hlim : Tendsto (fun N : ℕ ↦
      ∑ s : S, (((1 / (N : ℝ)) • ∑ n ∈ Finset.range N, ∑ t ∈ Finset.range n,
        ((G.transitionMatrixOf μ.jointProb) ^ t - hU.stationaryMatrix)) s₀ s) * g s)
      atTop (𝓝 (G.mvValue β hG μ s₀)) := by
    change Tendsto _ atTop (𝓝 (∑ s : S, hU.deviationMatrix s₀ s * g s))
    exact tendsto_finsetSum Finset.univ fun s _ ↦
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
        hU.tendsto_cesaro_sum_pow_sub_stationaryMatrix s₀) s).mul
        (tendsto_const_nhds (x := g s)))
  refine hlim.congr fun N ↦ ?_
  dsimp only [g, TeamStochasticGame.transitionMatrix]
  have hterm (t : ℕ) :
      ∑ s : S, (((G.transitionMatrixOf μ.jointProb ^ t) s₀ s - hU.stationaryMatrix s₀ s) *
        G.expectedSurrogateReward β hG μ s) =
      ((G.transitionMatrixOf μ.jointProb ^ t) *ᵥ
        (G.expectedSurrogateReward β hG μ - G.mvPerf β hG μ • (1 : S → ℝ))) s₀ := by
    have hrow_stat :
        ∑ s : S, hU.stationaryMatrix s₀ s * G.expectedSurrogateReward β hG μ s =
          G.mvPerf β hG μ := by
      simp only [Matrix.IsUnichain.stationaryMatrix_apply]
      exact (G.mvPerf_eq_stationary_surrogate β hG μ).symm
    have hrow_stoch : ∑ s : S, (G.transitionMatrixOf μ.jointProb ^ t) s₀ s = 1 :=
      (IsStochasticMatrix.pow (G.isStochasticMatrix_transitionMatrix μ) t).row_sum s₀
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
      mul_one, mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow_stoch, one_mul,
      hrow_stat]
  calc ∑ s : S, (((1 / (N : ℝ)) • ∑ n ∈ Finset.range N, ∑ t ∈ Finset.range n,
        ((G.transitionMatrixOf μ.jointProb) ^ t - hU.stationaryMatrix)) s₀ s) *
        G.expectedSurrogateReward β hG μ s
      = ∑ s : S, (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, ∑ t ∈ Finset.range n,
          (((G.transitionMatrixOf μ.jointProb ^ t) s₀ s - hU.stationaryMatrix s₀ s) *
            G.expectedSurrogateReward β hG μ s) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply, smul_eq_mul,
            Finset.sum_mul, mul_assoc]
    _ = (1 / (N : ℝ)) * ∑ s : S, ∑ n ∈ Finset.range N, ∑ t ∈ Finset.range n,
          (((G.transitionMatrixOf μ.jointProb ^ t) s₀ s - hU.stationaryMatrix s₀ s) *
            G.expectedSurrogateReward β hG μ s) := (Finset.mul_sum _ _ _).symm
    _ = (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, ∑ s : S, ∑ t ∈ Finset.range n,
          (((G.transitionMatrixOf μ.jointProb ^ t) s₀ s - hU.stationaryMatrix s₀ s) *
            G.expectedSurrogateReward β hG μ s) := by rw [Finset.sum_comm]
    _ = (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, ∑ t ∈ Finset.range n, ∑ s : S,
          (((G.transitionMatrixOf μ.jointProb ^ t) s₀ s - hU.stationaryMatrix s₀ s) *
            G.expectedSurrogateReward β hG μ s) := by
          congr 1
          exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_comm
    _ = (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, ∑ t ∈ Finset.range n,
          ((G.transitionMatrixOf μ.jointProb ^ t) *ᵥ
            (G.expectedSurrogateReward β hG μ - G.mvPerf β hG μ • (1 : S → ℝ))) s₀ := by
          congr 1
          refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun t _ ↦ hterm t

/-- Series representation of `V_f^μ` under aperiodicity of `P^μ`. -/
theorem TeamStochasticGame.tendsto_sum_mvValue_of_isAperiodic (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) (hAp : (G.transitionMatrix μ).IsAperiodic) (s₀ : S) :
    Tendsto (fun N : ℕ ↦ ∑ t ∈ Finset.range N, (((G.transitionMatrix μ) ^ t) *ᵥ
      (G.expectedSurrogateReward β hG μ - G.mvPerf β hG μ • (1 : S → ℝ))) s₀)
      atTop (𝓝 (G.mvValue β hG μ s₀)) := by
  let hU := G.isUnichainOf μ.isProbDist_jointProb (hG μ)
  let g := G.expectedSurrogateReward β hG μ
  have hlim : Tendsto (fun N : ℕ ↦
      ∑ s : S, ((∑ t ∈ Finset.range N,
        ((G.transitionMatrixOf μ.jointProb) ^ t - hU.stationaryMatrix)) s₀ s) * g s)
      atTop (𝓝 (G.mvValue β hG μ s₀)) := by
    change Tendsto _ atTop (𝓝 (∑ s : S, hU.deviationMatrix s₀ s * g s))
    exact tendsto_finsetSum Finset.univ fun s _ ↦
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
        (hU.tendsto_sum_pow_sub_stationaryMatrix_of_isAperiodic_on_closedClass
          (fun x _ ↦ (Matrix.isAperiodic_iff _).mp hAp x)) s₀) s).mul
        (tendsto_const_nhds (x := g s)))
  refine hlim.congr fun N ↦ ?_
  dsimp only [g, TeamStochasticGame.transitionMatrix]
  have hterm (t : ℕ) :
      ∑ s : S, (((G.transitionMatrixOf μ.jointProb ^ t) s₀ s - hU.stationaryMatrix s₀ s) *
        G.expectedSurrogateReward β hG μ s) =
      ((G.transitionMatrixOf μ.jointProb ^ t) *ᵥ
        (G.expectedSurrogateReward β hG μ - G.mvPerf β hG μ • (1 : S → ℝ))) s₀ := by
    have hrow_stat :
        ∑ s : S, hU.stationaryMatrix s₀ s * G.expectedSurrogateReward β hG μ s =
          G.mvPerf β hG μ := by
      simp only [Matrix.IsUnichain.stationaryMatrix_apply]
      exact (G.mvPerf_eq_stationary_surrogate β hG μ).symm
    have hrow_stoch : ∑ s : S, (G.transitionMatrixOf μ.jointProb ^ t) s₀ s = 1 :=
      (IsStochasticMatrix.pow (G.isStochasticMatrix_transitionMatrix μ) t).row_sum s₀
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
      mul_one, mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow_stoch, one_mul,
      hrow_stat]
  calc ∑ s : S, ((∑ t ∈ Finset.range N,
        ((G.transitionMatrixOf μ.jointProb) ^ t - hU.stationaryMatrix)) s₀ s) *
        G.expectedSurrogateReward β hG μ s
      = ∑ s : S, ∑ t ∈ Finset.range N,
          (((G.transitionMatrixOf μ.jointProb ^ t) s₀ s - hU.stationaryMatrix s₀ s) *
            G.expectedSurrogateReward β hG μ s) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [Matrix.sum_apply, Matrix.sub_apply, Finset.sum_mul]
    _ = ∑ t ∈ Finset.range N, ∑ s : S,
          (((G.transitionMatrixOf μ.jointProb ^ t) s₀ s - hU.stationaryMatrix s₀ s) *
            G.expectedSurrogateReward β hG μ s) := Finset.sum_comm
    _ = ∑ t ∈ Finset.range N,
          ((G.transitionMatrixOf μ.jointProb ^ t) *ᵥ
            (G.expectedSurrogateReward β hG μ - G.mvPerf β hG μ • (1 : S → ℝ))) s₀ :=
          Finset.sum_congr rfl fun t _ ↦ hterm t

/-- Surrogate state-action value function $Q_f^{\bm{\mu}}(s, \bm{a})$. -/
noncomputable def TeamStochasticGame.mvQValue (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) (s : S) (a : ∀ i, A i) : ℝ :=
  G.surrogateReward β hG μ s a - G.mvPerf β hG μ +
    ∑ s' : S, G.transition s a s' * G.mvValue β hG μ s'

lemma TeamStochasticGame.mvQValue_def (β : ℝ) (hG : G.IsErgodic) (μ : JointPolicy ι S A)
    (s : S) (a : ∀ i, A i) :
    G.mvQValue β hG μ s a = G.surrogateReward β hG μ s a - G.mvPerf β hG μ +
      ∑ s' : S, G.transition s a s' * G.mvValue β hG μ s' :=
  rfl

/-- Surrogate advantage function $A_f^{\bm{\mu}}(s, \bm{a}) = Q_f^{\bm{\mu}}(s, \bm{a}) -
V_f^{\bm{\mu}}(s)$. -/
noncomputable def TeamStochasticGame.mvAdv (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) (s : S) (a : ∀ i, A i) : ℝ :=
  G.mvQValue β hG μ s a - G.mvValue β hG μ s

lemma TeamStochasticGame.mvAdv_def (β : ℝ) (hG : G.IsErgodic) (μ : JointPolicy ι S A)
    (s : S) (a : ∀ i, A i) :
    G.mvAdv β hG μ s a = G.mvQValue β hG μ s a - G.mvValue β hG μ s :=
  rfl

/-- Average-reward advantage function $A^{\bm{\mu}}(s, \bm{a})$ (`β = 0` specialization of
`mvAdv`). -/
noncomputable abbrev TeamStochasticGame.avgAdv (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) (s : S) (a : ∀ i, A i) : ℝ :=
  G.mvAdv 0 hG μ s a

lemma TeamStochasticGame.expected_mvQValue (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) (s : S) :
    ∑ a : ∀ i, A i, μ.jointProb s a * G.mvQValue β hG μ s a = G.mvValue β hG μ s := by
  simp only [mvQValue_def, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, μ.sum_jointProb_eq_one s, one_mul]
  have htrans :
      ∑ a : ∀ i, A i, μ.jointProb s a * ∑ s' : S, G.transition s a s' * G.mvValue β hG μ s' =
        ∑ s' : S, G.transitionMatrix μ s s' * G.mvValue β hG μ s' := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    simp only [transitionMatrix_apply, Finset.sum_mul, mul_assoc]
  rw [htrans]
  exact (G.poisson_eq_mvValue β hG μ s).symm

/-- Expected surrogate advantage under policy `μ` at any state `s` is zero:
`∑ a, μ(a | s) * A_f^μ(s, a) = 0`. -/
theorem TeamStochasticGame.expected_mvAdv_eq_zero (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) (s : S) :
    ∑ a : ∀ i, A i, μ.jointProb s a * G.mvAdv β hG μ s a = 0 := by
  simp only [mvAdv_def, mul_sub, Finset.sum_sub_distrib, G.expected_mvQValue, ← Finset.sum_mul,
    μ.sum_jointProb_eq_one s, one_mul, sub_self]

end MetricsAndValues

end GameModel

section FundMatrixErratumCounterexample

private noncomputable def unitRewardGame : TeamStochasticGame (Fin 2) (Fin 2) (fun _ ↦ Bool) where
  transition _ _ _ := 1 / 2
  isProbDist_transition _ _ := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp⟩
  reward _ _ := 1

private lemma unitRewardGame_isErgodic : unitRewardGame.IsErgodic := fun μ ↦ by
  have hnn := (unitRewardGame.isStochasticMatrix_transitionMatrix μ).nonneg
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
  intro s s'
  refine ⟨1, Nat.zero_lt_one, ?_⟩
  rw [pow_one, TeamStochasticGame.transitionMatrix_apply]
  change 0 < ∑ a : Fin 2 → Bool, μ.jointProb s a * (1 / 2 : ℝ)
  rw [← Finset.sum_mul, μ.sum_jointProb_eq_one s, one_mul]
  norm_num

/-- Concrete two-agent, two-state ergodic MV-TSG (`β = 1`, `J^μ = 1`) witnessing that
`(I - P^μ + 1 * π^μ)⁻¹ *ᵥ f^μ ≠ V_f^μ` for every joint policy `μ`. -/
theorem fundamentalMatrix_mulVec_ne_mvValue_counterexample :
    ∃ (G : TeamStochasticGame (Fin 2) (Fin 2) (fun _ ↦ Bool)) (hG : G.IsErgodic),
      ∀ μ : JointPolicy (Fin 2) (Fin 2) (fun _ ↦ Bool),
        G.mvPerf 1 hG μ = 1 ∧
        G.fundamentalMatrix hG μ *ᵥ G.expectedSurrogateReward 1 hG μ ≠ G.mvValue 1 hG μ := by
  refine ⟨unitRewardGame, unitRewardGame_isErgodic, fun μ ↦ ?_⟩
  have havg : unitRewardGame.avgReward unitRewardGame_isErgodic μ = 1 := by
    have hexp (s : Fin 2) : unitRewardGame.expectedReward μ s = 1 := by
      rw [TeamStochasticGame.expectedReward_apply]
      change ∑ a : Fin 2 → Bool, μ.jointProb s a * 1 = 1
      simp_rw [mul_one]; exact μ.sum_jointProb_eq_one s
    change ∑ s : Fin 2, unitRewardGame.stationary unitRewardGame_isErgodic μ s *
      unitRewardGame.expectedReward μ s = 1
    simp_rw [hexp, mul_one]
    exact unitRewardGame.sum_stationary_eq_one unitRewardGame_isErgodic μ
  have hperf : unitRewardGame.mvPerf 1 unitRewardGame_isErgodic μ = 1 := by
    have hsurr (s : Fin 2) (a : Fin 2 → Bool) :
        unitRewardGame.surrogateReward 1 unitRewardGame_isErgodic μ s a = 1 := by
      rw [TeamStochasticGame.surrogateReward_def, havg]; change (1 : ℝ) - 1 * (1 - 1) ^ 2 = 1; ring
    have hexp_surr (s : Fin 2) :
        unitRewardGame.expectedSurrogateReward 1 unitRewardGame_isErgodic μ s = 1 := by
      rw [TeamStochasticGame.expectedSurrogateReward_def]
      simp_rw [hsurr, mul_one]; exact μ.sum_jointProb_eq_one s
    rw [unitRewardGame.mvPerf_eq_stationary_surrogate 1 unitRewardGame_isErgodic μ]
    simp_rw [hexp_surr, mul_one]
    exact unitRewardGame.sum_stationary_eq_one unitRewardGame_isErgodic μ
  refine ⟨hperf, fun heq ↦ ?_⟩
  have h0 := congrFun heq 0
  rw [unitRewardGame.fundamentalMatrix_mulVec_surrogate_eq 1 unitRewardGame_isErgodic μ 0,
    hperf] at h0
  linarith

end FundMatrixErratumCounterexample

end Papers.arxiv_2503_22779
