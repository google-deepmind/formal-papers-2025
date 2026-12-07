module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthon, Joost-Pieter Katoen, Zihan
   Zhou, "A Direct Reduction from Stochastic Parity Games to Simple Stochastic Games",
   arXiv:2506.06223, https://arxiv.org/abs/2506.06223. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2506_06223.MarkovChain

import CslibFrontier.Probability.PMF
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Monad
import TauCeti.Probability.Kernel.PMF
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Process.MarkovChain

/-!
# Stochastic Games, Strategies, Play Measures, and Game Values

This module formalizes Section 2.2 ("Stochastic Games") of Berthon, Katoen, and Zhou
(`arXiv:2506.06223`): turn-based stochastic arenas, general history-dependent randomized strategies
(`Σ_∃^A`, `Σ_∀^A`), pure memoryless strategies (`Σ_∃`, `Σ_∀`), induced Markov chains `M_{σ,γ}`,
general play measures `ℙ^v_{σ,γ}`, reachability objectives `RE(T)` and parity objectives `PA(p)`,
game values `⟨E⟩` and `⟨A⟩`, optimal strategies, the connection between parity winning
probabilities and even BSCC reachability under pure memoryless strategies, and the general
saddle-point determinacy lemma.

## Main definitions

* `Owner`: vertex ownership (`eve`, `adam`, `rand`).
* `StochasticArena`: turn-based non-blocking stochastic arena `G = ((V, E), (V_∃, V_∀, V_R), Δ)`.
* `EveStrategy`, `AdamStrategy`: general history-dependent randomized strategies `Σ_∃^A`, `Σ_∀^A`.
* `PureMemorylessEve`, `PureMemorylessAdam`: pure memoryless strategies `Σ_∃`, `Σ_∀`.
* `PlayHistory`, `stepDist`, `historyMC`, `inducedMC`, `playMeasure`, `winProb`: lifted history
  Markov chain, induced pure memoryless Markov chain, play measure, and winning probability.
* `reachObjective`, `parityObjective`, `evenBSCCUnion`, `oddBSCCUnion`: game objectives and BSCC
  unions.
* `eveValue`, `adamValue`, `IsOptimalEve`, `IsOptimalAdam`: game values and optimality.

## Main results

* `playMeasure_pureMemoryless`: for pure memoryless strategies `(σ, γ)`, `playMeasure` coincides
  with `pathMeasure (inducedMC G σ γ)`.
* `winProb_parityObjective_pureMemoryless`: under pure memoryless strategies, `ℙ^v_{σ,γ}(PA(p))`
  equals `Pr^v_{σ,γ}(Reach(B_E))`.
* `determinacy_of_saddle_point`: any uniform pure memoryless saddle point implies determinacy,
  global pure memoryless optimality, and pure memoryless value sufficiency.
-/

namespace Papers.arxiv_2506_06223

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

public section

/-- Ownership of a vertex in a turn-based stochastic arena: Eve (`V_∃`), Adam (`V_∀`), or
random (`V_R`). -/
inductive Owner where
  | eve
  | adam
  | rand
  deriving DecidableEq, Repr

/-- A non-blocking turn-based stochastic arena `G = ((V, E), (V_∃, V_∀, V_R), Δ)`. -/
@[ext]
structure StochasticArena (V : Type*) where
  /-- Partition of `V` into Eve, Adam, and random vertices. -/
  owner : V → Owner
  /-- Directed edge set `E ⊆ V × V`. -/
  edges : Set (V × V)
  /-- Probabilistic transition distribution `Δ(v)` (used when `owner v = Owner.rand`). -/
  trans : V → PMF V
  /-- Every vertex has at least one outgoing edge. -/
  nonBlocking : ∀ v : V, ∃ w : V, (v, w) ∈ edges
  /-- For random vertices, outgoing edges are exactly the support of `trans v`. -/
  edge_iff_rand : ∀ v : V, owner v = Owner.rand → ∀ w : V, (v, w) ∈ edges ↔ trans v w ≠ 0

/-- Directed edge relation `E(u, v)` of a stochastic arena `G`. -/
abbrev StochasticArena.edge {V : Type*} (G : StochasticArena V) (u v : V) : Prop :=
  (u, v) ∈ G.edges

theorem StochasticArena.edge_iff {V : Type*} (G : StochasticArena V) (u v : V) :
    G.edge u v ↔ (u, v) ∈ G.edges := by
  unfold StochasticArena.edge
  exact show (u, v) ∈ G.edges ↔ (u, v) ∈ G.edges from Iff.rfl

/-- Real-valued random transition probability `Δ(v, w)` in a stochastic arena. -/
noncomputable def randProb {V : Type*} (G : StochasticArena V) (v w : V) : ℝ :=
  (G.trans v w).toReal

theorem randProb_eq {V : Type*} (G : StochasticArena V) (v w : V) :
    randProb G v w = (G.trans v w).toReal := by
  unfold randProb
  exact show (G.trans v w).toReal = (G.trans v w).toReal from rfl

theorem randProb_nonneg {V : Type*} (G : StochasticArena V) (v w : V) :
    0 ≤ randProb G v w :=
  show 0 ≤ (G.trans v w).toReal from ENNReal.toReal_nonneg

theorem randProb_le_one {V : Type*} (G : StochasticArena V) (v w : V) :
    randProb G v w ≤ 1 := by
  rw [randProb_eq]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (G.trans v).coe_le_one w)

theorem randProb_pos_iff_edge {V : Type*} (G : StochasticArena V) {v : V}
    (hv : G.owner v = Owner.rand) (w : V) :
    0 < randProb G v w ↔ G.edge v w := by
  rw [randProb_eq, ENNReal.toReal_pos_iff]
  dsimp only [StochasticArena.edge]
  rw [G.edge_iff_rand v hv w]
  exact ⟨fun h => ne_of_gt h.1, fun h => ⟨pos_iff_ne_zero.mpr h, PMF.apply_lt_top _ _⟩⟩

theorem sum_randProb_eq_one {V : Type*} [Fintype V] (G : StochasticArena V) (v : V) :
    ∑ w : V, randProb G v w = 1 :=
  Cslib.Probability.PMF.sum_toReal (G.trans v)

/-- An infinite sequence `π : ℕ → V` is a valid play of `G` if every consecutive pair is an edge. -/
def IsPlay {V : Type*} (G : StochasticArena V) (π : ℕ → V) : Prop :=
  ∀ n : ℕ, G.edge (π n) (π (n + 1))

/-- The set `Π_G` of all infinite plays in `G`. -/
def playSet {V : Type*} (G : StochasticArena V) : Set (ℕ → V) :=
  {π | IsPlay G π}

theorem mem_playSet_iff {V : Type*} (G : StochasticArena V) (π : ℕ → V) :
    π ∈ playSet G ↔ ∀ n : ℕ, G.edge (π n) (π (n + 1)) := by
  unfold playSet IsPlay
  exact show (∀ n : ℕ, G.edge (π n) (π (n + 1))) ↔ _ from Iff.rfl

/-- The reachability objective `RE(T) = {π ∈ Π_G | ∃ k, π k ∈ T}`. -/
def reachObjective {V : Type*} (G : StochasticArena V) (T : Set V) : Set (ℕ → V) :=
  playSet G ∩ reachEvent T

theorem reachObjective_eq {V : Type*} (G : StochasticArena V) (T : Set V) :
    reachObjective G T = playSet G ∩ reachEvent T := by
  unfold reachObjective
  exact show playSet G ∩ reachEvent T = _ from rfl

theorem reachObjective_subset_playSet {V : Type*} (G : StochasticArena V) (T : Set V) :
    reachObjective G T ⊆ playSet G := by
  rw [reachObjective_eq G T]
  exact Set.inter_subset_left

/-- The parity event on `ℕ → V`: the minimum priority appearing infinitely often is even. -/
def parityEvent {V : Type*} (p : V → ℕ) : Set (ℕ → V) :=
  {π | ∃ k : ℕ, Even k ∧ (∃ v ∈ infVisited π, p v = k) ∧ ∀ v ∈ infVisited π, k ≤ p v}

/-- The parity objective `PA(p) = {π ∈ Π_G | min(p(inf(π))) is even}`. -/
def parityObjective {V : Type*} (G : StochasticArena V) (p : V → ℕ) : Set (ℕ → V) :=
  playSet G ∩ parityEvent p

theorem parityObjective_eq {V : Type*} (G : StochasticArena V) (p : V → ℕ) :
    parityObjective G p = playSet G ∩ parityEvent p := by
  unfold parityObjective
  exact show playSet G ∩ parityEvent p = _ from rfl

theorem parityObjective_subset_playSet {V : Type*} (G : StochasticArena V) (p : V → ℕ) :
    parityObjective G p ⊆ playSet G := by
  rw [parityObjective_eq G p]
  exact Set.inter_subset_left

theorem mem_parityEvent_iff {V : Type*} (p : V → ℕ) (π : ℕ → V) :
    π ∈ parityEvent p ↔
      ∃ k : ℕ, Even k ∧ (∃ v ∈ infVisited π, p v = k) ∧ ∀ v ∈ infVisited π, k ≤ p v := by
  unfold parityEvent
  rfl

theorem measurableSet_playSet {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) : MeasurableSet (playSet G) := by
  have heq : playSet G = ⋂ n : ℕ, ⋃ u : V,
      ((fun π : ℕ → V => π n) ⁻¹' {u}) ∩ ((fun π : ℕ → V => π (n + 1)) ⁻¹' {w | G.edge u w}) := by
    ext π
    simp [playSet, IsPlay]
  rw [heq]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun u =>
    ((measurable_pi_apply n) MeasurableSet.of_discrete).inter
      ((measurable_pi_apply (n + 1)) MeasurableSet.of_discrete)

theorem measurableSet_reachObjective {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (T : Set V) :
    MeasurableSet (reachObjective G T) :=
  (measurableSet_playSet G).inter (measurableSet_reachEvent T)

theorem measurableSet_infVisited_mem {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (v : V) : MeasurableSet {π : ℕ → V | v ∈ infVisited π} := by
  have heq : {π : ℕ → V | v ∈ infVisited π} =
      ⋂ N : ℕ, ⋃ k : ℕ, (fun π : ℕ → V => π (N + k)) ⁻¹' {v} := by
    ext π
    simp only [Set.mem_ofPred_eq, mem_infVisited_iff, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h N
      obtain ⟨n, hn, hnv⟩ := h N
      exact ⟨n - N, by rw [Nat.add_sub_of_le hn]; exact hnv⟩
    · intro h N
      obtain ⟨k, hk⟩ := h N
      exact ⟨N + k, Nat.le_add_right N k, hk⟩
  rw [heq]
  exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun k =>
    (measurable_pi_apply (N + k)) MeasurableSet.of_discrete

theorem measurableSet_parityEvent {V : Type*} [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (p : V → ℕ) : MeasurableSet (parityEvent p) := by
  have _ : Fintype V := Fintype.ofFinite V
  have heq : parityEvent p =
      ⋃ k ∈ Finset.univ.image p,
        if Even k then
          (⋃ v ∈ Finset.univ.filter (fun v => p v = k), {π : ℕ → V | v ∈ infVisited π}) ∩
          (⋂ v ∈ Finset.univ.filter (fun v => p v < k), {π : ℕ → V | v ∈ infVisited π}ᶜ)
        else ∅ := by
    ext π
    simp only [parityEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨k, hke, ⟨v, hv, hpk⟩, hmin⟩
      refine ⟨k, ⟨v, hpk⟩, ?_⟩
      simp only [hke, ↓reduceIte, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
      exact ⟨⟨v, hpk, hv⟩, fun u hu hmem => not_le_of_gt hu (hmin u hmem)⟩
    · rintro ⟨k, ⟨_, _⟩, hk⟩
      by_cases hke : Even k
      · simp only [hke, ↓reduceIte, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_filter,
          Finset.mem_univ, true_and, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq] at hk
        obtain ⟨⟨v, hpk, hv⟩, hmin⟩ := hk
        exact ⟨k, hke, ⟨v, hv, hpk⟩, fun u hu => by
          by_contra hlt
          exact hmin u (not_le.mp hlt) hu⟩
      · simp [hke] at hk
  rw [heq]
  refine MeasurableSet.biUnion (Finset.countable_toSet _) fun k _ => ?_
  split_ifs
  · refine MeasurableSet.inter ?_ ?_
    · exact MeasurableSet.biUnion (Finset.countable_toSet _) fun v _ =>
        measurableSet_infVisited_mem v
    · exact MeasurableSet.biInter (Finset.countable_toSet _) fun v _ =>
        (measurableSet_infVisited_mem v).compl
  · exact MeasurableSet.empty

theorem measurableSet_parityObjective {V : Type*} [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (p : V → ℕ) :
    MeasurableSet (parityObjective G p) :=
  (measurableSet_playSet G).inter (measurableSet_parityEvent p)

section Strategies

/-- A general (history-dependent, randomized) strategy of Eve (`σ ∈ Σ_∃^A`). -/
@[ext]
structure EveStrategy {V : Type*} (G : StochasticArena V) where
  /-- Distribution over next vertices given past vertices `w` and current vertex `v`. -/
  choose : List V → V → PMF V
  /-- Support legality at Eve vertices. -/
  valid : ∀ (w : List V) (v : V), G.owner v = Owner.eve → ∀ v' : V, choose w v v' ≠ 0 → G.edge v v'

/-- A general (history-dependent, randomized) strategy of Adam (`γ ∈ Σ_∀^A`). -/
@[ext]
structure AdamStrategy {V : Type*} (G : StochasticArena V) where
  /-- Distribution over next vertices given past vertices `w` and current vertex `v`. -/
  choose : List V → V → PMF V
  /-- Support legality at Adam vertices. -/
  valid : ∀ (w : List V) (v : V), G.owner v = Owner.adam → ∀ v' : V, choose w v v' ≠ 0 → G.edge v v'

/-- A pure memoryless strategy of Eve (`σ ∈ Σ_∃`). -/
@[ext]
structure PureMemorylessEve {V : Type*} (G : StochasticArena V) where
  /-- Successor chosen at each Eve vertex. -/
  next : (v : V) → G.owner v = Owner.eve → V
  /-- Chosen successor is a legal outgoing edge. -/
  valid : ∀ (v : V) (h : G.owner v = Owner.eve), G.edge v (next v h)

/-- A pure memoryless strategy of Adam (`γ ∈ Σ_∀`). -/
@[ext]
structure PureMemorylessAdam {V : Type*} (G : StochasticArena V) where
  /-- Successor chosen at each Adam vertex. -/
  next : (v : V) → G.owner v = Owner.adam → V
  /-- Chosen successor is a legal outgoing edge. -/
  valid : ∀ (v : V) (h : G.owner v = Owner.adam), G.edge v (next v h)

theorem nonempty_pureMemorylessEve {V : Type*} (G : StochasticArena V) :
    Nonempty (PureMemorylessEve G) :=
  ⟨⟨fun v _ => Classical.choose (G.nonBlocking v),
    fun v _ => Classical.choose_spec (G.nonBlocking v)⟩⟩

theorem nonempty_pureMemorylessAdam {V : Type*} (G : StochasticArena V) :
    Nonempty (PureMemorylessAdam G) :=
  ⟨⟨fun v _ => Classical.choose (G.nonBlocking v),
    fun v _ => Classical.choose_spec (G.nonBlocking v)⟩⟩

theorem finite_pureMemorylessEve {V : Type*} [Finite V] (G : StochasticArena V) :
    Finite (PureMemorylessEve G) := by
  refine Finite.of_injective
    (fun (σ : PureMemorylessEve G) (v : {v : V // G.owner v = Owner.eve}) => σ.next v.1 v.2) ?_
  intro σ₁ σ₂ h
  ext v hv
  exact congrFun h ⟨v, hv⟩

theorem finite_pureMemorylessAdam {V : Type*} [Finite V] (G : StochasticArena V) :
    Finite (PureMemorylessAdam G) := by
  refine Finite.of_injective
    (fun (γ : PureMemorylessAdam G) (v : {v : V // G.owner v = Owner.adam}) => γ.next v.1 v.2) ?_
  intro γ₁ γ₂ h
  ext v hv
  exact congrFun h ⟨v, hv⟩

/-- Embed a pure memoryless Eve strategy into `Σ_∃^A`. -/
noncomputable def PureMemorylessEve.toStrategy {V : Type*} {G : StochasticArena V}
    (σ : PureMemorylessEve G) : EveStrategy G where
  choose _ v := if h : G.owner v = Owner.eve then PMF.pure (σ.next v h) else PMF.pure v
  valid _ v hv v' hv' := by
    simp only [hv, ↓reduceDIte, PMF.pure_apply] at hv'
    have heq : v' = σ.next v hv := by
      by_contra hne
      exact hv' (by simp [hne])
    exact heq ▸ σ.valid v hv

theorem PureMemorylessEve.toStrategy_choose {V : Type*} {G : StochasticArena V}
    (σ : PureMemorylessEve G) (w : List V) {v : V} (hv : G.owner v = Owner.eve) :
    σ.toStrategy.choose w v = PMF.pure (σ.next v hv) := by
  unfold PureMemorylessEve.toStrategy
  simp [hv]

/-- Embed a pure memoryless Adam strategy into `Σ_∀^A`. -/
noncomputable def PureMemorylessAdam.toStrategy {V : Type*} {G : StochasticArena V}
    (γ : PureMemorylessAdam G) : AdamStrategy G where
  choose _ v := if h : G.owner v = Owner.adam then PMF.pure (γ.next v h) else PMF.pure v
  valid _ v hv v' hv' := by
    simp only [hv, ↓reduceDIte, PMF.pure_apply] at hv'
    have heq : v' = γ.next v hv := by
      by_contra hne
      exact hv' (by simp [hne])
    exact heq ▸ γ.valid v hv

theorem PureMemorylessAdam.toStrategy_choose {V : Type*} {G : StochasticArena V}
    (γ : PureMemorylessAdam G) (w : List V) {v : V} (hv : G.owner v = Owner.adam) :
    γ.toStrategy.choose w v = PMF.pure (γ.next v hv) := by
  unfold PureMemorylessAdam.toStrategy
  simp [hv]

theorem nonempty_eveStrategy {V : Type*} (G : StochasticArena V) : Nonempty (EveStrategy G) :=
  let ⟨σ⟩ := nonempty_pureMemorylessEve G
  ⟨σ.toStrategy⟩

theorem nonempty_adamStrategy {V : Type*} (G : StochasticArena V) : Nonempty (AdamStrategy G) :=
  let ⟨γ⟩ := nonempty_pureMemorylessAdam G
  ⟨γ.toStrategy⟩

/-- Finite non-empty play history `w · v ∈ V^* · V`, storing past vertices and current vertex. -/
@[ext]
structure PlayHistory (V : Type*) where
  /-- Past vertices visited before `current`. -/
  past : List V
  /-- Current vertex at the end of the history. -/
  current : V

instance {V : Type*} : MeasurableSpace (PlayHistory V) := ⊤

instance {V : Type*} : DiscreteMeasurableSpace (PlayHistory V) := ⟨fun _ => trivial⟩

instance {V : Type*} [Countable V] : Countable (PlayHistory V) :=
  Countable.of_equiv (List V × V)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun h => (h.past, h.current)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- One-step vertex distribution induced by general strategies `(σ, γ)` at history `(w, u)`. -/
noncomputable def stepDist {V : Type*} (G : StochasticArena V)
    (σ : EveStrategy G) (γ : AdamStrategy G) (w : List V) (u : V) : PMF V :=
  match G.owner u with
  | Owner.eve => σ.choose w u
  | Owner.adam => γ.choose w u
  | Owner.rand => G.trans u

theorem stepDist_eve {V : Type*} (G : StochasticArena V)
    (σ : EveStrategy G) (γ : AdamStrategy G) (w : List V) {u : V}
    (hu : G.owner u = Owner.eve) :
    stepDist G σ γ w u = σ.choose w u := by
  have ho : G.owner u = Owner.eve := hu
  unfold stepDist
  rw [ho]

theorem stepDist_adam {V : Type*} (G : StochasticArena V)
    (σ : EveStrategy G) (γ : AdamStrategy G) (w : List V) {u : V}
    (hu : G.owner u = Owner.adam) :
    stepDist G σ γ w u = γ.choose w u := by
  have ho : G.owner u = Owner.adam := hu
  unfold stepDist
  rw [ho]

theorem stepDist_rand {V : Type*} (G : StochasticArena V)
    (σ : EveStrategy G) (γ : AdamStrategy G) (w : List V) {u : V}
    (hu : G.owner u = Owner.rand) :
    stepDist G σ γ w u = G.trans u := by
  have ho : G.owner u = Owner.rand := hu
  unfold stepDist
  rw [ho]

theorem stepDist_valid {V : Type*} (G : StochasticArena V)
    (σ : EveStrategy G) (γ : AdamStrategy G) (w : List V) (u v : V)
    (h : stepDist G σ γ w u v ≠ 0) : G.edge u v := by
  cases ho : G.owner u with
  | eve =>
    rw [stepDist_eve G σ γ w ho] at h
    exact σ.valid w u ho v h
  | adam =>
    rw [stepDist_adam G σ γ w ho] at h
    exact γ.valid w u ho v h
  | rand =>
    rw [stepDist_rand G σ γ w ho] at h
    exact (G.edge_iff_rand u ho v).mpr h

/-- The lifted countable-state Markov chain on `PlayHistory V` induced by general strategies
`(σ, γ)`. -/
noncomputable def historyMC {V : Type*} (G : StochasticArena V)
    (σ : EveStrategy G) (γ : AdamStrategy G) :
    Cslib.Probability.MarkovChain (PlayHistory V) where
  step h := (stepDist G σ γ h.past h.current).map (fun v' => ⟨h.past ++ [h.current], v'⟩)

theorem historyMC_step {V : Type*} (G : StochasticArena V)
    (σ : EveStrategy G) (γ : AdamStrategy G) (h : PlayHistory V) :
    (historyMC G σ γ).step h =
      (stepDist G σ γ h.past h.current).map (fun v' => ⟨h.past ++ [h.current], v'⟩) := by
  unfold historyMC
  exact show (stepDist G σ γ h.past h.current).map
    (fun v' => PlayHistory.mk (h.past ++ [h.current]) v') = _ from rfl

theorem historyMC_eq_of_stepDist {V : Type*} {G₁ G₂ : StochasticArena V}
    {σ₁ : EveStrategy G₁} {γ₁ : AdamStrategy G₁}
    {σ₂ : EveStrategy G₂} {γ₂ : AdamStrategy G₂}
    (h : ∀ (w : List V) (u : V), stepDist G₁ σ₁ γ₁ w u = stepDist G₂ σ₂ γ₂ w u) :
    historyMC G₁ σ₁ γ₁ = historyMC G₂ σ₂ γ₂ := by
  unfold historyMC
  congr 1
  funext hist
  rw [h hist.past hist.current]

/-- The finite-state Markov chain `M_{σ,γ}` on `V` induced by pure memoryless strategies `(σ, γ)`.
-/
noncomputable def inducedMC {V : Type*} (G : StochasticArena V)
    (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) :
    Cslib.Probability.MarkovChain V where
  step u :=
    if he : G.owner u = Owner.eve then PMF.pure (σ.next u he)
    else if ha : G.owner u = Owner.adam then PMF.pure (γ.next u ha)
    else G.trans u

theorem transProb_inducedMC_eve {V : Type*} [DecidableEq V] (G : StochasticArena V)
    (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) {u : V}
    (hu : G.owner u = Owner.eve) (w : V) :
    transProb (inducedMC G σ γ) u w = if w = σ.next u hu then 1 else 0 := by
  rw [transProb_eq]
  change ((if he : G.owner u = Owner.eve then PMF.pure (σ.next u he)
    else if ha : G.owner u = Owner.adam then PMF.pure (γ.next u ha)
    else G.trans u) w).toReal = _
  simp only [hu, ↓reduceDIte, PMF.pure_apply]
  split_ifs <;> simp

theorem transProb_inducedMC_adam {V : Type*} [DecidableEq V] (G : StochasticArena V)
    (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) {u : V}
    (hu : G.owner u = Owner.adam) (w : V) :
    transProb (inducedMC G σ γ) u w = if w = γ.next u hu then 1 else 0 := by
  rw [transProb_eq]
  change ((if he : G.owner u = Owner.eve then PMF.pure (σ.next u he)
    else if ha : G.owner u = Owner.adam then PMF.pure (γ.next u ha)
    else G.trans u) w).toReal = _
  have hne : G.owner u ≠ Owner.eve := by rw [hu]; decide
  rw [dite_eq_right_of_eq_false (eq_false hne), dite_eq_left_of_eq_true (eq_true hu),
    PMF.pure_apply]
  split_ifs <;> simp

theorem transProb_inducedMC_rand {V : Type*} (G : StochasticArena V)
    (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) {u : V}
    (hu : G.owner u = Owner.rand) (w : V) :
    transProb (inducedMC G σ γ) u w = randProb G u w := by
  rw [transProb_eq, randProb_eq]
  have hne1 : G.owner u ≠ Owner.eve := by rw [hu]; decide
  have hne2 : G.owner u ≠ Owner.adam := by rw [hu]; decide
  change ((if he : G.owner u = Owner.eve then PMF.pure (σ.next u he)
    else if ha : G.owner u = Owner.adam then PMF.pure (γ.next u ha)
    else G.trans u) w).toReal = _
  simp only [hne1, hne2, ↓reduceDIte]

theorem transProb_inducedMC_pos_imp_edge {V : Type*} (G : StochasticArena V)
    (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) {u w : V}
    (h : 0 < transProb (inducedMC G σ γ) u w) : G.edge u w := by
  classical
  cases ho : G.owner u with
  | eve =>
    rw [transProb_inducedMC_eve G σ γ ho w] at h
    split_ifs at h with hw
    · exact hw ▸ σ.valid u ho
    · linarith
  | adam =>
    rw [transProb_inducedMC_adam G σ γ ho w] at h
    split_ifs at h with hw
    · exact hw ▸ γ.valid u ho
    · linarith
  | rand =>
    rw [transProb_inducedMC_rand G σ γ ho w] at h
    exact (randProb_pos_iff_edge G ho w).mp h

/-- The probability measure `ℙ^v_{σ,γ}` on infinite paths `ℕ → V` induced by arbitrary
history-dependent randomized strategies `σ ∈ Σ_∃^A`, `γ ∈ Σ_∀^A` from initial vertex `v`. -/
noncomputable def playMeasure {V : Type*} [Countable V] [MeasurableSpace V]
    (G : StochasticArena V) (σ : EveStrategy G) (γ : AdamStrategy G) (v : V) : Measure (ℕ → V) :=
  Measure.map (fun (H : ℕ → PlayHistory V) (n : ℕ) => (H n).current)
    (pathMeasure (historyMC G σ γ) ⟨[], v⟩)

theorem measurable_projPlay {V : Type*} [MeasurableSpace V] :
    Measurable (fun (H : ℕ → PlayHistory V) (n : ℕ) => (H n).current) :=
  measurable_pi_iff.mpr fun n =>
    (Measurable.of_discrete (f := fun h : PlayHistory V => h.current)).comp (measurable_pi_apply n)

theorem playMeasure_eq {V : Type*} [Countable V] [MeasurableSpace V] (G : StochasticArena V)
    (σ : EveStrategy G) (γ : AdamStrategy G) (v : V) :
    playMeasure G σ γ v =
      Measure.map (fun (H : ℕ → PlayHistory V) (n : ℕ) => (H n).current)
        (pathMeasure (historyMC G σ γ) ⟨[], v⟩) := by
  unfold playMeasure
  exact show Measure.map _ (pathMeasure (historyMC G σ γ) ⟨[], v⟩) = _ from rfl

theorem playMeasure_isProbabilityMeasure {V : Type*} [Countable V] [MeasurableSpace V]
    (G : StochasticArena V) (σ : EveStrategy G) (γ : AdamStrategy G) (v : V) :
    IsProbabilityMeasure (playMeasure G σ γ v) := by
  rw [playMeasure_eq]
  have _ : IsProbabilityMeasure (pathMeasure (historyMC G σ γ) ⟨[], v⟩) :=
    pathMeasure_isProbabilityMeasure _ _
  exact ⟨by rw [Measure.map_apply measurable_projPlay MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

theorem playMeasure_playSet_eq_one {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V)
    (σ : EveStrategy G) (γ : AdamStrategy G) (v : V) :
    playMeasure G σ γ v (playSet G) = 1 := by
  have _ : IsProbabilityMeasure (playMeasure G σ γ v) :=
    playMeasure_isProbabilityMeasure G σ γ v
  rw [← prob_compl_eq_zero_iff (measurableSet_playSet G), playMeasure_eq,
    Measure.map_apply measurable_projPlay (measurableSet_playSet G).compl]
  have hsub : (fun (H : ℕ → PlayHistory V) (n : ℕ) => (H n).current) ⁻¹' (playSet G)ᶜ =
      ⋃ n : ℕ, {H : ℕ → PlayHistory V | ¬ G.edge (H n).current (H (n + 1)).current} := by
    ext H
    simp [playSet, IsPlay]
  rw [hsub]
  refine measure_iUnion_null fun n => ?_
  let μ := pathMeasure (historyMC G σ γ) ⟨[], v⟩
  let E : Set (PlayHistory V × PlayHistory V) := {p | ¬ G.edge p.1.current p.2.current}
  have hpair : μ {H : ℕ → PlayHistory V | ¬ G.edge (H n).current (H (n + 1)).current} =
      (μ.map (fun H : ℕ → PlayHistory V => (H n, H (n + 1)))) E := by
    rw [Measure.map_apply ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1)))
      MeasurableSet.of_discrete]
    rfl
  rw [hpair]
  have hlaw : μ.map (fun H : ℕ → PlayHistory V => (H n, H (n + 1))) =
      (μ.map (fun H : ℕ → PlayHistory V => H n)) ⊗ₘ mcKernel (historyMC G σ γ) := by
    dsimp only [μ]
    rw [pathMeasure_eq]
    exact TauCeti.Probability.markovChainLaw_map_pair_succ
      (Measure.dirac (PlayHistory.mk [] v)) (mcKernel (historyMC G σ γ)) n
  rw [hlaw, Measure.compProd_apply MeasurableSet.of_discrete]
  refine (lintegral_eq_zero_iff Measurable.of_discrete).mpr ?_
  refine Filter.Eventually.of_forall fun h => ?_
  dsimp only [Pi.zero_apply]
  rw [mcKernel_apply, PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete, Set.disjoint_iff]
  rintro h' ⟨hsupp, hmem⟩
  rw [historyMC_step, PMF.mem_support_map_iff] at hsupp
  obtain ⟨v', hv', rfl⟩ := hsupp
  exact hmem (stepDist_valid G σ γ h.past h.current v' ((PMF.mem_support_iff _ _).mp hv'))

/-- For pure memoryless strategies `(σ, γ)`, the lifted `playMeasure` coincides identically with
`pathMeasure (inducedMC G σ γ)`. -/
theorem playMeasure_pureMemoryless {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V)
    (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) (v : V) :
    playMeasure G σ.toStrategy γ.toStrategy v = pathMeasure (inducedMC G σ γ) v := by
  rw [playMeasure_eq, pathMeasure_eq, pathMeasure_eq]
  have hf : Measurable (fun h : PlayHistory V => h.current) := Measurable.of_discrete
  have hcomp : ∀ h : PlayHistory V,
      (mcKernel (historyMC G σ.toStrategy γ.toStrategy) h).map (fun h' => h'.current) =
        mcKernel (inducedMC G σ γ) h.current := by
    intro h
    rw [mcKernel_apply, mcKernel_apply, PMF.toMeasure_map _ _ hf]
    congr 1
    rw [historyMC_step, PMF.map_comp]
    have hid : (fun h' : PlayHistory V => h'.current) ∘
        (fun v' => PlayHistory.mk (h.past ++ [h.current]) v') = id := rfl
    rw [hid, PMF.map_id]
    ext w
    unfold stepDist inducedMC PureMemorylessEve.toStrategy PureMemorylessAdam.toStrategy
    cases ho : G.owner h.current with
    | eve => simp [ho]
    | adam => simp [ho]
    | rand => simp [ho]
  have hmap := Measure.markovChainLaw_map_comp
    (ν := Measure.dirac (PlayHistory.mk [] v))
    (η := mcKernel (historyMC G σ.toStrategy γ.toStrategy))
    (κ := mcKernel (inducedMC G σ γ)) hf hcomp
  simpa [Measure.map_dirac' hf] using hmap

/-- Winning probability `ℙ^v_{σ,γ}(Φ)` for Eve under strategies `(σ, γ)` from vertex `v`. -/
noncomputable def winProb {V : Type*} [Countable V] [MeasurableSpace V] (G : StochasticArena V)
    (σ : EveStrategy G) (γ : AdamStrategy G) (Φ : Set (ℕ → V)) (v : V) : ℝ :=
  (playMeasure G σ γ v).real Φ

theorem winProb_eq {V : Type*} [Countable V] [MeasurableSpace V] (G : StochasticArena V)
    (σ : EveStrategy G) (γ : AdamStrategy G) (Φ : Set (ℕ → V)) (v : V) :
    winProb G σ γ Φ v = (playMeasure G σ γ v).real Φ := by
  unfold winProb
  exact show (playMeasure G σ γ v).real Φ = _ from rfl

theorem winProb_nonneg {V : Type*} [Countable V] [MeasurableSpace V] (G : StochasticArena V)
    (σ : EveStrategy G) (γ : AdamStrategy G) (Φ : Set (ℕ → V)) (v : V) :
    0 ≤ winProb G σ γ Φ v :=
  show 0 ≤ (playMeasure G σ γ v).real Φ from measureReal_nonneg

theorem winProb_le_one {V : Type*} [Countable V] [MeasurableSpace V] (G : StochasticArena V)
    (σ : EveStrategy G) (γ : AdamStrategy G) (Φ : Set (ℕ → V)) (v : V) :
    winProb G σ γ Φ v ≤ 1 := by
  have _ : IsProbabilityMeasure (playMeasure G σ γ v) :=
    playMeasure_isProbabilityMeasure G σ γ v
  rw [winProb_eq, Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

theorem winProb_inter_playSet {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V)
    (σ : EveStrategy G) (γ : AdamStrategy G) {Φ : Set (ℕ → V)} (v : V) :
    winProb G σ γ (playSet G ∩ Φ) v = winProb G σ γ Φ v := by
  have _ : IsProbabilityMeasure (playMeasure G σ γ v) :=
    playMeasure_isProbabilityMeasure G σ γ v
  rw [winProb_eq, winProb_eq]
  have hae : ∀ᵐ π ∂playMeasure G σ γ v, π ∈ playSet G := by
    rw [ae_iff]
    change playMeasure G σ γ v (playSet G)ᶜ = 0
    rw [prob_compl_eq_zero_iff (measurableSet_playSet G)]
    exact playMeasure_playSet_eq_one G σ γ v
  have hEq : playMeasure G σ γ v (playSet G ∩ Φ) = playMeasure G σ γ v Φ := by
    refine measure_congr ?_
    filter_upwards [hae] with π hπ
    exact ⟨fun h => h.2, fun h => ⟨hπ, h⟩⟩
  simp [Measure.real, hEq]

theorem winProb_compl_playSet {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V)
    (σ : EveStrategy G) (γ : AdamStrategy G) {Φ : Set (ℕ → V)} (hΦ : MeasurableSet Φ)
    (hsub : Φ ⊆ playSet G) (v : V) :
    winProb G σ γ (playSet G \ Φ) v = 1 - winProb G σ γ Φ v := by
  have _ : IsProbabilityMeasure (playMeasure G σ γ v) :=
    playMeasure_isProbabilityMeasure G σ γ v
  have h1 : playMeasure G σ γ v (playSet G \ Φ) + playMeasure G σ γ v Φ = 1 := by
    rw [← measure_union disjoint_sdiff_self_left hΦ, Set.sdiff_union_of_subset hsub]
    exact playMeasure_playSet_eq_one G σ γ v
  rw [winProb_eq, winProb_eq, Measure.real, Measure.real]
  have hto := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hto
  linarith

theorem winProb_reachObjective_pureMemoryless {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V)
    (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) (T : Set V) (v : V) :
    winProb G σ.toStrategy γ.toStrategy (reachObjective G T) v =
      reachProb (inducedMC G σ γ) T v := by
  rw [reachObjective, winProb_inter_playSet G, winProb_eq, playMeasure_pureMemoryless, reachProb_eq]

/-- The union `B_E = ⋃_{min(p(B)) even} B` of all even BSCCs of a Markov chain `P` with priority
function `p`. -/
def evenBSCCUnion {V : Type*} [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (P : Cslib.Probability.MarkovChain V) (p : V → ℕ) : Set V :=
  ⋃ B ∈ {B : Set V | IsBSCC P B ∧
    ∃ k : ℕ, Even k ∧ (∃ u ∈ B, p u = k) ∧ ∀ u ∈ B, k ≤ p u}, B

theorem mem_evenBSCCUnion_iff {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (p : V → ℕ) (v : V) :
    v ∈ evenBSCCUnion P p ↔
      ∃ B : Set V, (IsBSCC P B ∧
        ∃ k : ℕ, Even k ∧ (∃ u ∈ B, p u = k) ∧ ∀ u ∈ B, k ≤ p u) ∧ v ∈ B := by
  unfold evenBSCCUnion
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]

/-- The union `B_O = ⋃_{min(p(B)) odd} B` of all odd BSCCs of a Markov chain `P` with priority
function `p`. -/
def oddBSCCUnion {V : Type*} [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (P : Cslib.Probability.MarkovChain V) (p : V → ℕ) : Set V :=
  ⋃ B ∈ {B : Set V | IsBSCC P B ∧
    ∃ k : ℕ, Odd k ∧ (∃ u ∈ B, p u = k) ∧ ∀ u ∈ B, k ≤ p u}, B

theorem mem_oddBSCCUnion_iff {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (p : V → ℕ) (v : V) :
    v ∈ oddBSCCUnion P p ↔
      ∃ B : Set V, (IsBSCC P B ∧
        ∃ k : ℕ, Odd k ∧ (∃ u ∈ B, p u = k) ∧ ∀ u ∈ B, k ≤ p u) ∧ v ∈ B := by
  unfold oddBSCCUnion
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]

/-- Under pure memoryless strategies `(σ, γ)`, Eve's winning probability for the parity objective
`PA(p)` equals the reachability probability of the union `B_E` of even BSCCs of `M_{σ,γ}`. -/
theorem winProb_parityObjective_pureMemoryless {V : Type*} [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V)
    (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) (p : V → ℕ) (v : V) :
    winProb G σ.toStrategy γ.toStrategy (parityObjective G p) v =
      reachProb (inducedMC G σ γ) (evenBSCCUnion (inducedMC G σ γ) p) v := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  rw [parityObjective, winProb_inter_playSet, winProb_eq, playMeasure_pureMemoryless]
  let P := inducedMC G σ γ
  let S_E : Set (Set V) :=
    {B : Set V | IsBSCC P B ∧ ∃ k : ℕ, Even k ∧ (∃ u ∈ B, p u = k) ∧ ∀ u ∈ B, k ≤ p u}
  have hlim : ∀ᵐ π ∂pathMeasure P v, infVisited π ∈ bsccSet P := by
    have h1 := limit_behavior_markov_chain P v
    have _ : IsProbabilityMeasure (pathMeasure P v) := pathMeasure_isProbabilityMeasure P v
    have hm : MeasurableSet {π : ℕ → V | infVisited π ∈ bsccSet P} := by
      have heq : {π : ℕ → V | infVisited π ∈ bsccSet P} =
          ⋃ B ∈ (bsccSet P).toFinite.toFinset, {π : ℕ → V | infVisited π = B} := by
        ext π
        simp
      rw [heq]
      refine MeasurableSet.biUnion (Finset.countable_toSet _) fun B _ => ?_
      have hB : {π : ℕ → V | infVisited π = B} =
          (⋂ u ∈ Finset.univ.filter (fun u => u ∈ B), {π | u ∈ infVisited π}) ∩
          (⋂ u ∈ Finset.univ.filter (fun u => u ∉ B), {π | u ∈ infVisited π}ᶜ) := by
        ext π
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_filter,
          Finset.mem_univ, true_and, Set.mem_compl_iff]
        constructor
        · intro h; subst h; exact ⟨fun _ hu => hu, fun _ hu => hu⟩
        · rintro ⟨h1, h2⟩
          ext u
          by_cases hu : u ∈ B
          · exact ⟨fun _ => hu, fun _ => h1 u hu⟩
          · exact ⟨fun h => absurd h (h2 u hu), fun h => absurd h hu⟩
      rw [hB]
      exact (MeasurableSet.biInter (Finset.countable_toSet _) fun u _ =>
        measurableSet_infVisited_mem u).inter
        (MeasurableSet.biInter (Finset.countable_toSet _) fun u _ =>
          (measurableSet_infVisited_mem u).compl)
    rw [ae_iff]
    change pathMeasure P v {π : ℕ → V | infVisited π ∈ bsccSet P}ᶜ = 0
    rw [prob_compl_eq_zero_iff hm]
    exact h1
  have hpeq : pathMeasure P v (parityEvent p) =
      pathMeasure P v {π : ℕ → V | infVisited π ∈ S_E} := by
    refine measure_congr ?_
    filter_upwards [hlim] with π hπ
    exact ⟨fun hp => ⟨(mem_bsccSet_iff P _).mp hπ, hp⟩, fun h => h.2⟩
  have hreal_eq : (pathMeasure P v).real (parityEvent p) =
      (pathMeasure P v).real {π : ℕ → V | infVisited π ∈ S_E} := by
    simp [Measure.real, hpeq]
  rw [hreal_eq]
  exact pathMeasure_infVisited_mem_eq_reachProb P S_E
    (fun _ h => (mem_bsccSet_iff P _).mpr h.1) v

end Strategies

section ValuesAndDeterminacy

/-- Eve's value `⟨E⟩(Φ)(v) = sup_{σ ∈ Σ_∃^A} inf_{γ ∈ Σ_∀^A} ℙ^v_{σ,γ}(Φ)`. -/
noncomputable def eveValue {V : Type*} [Countable V] [MeasurableSpace V] (G : StochasticArena V)
    (Φ : Set (ℕ → V)) (v : V) : ℝ :=
  ⨆ σ : EveStrategy G, ⨅ γ : AdamStrategy G, winProb G σ γ Φ v

/-- Adam's value `⟨A⟩(Π \ Φ)(v) = sup_{γ ∈ Σ_∀^A} inf_{σ ∈ Σ_∃^A} ℙ^v_{σ,γ}(Π \ Φ)`. -/
noncomputable def adamValue {V : Type*} [Countable V] [MeasurableSpace V] (G : StochasticArena V)
    (Φ : Set (ℕ → V)) (v : V) : ℝ :=
  ⨆ γ : AdamStrategy G, ⨅ σ : EveStrategy G, winProb G σ γ (playSet G \ Φ) v

/-- Strategy `σ ∈ Σ_∃^A` is optimal for Eve from vertex `v` for objective `Φ`. -/
def IsOptimalEve {V : Type*} [Countable V] [MeasurableSpace V] (G : StochasticArena V)
    (Φ : Set (ℕ → V)) (σ : EveStrategy G) (v : V) : Prop :=
  (⨅ γ : AdamStrategy G, winProb G σ γ Φ v) = eveValue G Φ v

theorem isOptimalEve_iff {V : Type*} [Countable V] [MeasurableSpace V] (G : StochasticArena V)
    (Φ : Set (ℕ → V)) (σ : EveStrategy G) (v : V) :
    IsOptimalEve G Φ σ v ↔ (⨅ γ : AdamStrategy G, winProb G σ γ Φ v) = eveValue G Φ v := by
  unfold IsOptimalEve
  exact show (⨅ γ : AdamStrategy G, winProb G σ γ Φ v) = eveValue G Φ v ↔ _ from Iff.rfl

/-- Strategy `γ ∈ Σ_∀^A` is optimal for Adam from vertex `v` for objective `Φ`
(winning objective `Π \ Φ` for Adam). -/
def IsOptimalAdam {V : Type*} [Countable V] [MeasurableSpace V] (G : StochasticArena V)
    (Φ : Set (ℕ → V)) (γ : AdamStrategy G) (v : V) : Prop :=
  (⨅ σ : EveStrategy G, winProb G σ γ (playSet G \ Φ) v) = adamValue G Φ v

theorem isOptimalAdam_iff {V : Type*} [Countable V] [MeasurableSpace V] (G : StochasticArena V)
    (Φ : Set (ℕ → V)) (γ : AdamStrategy G) (v : V) :
    IsOptimalAdam G Φ γ v ↔
      (⨅ σ : EveStrategy G, winProb G σ γ (playSet G \ Φ) v) = adamValue G Φ v := by
  unfold IsOptimalAdam
  exact show (⨅ σ : EveStrategy G, winProb G σ γ (playSet G \ Φ) v) =
    adamValue G Φ v ↔ _ from Iff.rfl

/-- A pure memoryless saddle point `(σ*, γ*)` against all general strategies yields determinacy
(`⟨E⟩(Φ)(v) + ⟨A⟩(Π \ Φ)(v) = 1`), global pure memoryless optimality for both players, and
equality of the general `sup-inf` value with the pure memoryless `sup-inf` value. -/
theorem determinacy_of_saddle_point {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) {Φ : Set (ℕ → V)}
    (hΦ : MeasurableSet Φ) (hsub : Φ ⊆ playSet G)
    (σStar : PureMemorylessEve G) (γStar : PureMemorylessAdam G)
    (hEve : ∀ v : V, ∀ σ : EveStrategy G,
      winProb G σ γStar.toStrategy Φ v ≤ winProb G σStar.toStrategy γStar.toStrategy Φ v)
    (hAdam : ∀ v : V, ∀ γ : AdamStrategy G,
      winProb G σStar.toStrategy γStar.toStrategy Φ v ≤ winProb G σStar.toStrategy γ Φ v) :
    (∀ v : V, eveValue G Φ v = winProb G σStar.toStrategy γStar.toStrategy Φ v) ∧
    (∀ v : V, eveValue G Φ v + adamValue G Φ v = 1) ∧
    (∀ v : V, IsOptimalEve G Φ σStar.toStrategy v ∧ IsOptimalAdam G Φ γStar.toStrategy v) ∧
    (∀ v : V, eveValue G Φ v =
      ⨆ σ : PureMemorylessEve G, ⨅ γ : PureMemorylessAdam G,
        winProb G σ.toStrategy γ.toStrategy Φ v) := by
  have _ : Nonempty (EveStrategy G) := nonempty_eveStrategy G
  have _ : Nonempty (AdamStrategy G) := nonempty_adamStrategy G
  have _ : Nonempty (PureMemorylessEve G) := nonempty_pureMemorylessEve G
  have _ : Nonempty (PureMemorylessAdam G) := nonempty_pureMemorylessAdam G
  have hBddBelow_γ : ∀ (σ : EveStrategy G) (v : V),
      BddBelow (Set.range fun γ : AdamStrategy G => winProb G σ γ Φ v) :=
    fun _ _ => ⟨0, by rintro _ ⟨_, rfl⟩; exact winProb_nonneg ..⟩
  have hBddAbove_σ : ∀ v : V,
      BddAbove (Set.range fun σ : EveStrategy G => ⨅ γ : AdamStrategy G, winProb G σ γ Φ v) :=
    fun v => ⟨1, by
      rintro _ ⟨σ, rfl⟩
      exact ciInf_le_of_le (hBddBelow_γ σ v) γStar.toStrategy (winProb_le_one ..)⟩
  have hBddBelow_σA : ∀ (γ : AdamStrategy G) (v : V),
      BddBelow (Set.range fun σ : EveStrategy G => winProb G σ γ (playSet G \ Φ) v) :=
    fun _ _ => ⟨0, by rintro _ ⟨_, rfl⟩; exact winProb_nonneg ..⟩
  have hBddAbove_γA : ∀ v : V,
      BddAbove (Set.range fun γ : AdamStrategy G =>
        ⨅ σ : EveStrategy G, winProb G σ γ (playSet G \ Φ) v) :=
    fun v => ⟨1, by
      rintro _ ⟨γ, rfl⟩
      exact ciInf_le_of_le (hBddBelow_σA γ v) σStar.toStrategy (winProb_le_one ..)⟩
  have heve_eq : ∀ v : V, eveValue G Φ v = winProb G σStar.toStrategy γStar.toStrategy Φ v := by
    intro v
    apply le_antisymm
    · refine ciSup_le fun σ => ?_
      exact (ciInf_le (hBddBelow_γ σ v) γStar.toStrategy).trans (hEve v σ)
    · refine le_ciSup_of_le (hBddAbove_σ v) σStar.toStrategy ?_
      exact le_ciInf fun γ => hAdam v γ
  have hadam_eq : ∀ v : V,
      adamValue G Φ v = 1 - winProb G σStar.toStrategy γStar.toStrategy Φ v := by
    intro v
    apply le_antisymm
    · refine ciSup_le fun γ => ?_
      refine (ciInf_le (hBddBelow_σA γ v) σStar.toStrategy).trans ?_
      rw [winProb_compl_playSet G _ _ hΦ hsub v]
      linarith [hAdam v γ]
    · refine le_ciSup_of_le (hBddAbove_γA v) γStar.toStrategy ?_
      refine le_ciInf fun σ => ?_
      rw [winProb_compl_playSet G _ _ hΦ hsub v]
      linarith [hEve v σ]
  refine ⟨heve_eq, fun v => by rw [heve_eq v, hadam_eq v]; ring, fun v => ⟨?_, ?_⟩, fun v => ?_⟩
  · unfold IsOptimalEve
    rw [heve_eq v]
    exact le_antisymm (ciInf_le (hBddBelow_γ σStar.toStrategy v) γStar.toStrategy)
      (le_ciInf fun γ => hAdam v γ)
  · unfold IsOptimalAdam
    rw [hadam_eq v]
    refine le_antisymm ?_ ?_
    · refine (ciInf_le (hBddBelow_σA γStar.toStrategy v) σStar.toStrategy).trans ?_
      rw [winProb_compl_playSet G _ _ hΦ hsub v]
    · refine le_ciInf fun σ => ?_
      rw [winProb_compl_playSet G _ _ hΦ hsub v]
      linarith [hEve v σ]
  · rw [heve_eq v]
    have hBddBelow_pm : ∀ (σ : PureMemorylessEve G),
        BddBelow (Set.range fun γ : PureMemorylessAdam G =>
          winProb G σ.toStrategy γ.toStrategy Φ v) :=
      fun _ => ⟨0, by rintro _ ⟨_, rfl⟩; exact winProb_nonneg ..⟩
    have hBddAbove_pm : BddAbove (Set.range fun σ : PureMemorylessEve G =>
        ⨅ γ : PureMemorylessAdam G, winProb G σ.toStrategy γ.toStrategy Φ v) :=
      ⟨1, by
        rintro _ ⟨σ, rfl⟩
        exact ciInf_le_of_le (hBddBelow_pm σ) γStar (winProb_le_one ..)⟩
    apply le_antisymm
    · refine le_ciSup_of_le hBddAbove_pm σStar ?_
      exact le_ciInf fun γ => hAdam v γ.toStrategy
    · refine ciSup_le fun σ => ?_
      exact (ciInf_le (hBddBelow_pm σ) γStar).trans (hEve v σ.toStrategy)

end ValuesAndDeterminacy

end

end Papers.arxiv_2506_06223
