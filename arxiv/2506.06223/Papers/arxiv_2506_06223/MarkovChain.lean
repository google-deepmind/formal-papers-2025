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

public import CslibFrontier.Probability.MarkovChain.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Probability.Kernel.ClosedClass.Basic
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Kernel.Reachability
public import TauCeti.Probability.Process.MarkovChain
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Probability.MarkovChain.ClosedClass
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.Reachability
import TauCeti.Probability.MarkovChain.Recurrence

/-!
# Finite-State Discrete-Time Markov Chains: Reachability and Limit Behavior

This module formalizes Section 2.1 ("Discrete-Time Markov Chains") of Berthon, Katoen, and Zhou
(`arXiv:2506.06223`), built directly on `Cslib.Probability.MarkovChain` and `TauCeti`'s
measure-theoretic Markov-chain path laws (`TauCeti.Probability.markovChainLaw`).

## Main definitions

* `Papers.arxiv_2506_06223.mcKernel`: Markov kernel `Kernel.ofPMF P.step` associated with a
  `Cslib.Probability.MarkovChain V`.
* `Papers.arxiv_2506_06223.transProb`, `transProbSet`: real-valued one-step transition
  probabilities `δ(u, v)` and `δ(u, S)`.
* `Papers.arxiv_2506_06223.pathMeasure`: probability measure on infinite paths `ℕ → V` starting
  at a state `v`.
* `Papers.arxiv_2506_06223.reachEvent`, `reachProb`, `reachProbLe`: reachability events and
  probabilities `Pr^v(Reach(T))` together with bounded-horizon approximations.
* `Papers.arxiv_2506_06223.infVisited`, `preStar`, `IsBSCC`, `bsccSet`, `bsccUnion`: infinitely
  often visited states `inf(π)`, backward reachability `Pre*(T)`, and bottom strongly connected
  components `BSCC(M)`.

## Main results

* `Papers.arxiv_2506_06223.reachability_unique_solution`: Theorem 1 (`th:reachability`) —
  reachability probabilities on `V_Q = Pre*(T) \ T` uniquely solve `x = A x + b`.
* `Papers.arxiv_2506_06223.limit_behavior_markov_chain`: Theorem 2 (`th:limitMarkov`) —
  almost every path satisfies `inf(π) ∈ BSCC(M)`.
* `Papers.arxiv_2506_06223.reachProb_le_of_superharmonic` and
  `Papers.arxiv_2506_06223.reachProb_eq_mul_of_bottleneck`: comparison and bottleneck
  factorization lemmas used in the gadget and lower-bound proofs.

## References

* R. Berthon, J.-P. Katoen, and Z. Zhou, "A Direct Reduction from Stochastic Parity Games to
  Simple Stochastic Games", `arXiv:2506.06223`, Section 2.1.
* C. Baier and J.-P. Katoen, *Principles of Model Checking*, MIT Press (2008).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2506_06223

section BasicDefs

/-- The Markov transition kernel induced by a discrete Markov chain `P`. -/
noncomputable abbrev mcKernel {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) : Kernel V V :=
  Kernel.ofPMF P.step

/-- Real-valued one-step transition probability `δ(u, v)`. -/
noncomputable def transProb {V : Type*} (P : Cslib.Probability.MarkovChain V) (u v : V) : ℝ :=
  (P u v).toReal

/-- Transition probability into a set `S ⊆ V`, i.e. `δ(u, S) = ∑_{v ∈ S} δ(u, v)`. -/
noncomputable def transProbSet {V : Type*} [MeasurableSpace V]
    (P : Cslib.Probability.MarkovChain V) (u : V) (S : Set V) : ℝ :=
  ((P u).toMeasure S).toReal

/-- The probability measure on infinite paths `ℕ → V` starting from state `v`. -/
noncomputable def pathMeasure {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (v : V) :
    Measure (ℕ → V) :=
  markovChainLaw (Measure.dirac v) (mcKernel P)

instance instIsProbabilityMeasurePathMeasure {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (v : V) :
    IsProbabilityMeasure (pathMeasure P v) := by
  unfold pathMeasure
  infer_instance

/-- The reachability event `Reach(T) = {π : ℕ → V | ∃ i, π i ∈ T}`. -/
def reachEvent {V : Type*} (T : Set V) : Set (ℕ → V) :=
  {π | ∃ i : ℕ, π i ∈ T}

/-- The bounded-horizon reachability event `{π : ℕ → V | ∃ i ≤ k, π i ∈ T}`. -/
def reachLeEvent {V : Type*} (T : Set V) (k : ℕ) : Set (ℕ → V) :=
  {π | ∃ i ≤ k, π i ∈ T}

/-- The probability `Pr^v(Reach(T))` of reaching `T` starting from `v`. -/
noncomputable def reachProb {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (T : Set V) (v : V) : ℝ :=
  (pathMeasure P v).real (reachEvent T)

/-- The probability of reaching `T` within at most `k` steps starting from `v`. -/
noncomputable def reachProbLe {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (T : Set V) (k : ℕ)
    (v : V) : ℝ :=
  (pathMeasure P v).real (reachLeEvent T k)

/-- The set `inf(π)` of states visited infinitely often along an infinite path `π`. -/
def infVisited {V : Type*} (π : ℕ → V) : Set V :=
  {v | {n : ℕ | π n = v}.Infinite}

/-- Backward reachability set `Pre*(T)` of states from which `T` is reachable. -/
def preStar {V : Type*} [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (P : Cslib.Probability.MarkovChain V) (T : Set V) : Set V :=
  {v | ∃ u ∈ T, (mcKernel P).Reaches v u}

/-- A set `L ⊆ V` is a bottom strongly connected component (BSCC) of `P` if it is nonempty,
mutually reachable, and has no outgoing positive-probability transitions. -/
def IsBSCC {V : Type*} [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (P : Cslib.Probability.MarkovChain V) (L : Set V) : Prop :=
  L.Nonempty ∧ (∀ u ∈ L, ∀ v ∈ L, (mcKernel P).Reaches u v) ∧
    (∀ u ∈ L, ∀ v : V, 0 < transProb P u v → v ∈ L)

/-- The collection `BSCC(M)` of all bottom strongly connected components of `P`. -/
def bsccSet {V : Type*} [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (P : Cslib.Probability.MarkovChain V) : Set (Set V) :=
  {L | IsBSCC P L}

/-- The union of all states belonging to some BSCC of `P`. -/
def bsccUnion {V : Type*} [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (P : Cslib.Probability.MarkovChain V) : Set V :=
  ⋃ L ∈ bsccSet P, L

theorem mem_bsccUnion_iff {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (v : V) :
    v ∈ bsccUnion P ↔ ∃ L ∈ bsccSet P, v ∈ L := by
  simp [bsccUnion]

theorem transProb_eq {V : Type*} (P : Cslib.Probability.MarkovChain V) (u v : V) :
    transProb P u v = (P u v).toReal := by
  unfold transProb
  rfl

theorem mem_preStar_iff {V : Type*} [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (P : Cslib.Probability.MarkovChain V) (T : Set V) (v : V) :
    v ∈ preStar P T ↔ ∃ u ∈ T, (mcKernel P).Reaches v u := by
  unfold preStar
  rfl

theorem pathMeasure_eq {V : Type*} [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (P : Cslib.Probability.MarkovChain V) (v : V) :
    pathMeasure P v = TauCeti.Probability.markovChainLaw (Measure.dirac v) (mcKernel P) := by
  unfold pathMeasure
  rfl

theorem pathMeasure_isProbabilityMeasure {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (v : V) :
    IsProbabilityMeasure (pathMeasure P v) := by
  rw [pathMeasure_eq]
  infer_instance

theorem reachProb_eq {V : Type*} [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (P : Cslib.Probability.MarkovChain V) (T : Set V) (v : V) :
    reachProb P T v = (pathMeasure P v).real (reachEvent T) := by
  unfold reachProb
  rfl

theorem reachProbLe_eq {V : Type*} [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (P : Cslib.Probability.MarkovChain V) (T : Set V) (k : ℕ) (v : V) :
    reachProbLe P T k v = (pathMeasure P v).real (reachLeEvent T k) := by
  unfold reachProbLe
  rfl

theorem mem_reachEvent_iff {V : Type*} (T : Set V) (π : ℕ → V) :
    π ∈ reachEvent T ↔ ∃ n : ℕ, π n ∈ T := by
  unfold reachEvent
  rfl

theorem mem_reachLeEvent_iff {V : Type*} (T : Set V) (k : ℕ) (π : ℕ → V) :
    π ∈ reachLeEvent T k ↔ ∃ n ≤ k, π n ∈ T := by
  unfold reachLeEvent
  rfl

theorem mem_infVisited_iff {V : Type*} (π : ℕ → V) (v : V) :
    v ∈ infVisited π ↔ ∀ N : ℕ, ∃ n ≥ N, π n = v := by
  unfold infVisited
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h N
    obtain ⟨n, hn, hgt⟩ := h.exists_gt N
    exact ⟨n, le_of_lt hgt, hn⟩
  · intro h
    refine Set.infinite_of_forall_exists_gt fun N => ?_
    obtain ⟨n, hn, hnv⟩ := h (N + 1)
    exact ⟨n, hnv, hn⟩

theorem mem_bsccSet_iff {V : Type*} [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (P : Cslib.Probability.MarkovChain V) (L : Set V) :
    L ∈ bsccSet P ↔ IsBSCC P L := by
  unfold bsccSet
  rfl

theorem isBSCC_nonempty {V : Type*} [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {P : Cslib.Probability.MarkovChain V} {L : Set V} (h : IsBSCC P L) : L.Nonempty :=
  h.1

theorem isBSCC_reaches {V : Type*} [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {P : Cslib.Probability.MarkovChain V} {L : Set V} (h : IsBSCC P L) :
    ∀ u ∈ L, ∀ v ∈ L, (mcKernel P).Reaches u v :=
  h.2.1

theorem isBSCC_closed {V : Type*} [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {P : Cslib.Probability.MarkovChain V} {L : Set V} (h : IsBSCC P L) :
    ∀ u ∈ L, ∀ v : V, 0 < transProb P u v → v ∈ L :=
  h.2.2

theorem ae_forall_reaches_pathMeasure {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (v : V) :
    ∀ᵐ π ∂pathMeasure P v, ∀ i j : ℕ, i ≤ j → (mcKernel P).Reaches (π i) (π j) := by
  rw [pathMeasure_eq]
  exact Kernel.ae_forall_reaches (mcKernel P) (Measure.dirac v)

theorem mcKernel_apply {V : Type*} [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (P : Cslib.Probability.MarkovChain V) (v : V) :
    mcKernel P v = (P.step v).toMeasure := by
  unfold mcKernel
  exact Kernel.ofPMF_apply P.step v

theorem transProb_nonneg {V : Type*} (P : Cslib.Probability.MarkovChain V) (u v : V) :
    0 ≤ transProb P u v :=
  ENNReal.toReal_nonneg

theorem transProb_le_one {V : Type*} (P : Cslib.Probability.MarkovChain V) (u v : V) :
    transProb P u v ≤ 1 := by
  unfold transProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (P u) v)

theorem sum_transProb_eq_one {V : Type*} [Fintype V] (P : Cslib.Probability.MarkovChain V)
    (u : V) :
    ∑ v : V, transProb P u v = 1 :=
  Cslib.Probability.PMF.sum_toReal (P u)

theorem transProb_pos_iff {V : Type*} (P : Cslib.Probability.MarkovChain V) (u v : V) :
    0 < transProb P u v ↔ P u v ≠ 0 := by
  unfold transProb
  constructor
  · intro h h0
    simp [h0] at h
  · intro h
    exact ENNReal.toReal_pos h (PMF.apply_ne_top (P u) v)

theorem transProb_pos_iff_kernel {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (u v : V) :
    0 < transProb P u v ↔ 0 < mcKernel P u {v} := by
  rw [transProb_pos_iff]
  change P.step u v ≠ 0 ↔ 0 < Kernel.ofPMF P.step u {v}
  rw [Kernel.ofPMF_apply_singleton, pos_iff_ne_zero]

theorem transProb_eq_zero_iff {V : Type*} (P : Cslib.Probability.MarkovChain V) (u v : V) :
    transProb P u v = 0 ↔ P u v = 0 := by
  constructor
  · intro h
    by_contra hne
    exact ne_of_gt ((transProb_pos_iff P u v).mpr hne) h
  · intro h
    simp [transProb, h]

theorem transProbSet_eq_sum {V : Type*} [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (P : Cslib.Probability.MarkovChain V) (u : V) (S : Set V) [DecidablePred (· ∈ S)] :
    transProbSet P u S = ∑ v : V, if v ∈ S then transProb P u v else 0 := by
  classical
  unfold transProbSet
  rw [PMF.toMeasure_apply_eq_tsum (P u) S, tsum_fintype,
    ENNReal.toReal_sum (fun v _ => by
      by_cases hv : v ∈ S
      · simp [Set.indicator_of_mem hv, PMF.apply_ne_top]
      · simp [Set.indicator_of_notMem hv])]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ S
  · simp [transProb, hv]
  · simp [hv]

theorem transProbSet_nonneg {V : Type*} [MeasurableSpace V] (P : Cslib.Probability.MarkovChain V)
    (u : V) (S : Set V) :
    0 ≤ transProbSet P u S :=
  ENNReal.toReal_nonneg

theorem transProbSet_le_one {V : Type*} [MeasurableSpace V] (P : Cslib.Probability.MarkovChain V)
    (u : V) (S : Set V) :
    transProbSet P u S ≤ 1 := by
  unfold transProbSet
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using prob_le_one (μ := (P u).toMeasure))

theorem transProbSet_univ {V : Type*} [MeasurableSpace V] (P : Cslib.Probability.MarkovChain V)
    (u : V) :
    transProbSet P u Set.univ = 1 := by
  simp [transProbSet]

theorem transProbSet_singleton {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V]
    (P : Cslib.Probability.MarkovChain V) (u v : V) :
    transProbSet P u {v} = transProb P u v := by
  simp [transProbSet, transProb, PMF.toMeasure_apply_singleton]

theorem transProbSet_union_of_disjoint {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (P : Cslib.Probability.MarkovChain V) (u : V) {S T : Set V} (hST : Disjoint S T) :
    transProbSet P u (S ∪ T) = transProbSet P u S + transProbSet P u T := by
  unfold transProbSet
  rw [measure_union hST (MeasurableSet.of_discrete),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

theorem transProbSet_add_compl {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (P : Cslib.Probability.MarkovChain V) (u : V) (S : Set V) :
    transProbSet P u S + transProbSet P u Sᶜ = 1 := by
  rw [← transProbSet_union_of_disjoint P u disjoint_compl_right, Set.union_compl_self,
    transProbSet_univ]

@[measurability]
theorem measurableSet_reachLeEvent {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (T : Set V) (k : ℕ) : MeasurableSet (reachLeEvent T k) := by
  have h : reachLeEvent T k = ⋃ i ∈ Finset.range (k + 1), (fun π : ℕ → V => π i) ⁻¹' T := by
    ext π
    simp [reachLeEvent]
  rw [h]
  exact Finset.measurableSet_biUnion _ fun i _ =>
    (measurable_pi_apply i) (MeasurableSet.of_discrete)

@[measurability]
theorem measurableSet_reachEvent {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (T : Set V) : MeasurableSet (reachEvent T) := by
  have h : reachEvent T = ⋃ i : ℕ, (fun π : ℕ → V => π i) ⁻¹' T := by
    ext π
    simp [reachEvent]
  rw [h]
  exact MeasurableSet.iUnion fun i => (measurable_pi_apply i) (MeasurableSet.of_discrete)

theorem reachEvent_eq_iUnion_reachLeEvent {V : Type*} (T : Set V) :
    reachEvent T = ⋃ k : ℕ, reachLeEvent T k := by
  ext π
  simp only [reachEvent, reachLeEvent, mem_ofPred_eq, mem_iUnion]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, i, le_rfl, hi⟩, fun ⟨_, i, _, hi⟩ => ⟨i, hi⟩⟩

theorem monotone_reachLeEvent {V : Type*} (T : Set V) : Monotone (reachLeEvent T) := by
  intro j k hjk π ⟨i, hij, hi⟩
  exact ⟨i, hij.trans hjk, hi⟩

theorem reachProbLe_nonneg {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (T : Set V) (k : ℕ)
    (v : V) :
    0 ≤ reachProbLe P T k v :=
  measureReal_nonneg

theorem reachProbLe_le_one {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (T : Set V) (k : ℕ)
    (v : V) :
    reachProbLe P T k v ≤ 1 := by
  unfold reachProbLe
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

theorem reachProb_nonneg {V : Type*} [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (P : Cslib.Probability.MarkovChain V) (T : Set V) (v : V) :
    0 ≤ reachProb P T v :=
  measureReal_nonneg

theorem reachProb_le_one {V : Type*} [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (P : Cslib.Probability.MarkovChain V) (T : Set V) (v : V) :
    reachProb P T v ≤ 1 := by
  unfold reachProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

theorem tendsto_reachProbLe {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (T : Set V) (v : V) :
    Tendsto (fun k => reachProbLe P T k v) atTop (𝓝 (reachProb P T v)) := by
  unfold reachProbLe reachProb
  rw [reachEvent_eq_iUnion_reachLeEvent]
  have h := tendsto_measure_iUnion_atTop (μ := pathMeasure P v) (monotone_reachLeEvent T)
  have hfin : pathMeasure P v (⋃ k, reachLeEvent T k) ≠ ⊤ := measure_ne_top _ _
  exact (ENNReal.continuousAt_toReal hfin).tendsto.comp h

theorem reachProbLe_le_reachProb {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (T : Set V) (k : ℕ)
    (v : V) :
    reachProbLe P T k v ≤ reachProb P T v := by
  unfold reachProbLe reachProb
  exact measureReal_mono (fun π ⟨i, _, hi⟩ => ⟨i, hi⟩)

theorem reachProb_mono {V : Type*} [Countable V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (P : Cslib.Probability.MarkovChain V) {S T : Set V} (hST : S ⊆ T) (v : V) :
    reachProb P S v ≤ reachProb P T v := by
  unfold reachProb
  exact measureReal_mono (fun π ⟨i, hi⟩ => ⟨i, hST hi⟩)

end BasicDefs

section OneStepRecurrence

private theorem pathMeasure_eval_zero_ae {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (v : V) :
    ∀ᵐ π ∂pathMeasure P v, π 0 = v :=
  markovChainLaw_dirac_ae_apply_zero (κ := mcKernel P) v

theorem reachProbLe_zero_of_mem {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) {T : Set V} {v : V}
    (hv : v ∈ T) :
    reachProbLe P T 0 v = 1 := by
  unfold reachProbLe
  have hae : pathMeasure P v (reachLeEvent T 0) = pathMeasure P v Set.univ := by
    refine measure_congr ?_
    filter_upwards [pathMeasure_eval_zero_ae P v] with π hπ
    simp [reachLeEvent, hπ, hv]
  simp [Measure.real, hae]

theorem reachProbLe_zero_of_notMem {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) {T : Set V} {v : V}
    (hv : v ∉ T) :
    reachProbLe P T 0 v = 0 := by
  unfold reachProbLe
  have hae : pathMeasure P v (reachLeEvent T 0) = pathMeasure P v ∅ := by
    refine measure_congr ?_
    filter_upwards [pathMeasure_eval_zero_ae P v] with π hπ
    simp [reachLeEvent, hπ, hv]
  simp [Measure.real, hae]

private theorem pathMeasure_shift_one {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (v : V)
    {A : Set (ℕ → V)} (hA : MeasurableSet A) :
    pathMeasure P v ((fun π n => π (n + 1)) ⁻¹' A) =
      ∑ u : V, P v u * pathMeasure P u A := by
  have hshift : (pathMeasure P v).map (shift V)^[1] =
      markovChainLaw ((mcKernel P ^ 1 : Kernel V V) ∘ₘ Measure.dirac v) (mcKernel P) :=
    Measure.markovChainLaw_map_shift_iterate (ν := Measure.dirac v) (κ := mcKernel P) 1
  have h1 : (fun π : ℕ → V => fun n => π (n + 1)) = (shift V)^[1] := rfl
  rw [h1]
  have hmeas : Measurable ((shift V)^[1]) := by
    simp only [Function.iterate_one]
    exact measurable_pi_iff.2 fun n => measurable_pi_apply (n + 1)
  rw [← Measure.map_apply hmeas hA, hshift]
  have hcomp : (mcKernel P ^ 1 : Kernel V V) ∘ₘ Measure.dirac v = (P v).toMeasure := by
    rw [pow_one, Measure.dirac_bind (Kernel.measurable _), Kernel.ofPMF_apply]
  rw [hcomp, Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hA (Kernel.aemeasurable _)]
  rw [lintegral_countable', tsum_fintype]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.of_discrete), mul_comm,
    Kernel.markovChainKernel_apply]
  rfl

theorem reachProbLe_succ_of_mem {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) {T : Set V} {v : V}
    (hv : v ∈ T) (k : ℕ) :
    reachProbLe P T (k + 1) v = 1 := by
  unfold reachProbLe
  have h1 : pathMeasure P v (reachLeEvent T (k + 1)) = 1 := by
    have hae : ∀ᵐ π ∂pathMeasure P v, π ∈ reachLeEvent T (k + 1) := by
      filter_upwards [pathMeasure_eval_zero_ae P v] with π hπ
      exact ⟨0, Nat.zero_le _, by simpa [hπ] using hv⟩
    rw [← prob_compl_eq_zero_iff (measurableSet_reachLeEvent T (k + 1))]
    exact ae_iff.mp hae
  simp [Measure.real, h1]

theorem reachProbLe_succ_of_notMem {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) {T : Set V} {v : V}
    (hv : v ∉ T) (k : ℕ) :
    reachProbLe P T (k + 1) v = ∑ u : V, transProb P v u * reachProbLe P T k u := by
  unfold reachProbLe
  have hae : pathMeasure P v (reachLeEvent T (k + 1)) =
      pathMeasure P v ((fun π n => π (n + 1)) ⁻¹' reachLeEvent T k) := by
    refine measure_congr ?_
    filter_upwards [pathMeasure_eval_zero_ae P v] with π hπ
    simp only [reachLeEvent, mem_ofPred_eq, mem_preimage]
    constructor
    · rintro ⟨i, hik, hi⟩
      cases i with
      | zero => exact absurd (by simpa [hπ] using hi) hv
      | succ j => exact ⟨j, Nat.le_of_succ_le_succ hik, hi⟩
    · rintro ⟨j, hjk, hj⟩
      exact ⟨j + 1, Nat.succ_le_succ hjk, hj⟩
  rw [Measure.real, hae, pathMeasure_shift_one P v (measurableSet_reachLeEvent T k)]
  rw [ENNReal.toReal_sum (fun u _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [ENNReal.toReal_mul]
  rfl

theorem reachProb_eq_one_of_mem {V : Type*} [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) {T : Set V} {v : V}
    (hv : v ∈ T) :
    reachProb P T v = 1 := by
  have h : (fun k => reachProbLe P T k v) = fun _ => (1 : ℝ) := by
    ext k
    cases k with
    | zero => exact reachProbLe_zero_of_mem P hv
    | succ k => exact reachProbLe_succ_of_mem P hv k
  have ht := tendsto_reachProbLe P T v
  rw [h] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

private theorem tendsto_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun k => ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem reachProb_eq_sum_of_notMem {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) {T : Set V} {v : V}
    (hv : v ∉ T) :
    reachProb P T v = ∑ u : V, transProb P v u * reachProb P T u := by
  have h1 : Tendsto (fun k => reachProbLe P T (k + 1) v) atTop (𝓝 (reachProb P T v)) :=
    (tendsto_reachProbLe P T v).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun k => ∑ u : V, transProb P v u * reachProbLe P T k u) atTop
      (𝓝 (∑ u : V, transProb P v u * reachProb P T u)) :=
    tendsto_sum_real Finset.univ fun u _ => (tendsto_reachProbLe P T u).const_mul _
  have heq : (fun k => reachProbLe P T (k + 1) v) =
      fun k => ∑ u : V, transProb P v u * reachProbLe P T k u :=
    funext fun k => reachProbLe_succ_of_notMem P hv k
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

theorem reachProb_le_of_superharmonic {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (T : Set V)
    (x : V → ℝ) (hx0 : ∀ v, 0 ≤ x v) (hxT : ∀ v ∈ T, 1 ≤ x v)
    (hxstep : ∀ v ∉ T, ∑ u : V, transProb P v u * x u ≤ x v) :
    ∀ v : V, reachProb P T v ≤ x v := by
  have hle : ∀ k v, reachProbLe P T k v ≤ x v := by
    intro k
    induction k with
    | zero =>
      intro v
      by_cases hv : v ∈ T
      · rw [reachProbLe_zero_of_mem P hv]; exact hxT v hv
      · rw [reachProbLe_zero_of_notMem P hv]; exact hx0 v
    | succ k ih =>
      intro v
      by_cases hv : v ∈ T
      · rw [reachProbLe_succ_of_mem P hv]; exact hxT v hv
      · rw [reachProbLe_succ_of_notMem P hv]
        calc ∑ u : V, transProb P v u * reachProbLe P T k u
            ≤ ∑ u : V, transProb P v u * x u :=
              Finset.sum_le_sum fun u _ =>
                mul_le_mul_of_nonneg_left (ih u) (transProb_nonneg P v u)
          _ ≤ x v := hxstep v hv
  intro v
  exact le_of_tendsto (tendsto_reachProbLe P T v) (Eventually.of_forall fun k => hle k v)

end OneStepRecurrence

section LinearSystem

private theorem kernel_pow_apply_singleton_eq_sum {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (n : ℕ) (u w : V) :
    (mcKernel P ^ (n + 1)) u {w} = ∑ z : V, P u z * (mcKernel P ^ n) z {w} := by
  rw [show n + 1 = 1 + n by omega, Kernel.pow_add_apply_singleton, tsum_fintype]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [pow_one]
  change Kernel.ofPMF P.step u {z} * (mcKernel P ^ n) z {w} = P.step u z * (mcKernel P ^ n) z {w}
  rw [Kernel.ofPMF_apply_singleton]

private theorem reachProbLe_pos_of_pow_pos {V : Type*} [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (T : Set V) :
    ∀ (n : ℕ) (v u : V), u ∈ T → 0 < (mcKernel P ^ n) v {u} → 0 < reachProbLe P T n v := by
  have _ : Fintype V := Fintype.ofFinite V
  intro n
  induction n with
  | zero =>
    intro v u hu hpos
    rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' _ (MeasurableSet.of_discrete)] at hpos
    have hvu : v = u := by
      by_contra hne
      simp [Set.indicator_of_notMem (show v ∉ ({u} : Set V) by simpa using hne)] at hpos
    rw [hvu, reachProbLe_zero_of_mem P hu]
    exact zero_lt_one
  | succ n ih =>
    intro v u hu hpos
    by_cases hv : v ∈ T
    · rw [reachProbLe_succ_of_mem P hv]
      exact zero_lt_one
    · rw [reachProbLe_succ_of_notMem P hv]
      rw [kernel_pow_apply_singleton_eq_sum] at hpos
      have hex : ∃ z : V, 0 < P v z * (mcKernel P ^ n) z {u} := by
        by_contra hall
        push Not at hall
        have h0 : ∑ z : V, P v z * (mcKernel P ^ n) z {u} = 0 :=
          Finset.sum_eq_zero fun z _ => le_antisymm (hall z) zero_le
        exact ne_of_gt hpos h0
      obtain ⟨z, hz⟩ := hex
      have hp1 : P v z ≠ 0 := fun h0 => by simp [h0] at hz
      have hp2 : 0 < (mcKernel P ^ n) z {u} := by
        by_contra h0
        have heq0 : (mcKernel P ^ n) z {u} = 0 := le_antisymm (not_lt.mp h0) zero_le
        simp [heq0] at hz
      have hterm : 0 < transProb P v z * reachProbLe P T n z :=
        mul_pos ((transProb_pos_iff P v z).mpr hp1) (ih z u hu hp2)
      exact lt_of_lt_of_le hterm (Finset.single_le_sum
        (fun w _ => mul_nonneg (transProb_nonneg P v w) (reachProbLe_nonneg P T n w))
        (Finset.mem_univ z))

theorem reachProb_pos_of_mem_preStar {V : Type*} [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) {T : Set V} {v : V}
    (hv : v ∈ preStar P T) :
    0 < reachProb P T v := by
  obtain ⟨u, hu, hreach⟩ := hv
  obtain ⟨n, hn⟩ := (Kernel.reaches_def v u).mp hreach
  exact lt_of_lt_of_le (reachProbLe_pos_of_pow_pos P T n v u hu hn)
    (reachProbLe_le_reachProb P T n v)

theorem reachProb_eq_zero_of_notMem_preStar {V : Type*} [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) {T : Set V} {v : V}
    (hv : v ∉ preStar P T) :
    reachProb P T v = 0 := by
  have _ : Fintype V := Fintype.ofFinite V
  have hle : ∀ k u, u ∉ preStar P T → reachProbLe P T k u = 0 := by
    intro k
    induction k with
    | zero =>
      intro u hu
      have huT : u ∉ T := fun h => hu ⟨u, h, Kernel.Reaches.refl u⟩
      exact reachProbLe_zero_of_notMem P huT
    | succ k ih =>
      intro u hu
      have huT : u ∉ T := fun h => hu ⟨u, h, Kernel.Reaches.refl u⟩
      rw [reachProbLe_succ_of_notMem P huT]
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hw : P u w = 0
      · simp [transProb, hw]
      · have hwpre : w ∉ preStar P T := by
          intro ⟨t, ht, hwt⟩
          have huw : (mcKernel P).Reaches u w :=
            Kernel.reaches_of_pos ((transProb_pos_iff_kernel P u w).mp
              ((transProb_pos_iff P u w).mpr hw))
          exact hu ⟨t, ht, huw.trans hwt⟩
        simp [ih w hwpre]
  have ht := tendsto_reachProbLe P T v
  have h0 : (fun k => reachProbLe P T k v) = fun _ => (0 : ℝ) := funext fun k => hle k v hv
  rw [h0] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem reachProb_pos_iff_mem_preStar {V : Type*} [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (T : Set V) (v : V) :
    0 < reachProb P T v ↔ v ∈ preStar P T := by
  constructor
  · intro h
    by_contra hnot
    exact ne_of_gt h (reachProb_eq_zero_of_notMem_preStar P hnot)
  · exact reachProb_pos_of_mem_preStar P

/-- The finite set `V_Q = Pre*(T) \ T` of transient states that can reach `T`. -/
noncomputable def reachState {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (T : Set V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => v ∈ preStar P T \ T

theorem mem_reachState_iff {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (T : Set V) (v : V) :
    v ∈ reachState P T ↔ v ∈ preStar P T \ T := by
  classical
  simp [reachState]

/-- The sub-stochastic transition matrix `A` on `V_Q = Pre*(T) \ T`. -/
noncomputable def reachMatrix {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (T : Set V) :
    Matrix ↥(reachState P T) ↥(reachState P T) ℝ :=
  fun u w => transProb P u.1 w.1

theorem reachMatrix_apply {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (T : Set V)
    (u w : ↥(reachState P T)) :
    reachMatrix P T u w = transProb P u.1 w.1 := by
  unfold reachMatrix
  rfl

/-- The direct-target transition vector `b` on `V_Q = Pre*(T) \ T`. -/
noncomputable def reachTargetVec {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (T : Set V) :
    ↥(reachState P T) → ℝ :=
  fun u => transProbSet P u.1 T

theorem reachTargetVec_apply {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (T : Set V)
    (u : ↥(reachState P T)) :
    reachTargetVec P T u = transProbSet P u.1 T := by
  unfold reachTargetVec
  rfl

private theorem sum_reachState_eq_sum_ite {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (T : Set V)
    [DecidablePred (· ∈ preStar P T \ T)] (f : V → ℝ) :
    ∑ w : ↥(reachState P T), f w.1 = ∑ w : V, if w ∈ preStar P T \ T then f w else 0 := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun (w : ↥(reachState P T)) _ => w.1)
    (fun w _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_reachState_iff P T w.1).mp w.2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun w hw => ⟨⟨w, (mem_reachState_iff P T w).mpr (Finset.mem_filter.mp hw).2⟩,
      Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

private theorem reachProb_eq_matrix_mulVec_add {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (T : Set V) :
    let x : ↥(reachState P T) → ℝ := fun u => reachProb P T u.1
    x = reachMatrix P T *ᵥ x + reachTargetVec P T := by
  classical
  intro x
  funext u
  rw [Pi.add_apply, Matrix.mulVec, dotProduct]
  change reachProb P T u.1 =
    (∑ w : ↥(reachState P T), transProb P u.1 w.1 * reachProb P T w.1) + transProbSet P u.1 T
  have hu := (mem_reachState_iff P T u.1).mp u.2
  rw [reachProb_eq_sum_of_notMem P hu.2, transProbSet_eq_sum,
    sum_reachState_eq_sum_ite P T (fun w => transProb P u.1 w * reachProb P T w)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hwT : w ∈ T
  · simp [hwT, reachProb_eq_one_of_mem P hwT]
  · by_cases hwPre : w ∈ preStar P T
    · simp [hwT, hwPre]
    · simp [hwT, hwPre, reachProb_eq_zero_of_notMem_preStar P hwPre]

private theorem reachMatrix_pow_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (P : Cslib.Probability.MarkovChain V) (T : Set V) :
    ∀ (k : ℕ) (u w : ↥(reachState P T)), 0 ≤ (reachMatrix P T ^ k) u w := by
  intro k
  induction k with
  | zero =>
    intro u w
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> linarith
  | succ k ih =>
    intro u w
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (ih u z) (transProb_nonneg P z.1 w.1)

private theorem reachMatrix_pow_row_sum_le_one_sub_reachProbLe {V : Type*} [Fintype V]
    [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (P : Cslib.Probability.MarkovChain V) (T : Set V) :
    ∀ (k : ℕ) (u : ↥(reachState P T)),
      ∑ w : ↥(reachState P T), (reachMatrix P T ^ k) u w ≤ 1 - reachProbLe P T k u.1 := by
  intro k
  induction k with
  | zero =>
    intro u
    have hu := (mem_reachState_iff P T u.1).mp u.2
    rw [pow_zero, reachProbLe_zero_of_notMem P hu.2]
    simp [Matrix.one_apply]
  | succ k ih =>
    intro u
    have hu := (mem_reachState_iff P T u.1).mp u.2
    rw [pow_succ', reachProbLe_succ_of_notMem P hu.2]
    have hsum : ∑ w : ↥(reachState P T), (reachMatrix P T * reachMatrix P T ^ k) u w =
        ∑ z : ↥(reachState P T),
          transProb P u.1 z.1 * ∑ w : ↥(reachState P T), (reachMatrix P T ^ k) z w := by
      simp_rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsum]
    have hstep1 : ∑ z : ↥(reachState P T),
        transProb P u.1 z.1 * ∑ w : ↥(reachState P T), (reachMatrix P T ^ k) z w ≤
        ∑ z : ↥(reachState P T), transProb P u.1 z.1 * (1 - reachProbLe P T k z.1) :=
      Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (ih z) (transProb_nonneg P u.1 z.1)
    have hstep2 : ∑ z : ↥(reachState P T), transProb P u.1 z.1 * (1 - reachProbLe P T k z.1) ≤
        ∑ z : V, transProb P u.1 z * (1 - reachProbLe P T k z) := by
      classical
      rw [sum_reachState_eq_sum_ite P T (fun z => transProb P u.1 z * (1 - reachProbLe P T k z))]
      refine Finset.sum_le_sum fun z _ => ?_
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (transProb_nonneg P u.1 z)
          (sub_nonneg.mpr (reachProbLe_le_one P T k z))
    have hstep3 : ∑ z : V, transProb P u.1 z * (1 - reachProbLe P T k z) =
        1 - ∑ z : V, transProb P u.1 z * reachProbLe P T k z := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_transProb_eq_one]
    linarith

private theorem exists_pow_row_sum_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (P : Cslib.Probability.MarkovChain V) (T : Set V) :
    ∃ m : ℕ, ∀ u : ↥(reachState P T),
      ∑ w : ↥(reachState P T), (reachMatrix P T ^ m) u w < 1 := by
  classical
  have hex : ∀ u : ↥(reachState P T), ∃ k : ℕ, 0 < reachProbLe P T k u.1 := by
    intro u
    obtain ⟨t, ht, hreach⟩ := ((mem_reachState_iff P T u.1).mp u.2).1
    obtain ⟨k, hk⟩ := (Kernel.reaches_def u.1 t).mp hreach
    exact ⟨k, reachProbLe_pos_of_pow_pos P T k u.1 t ht hk⟩
  choose f hf using hex
  let m : ℕ := Finset.univ.sup f
  refine ⟨m, fun u => ?_⟩
  have hfm : f u ≤ m := Finset.le_sup (Finset.mem_univ u)
  have hmono : reachProbLe P T (f u) u.1 ≤ reachProbLe P T m u.1 :=
    measureReal_mono (monotone_reachLeEvent T hfm)
  have hpos : 0 < reachProbLe P T m u.1 := lt_of_lt_of_le (hf u) hmono
  linarith [reachMatrix_pow_row_sum_le_one_sub_reachProbLe P T m u]

private theorem reachMatrix_hom_eq_zero {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (T : Set V)
    {d : ↥(reachState P T) → ℝ} (hd : d = reachMatrix P T *ᵥ d) :
    d = 0 := by
  classical
  by_cases hne : Nonempty ↥(reachState P T)
  · obtain ⟨m, hm⟩ := exists_pow_row_sum_lt_one P T
    have hpow : ∀ k, d = (reachMatrix P T ^ k) *ᵥ d := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih, ← hd]
    have hdm : d = (reachMatrix P T ^ m) *ᵥ d := hpow m
    obtain ⟨u₀, _, hu₀⟩ := Finset.exists_max_image Finset.univ (fun u => |d u|)
      (Finset.univ_nonempty)
    let M : ℝ := |d u₀|
    have hρ : ∑ w : ↥(reachState P T), (reachMatrix P T ^ m) u₀ w < 1 := hm u₀
    have hMle : M ≤ (∑ w : ↥(reachState P T), (reachMatrix P T ^ m) u₀ w) * M := by
      have h1 : d u₀ = ∑ w, (reachMatrix P T ^ m) u₀ w * d w := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hdm u₀
      calc M = |∑ w, (reachMatrix P T ^ m) u₀ w * d w| := by rw [← h1]
        _ ≤ ∑ w, |(reachMatrix P T ^ m) u₀ w * d w| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ w, (reachMatrix P T ^ m) u₀ w * |d w| := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [abs_mul, abs_of_nonneg (reachMatrix_pow_nonneg P T m u₀ w)]
        _ ≤ ∑ w, (reachMatrix P T ^ m) u₀ w * M :=
            Finset.sum_le_sum fun w _ =>
              mul_le_mul_of_nonneg_left (hu₀ w (Finset.mem_univ w))
                (reachMatrix_pow_nonneg P T m u₀ w)
        _ = (∑ w, (reachMatrix P T ^ m) u₀ w) * M := (Finset.sum_mul _ _ _).symm
    have hM0 : M = 0 := by
      have hMnn : 0 ≤ M := abs_nonneg _
      nlinarith
    funext u
    have hu0 : |d u| ≤ 0 := by
      calc |d u| ≤ M := hu₀ u (Finset.mem_univ u)
        _ = 0 := hM0
    exact abs_eq_zero.mp (le_antisymm hu0 (abs_nonneg _))
  · funext u
    exact (hne ⟨u⟩).elim

/-- Uniqueness form of Theorem 1 (`th:reachability`): any solution `y` of `y = A y + b` on
`V_Q = Pre*(T) \ T` coincides with `fun u => reachProb P T u.1`. -/
theorem reachability_eq_of_solution {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (T : Set V)
    {y : ↥(reachState P T) → ℝ}
    (hy : y = reachMatrix P T *ᵥ y + reachTargetVec P T) :
    ∀ u, y u = reachProb P T u.1 := by
  have hx := reachProb_eq_matrix_mulVec_add P T
  let x : ↥(reachState P T) → ℝ := fun u => reachProb P T u.1
  have hd : y - x = reachMatrix P T *ᵥ (y - x) := by
    rw [Matrix.mulVec_sub]
    funext u
    have hyu := congrFun hy u
    have hxu := congrFun hx u
    simp only [Pi.sub_apply, Pi.add_apply] at hyu hxu ⊢
    linarith
  have hd0 := reachMatrix_hom_eq_zero P T hd
  intro u
  have h0 := congrFun hd0 u
  simp only [Pi.sub_apply, Pi.zero_apply] at h0
  linarith

/-- **Theorem 1 (`th:reachability`, Baier & Katoen 2008)**: The linear equation system
`x = A x + b` on `V_Q = Pre*(T) \ T` has a unique solution, and the reachability probability
vector `x_v = Pr^v(Reach(T))` is a solution (hence the unique solution). -/
theorem reachability_unique_solution {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (T : Set V) :
    (∃! x : ↥(reachState P T) → ℝ,
      x = reachMatrix P T *ᵥ x + reachTargetVec P T) ∧
    (fun u : ↥(reachState P T) => reachProb P T u.1) =
      reachMatrix P T *ᵥ (fun u : ↥(reachState P T) => reachProb P T u.1) +
        reachTargetVec P T := by
  refine ⟨⟨fun u => reachProb P T u.1, reachProb_eq_matrix_mulVec_add P T, ?_⟩,
    reachProb_eq_matrix_mulVec_add P T⟩
  intro y hy
  funext u
  exact reachability_eq_of_solution P T hy u

/-- The matrix `I - A` on `V_Q = Pre*(T) \ T` has nonzero determinant. -/
theorem det_one_sub_reachMatrix_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (P : Cslib.Probability.MarkovChain V) (T : Set V) :
    (1 - reachMatrix P T).det ≠ 0 := by
  by_contra hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hfix : v = reachMatrix P T *ᵥ v := by
    have h1 : (1 - reachMatrix P T) *ᵥ v = v - reachMatrix P T *ᵥ v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [h1] at hv
    exact sub_eq_zero.mp hv
  exact hv0 (reachMatrix_hom_eq_zero P T hfix)

/-- Bottleneck factorization: if every direct transition into `T` from outside `T` leaves a
single frontier state `v_f`, then `Pr^v(Reach(T)) = Pr^v(Reach({v_f})) * Pr^{v_f}(Reach(T))`
for all `v ∉ T`. -/
theorem reachProb_eq_mul_of_bottleneck {V : Type*} [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (T : Set V)
    {v_f : V} (hbottle : ∀ u : V, u ∉ T → u ≠ v_f → ∀ w ∈ T, transProb P u w = 0) :
    ∀ v : V, v ∉ T → reachProb P T v = reachProb P {v_f} v * reachProb P T v_f := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let S : Set V := T ∪ {v_f}
  let y : ↥(reachState P S) → ℝ := fun u => reachProb P {v_f} u.1 * reachProb P T v_f
  let z : ↥(reachState P S) → ℝ := fun u => reachProb P T u.1
  have hy_eq : y = reachMatrix P S *ᵥ y + fun u => transProb P u.1 v_f * reachProb P T v_f := by
    funext u
    have hu := (mem_reachState_iff P S u.1).mp u.2
    have huT : u.1 ∉ T := fun h => hu.2 (Or.inl h)
    have huvf : u.1 ≠ v_f := fun h => hu.2 (Or.inr h)
    have hrec := reachProb_eq_sum_of_notMem P (T := {v_f}) (v := u.1) huvf
    simp only [y, Pi.add_apply, Matrix.mulVec, dotProduct, reachMatrix]
    rw [hrec, Finset.sum_mul, sum_reachState_eq_sum_ite P S
      (fun w => transProb P u.1 w * (reachProb P {v_f} w * reachProb P T v_f))]
    have hv_term : transProb P u.1 v_f * reachProb P T v_f =
        ∑ w : V, if w = v_f then transProb P u.1 w * reachProb P T v_f else 0 := by
      simp
    rw [hv_term, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hwvf : w = v_f
    · rw [hwvf]
      have hmem : v_f ∈ S := Or.inr rfl
      rw [reachProb_eq_one_of_mem P (Set.mem_singleton v_f)]
      simp [hmem]
    · by_cases hwT : w ∈ T
      · have h0 := hbottle u.1 huT huvf w hwT
        have hmem : w ∈ S := Or.inl hwT
        simp [hwvf, hmem, h0]
      · have hwS : w ∉ S := fun h => h.elim hwT hwvf
        by_cases hwPre : w ∈ preStar P S
        · simp [hwvf, hwS, hwPre, mul_assoc]
        · have hwPre_vf : w ∉ preStar P {v_f} := fun ⟨x, hx, hr⟩ =>
            hwPre ⟨x, Or.inr hx, hr⟩
          simp [hwvf, hwS, hwPre, reachProb_eq_zero_of_notMem_preStar P hwPre_vf]
  have hz_eq : z = reachMatrix P S *ᵥ z + fun u => transProb P u.1 v_f * reachProb P T v_f := by
    funext u
    have hu := (mem_reachState_iff P S u.1).mp u.2
    have huT : u.1 ∉ T := fun h => hu.2 (Or.inl h)
    have huvf : u.1 ≠ v_f := fun h => hu.2 (Or.inr h)
    have hrec := reachProb_eq_sum_of_notMem P (T := T) (v := u.1) huT
    simp only [z, Pi.add_apply, Matrix.mulVec, dotProduct, reachMatrix]
    rw [hrec, sum_reachState_eq_sum_ite P S (fun w => transProb P u.1 w * reachProb P T w)]
    have hv_term : transProb P u.1 v_f * reachProb P T v_f =
        ∑ w : V, if w = v_f then transProb P u.1 w * reachProb P T w else 0 := by
      simp
    rw [hv_term, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hwvf : w = v_f
    · rw [hwvf]
      have hmem : v_f ∈ S := Or.inr rfl
      simp [hmem]
    · by_cases hwT : w ∈ T
      · have h0 := hbottle u.1 huT huvf w hwT
        have hmem : w ∈ S := Or.inl hwT
        simp [hwvf, hmem, h0]
      · have hwS : w ∉ S := fun h => h.elim hwT hwvf
        by_cases hwPre : w ∈ preStar P S
        · simp [hwvf, hwS, hwPre]
        · have hwPreT : w ∉ preStar P T := fun ⟨x, hx, hr⟩ =>
            hwPre ⟨x, Or.inl hx, hr⟩
          simp [hwvf, hwS, hwPre, reachProb_eq_zero_of_notMem_preStar P hwPreT]
  have hdiff : z - y = reachMatrix P S *ᵥ (z - y) := by
    rw [Matrix.mulVec_sub]
    funext u
    have hzu := congrFun hz_eq u
    have hyu := congrFun hy_eq u
    simp only [Pi.sub_apply, Pi.add_apply] at hzu hyu ⊢
    linarith
  have hzy : z = y := sub_eq_zero.mp (reachMatrix_hom_eq_zero P S hdiff)
  intro v hvT
  by_cases hvvf : v = v_f
  · subst hvvf
    rw [reachProb_eq_one_of_mem P (Set.mem_singleton v), one_mul]
  · have hvS : v ∉ S := fun h => h.elim hvT hvvf
    by_cases hvPre : v ∈ preStar P S
    · exact congrFun hzy ⟨v, (mem_reachState_iff P S v).mpr ⟨hvPre, hvS⟩⟩
    · have hvPreT : v ∉ preStar P T := fun ⟨x, hx, hr⟩ => hvPre ⟨x, Or.inl hx, hr⟩
      have hvPreVf : v ∉ preStar P {v_f} := fun ⟨x, hx, hr⟩ => hvPre ⟨x, Or.inr hx, hr⟩
      rw [reachProb_eq_zero_of_notMem_preStar P hvPreT,
        reachProb_eq_zero_of_notMem_preStar P hvPreVf, zero_mul]

end LinearSystem

section BSCCAndLimit

theorem isClosedSet_iff_transProb {V : Type*} [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (L : Set V) :
    (mcKernel P).IsClosedSet L ↔ ∀ u ∈ L, ∀ v : V, 0 < transProb P u v → v ∈ L := by
  have _ : Fintype V := Fintype.ofFinite V
  rw [Kernel.isClosedSet_def]
  constructor
  · intro h u hu v hv
    by_contra hvL
    have h0 := h u hu
    have hle : mcKernel P u {v} ≤ mcKernel P u Lᶜ :=
      measure_mono (Set.singleton_subset_iff.mpr hvL)
    rw [h0] at hle
    exact not_lt_of_ge hle ((transProb_pos_iff_kernel P u v).mp hv)
  · intro h u hu
    rw [Kernel.ofPMF_apply]
    have hsum : (P u).toMeasure Lᶜ = ∑' v : V, Lᶜ.indicator (P u) v :=
      PMF.toMeasure_apply_eq_tsum (P u) Lᶜ
    rw [hsum, tsum_fintype]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hvL : v ∈ L
    · simp [Set.indicator_of_notMem (show v ∉ Lᶜ from not_not.mpr hvL)]
    · have h0 : P u v = 0 := by
        by_contra hne
        exact hvL (h u hu v ((transProb_pos_iff P u v).mpr hne))
      simp [Set.indicator_of_mem (show v ∈ Lᶜ from hvL), h0]

theorem isBSCC_iff_exists_closed_communicatingClass {V : Type*} [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (L : Set V) :
    IsBSCC P L ↔
      ∃ x : V, L = (mcKernel P).communicatingClass x ∧ (mcKernel P).IsClosedSet L := by
  constructor
  · rintro ⟨⟨x, hx⟩, hsc, hcl⟩
    have hclosed : (mcKernel P).IsClosedSet L := (isClosedSet_iff_transProb P L).mpr hcl
    refine ⟨x, ?_, hclosed⟩
    ext y
    rw [Kernel.mem_communicatingClass_iff, Kernel.communicates_def]
    constructor
    · intro hy
      exact ⟨hsc x hx y hy, hsc y hy x hx⟩
    · rintro ⟨hxy, _⟩
      exact (Kernel.isClosedSet_iff_forall_reaches_mem.mp hclosed) x hx y hxy
  · rintro ⟨x, rfl, hclosed⟩
    refine ⟨⟨x, (Kernel.mem_communicatingClass_iff x x).mpr (Kernel.Communicates.refl x)⟩,
      ?_, (isClosedSet_iff_transProb P _).mp hclosed⟩
    intro u hu v hv
    rw [Kernel.mem_communicatingClass_iff] at hu hv
    exact ((Kernel.communicates_def u v).mp (hu.symm.trans hv)).1

theorem isBSCC_disjoint {V : Type*} [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {P : Cslib.Probability.MarkovChain V} {L₁ L₂ : Set V}
    (h₁ : IsBSCC P L₁) (h₂ : IsBSCC P L₂) (hne : L₁ ≠ L₂) :
    Disjoint L₁ L₂ := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  obtain ⟨a, rfl, _⟩ := (isBSCC_iff_exists_closed_communicatingClass P L₁).mp h₁
  obtain ⟨b, rfl, _⟩ := (isBSCC_iff_exists_closed_communicatingClass P L₂).mp h₂
  rw [Kernel.mem_communicatingClass_iff] at hx₁ hx₂
  ext y
  simp only [Kernel.mem_communicatingClass_iff]
  exact ⟨fun h => hx₂.trans (hx₁.symm.trans h), fun h => hx₁.trans (hx₂.symm.trans h)⟩

theorem exists_isBSCC {V : Type*} [Finite V] [Nonempty V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) :
    ∃ L, IsBSCC P L := by
  obtain ⟨x, hx⟩ := Kernel.exists_isClosedSet_communicatingClass (mcKernel P)
  exact ⟨(mcKernel P).communicatingClass x,
    (isBSCC_iff_exists_closed_communicatingClass P _).mpr ⟨x, rfl, hx⟩⟩

theorem bsccUnion_nonempty {V : Type*} [Finite V] [Nonempty V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) :
    (bsccUnion P).Nonempty := by
  obtain ⟨L, hL⟩ := exists_isBSCC P
  obtain ⟨x, hx⟩ := hL.1
  exact ⟨x, Set.mem_biUnion hL hx⟩

private theorem ae_infVisited_eq_of_mem_isBSCC {V : Type*} [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V)
    {L : Set V} (hL : IsBSCC P L) {x : V} (hx : x ∈ L) :
    ∀ᵐ π ∂pathMeasure P x, infVisited π = L := by
  obtain ⟨a, rfl, hclosed⟩ := (isBSCC_iff_exists_closed_communicatingClass P L).mp hL
  have hmeas : MeasurableSet ((mcKernel P).communicatingClass a) :=
    (mcKernel P).measurableSet_communicatingClass a
  have _ : IsMarkovKernel ((mcKernel P).subtype hmeas) :=
    (Kernel.isMarkovKernel_subtype_iff_isClosedSet hmeas).mpr hclosed
  have _ : Kernel.IsIrreducible Measure.count ((mcKernel P).subtype hmeas) :=
    Kernel.isIrreducible_subtype_communicatingClass a
  let x' : (mcKernel P).communicatingClass a := ⟨x, hx⟩
  have hrec : ((mcKernel P).subtype hmeas).IsRecurrent x' :=
    Kernel.isRecurrent_of_finite x'
  have hsub := hrec.ae_forall_infinite_setOf_eq (Measure.dirac x')
  have hmap := Kernel.markovChainLaw_map_subtype (mcKernel P) hmeas (Measure.dirac x')
  have hdir : (Measure.dirac x').map Subtype.val = Measure.dirac x :=
    Measure.map_dirac' measurable_subtype_coe x'
  rw [hdir] at hmap
  have hfmeas : Measurable (fun (ω : ℕ → (mcKernel P).communicatingClass a) (n : ℕ) =>
      (ω n).val) :=
    measurable_pi_iff.2 fun n => measurable_subtype_coe.comp (measurable_pi_apply n)
  have hmem_ae : ∀ᵐ π ∂pathMeasure P x, ∀ n, π n ∈ (mcKernel P).communicatingClass a := by
    have h := Kernel.ae_forall_mem_markovChainLaw_map_subtype (mcKernel P) hmeas (Measure.dirac x')
    rwa [hdir] at h
  have hinf_ae : ∀ᵐ π ∂pathMeasure P x,
      ∀ y ∈ (mcKernel P).communicatingClass a, {n | π n = y}.Infinite := by
    change ∀ᵐ π ∂markovChainLaw (Measure.dirac x) (mcKernel P), _
    rw [← hmap]
    rw [ae_map_iff hfmeas.aemeasurable]
    · filter_upwards [hsub] with ω hω y hy
      have := hω ⟨y, hy⟩
      simpa [Subtype.ext_iff] using this
    · have hset : {π : ℕ → V | ∀ y ∈ (mcKernel P).communicatingClass a,
          {n | π n = y}.Infinite} =
          ⋂ y ∈ (mcKernel P).communicatingClass a, ⋂ N : ℕ, ⋃ n ≥ N,
            (fun π : ℕ → V => π n) ⁻¹' {y} := by
        ext π
        simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_preimage, mem_singleton_iff]
        constructor
        · intro h y hy N
          obtain ⟨n, hn, hgt⟩ := (h y hy).exists_gt N
          exact ⟨n, le_of_lt hgt, hn⟩
        · intro h y hy
          rw [Set.infinite_iff_exists_gt]
          intro N
          obtain ⟨n, hge, hn⟩ := h y hy (N + 1)
          exact ⟨n, hn, Nat.lt_of_succ_le hge⟩
      rw [hset]
      refine MeasurableSet.biInter (Set.toFinite _).countable fun y _ =>
        MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n =>
        MeasurableSet.iUnion fun _ => ?_
      exact (measurable_pi_apply n) (MeasurableSet.of_discrete)
  filter_upwards [hmem_ae, hinf_ae] with π hmem hinf
  ext y
  constructor
  · intro hy
    obtain ⟨n, hn⟩ := hy.nonempty
    exact hn ▸ hmem n
  · exact hinf y

private theorem infVisited_shift {V : Type*} (π : ℕ → V) (k : ℕ) :
    infVisited (fun n => π (n + k)) = infVisited π := by
  ext y
  simp only [infVisited, mem_ofPred_eq, Set.infinite_iff_exists_gt]
  constructor
  · intro h N
    obtain ⟨m, hm, hgt⟩ := h N
    exact ⟨m + k, hm, by omega⟩
  · intro h N
    obtain ⟨n, hn, hgt⟩ := h (N + k)
    exact ⟨n - k, by simpa [Nat.sub_add_cancel (by omega : k ≤ n)] using hn, by omega⟩

private theorem measurableSet_infVisited_eq {V : Type*} [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (L : Set V) :
    MeasurableSet {π : ℕ → V | infVisited π = L} := by
  have h : {π : ℕ → V | infVisited π = L} =
      (⋂ y ∈ L, ⋂ N : ℕ, ⋃ n ≥ N, (fun π : ℕ → V => π n) ⁻¹' {y}) ∩
      (⋂ y ∈ Lᶜ, ⋃ N : ℕ, ⋂ n ≥ N, (fun π : ℕ → V => π n) ⁻¹' {y}ᶜ) := by
    ext π
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, mem_compl_iff,
      mem_preimage, mem_singleton_iff]
    constructor
    · intro hEq
      constructor
      · intro y hy N
        have hinf : {n | π n = y}.Infinite := by
          rw [← hEq] at hy; exact hy
        obtain ⟨n, hn, hgt⟩ := hinf.exists_gt N
        exact ⟨n, le_of_lt hgt, hn⟩
      · intro y hy
        have hfin : {n | π n = y}.Finite := by
          by_contra hinf
          exact hy (hEq ▸ hinf)
        by_cases hne : {n | π n = y}.Nonempty
        · obtain ⟨M, hM⟩ := hfin.bddAbove
          exact ⟨M + 1, fun n hn hny => by
            have := hM hny; omega⟩
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          exact ⟨0, fun n _ hny => by
            have : n ∈ (∅ : Set ℕ) := hne ▸ hny
            exact this⟩
    · rintro ⟨h1, h2⟩
      ext y
      constructor
      · intro hy
        by_contra hyL
        obtain ⟨N, hN⟩ := h2 y hyL
        obtain ⟨n, hn, hgt⟩ := hy.exists_gt N
        exact hN n (le_of_lt hgt) hn
      · intro hy
        change {n : ℕ | π n = y}.Infinite
        rw [Set.infinite_iff_exists_gt]
        intro N
        obtain ⟨n, hge, hn⟩ := h1 y hy (N + 1)
        exact ⟨n, hn, Nat.lt_of_succ_le hge⟩
  rw [h]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.biInter (Set.toFinite L).countable fun y _ =>
      MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n =>
      MeasurableSet.iUnion fun _ => (measurable_pi_apply n) (MeasurableSet.of_discrete)
  · refine MeasurableSet.biInter (Set.toFinite Lᶜ).countable fun y _ =>
      MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => (measurable_pi_apply n) (MeasurableSet.of_discrete)

/-- **Theorem 2 (`th:limitMarkov`, Baier & Katoen 2008)**: In a finite-state Markov chain,
almost every path has its set of infinitely often visited states equal to a BSCC. -/
theorem limit_behavior_markov_chain {V : Type*} [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (v : V) :
    pathMeasure P v {π | infVisited π ∈ bsccSet P} = 1 := by
  have hmeas_good : MeasurableSet {π : ℕ → V | infVisited π ∈ bsccSet P} := by
    have heq : {π : ℕ → V | infVisited π ∈ bsccSet P} =
        ⋃ L ∈ bsccSet P, {π : ℕ → V | infVisited π = L} := by
      ext π; simp
    rw [heq]
    exact MeasurableSet.biUnion (Set.toFinite _).countable fun L _ =>
      measurableSet_infVisited_eq L
  rw [← prob_compl_eq_zero_iff hmeas_good]
  let bad : Set (ℕ → V) := {π | infVisited π ∈ bsccSet P}ᶜ
  have hbad_meas : MeasurableSet bad := hmeas_good.compl
  have hsub : ∀ᵐ π ∂pathMeasure P v, π ∈ bad →
      ∃ k : ℕ, ∃ x : V, (mcKernel P).IsClosedSet ((mcKernel P).communicatingClass x) ∧
        π k = x ∧ (shift V)^[k] π ∈ bad := by
    filter_upwards [Kernel.ae_exists_forall_mem_isClosedSet_communicatingClass
      (mcKernel P) (Measure.dirac v)] with π ⟨k, hcl, _⟩ hbad
    refine ⟨k, π k, hcl, rfl, ?_⟩
    change infVisited ((shift V)^[k] π) ∉ bsccSet P
    have hsh : (shift V)^[k] π = fun n => π (n + k) := by
      ext n
      induction k generalizing π with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply]
        simp [add_assoc]
    rw [hsh, infVisited_shift]
    exact hbad
  have hzero_piece : ∀ (k : ℕ) (x : V),
      (mcKernel P).IsClosedSet ((mcKernel P).communicatingClass x) →
      pathMeasure P v {π | π k = x ∧ (shift V)^[k] π ∈ bad} = 0 := by
    intro k x hcl
    have hL : IsBSCC P ((mcKernel P).communicatingClass x) :=
      (isBSCC_iff_exists_closed_communicatingClass P _).mpr ⟨x, rfl, hcl⟩
    have hxL : x ∈ (mcKernel P).communicatingClass x :=
      (Kernel.mem_communicatingClass_iff x x).mpr (Kernel.Communicates.refl x)
    have hbad_x : pathMeasure P x bad = 0 := by
      have hae := ae_infVisited_eq_of_mem_isBSCC P hL hxL
      have hsub_ae : ∀ᵐ π ∂pathMeasure P x, infVisited π ∈ bsccSet P := by
        filter_upwards [hae] with π hπ
        rw [hπ]
        exact hL
      exact ae_iff.mp hsub_ae
    have hmeas_sh : Measurable ((shift V)^[k]) := by
      clear hcl hL hxL hbad_x
      induction k with
      | zero => exact measurable_id
      | succ k ih =>
        rw [Function.iterate_succ]
        exact Measurable.comp ih (measurable_pi_iff.2 fun n => measurable_pi_apply (n + 1))
    let A : Set (Fin (k + 1) → V) := {w | w (Fin.last k) = x}
    have hA : MeasurableSet A := MeasurableSet.of_discrete
    have hrest := Measure.markovChainLaw_restrict_map_shift_iterate
      (ν := Measure.dirac v) (κ := mcKernel P) k hA
    have hset : {π : ℕ → V | π k = x ∧ (shift V)^[k] π ∈ bad} =
        ((fun π (i : Fin (k + 1)) => π i.1) ⁻¹' A) ∩ ((shift V)^[k] ⁻¹' bad) := by
      ext π
      simp [A]
    rw [hset]
    change pathMeasure P v (((fun π (i : Fin (k + 1)) => π i.1) ⁻¹' A) ∩
      ((shift V)^[k] ⁻¹' bad)) = 0
    have hrew : pathMeasure P v (((fun π (i : Fin (k + 1)) => π i.1) ⁻¹' A) ∩
        ((shift V)^[k] ⁻¹' bad)) =
        (((pathMeasure P v).restrict ((fun π (i : Fin (k + 1)) => π i.1) ⁻¹' A)).map
          (shift V)^[k]) bad := by
      rw [Measure.map_apply hmeas_sh hbad_meas,
        Measure.restrict_apply (hmeas_sh hbad_meas), Set.inter_comm]
    rw [hrew]
    unfold pathMeasure at *
    rw [hrest, Measure.markovChainLaw_eq_comp, Measure.bind_apply hbad_meas (Kernel.aemeasurable _)]
    let ν' : Measure V :=
      ((markovChainLaw (Measure.dirac v) (mcKernel P)).restrict
        ((fun π (i : Fin (k + 1)) => π i.1) ⁻¹' A)).map (fun π => π k)
    change ∫⁻ y, (mcKernel P).markovChainKernel y bad ∂ν' = 0
    have hν' : ∀ᵐ y ∂ν', y = x := by
      dsimp only [ν']
      refine (ae_map_iff (measurable_pi_apply k).aemeasurable
        (MeasurableSet.of_discrete : MeasurableSet {y : V | y = x})).mpr ?_
      rw [ae_restrict_iff' ((measurable_pi_iff.2 fun i => measurable_pi_apply i.1) hA)]
      exact Eventually.of_forall fun π hπ => hπ
    refine (lintegral_eq_zero_iff (Kernel.measurable_coe _ hbad_meas)).mpr ?_
    filter_upwards [hν'] with y hy
    rw [hy, Kernel.markovChainKernel_apply]
    exact hbad_x
  have hcov : pathMeasure P v bad ≤
      pathMeasure P v (⋃ k : ℕ, ⋃ x : V, ⋃ (_ : (mcKernel P).IsClosedSet
        ((mcKernel P).communicatingClass x)),
        {π | π k = x ∧ (shift V)^[k] π ∈ bad}) := by
    refine measure_mono_ae ?_
    filter_upwards [hsub] with π hπ hmem
    obtain ⟨k, x, hcl, hkx, hsh⟩ := hπ hmem
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hcl, hkx, hsh⟩⟩⟩
  refine le_antisymm (hcov.trans ((measure_iUnion_le _).trans (le_of_eq ?_))) zero_le
  rw [tsum_eq_zero_iff]
  intro k
  refine le_antisymm ((measure_iUnion_le _).trans (le_of_eq ?_)) zero_le
  rw [tsum_eq_zero_iff]
  intro x
  by_cases hcl : (mcKernel P).IsClosedSet ((mcKernel P).communicatingClass x)
  · simp [hcl, hzero_piece k x hcl]
  · simp [hcl]

/-- Real-valued form of Theorem 2 (`th:limitMarkov`). -/
theorem limit_behavior_markov_chain_real {V : Type*} [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (v : V) :
    (pathMeasure P v).real {π | infVisited π ∈ bsccSet P} = 1 := by
  simp [Measure.real, limit_behavior_markov_chain]

/-- Every path enters `bsccUnion P` with probability `1`. -/
theorem reachProb_bsccUnion {V : Type*} [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (v : V) :
    reachProb P (bsccUnion P) v = 1 := by
  unfold reachProb
  have hsub : {π : ℕ → V | infVisited π ∈ bsccSet P} ⊆ reachEvent (bsccUnion P) := by
    intro π hπ
    obtain ⟨x, hx⟩ := hπ.1
    obtain ⟨n, hn⟩ := hx.nonempty
    exact ⟨n, Set.mem_biUnion hπ (hn ▸ hx)⟩
  have h1 : pathMeasure P v (reachEvent (bsccUnion P)) = 1 :=
    le_antisymm prob_le_one (by rw [← limit_behavior_markov_chain P v]; exact measure_mono hsub)
  simp [Measure.real, h1]

/-- For any family `S ⊆ bsccSet P`, reaching `⋃ L ∈ S, L` and reaching `⋃ L ∈ bsccSet P \ S, L`
are disjoint events whose probabilities sum to `1`. -/
theorem reachProb_bscc_partition {V : Type*} [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V) (S : Set (Set V))
    (hS : S ⊆ bsccSet P) (v : V) :
    reachProb P (⋃ L ∈ S, L) v + reachProb P (⋃ L ∈ bsccSet P \ S, L) v = 1 := by
  let A := ⋃ L ∈ S, L
  let B := ⋃ L ∈ bsccSet P \ S, L
  have hA_cl : (mcKernel P).IsClosedSet A := by
    rw [isClosedSet_iff_transProb]
    intro u hu w huw
    obtain ⟨L, hLS, huL⟩ := Set.mem_iUnion₂.mp hu
    exact Set.mem_biUnion hLS ((hS hLS).2.2 u huL w huw)
  have hB_cl : (mcKernel P).IsClosedSet B := by
    rw [isClosedSet_iff_transProb]
    intro u hu w huw
    obtain ⟨L, hLB, huL⟩ := Set.mem_iUnion₂.mp hu
    exact Set.mem_biUnion hLB (hLB.1.2.2 u huL w huw)
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    obtain ⟨L₁, hL₁, hx₁⟩ := Set.mem_iUnion₂.mp hxA
    obtain ⟨L₂, hL₂, hx₂⟩ := Set.mem_iUnion₂.mp hxB
    have hne : L₁ ≠ L₂ := fun h => hL₂.2 (h ▸ hL₁)
    exact Set.disjoint_left.mp (isBSCC_disjoint (hS hL₁) hL₂.1 hne) hx₁ hx₂
  have hAB_union : A ∪ B = bsccUnion P := by
    ext x
    simp only [A, B, bsccUnion, mem_union, mem_iUnion, Set.mem_sdiff]
    constructor
    · rintro (⟨L, hL, hx⟩ | ⟨L, ⟨hL, _⟩, hx⟩)
      · exact ⟨L, hS hL, hx⟩
      · exact ⟨L, hL, hx⟩
    · rintro ⟨L, hL, hx⟩
      by_cases hLS : L ∈ S
      · exact Or.inl ⟨L, hLS, hx⟩
      · exact Or.inr ⟨L, ⟨hL, hLS⟩, hx⟩
  have hdisj_ae : pathMeasure P v (reachEvent A ∩ reachEvent B) = 0 := by
    have hae : ∀ᵐ π ∂pathMeasure P v, π ∉ reachEvent A ∩ reachEvent B := by
      filter_upwards [Kernel.ae_forall_reaches (mcKernel P) (Measure.dirac v)] with π hreach
      rintro ⟨⟨i, hiA⟩, ⟨j, hjB⟩⟩
      rcases le_total i j with hij | hji
      · have hjA : π j ∈ A :=
          (Kernel.isClosedSet_iff_forall_reaches_mem.mp hA_cl) (π i) hiA (π j) (hreach i j hij)
        exact Set.disjoint_left.mp hAB_disj hjA hjB
      · have hiB : π i ∈ B :=
          (Kernel.isClosedSet_iff_forall_reaches_mem.mp hB_cl) (π j) hjB (π i) (hreach j i hji)
        exact Set.disjoint_left.mp hAB_disj hiA hiB
    simpa using ae_iff.mp hae
  have hunion : reachEvent A ∪ reachEvent B = reachEvent (bsccUnion P) := by
    ext π
    simp only [reachEvent, mem_union, mem_ofPred_eq, ← hAB_union]
    exact ⟨fun h => h.elim (fun ⟨i, hi⟩ => ⟨i, Or.inl hi⟩) (fun ⟨i, hi⟩ => ⟨i, Or.inr hi⟩),
      fun ⟨i, hi⟩ => hi.elim (fun h => Or.inl ⟨i, h⟩) (fun h => Or.inr ⟨i, h⟩)⟩
  unfold reachProb
  have hadd := measureReal_union_add_inter (μ := pathMeasure P v)
    (s := reachEvent A) (t := reachEvent B) (measurableSet_reachEvent B)
  have h0 : (pathMeasure P v).real (reachEvent A ∩ reachEvent B) = 0 := by
    simp [Measure.real, hdisj_ae]
  rw [hunion, h0, add_zero] at hadd
  rw [← hadd]
  exact reachProb_bsccUnion P v

/-- For a family `S ⊆ bsccSet P`, the probability that `inf(π) ∈ S` equals
the probability of reaching `⋃ L ∈ S, L`. -/
theorem pathMeasure_infVisited_mem_eq_reachProb {V : Type*} [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (P : Cslib.Probability.MarkovChain V)
    (S : Set (Set V)) (hS : S ⊆ bsccSet P) (v : V) :
    (pathMeasure P v).real {π | infVisited π ∈ S} = reachProb P (⋃ L ∈ S, L) v := by
  let A := ⋃ L ∈ S, L
  have hcongr : pathMeasure P v {π | infVisited π ∈ S} = pathMeasure P v (reachEvent A) := by
    refine measure_congr ?_
    have hlim : ∀ᵐ π ∂pathMeasure P v, infVisited π ∈ bsccSet P := by
      rw [ae_iff]
      have hmeas : MeasurableSet {π : ℕ → V | infVisited π ∈ bsccSet P} := by
        have heq : {π : ℕ → V | infVisited π ∈ bsccSet P} =
            ⋃ L ∈ bsccSet P, {π : ℕ → V | infVisited π = L} := by ext π; simp
        rw [heq]
        exact MeasurableSet.biUnion (Set.toFinite _).countable fun L _ =>
          measurableSet_infVisited_eq L
      exact (prob_compl_eq_zero_iff hmeas).mpr (limit_behavior_markov_chain P v)
    filter_upwards [hlim, Kernel.ae_forall_reaches (mcKernel P) (Measure.dirac v)]
      with π hπ hreach
    simp only [mem_ofPred_eq, reachEvent]
    constructor
    · intro hmem
      obtain ⟨x, hx⟩ := (hS hmem).1
      obtain ⟨n, hn⟩ := hx.nonempty
      exact ⟨n, Set.mem_biUnion hmem (hn ▸ hx)⟩
    · rintro ⟨i, hiA⟩
      obtain ⟨L, hLS, hiL⟩ := Set.mem_iUnion₂.mp hiA
      have hLcl : (mcKernel P).IsClosedSet L :=
        (isClosedSet_iff_transProb P L).mpr (hS hLS).2.2
      obtain ⟨x, hxinf⟩ := hπ.1
      obtain ⟨j, hjx, hji⟩ := hxinf.exists_gt i
      have hjL : π j ∈ L :=
        (Kernel.isClosedSet_iff_forall_reaches_mem.mp hLcl) (π i) hiL (π j)
          (hreach i j (le_of_lt hji))
      have hxL : x ∈ L := hjx ▸ hjL
      have hEq : infVisited π = L := by
        by_contra hne
        exact Set.disjoint_left.mp (isBSCC_disjoint hπ (hS hLS) hne) hxinf hxL
      exact hEq ▸ hLS
  simp [Measure.real, reachProb, hcongr, A]

end BSCCAndLimit

end Papers.arxiv_2506_06223
