module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Aleandri, Paolo Dai Pra, Ida
   Germana Minelli, "Reinforced dynamics for interacting agents in competitive or cooperative
   environments", arXiv:2509.13493, https://arxiv.org/abs/2509.13493, DOI:
   https://doi.org/10.1214/26-ecp799. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13493.Defs
public import Papers.arxiv_2509_13493.GraphHierarchy
public import Papers.arxiv_2509_13493.ReducibleForcing

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Papers.arxiv_2509_13493.ForcingDynamics
import Papers.arxiv_2509_13493.IrreducibleConvergence

/-!
# Stubborn Agents in Reducible Reinforced Stochastic Dynamics

This module formalizes the stubborn-agents extension of hierarchical almost-sure convergence and
synchronization for mixed competitive and cooperative reinforced stochastic dynamics on finite
reducible interaction graphs, under standard Lean axioms. Closed stubborn agents retain their
(possibly random) `[0, 1]`-valued initial states identically in time and act as singleton level-`0`
forcing sources for higher-level classes, while non-stubborn classes retain the full level-`0`
synchronization/non-degeneracy dichotomy and repaired `- I` recursive forcing formulas.

## Main declarations

- `Papers.arxiv_2509_13493.IsStubbornAgent`: predicate characterizing a time-invariant
  `ℱ 0`-measurable agent state in `[0, 1]`.
- `Papers.arxiv_2509_13493.IsMixedWithStubbornDynamics`: mixed competitive/cooperative
  reinforced dynamics in the presence of a closed set `S : Set V` of stubborn agents.
- `Papers.arxiv_2509_13493.reducible_mixed_with_stubborn_ae_convergence`: hierarchical
  almost-sure convergence theorem with stubborn agents at level `0`, non-stubborn level-`0`
  synchronization and conditional non-degeneracy, and repaired level-`m + 1` forcing formulas.
- `Papers.arxiv_2509_13493.exists_stubborn_mixed_nonvacuous_witness`: three-agent non-vacuity
  witness on `Fin 3` and `Ω = Bool` with a random stubborn agent influencing higher-level
  cooperative and competitive agents.

## Source correspondence

- `Main-arxiv.tex` (`arXiv:2509.13493`, Section
  `\label{sec:reducble_graph}`, Remark on stubborn agents at lines 577–579, extending the
  reducible-graph convergence theorem at lines 553–576).

## Formalization Notes

- Inherits the Section `\label{sec:reducble_graph}` line-565 competitive drift matrix sign repair
  (`competitiveK` with `- I` rather than `+ I`) and the conditional uncorrelatedness and
  non-polarity hypotheses for level-`0` non-degeneracy (`README.md#formalization-notes`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2509_13493

/-! ### 1. Stubborn Agent and Mixed Dynamics Predicates -/

section StubbornPredicates

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω}

/-- Predicate stating that agent `i` is a stubborn agent: its state `Z n ω i` is adapted at time
`0`, bounded in `[0, 1]`, and constant in time `Z n ω i = Z 0 ω i` (possibly random). -/
def IsStubbornAgent (ℱ : Filtration ℕ mΩ) (Z : ℕ → Ω → V → ℝ) (i : V) : Prop :=
  StronglyMeasurable[ℱ 0] (fun ω ↦ Z 0 ω i) ∧
  (∀ ω, Z 0 ω i ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ n ω, Z n ω i = Z 0 ω i)

/-- Definitional expansion of `IsStubbornAgent`. -/
theorem isStubbornAgent_def (ℱ : Filtration ℕ mΩ) (Z : ℕ → Ω → V → ℝ) (i : V) :
    IsStubbornAgent ℱ Z i =
      (StronglyMeasurable[ℱ 0] (fun ω ↦ Z 0 ω i) ∧
        (∀ ω, Z 0 ω i ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ n ω, Z n ω i = Z 0 ω i)) := by rfl

/-- Characterization of `IsStubbornAgent`. -/
@[simp, grind =]
theorem isStubbornAgent_iff (ℱ : Filtration ℕ mΩ) (Z : ℕ → Ω → V → ℝ) (i : V) :
    IsStubbornAgent ℱ Z i ↔
      StronglyMeasurable[ℱ 0] (fun ω ↦ Z 0 ω i) ∧
      (∀ ω, Z 0 ω i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n ω, Z n ω i = Z 0 ω i) := by rfl

/-- Mixed-attitude reinforced dynamics with a set `S : Set V` of closed stubborn agents: agents
in `S` are stubborn (`IsStubbornAgent ℱ Z i`) with no outgoing interactions (`∀ j ≠ i, A i j = 0`),
while agents outside `S` follow the reinforced competitive or cooperative updates determined by
`att`. -/
def IsMixedWithStubbornDynamics [Fintype V] [DecidableEq V] (r : ℕ → ℝ) (A : Matrix V V ℝ)
    (att : V → Attitude) (S : Set V) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
    (Z Y : ℕ → Ω → V → ℝ) : Prop :=
  (∀ i ∈ S, IsStubbornAgent ℱ Z i ∧ ∀ j ≠ i, A i j = 0) ∧
  (∀ i ∉ S, StronglyMeasurable[ℱ 0] (fun ω ↦ Z 0 ω i)) ∧
  (∀ n, ∀ i ∉ S, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ Y (n + 1) ω i)) ∧
  (∀ ω, ∀ i ∉ S, Z 0 ω i ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ n ω, ∀ i ∉ S, Y (n + 1) ω i = 0 ∨ Y (n + 1) ω i = 1) ∧
  (∀ n ω, ∀ i ∉ S, Z (n + 1) ω i = (1 - r n) * Z n ω i + r n * Y (n + 1) ω i) ∧
  ∀ n, ∀ i ∉ S, match att i with
    | .competitive =>
        P[fun ω ↦ Y (n + 1) ω i | ℱ n] =ᵐ[P]
          fun ω ↦ A i i * Z n ω i + ∑ j ∈ Finset.univ.erase i, A i j * (1 - Z n ω j)
    | .cooperative =>
        P[fun ω ↦ Y (n + 1) ω i | ℱ n] =ᵐ[P] fun ω ↦ ∑ j, A i j * Z n ω j

/-- Definitional expansion of `IsMixedWithStubbornDynamics`. -/
theorem isMixedWithStubbornDynamics_def [Fintype V] [DecidableEq V] (r : ℕ → ℝ)
    (A : Matrix V V ℝ) (att : V → Attitude) (S : Set V) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
    (Z Y : ℕ → Ω → V → ℝ) :
    IsMixedWithStubbornDynamics r A att S ℱ P Z Y =
      ((∀ i ∈ S, IsStubbornAgent ℱ Z i ∧ ∀ j ≠ i, A i j = 0) ∧
        (∀ i ∉ S, StronglyMeasurable[ℱ 0] (fun ω ↦ Z 0 ω i)) ∧
        (∀ n, ∀ i ∉ S, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ Y (n + 1) ω i)) ∧
        (∀ ω, ∀ i ∉ S, Z 0 ω i ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ n ω, ∀ i ∉ S, Y (n + 1) ω i = 0 ∨ Y (n + 1) ω i = 1) ∧
        (∀ n ω, ∀ i ∉ S, Z (n + 1) ω i = (1 - r n) * Z n ω i + r n * Y (n + 1) ω i) ∧
        ∀ n, ∀ i ∉ S, match att i with
          | .competitive =>
              P[fun ω ↦ Y (n + 1) ω i | ℱ n] =ᵐ[P]
                fun ω ↦ A i i * Z n ω i + ∑ j ∈ Finset.univ.erase i, A i j * (1 - Z n ω j)
          | .cooperative =>
              P[fun ω ↦ Y (n + 1) ω i | ℱ n] =ᵐ[P] fun ω ↦ ∑ j, A i j * Z n ω j) := by rfl

/-- Characterization of `IsMixedWithStubbornDynamics`. -/
@[simp, grind =]
theorem isMixedWithStubbornDynamics_iff [Fintype V] [DecidableEq V] (r : ℕ → ℝ)
    (A : Matrix V V ℝ) (att : V → Attitude) (S : Set V) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
    (Z Y : ℕ → Ω → V → ℝ) :
    IsMixedWithStubbornDynamics r A att S ℱ P Z Y ↔
      (∀ i ∈ S, IsStubbornAgent ℱ Z i ∧ ∀ j ≠ i, A i j = 0) ∧
      (∀ i ∉ S, StronglyMeasurable[ℱ 0] (fun ω ↦ Z 0 ω i)) ∧
      (∀ n, ∀ i ∉ S, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ Y (n + 1) ω i)) ∧
      (∀ ω, ∀ i ∉ S, Z 0 ω i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n ω, ∀ i ∉ S, Y (n + 1) ω i = 0 ∨ Y (n + 1) ω i = 1) ∧
      (∀ n ω, ∀ i ∉ S, Z (n + 1) ω i = (1 - r n) * Z n ω i + r n * Y (n + 1) ω i) ∧
      ∀ n, ∀ i ∉ S, match att i with
        | .competitive =>
            P[fun ω ↦ Y (n + 1) ω i | ℱ n] =ᵐ[P]
              fun ω ↦ A i i * Z n ω i + ∑ j ∈ Finset.univ.erase i, A i j * (1 - Z n ω j)
        | .cooperative =>
            P[fun ω ↦ Y (n + 1) ω i | ℱ n] =ᵐ[P] fun ω ↦ ∑ j, A i j * Z n ω j := by rfl

/-- When the stubborn set `S` is empty, `IsMixedWithStubbornDynamics` coincides with
`IsMixedDynamics`. -/
theorem isMixedWithStubbornDynamics_empty_iff [Fintype V] [DecidableEq V] (r : ℕ → ℝ)
    (A : Matrix V V ℝ) (att : V → Attitude) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
    (Z Y : ℕ → Ω → V → ℝ) :
    IsMixedWithStubbornDynamics r A att ∅ ℱ P Z Y ↔ IsMixedDynamics r A att ℱ P Z Y := by
  rw [isMixedWithStubbornDynamics_iff, isMixedDynamics_iff, isReinforcedBase_iff]
  refine ⟨fun ⟨_, h1, h2, h3, h4, h5, h6⟩ ↦
      ⟨⟨fun i ↦ h1 i (Set.notMem_empty i), fun n i ↦ h2 n i (Set.notMem_empty i),
        fun ω i ↦ h3 ω i (Set.notMem_empty i), fun n ω i ↦ h4 n ω i (Set.notMem_empty i),
        fun n ω i ↦ h5 n ω i (Set.notMem_empty i)⟩,
        fun n i ↦ h6 n i (Set.notMem_empty i)⟩,
    fun ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ ↦
      ⟨fun i hi ↦ False.elim (Set.notMem_empty i hi), fun i _ ↦ h1 i, fun n i _ ↦ h2 n i,
        fun ω i _ ↦ h3 ω i, fun n ω i _ ↦ h4 n ω i, fun n ω i _ ↦ h5 n ω i,
        fun n i _ ↦ h6 n i⟩⟩

end StubbornPredicates

/-! ### 2. Restriction Helpers and Hierarchical Induction with Stubborn Agents -/

section StubbornHelpers

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω}

private lemma scc_singleton_level_zero_of_stubborn {A : Matrix V V ℝ}
    {S : Set V} (hstub_out : ∀ i ∈ S, ∀ j ≠ i, A i j = 0) {i : V} (hi : i ∈ S) :
    ((interactionDigraph A).toSCC i).carrier = {i} ∧
      (interactionDigraph A).toSCC i ∈ sccAtLevel (interactionDigraph A) 0 := by
  let D := interactionDigraph A
  have hclosed : ∀ j : V, ¬ D.Adj i j := fun j hadj ↦ by
    rw [interactionDigraph_adj] at hadj
    exact hadj.2 (hstub_out i hi j hadj.1.symm)
  have hreach_eq : ∀ u : V, Relation.ReflTransGen D.Adj i u → u = i := by
    intro u hiu
    induction hiu with
    | refl => rfl
    | @tail b c _ hbc ih =>
      subst ih
      exact absurd hbc (hclosed c)
  have hs_sink : D.toSCC i ∈ sccAtLevel D 0 := by
    rw [mem_sccAtLevel_zero_iff_sccIsSink, Digraph.SCC.isSink_iff_forall_reflTransGen]
    intro u hu w huw
    have hiu : Relation.ReflTransGen D.Adj i u :=
      (Digraph.toSCC_eq_iff.mp (Digraph.SCC.mem_carrier.mp hu)).2
    have heq : w = i := hreach_eq w (hiu.trans huw)
    rw [heq]
    exact Digraph.SCC.mem_carrier_self D i
  have hcar : (D.toSCC i).carrier = {i} := by
    ext j
    simp only [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hij⟩ ↦ hreach_eq j hij, fun h ↦ h ▸ ⟨.refl, .refl⟩⟩
  exact ⟨hcar, hs_sink⟩

private lemma class_disjoint_stubborn_of_not_subset {A : Matrix V V ℝ} {S : Set V}
    (hstub_out : ∀ i ∈ S, ∀ j ≠ i, A i j = 0) {C : (interactionDigraph A).SCC}
    (hnot : ¬ C.carrier ⊆ S) : Disjoint C.carrier S := by
  rw [Set.disjoint_left]
  intro x hxC hxS
  obtain ⟨hcar, _⟩ := scc_singleton_level_zero_of_stubborn hstub_out hxS
  have hC_eq : C = (interactionDigraph A).toSCC x := (Digraph.SCC.mem_carrier.mp hxC).symm
  rw [hC_eq, hcar] at hnot
  exact hnot (Set.singleton_subset_iff.mpr hxS)

private lemma isReinforcedBase_finsetState_stubborn [Fintype V] [DecidableEq V] {r : ℕ → ℝ}
    {A : Matrix V V ℝ} {att : V → Attitude} {S : Set V} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {Z Y : ℕ → Ω → V → ℝ} (hdyn : IsMixedWithStubbornDynamics r A att S ℱ P Z Y)
    {C : (interactionDigraph A).SCC} (hC_not_stub : Disjoint C.carrier S) :
    IsReinforcedBase r ℱ (finsetState Z C.finset) (finsetState Y C.finset) := by
  obtain ⟨_, hZ0_m, hY_m, hZ0_Icc, hY_01, hZ_succ, _⟩ :=
    (isMixedWithStubbornDynamics_iff r A att S ℱ P Z Y).mp hdyn
  have hnot : ∀ i : C.finset, i.1 ∉ S := fun i ↦
    Set.disjoint_left.mp hC_not_stub (Digraph.SCC.mem_carrier.mpr (Digraph.SCC.mem_finset.mp i.2))
  simp only [isReinforcedBase_iff, finsetState_apply]
  exact ⟨fun i ↦ hZ0_m i.1 (hnot i), fun n i ↦ hY_m n i.1 (hnot i),
    fun ω i ↦ hZ0_Icc ω i.1 (hnot i), fun n ω i ↦ hY_01 n ω i.1 (hnot i),
    fun n ω i ↦ hZ_succ n ω i.1 (hnot i)⟩

private lemma stronglyMeasurable_Z_of_stubborn [Fintype V] [DecidableEq V] {r : ℕ → ℝ}
    {A : Matrix V V ℝ} {att : V → Attitude} {S : Set V} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {Z Y : ℕ → Ω → V → ℝ} (hdyn : IsMixedWithStubbornDynamics r A att S ℱ P Z Y)
    (n : ℕ) (i : V) :
    StronglyMeasurable[ℱ n] (fun ω ↦ Z n ω i) := by
  by_cases hi : i ∈ S
  · have hstub := (hdyn.1 i hi).1
    have heq : (fun ω ↦ Z n ω i) = fun ω ↦ Z 0 ω i := funext fun ω ↦ hstub.2.2 n ω
    rw [heq]
    exact hstub.1.mono (ℱ.mono (Nat.zero_le n))
  · obtain ⟨_, hZ0_m, hY_m, _, _, hZ_succ, _⟩ :=
      (isMixedWithStubbornDynamics_iff r A att S ℱ P Z Y).mp hdyn
    induction n with
    | zero => exact hZ0_m i hi
    | succ k ih =>
      have heq : (fun ω ↦ Z (k + 1) ω i) = fun ω ↦ (1 - r k) * Z k ω i + r k * Y (k + 1) ω i :=
        funext fun ω ↦ hZ_succ k ω i hi
      rw [heq]
      exact ((ih.mono (ℱ.mono (Nat.le_succ k))).const_mul _).add ((hY_m k i hi).const_mul _)

private lemma Z_mem_Icc_of_stubborn [Fintype V] [DecidableEq V] {r : ℕ → ℝ} (hr : IsStepSize r)
    {A : Matrix V V ℝ} {att : V → Attitude} {S : Set V} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {Z Y : ℕ → Ω → V → ℝ} (hdyn : IsMixedWithStubbornDynamics r A att S ℱ P Z Y)
    (n : ℕ) (ω : Ω) (i : V) :
    Z n ω i ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hi : i ∈ S
  · have hstub := (hdyn.1 i hi).1
    rw [hstub.2.2 n ω]
    exact hstub.2.1 ω
  · obtain ⟨_, _, _, hZ0_Icc, hY_01, hZ_succ, _⟩ :=
      (isMixedWithStubbornDynamics_iff r A att S ℱ P Z Y).mp hdyn
    induction n with
    | zero => exact hZ0_Icc ω i hi
    | succ k ih =>
      rw [hZ_succ k ω i hi]
      have hr0 : 0 ≤ 1 - r k := sub_nonneg.mpr (hr.lt_one k).le
      have hrk : 0 ≤ r k := (hr.pos k).le
      have hY_Icc : Y (k + 1) ω i ∈ Set.Icc (0 : ℝ) 1 := by
        rcases hY_01 k ω i hi with h | h <;> simp [h]
      exact ⟨add_nonneg (mul_nonneg hr0 ih.1) (mul_nonneg hrk hY_Icc.1),
        by nlinarith [ih.2, hY_Icc.2]⟩

private lemma condExp_finsetState_competitive_stubborn [Fintype V] [DecidableEq V]
    {P : Measure Ω} {r : ℕ → ℝ} {A : Matrix V V ℝ} {att : V → Attitude} {S : Set V}
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hdyn : IsMixedWithStubbornDynamics r A att S ℱ P Z Y)
    {C : (interactionDigraph A).SCC} (hdisj : Disjoint C.carrier S)
    (hatt : ∀ i ∈ C.carrier, att i = .competitive) (n : ℕ) (i : C.finset) :
    P[fun ω ↦ finsetState Y C.finset (n + 1) ω i | ℱ n] =ᵐ[P]
      fun ω ↦ A i.1 i.1 * Z n ω i.1 + ∑ j ∈ Finset.univ.erase i.1, A i.1 j * (1 - Z n ω j) := by
  have hiC : i.1 ∈ C.carrier := Digraph.SCC.mem_carrier.mpr (Digraph.SCC.mem_finset.mp i.2)
  have hiS : i.1 ∉ S := Set.disjoint_left.mp hdisj hiC
  have hi_cond := ((isMixedWithStubbornDynamics_iff r A att S ℱ P Z Y).mp hdyn).2.2.2.2.2.2
    n i.1 hiS
  rw [hatt i.1 hiC] at hi_cond
  simpa only [finsetState_apply] using hi_cond

private lemma condExp_finsetState_cooperative_stubborn [Fintype V] [DecidableEq V]
    {P : Measure Ω} {r : ℕ → ℝ} {A : Matrix V V ℝ} {att : V → Attitude} {S : Set V}
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hdyn : IsMixedWithStubbornDynamics r A att S ℱ P Z Y)
    {C : (interactionDigraph A).SCC} (hdisj : Disjoint C.carrier S)
    (hatt : ∀ i ∈ C.carrier, att i = .cooperative) (n : ℕ) (i : C.finset) :
    P[fun ω ↦ finsetState Y C.finset (n + 1) ω i | ℱ n] =ᵐ[P]
      fun ω ↦ ∑ j : V, A i.1 j * Z n ω j := by
  have hiC : i.1 ∈ C.carrier := Digraph.SCC.mem_carrier.mpr (Digraph.SCC.mem_finset.mp i.2)
  have hiS : i.1 ∉ S := Set.disjoint_left.mp hdisj hiC
  have hi_cond := ((isMixedWithStubbornDynamics_iff r A att S ℱ P Z Y).mp hdyn).2.2.2.2.2.2
    n i.1 hiS
  rw [hatt i.1 hiC] at hi_cond
  simpa only [finsetState_apply] using hi_cond

private lemma isCompetitiveDynamics_finsetState_stubborn_level_zero [Fintype V] [DecidableEq V]
    {P : Measure Ω} {r : ℕ → ℝ} {A : Matrix V V ℝ} {att : V → Attitude} {S : Set V}
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hdyn : IsMixedWithStubbornDynamics r A att S ℱ P Z Y)
    {C : (interactionDigraph A).SCC} (hC : C ∈ sccAtLevel (interactionDigraph A) 0)
    (hdisj : Disjoint C.carrier S) (hatt : ∀ i ∈ C.carrier, att i = .competitive) :
    IsCompetitiveDynamics r (finsetDiagBlock A C.finset) ℱ P (finsetState Z C.finset)
      (finsetState Y C.finset) := by
  have hclosed := mem_sccAtLevel_zero_iff_closed.mp hC
  rw [isCompetitiveDynamics_iff]
  refine ⟨isReinforcedBase_finsetState_stubborn hdyn hdisj, fun n i ↦ ?_⟩
  have hiC : i.1 ∈ C.carrier := Digraph.SCC.mem_carrier.mpr (Digraph.SCC.mem_finset.mp i.2)
  refine (condExp_finsetState_competitive_stubborn hdyn hdisj hatt n i).trans
    (ae_of_all P fun ω ↦ ?_)
  dsimp only
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i.1) (· ∈ C.finset)
    (fun j ↦ A i.1 j * (1 - Z n ω j))
  have hout : ∑ j ∈ (Finset.univ.erase i.1).filter (· ∉ C.finset),
      A i.1 j * (1 - Z n ω j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hj_not : j ∉ C.carrier := fun hc ↦
        (Finset.mem_filter.mp hj).2 (Digraph.SCC.mem_finset.mpr (Digraph.SCC.mem_carrier.mp hc))
      rw [hclosed i.1 hiC j hj_not, zero_mul]
  have hfilt : (Finset.univ.erase i.1).filter (· ∈ C.finset) =
      (Finset.univ.filter (· ∈ C.finset)).erase i.1 := by
    ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]; tauto
  have hin : (∑ j ∈ (Finset.univ.filter (· ∈ C.finset)).erase i.1, A i.1 j * (1 - Z n ω j)) =
      ∑ j ∈ Finset.univ.erase i, finsetDiagBlock A C.finset i j * (1 - Z n ω j.1) := by
    simp only [finsetDiagBlock_apply]
    exact (erase_coe_finset_eq_filter_erase C.finset i (fun j ↦ A i.1 j * (1 - Z n ω j))).symm
  rw [← hsplit, hout, add_zero, hfilt, hin]
  simp only [finsetDiagBlock_apply, finsetState_apply]

private lemma isCooperativeDynamics_finsetState_stubborn_level_zero [Fintype V] [DecidableEq V]
    {P : Measure Ω} {r : ℕ → ℝ} {A : Matrix V V ℝ} {att : V → Attitude} {S : Set V}
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hdyn : IsMixedWithStubbornDynamics r A att S ℱ P Z Y)
    {C : (interactionDigraph A).SCC} (hC : C ∈ sccAtLevel (interactionDigraph A) 0)
    (hdisj : Disjoint C.carrier S) (hatt : ∀ i ∈ C.carrier, att i = .cooperative) :
    IsCooperativeDynamics r (finsetDiagBlock A C.finset) ℱ P (finsetState Z C.finset)
      (finsetState Y C.finset) := by
  have hclosed := mem_sccAtLevel_zero_iff_closed.mp hC
  rw [isCooperativeDynamics_iff]
  refine ⟨isReinforcedBase_finsetState_stubborn hdyn hdisj, fun n i ↦ ?_⟩
  have hiC : i.1 ∈ C.carrier := Digraph.SCC.mem_carrier.mpr (Digraph.SCC.mem_finset.mp i.2)
  refine (condExp_finsetState_cooperative_stubborn hdyn hdisj hatt n i).trans
    (ae_of_all P fun ω ↦ ?_)
  dsimp only
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (· ∈ C.finset)
    (fun j ↦ A i.1 j * Z n ω j)
  have hout : ∑ j ∈ Finset.univ.filter (· ∉ C.finset), A i.1 j * Z n ω j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hj_not : j ∉ C.carrier := fun hc ↦
        (Finset.mem_filter.mp hj).2 (Digraph.SCC.mem_finset.mpr (Digraph.SCC.mem_carrier.mp hc))
      rw [hclosed i.1 hiC j hj_not, zero_mul]
  have hin : (∑ j ∈ Finset.univ.filter (· ∈ C.finset), A i.1 j * Z n ω j) =
      ∑ j : C.finset, finsetDiagBlock A C.finset i j * Z n ω j.1 := by
    rw [show Finset.univ.filter (· ∈ C.finset) = C.finset by ext j; simp]
    simp only [finsetDiagBlock_apply]
    exact (Finset.sum_coe_sort C.finset (fun j ↦ A i.1 j * Z n ω j)).symm
  rw [← hsplit, hout, add_zero, hin]
  simp only [finsetState_apply]

private lemma isCompetitiveForcingDynamics_finsetState_stubborn [Fintype V] [DecidableEq V]
    {P : Measure Ω} {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ} (hA : IsStochasticMatrix A)
    {att : V → Attitude} {S : Set V} {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hdyn : IsMixedWithStubbornDynamics r A att S ℱ P Z Y)
    (C : (interactionDigraph A).SCC) (hdisj : Disjoint C.carrier S)
    (hatt : ∀ i ∈ C.carrier, att i = .competitive) :
    IsCompetitiveForcingDynamics r (finsetDiagBlock A C.finset)
      (finsetCompetitiveForcing A C.finset Z) ℱ P (finsetState Z C.finset)
      (finsetState Y C.finset) := by
  rw [isCompetitiveForcingDynamics_iff]
  refine ⟨isReinforcedBase_finsetState_stubborn hdyn hdisj, fun n i ↦ ?_,
    finsetCompetitiveForcing_mem_Icc hA C.finset (Z_mem_Icc_of_stubborn hr hdyn), fun n i ↦ ?_⟩
  · simp_rw [finsetCompetitiveForcing_apply]
    by_cases h0 : 1 - ∑ j : C.finset, finsetDiagBlock A C.finset i j = 0
    · simp only [h0, ↓reduceIte]; exact stronglyMeasurable_const
    · simp only [h0, ↓reduceIte]
      simp_rw [div_eq_mul_inv]
      exact StronglyMeasurable.mul_const (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
        (stronglyMeasurable_const.sub (stronglyMeasurable_Z_of_stubborn hdyn n j)).const_mul _) _
  · refine (condExp_finsetState_competitive_stubborn hdyn hdisj hatt n i).trans
      (ae_of_all P fun ω ↦ ?_)
    dsimp only
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i.1) (· ∈ C.finset)
      (fun j ↦ A i.1 j * (1 - Z n ω j))
    have hfilt_in : (Finset.univ.erase i.1).filter (· ∈ C.finset) =
        (Finset.univ.filter (· ∈ C.finset)).erase i.1 := by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]; tauto
    have hfilt_out : (Finset.univ.erase i.1).filter (· ∉ C.finset) =
        Finset.univ.filter (· ∉ C.finset) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
        and_iff_right_iff_imp]
      have hi_mem : i.1 ∈ C.finset := i.2
      intro hj
      exact ⟨fun heq ↦ hj (heq ▸ hi_mem), trivial⟩
    have hin : (∑ j ∈ (Finset.univ.filter (· ∈ C.finset)).erase i.1, A i.1 j * (1 - Z n ω j)) =
        ∑ j ∈ Finset.univ.erase i, finsetDiagBlock A C.finset i j * (1 - Z n ω j.1) := by
      simp only [finsetDiagBlock_apply]
      exact (erase_coe_finset_eq_filter_erase C.finset i (fun j ↦ A i.1 j * (1 - Z n ω j))).symm
    have hfor := one_sub_finsetDiagBlock_mul_finsetCompetitiveForcing hA C.finset Z n ω i
    have hnot : Finset.univ.filter (fun j : V ↦ j ∉ C.finset) =
        Finset.univ.filter (fun j : V ↦ ¬ j ∈ C.finset) := rfl
    rw [← hsplit, hfilt_in, hfilt_out, hin, ← hnot, ← hfor]
    simp only [finsetDiagBlock_apply, finsetState_apply]
    ring

private lemma isCooperativeForcingDynamics_finsetState_stubborn [Fintype V] [DecidableEq V]
    {P : Measure Ω} {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ} (hA : IsStochasticMatrix A)
    {att : V → Attitude} {S : Set V} {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hdyn : IsMixedWithStubbornDynamics r A att S ℱ P Z Y)
    (C : (interactionDigraph A).SCC) (hdisj : Disjoint C.carrier S)
    (hatt : ∀ i ∈ C.carrier, att i = .cooperative) :
    IsCooperativeForcingDynamics r (finsetDiagBlock A C.finset)
      (finsetCooperativeForcing A C.finset Z) ℱ P (finsetState Z C.finset)
      (finsetState Y C.finset) := by
  rw [isCooperativeForcingDynamics_iff]
  refine ⟨isReinforcedBase_finsetState_stubborn hdyn hdisj, fun n i ↦ ?_,
    finsetCooperativeForcing_mem_Icc hA C.finset (Z_mem_Icc_of_stubborn hr hdyn), fun n i ↦ ?_⟩
  · simp_rw [finsetCooperativeForcing_apply]
    by_cases h0 : 1 - ∑ j : C.finset, finsetDiagBlock A C.finset i j = 0
    · simp only [h0, ↓reduceIte]; exact stronglyMeasurable_const
    · simp only [h0, ↓reduceIte]
      simp_rw [div_eq_mul_inv]
      exact StronglyMeasurable.mul_const (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
        (stronglyMeasurable_Z_of_stubborn hdyn n j).const_mul _) _
  · refine (condExp_finsetState_cooperative_stubborn hdyn hdisj hatt n i).trans
      (ae_of_all P fun ω ↦ ?_)
    dsimp only
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (· ∈ C.finset)
      (fun j ↦ A i.1 j * Z n ω j)
    have hin : (∑ j ∈ Finset.univ.filter (· ∈ C.finset), A i.1 j * Z n ω j) =
        ∑ j : C.finset, finsetDiagBlock A C.finset i j * Z n ω j.1 := by
      rw [show Finset.univ.filter (· ∈ C.finset) = C.finset by ext j; simp]
      simp only [finsetDiagBlock_apply]
      exact (Finset.sum_coe_sort C.finset (fun j ↦ A i.1 j * Z n ω j)).symm
    have hfor := one_sub_finsetDiagBlock_mul_finsetCooperativeForcing hA C.finset Z n ω i
    have hnot : Finset.univ.filter (fun j : V ↦ j ∉ C.finset) =
        Finset.univ.filter (fun j : V ↦ ¬ j ∈ C.finset) := rfl
    rw [← hsplit, hin, ← hnot, ← hfor]
    simp only [finsetState_apply]

private lemma disjoint_stubborn_of_level_succ {A : Matrix V V ℝ} {S : Set V}
    (hstub_out : ∀ i ∈ S, ∀ j ≠ i, A i j = 0) {m : ℕ} {C : (interactionDigraph A).SCC}
    (hC : C ∈ sccAtLevel (interactionDigraph A) (m + 1)) : Disjoint C.carrier S := by
  refine class_disjoint_stubborn_of_not_subset hstub_out fun hsub ↦ ?_
  obtain ⟨i, hi⟩ := C.carrier_nonempty
  have hl0 := (scc_singleton_level_zero_of_stubborn hstub_out (hsub hi)).2
  have hC_eq : C = (interactionDigraph A).toSCC i := (Digraph.SCC.mem_carrier.mp hi).symm
  rw [← hC_eq] at hl0
  exact Set.disjoint_left.mp (disjoint_sccAtLevel_of_lt (Nat.succ_pos m)) hl0 hC

private lemma exists_clamped_inv_mulVec_limit_stubborn [DecidableEq V] {P : Measure Ω}
    (S : Finset V) (K : Matrix S S ℝ) {cLim : Ω → S → ℝ}
    (hc_meas : ∀ j : S, StronglyMeasurable[mΩ] (fun ω ↦ cLim ω j)) {Z : ℕ → Ω → V → ℝ}
    (hZ_Icc : ∀ n ω (i : S), Z n ω i.1 ∈ Set.Icc (0 : ℝ) 1)
    (htend : ∀ᵐ ω ∂P, ∀ i : S,
      Tendsto (fun n ↦ Z n ω i.1) atTop (𝓝 ((-(K⁻¹ *ᵥ cLim ω)) i))) :
    ∃ zS : Ω → S → ℝ,
      (∀ i : S, StronglyMeasurable[mΩ] (fun ω ↦ zS ω i)) ∧
      (∀ ω (i : S), zS ω i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂P, ∀ i : S, Tendsto (fun n ↦ Z n ω i.1) atTop (𝓝 (zS ω i))) := by
  let raw : Ω → S → ℝ := fun ω ↦ -(K⁻¹ *ᵥ cLim ω)
  let clamp : Ω → S → ℝ := fun ω i ↦ max 0 (min 1 (raw ω i))
  have hraw_meas : ∀ i : S, StronglyMeasurable[mΩ] (fun ω ↦ raw ω i) := fun i ↦ by
    have hexp : (fun ω ↦ raw ω i) = fun ω ↦ ∑ j : S, (-K⁻¹ i j) * cLim ω j := by
      ext ω
      simp only [raw, Pi.neg_apply, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib, neg_mul]
    rw [hexp]
    exact Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ (hc_meas j).const_mul _
  refine ⟨clamp, fun i ↦ stronglyMeasurable_const.sup (stronglyMeasurable_const.inf (hraw_meas i)),
    fun ω i ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩, ?_⟩
  filter_upwards [htend] with ω hω i
  have hmem : raw ω i ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto (hω i) (Filter.Eventually.of_forall fun n ↦ hZ_Icc n ω i)
  have heq : clamp ω i = raw ω i := by
    dsimp only [clamp]; rw [min_eq_right hmem.2, max_eq_right hmem.1]
  exact heq.symm ▸ hω i

private lemma exists_class_limit_level_zero_stubborn [Fintype V] [DecidableEq V] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ}
    (hA : IsStochasticMatrix A) {att : V → Attitude} {S : Set V}
    (hclass_att : ∀ C : (interactionDigraph A).SCC, Disjoint C.carrier S →
      (∀ i ∈ C.carrier, att i = .competitive) ∨ (∀ i ∈ C.carrier, att i = .cooperative))
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hdyn : IsMixedWithStubbornDynamics r A att S ℱ P Z Y)
    (C : (interactionDigraph A).SCC) (hC : C ∈ sccAtLevel (interactionDigraph A) 0) :
    ∃ zC : Ω → C.finset → ℝ,
      (∀ i : C.finset, StronglyMeasurable[mΩ] (fun ω ↦ zC ω i)) ∧
      (∀ ω (i : C.finset), zC ω i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂P, ∀ i : C.finset, Tendsto (fun n ↦ Z n ω i.1) atTop (𝓝 (zC ω i))) := by
  classical
  have hstub_out : ∀ i ∈ S, ∀ j ≠ i, A i j = 0 := fun i hi ↦ (hdyn.1 i hi).2
  by_cases hsub : C.carrier ⊆ S
  · refine ⟨fun ω i ↦ Z 0 ω i.1,
      fun i ↦ (hdyn.1 i.1 (hsub (Digraph.SCC.mem_carrier.mpr
        (Digraph.SCC.mem_finset.mp i.2)))).1.1.mono (ℱ.le 0),
      fun ω i ↦ (hdyn.1 i.1 (hsub (Digraph.SCC.mem_carrier.mpr
        (Digraph.SCC.mem_finset.mp i.2)))).1.2.1 ω,
      ae_of_all P fun ω i ↦ ?_⟩
    have hiS : i.1 ∈ S := hsub (Digraph.SCC.mem_carrier.mpr (Digraph.SCC.mem_finset.mp i.2))
    have hconst : (fun n ↦ Z n ω i.1) = fun _ ↦ Z 0 ω i.1 :=
      funext fun n ↦ (hdyn.1 i.1 hiS).1.2.2 n ω
    rw [hconst]; exact tendsto_const_nhds
  · have hdisj := class_disjoint_stubborn_of_not_subset hstub_out hsub
    have : Nonempty C.finset := C.finset_nonempty.to_subtype
    obtain ⟨hA_C, hirr_C⟩ := isStochasticMatrix_finsetDiagBlock_of_level_zero hA hC
    rcases hclass_att C hdisj with hcomp | hcoop
    · have hdyn_C := isCompetitiveDynamics_finsetState_stubborn_level_zero hdyn hC hdisj hcomp
      obtain ⟨⟨zC, hz_meas, hz_Icc, htend⟩, _, _⟩ :=
        competitive_irreducible_convergence hr hA_C hirr_C hdyn_C
      exact ⟨zC, hz_meas, hz_Icc, by simpa only [finsetState_apply] using htend⟩
    · have hdyn_C := isCooperativeDynamics_finsetState_stubborn_level_zero hdyn hC hdisj hcoop
      obtain ⟨z_scalar, hz_meas, hz_Icc, htend, _⟩ :=
        cooperative_ae_synchronization hr hA_C hirr_C hdyn_C
      exact ⟨fun ω _ ↦ z_scalar ω, fun _ ↦ hz_meas, fun ω _ ↦ hz_Icc ω,
        by simpa only [finsetState_apply] using htend⟩

private lemma exists_class_limit_level_succ_stubborn [Fintype V] [DecidableEq V] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ}
    (hA : IsStochasticMatrix A) {att : V → Attitude} {S : Set V}
    (hclass_att : ∀ C : (interactionDigraph A).SCC, Disjoint C.carrier S →
      (∀ i ∈ C.carrier, att i = .competitive) ∨ (∀ i ∈ C.carrier, att i = .cooperative))
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hdyn : IsMixedWithStubbornDynamics r A att S ℱ P Z Y) {m : ℕ} (zM : Ω → V → ℝ)
    (hzM_meas : ∀ j : V, StronglyMeasurable[mΩ] (fun ω ↦ zM ω j))
    (hzM_tend : ∀ᵐ ω ∂P, ∀ j : V,
      sccLevel (interactionDigraph A) ((interactionDigraph A).toSCC j) ≤ m →
      Tendsto (fun n ↦ Z n ω j) atTop (𝓝 (zM ω j)))
    (C : (interactionDigraph A).SCC) (hC : C ∈ sccAtLevel (interactionDigraph A) (m + 1)) :
    ∃ zC : Ω → C.finset → ℝ,
      (∀ i : C.finset, StronglyMeasurable[mΩ] (fun ω ↦ zC ω i)) ∧
      (∀ ω (i : C.finset), zC ω i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂P, ∀ i : C.finset, Tendsto (fun n ↦ Z n ω i.1) atTop (𝓝 (zC ω i))) := by
  classical
  let D := interactionDigraph A
  have hstub_out : ∀ i ∈ S, ∀ j ≠ i, A i j = 0 := fun i hi ↦ (hdyn.1 i hi).2
  have hdisj := disjoint_stubborn_of_level_succ hstub_out hC
  obtain ⟨hsub, _, _, hreach⟩ := isRowSubstochastic_and_taussky_finsetDiagBlock_of_level_succ hA hC
  have hlow_ae : ∀ᵐ ω ∂P, ∀ j : V,
      sccLevel D (D.toSCC j) < sccLevel D C → Tendsto (fun n ↦ Z n ω j) atTop (𝓝 (zM ω j)) := by
    filter_upwards [hzM_tend] with ω hω j hj
    rw [sccLevel_eq_iff.mpr hC] at hj
    exact hω j (Nat.lt_succ_iff.mp hj)
  have hZ_Icc : ∀ n ω (i : C.finset), Z n ω i.1 ∈ Set.Icc (0 : ℝ) 1 :=
    fun n ω i ↦ Z_mem_Icc_of_stubborn hr hdyn n ω i.1
  rcases hclass_att C hdisj with hcomp | hcoop
  · have hdyn_C := isCompetitiveForcingDynamics_finsetState_stubborn hr hA hdyn C hdisj hcomp
    let qLim : Ω → C.finset → ℝ := fun ω i ↦
      finsetCompetitiveForcing A C.finset (fun _ _ ↦ zM ω) 0 ω i
    have hq_ae : ∀ᵐ ω ∂P, ∀ i : C.finset,
        Tendsto (fun n ↦ finsetCompetitiveForcing A C.finset Z n ω i) atTop (𝓝 (qLim ω i)) :=
      hlow_ae.mono fun ω hω i ↦ tendsto_finsetCompetitiveForcing_of_lower_tendsto C hω i
    have hfor := competitiveForcing_isUnit_and_ae_tendsto hr hsub hreach hdyn_C hq_ae
    have htend_for := hfor.2.2
    simp_rw [finsetState_apply] at htend_for
    have hq_meas : ∀ j : C.finset, StronglyMeasurable[mΩ] (fun ω ↦ qLim ω j) := fun j ↦ by
      dsimp only [qLim]; simp_rw [finsetCompetitiveForcing_apply]
      by_cases h0 : 1 - ∑ k : C.finset, finsetDiagBlock A C.finset j k = 0
      · simp only [h0, ↓reduceIte]; exact stronglyMeasurable_const
      · simp only [h0, ↓reduceIte]; simp_rw [div_eq_mul_inv]
        exact StronglyMeasurable.mul_const (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
          (stronglyMeasurable_const.sub (hzM_meas k)).const_mul _) _
    have hc_meas : ∀ j : C.finset, StronglyMeasurable[mΩ]
        (fun ω ↦ competitiveForcingC (finsetDiagBlock A C.finset) (qLim ω) j) := fun j ↦ by
      simp_rw [competitiveForcingC_apply]; exact ((hq_meas j).const_mul _).const_add _
    exact exists_clamped_inv_mulVec_limit_stubborn C.finset
      (competitiveK (finsetDiagBlock A C.finset)) hc_meas hZ_Icc htend_for
  · have hdyn_C := isCooperativeForcingDynamics_finsetState_stubborn hr hA hdyn C hdisj hcoop
    let qLim : Ω → C.finset → ℝ := fun ω i ↦
      finsetCooperativeForcing A C.finset (fun _ _ ↦ zM ω) 0 ω i
    have hq_ae : ∀ᵐ ω ∂P, ∀ i : C.finset,
        Tendsto (fun n ↦ finsetCooperativeForcing A C.finset Z n ω i) atTop (𝓝 (qLim ω i)) :=
      hlow_ae.mono fun ω hω i ↦ tendsto_finsetCooperativeForcing_of_lower_tendsto C hω i
    have hfor := cooperativeForcing_isUnit_and_ae_tendsto hr hsub hreach hdyn_C hq_ae
    have htend_for := hfor.2.2
    simp_rw [finsetState_apply] at htend_for
    have hq_meas : ∀ j : C.finset, StronglyMeasurable[mΩ] (fun ω ↦ qLim ω j) := fun j ↦ by
      dsimp only [qLim]; simp_rw [finsetCooperativeForcing_apply]
      by_cases h0 : 1 - ∑ k : C.finset, finsetDiagBlock A C.finset j k = 0
      · simp only [h0, ↓reduceIte]; exact stronglyMeasurable_const
      · simp only [h0, ↓reduceIte]; simp_rw [div_eq_mul_inv]
        exact StronglyMeasurable.mul_const (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
          (hzM_meas k).const_mul _) _
    have hc_meas : ∀ j : C.finset, StronglyMeasurable[mΩ]
        (fun ω ↦ cooperativeForcingC (finsetDiagBlock A C.finset) (qLim ω) j) := fun j ↦ by
      simp_rw [cooperativeForcingC_apply]; exact (hq_meas j).const_mul _
    exact exists_clamped_inv_mulVec_limit_stubborn C.finset
      (cooperativeK (finsetDiagBlock A C.finset)) hc_meas hZ_Icc htend_for

private lemma exists_level_le_limit_stubborn [Fintype V] [DecidableEq V] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ}
    (hA : IsStochasticMatrix A) {att : V → Attitude} {S : Set V}
    (hclass_att : ∀ C : (interactionDigraph A).SCC, Disjoint C.carrier S →
      (∀ i ∈ C.carrier, att i = .competitive) ∨ (∀ i ∈ C.carrier, att i = .cooperative))
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hdyn : IsMixedWithStubbornDynamics r A att S ℱ P Z Y) (M : ℕ) :
    ∃ zM : Ω → V → ℝ,
      (∀ j : V, StronglyMeasurable[mΩ] (fun ω ↦ zM ω j)) ∧
      (∀ ω j, zM ω j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ᵐ ω ∂P, ∀ j : V,
        sccLevel (interactionDigraph A) ((interactionDigraph A).toSCC j) ≤ M →
        Tendsto (fun n ↦ Z n ω j) atTop (𝓝 (zM ω j)) := by
  classical
  let D := interactionDigraph A
  induction M with
  | zero =>
    let hex : ∀ C : D.SCC, ∃ zC : Ω → C.finset → ℝ,
        (∀ i : C.finset, StronglyMeasurable[mΩ] (fun ω ↦ zC ω i)) ∧
        (∀ ω (i : C.finset), zC ω i ∈ Set.Icc (0 : ℝ) 1) ∧
        (C ∈ sccAtLevel D 0 →
          ∀ᵐ ω ∂P, ∀ i : C.finset, Tendsto (fun n ↦ Z n ω i.1) atTop (𝓝 (zC ω i))) :=
      fun C ↦ by
        by_cases hC : C ∈ sccAtLevel D 0
        · obtain ⟨zC, hm, hI, ht⟩ :=
            exists_class_limit_level_zero_stubborn hr hA hclass_att hdyn C hC
          exact ⟨zC, hm, hI, fun _ ↦ ht⟩
        · exact ⟨fun _ _ ↦ 0, fun _ ↦ stronglyMeasurable_const, fun _ _ ↦ by norm_num,
            fun h ↦ absurd h hC⟩
    choose zC hz_meas hz_Icc hz_tend using hex
    let z0 : Ω → V → ℝ := fun ω j ↦ zC (D.toSCC j) ω ⟨j, Digraph.SCC.mem_finset.mpr rfl⟩
    have hae_all : ∀ᵐ ω ∂P, ∀ C ∈ sccAtLevelFinset D 0,
        ∀ i : C.finset, Tendsto (fun n ↦ Z n ω i.1) atTop (𝓝 (zC C ω i)) := by
      have : Finite D.SCC := Finite.of_surjective D.toSCC D.toSCC_surjective
      let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
      refine ae_all_iff.mpr fun C ↦ ?_
      by_cases hC : C ∈ sccAtLevel D 0
      · exact (hz_tend C hC).mono fun ω hω _ ↦ hω
      · exact ae_of_all P fun _ hmem ↦ absurd (mem_sccAtLevelFinset.mp hmem) hC
    refine ⟨z0, fun j ↦ hz_meas (D.toSCC j) ⟨j, Digraph.SCC.mem_finset.mpr rfl⟩,
      fun ω j ↦ hz_Icc (D.toSCC j) ω ⟨j, Digraph.SCC.mem_finset.mpr rfl⟩, ?_⟩
    filter_upwards [hae_all] with ω hω j hj
    have hj0 : D.toSCC j ∈ sccAtLevel D 0 := sccLevel_eq_iff.mp (Nat.le_zero.mp hj)
    exact hω (D.toSCC j) (mem_sccAtLevelFinset.mpr hj0) ⟨j, Digraph.SCC.mem_finset.mpr rfl⟩
  | succ m ih =>
    obtain ⟨zM, hzM_meas, hzM_Icc, hzM_tend⟩ := ih
    let hex : ∀ C : D.SCC, ∃ zC : Ω → C.finset → ℝ,
        (∀ i : C.finset, StronglyMeasurable[mΩ] (fun ω ↦ zC ω i)) ∧
        (∀ ω (i : C.finset), zC ω i ∈ Set.Icc (0 : ℝ) 1) ∧
        (C ∈ sccAtLevel D (m + 1) →
          ∀ᵐ ω ∂P, ∀ i : C.finset, Tendsto (fun n ↦ Z n ω i.1) atTop (𝓝 (zC ω i))) :=
      fun C ↦ by
        by_cases hC : C ∈ sccAtLevel D (m + 1)
        · obtain ⟨zC, hm, hI, ht⟩ := exists_class_limit_level_succ_stubborn hr hA hclass_att hdyn
            zM hzM_meas hzM_tend C hC
          exact ⟨zC, hm, hI, fun _ ↦ ht⟩
        · exact ⟨fun _ _ ↦ 0, fun _ ↦ stronglyMeasurable_const, fun _ _ ↦ by norm_num,
            fun h ↦ absurd h hC⟩
    choose zC hz_meas hz_Icc hz_tend using hex
    let zNext : Ω → V → ℝ := fun ω j ↦
      if sccLevel D (D.toSCC j) = m + 1
        then zC (D.toSCC j) ω ⟨j, Digraph.SCC.mem_finset.mpr rfl⟩
        else zM ω j
    have hae_succ : ∀ᵐ ω ∂P, ∀ C ∈ sccAtLevelFinset D (m + 1),
        ∀ i : C.finset, Tendsto (fun n ↦ Z n ω i.1) atTop (𝓝 (zC C ω i)) := by
      have : Finite D.SCC := Finite.of_surjective D.toSCC D.toSCC_surjective
      let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
      refine ae_all_iff.mpr fun C ↦ ?_
      by_cases hC : C ∈ sccAtLevel D (m + 1)
      · exact (hz_tend C hC).mono fun ω hω _ ↦ hω
      · exact ae_of_all P fun _ hmem ↦ absurd (mem_sccAtLevelFinset.mp hmem) hC
    refine ⟨zNext, fun j ↦ ?_, fun ω j ↦ ?_, ?_⟩
    · dsimp only [zNext]; split_ifs
      · exact hz_meas (D.toSCC j) ⟨j, Digraph.SCC.mem_finset.mpr rfl⟩
      · exact hzM_meas j
    · dsimp only [zNext]; split_ifs
      · exact hz_Icc (D.toSCC j) ω ⟨j, Digraph.SCC.mem_finset.mpr rfl⟩
      · exact hzM_Icc ω j
    · filter_upwards [hzM_tend, hae_succ] with ω hprev hsucc j hj
      dsimp only [zNext]
      change sccLevel D (D.toSCC j) ≤ m + 1 at hj
      rcases Nat.of_le_succ hj with hle | heq
      · have hne : sccLevel D (D.toSCC j) ≠ m + 1 := by omega
        simp only [hne, ↓reduceIte]; exact hprev j hle
      · simp only [heq, ↓reduceIte]
        exact hsucc (D.toSCC j) (mem_sccAtLevelFinset.mpr (sccLevel_eq_iff.mp heq))
          ⟨j, Digraph.SCC.mem_finset.mpr rfl⟩

private lemma ae_eq_sync_of_tendsto [Fintype V] {P : Measure Ω} {A : Matrix V V ℝ}
    {C : (interactionDigraph A).SCC} {Z : ℕ → Ω → V → ℝ} {Z_inf : Ω → V → ℝ} {Z_C : Ω → ℝ}
    (htend : ∀ᵐ ω ∂P, ∀ i : V, Tendsto (fun n ↦ Z n ω i) atTop (𝓝 (Z_inf ω i)))
    (htend_C : ∀ᵐ ω ∂P, ∀ i : C.finset,
      Tendsto (fun n ↦ finsetState Z C.finset n ω i) atTop (𝓝 (Z_C ω))) :
    ∀ᵐ ω ∂P, ∀ i ∈ C.carrier, Z_inf ω i = Z_C ω := by
  filter_upwards [htend, htend_C] with ω hω1 hω2 i hi
  have h2 := hω2 ⟨i, Digraph.SCC.mem_finset.mpr (Digraph.SCC.mem_carrier.mp hi)⟩
  simp only [finsetState_apply] at h2
  exact tendsto_nhds_unique (hω1 i) h2

private lemma ae_eq_bipartite_of_tendsto [Fintype V] {P : Measure Ω} {A : Matrix V V ℝ}
    {C : (interactionDigraph A).SCC} {I J : Set C.finset} {Z : ℕ → Ω → V → ℝ}
    {Z_inf : Ω → V → ℝ} {Z_C : Ω → ℝ}
    (htend : ∀ᵐ ω ∂P, ∀ i : V, Tendsto (fun n ↦ Z n ω i) atTop (𝓝 (Z_inf ω i)))
    (htend_C : ∀ᵐ ω ∂P,
      (∀ i ∈ I, Tendsto (fun n ↦ finsetState Z C.finset n ω i) atTop (𝓝 (Z_C ω))) ∧
      (∀ i ∈ J, Tendsto (fun n ↦ finsetState Z C.finset n ω i) atTop (𝓝 (1 - Z_C ω)))) :
    ∀ᵐ ω ∂P,
      (∀ i : C.finset, i ∈ I → Z_inf ω i.1 = Z_C ω) ∧
      (∀ i : C.finset, i ∈ J → Z_inf ω i.1 = 1 - Z_C ω) := by
  filter_upwards [htend, htend_C] with ω hω1 hω2
  refine ⟨fun i hiI ↦ ?_, fun i hiJ ↦ ?_⟩
  · have h2 := hω2.1 i hiI; simp only [finsetState_apply] at h2
    exact tendsto_nhds_unique (hω1 i.1) h2
  · have h2 := hω2.2 i hiJ; simp only [finsetState_apply] at h2
    exact tendsto_nhds_unique (hω1 i.1) h2

end StubbornHelpers

/-! ### 3. Main Stubborn-Agents Convergence Theorem (Remark at Section 3.2 End) -/

section StubbornMainTheorem

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω}

/-- **Stubborn-agents extension (Remark at Section 3.2 end)**: when a set `S : Set V` of closed
stubborn agents is included at level `0` (with arbitrary possibly random initial states `Z 0 ω i`
preserved identically in time), `Z n` converges almost surely coordinatewise to `Z_inf`, with:
1. Every stubborn agent `i ∈ S` satisfies `Z_inf ω i = Z 0 ω i` almost surely.
2. Every non-stubborn level-`0` cooperative class `C` (`Disjoint C.carrier S`) synchronizes to a
   common `[0, 1]`-valued random variable `Z_C` (non-degenerate under restricted
   `IsCondUncorrelated` and non-polar `Z 0` on `C`).
3. Every non-stubborn level-`0` competitive class `C` either anti-synchronizes to `(Z_C, 1 - Z_C)`
   on any bipartition `(I, J)` of `interactionGraph (finsetDiagBlock A C.finset)` (non-degenerate
   under restricted `IsCondUncorrelated` and non-polar `Z 0` on `C`) or converges a.s. to `1 / 2`
   when `interactionGraph (finsetDiagBlock A C.finset)` is not bipartite.
4. Every higher-level class `C` of level `m + 1` is disjoint from `S`, has invertible
   `competitiveK (finsetDiagBlock A C.finset)` and `cooperativeK (finsetDiagBlock A C.finset)`, and
   satisfies the repaired `- I` recursive forcing equilibrium equation in terms of lower-level
   limits. -/
theorem reducible_mixed_with_stubborn_ae_convergence [Fintype V] [DecidableEq V] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℕ → ℝ} (hr : IsStepSize r) {A : Matrix V V ℝ}
    (hA : IsStochasticMatrix A) (att : V → Attitude) (S : Set V)
    (hclass_att : ∀ C : (interactionDigraph A).SCC, Disjoint C.carrier S →
      (∀ i ∈ C.carrier, att i = .competitive) ∨ (∀ i ∈ C.carrier, att i = .cooperative))
    {ℱ : Filtration ℕ mΩ} {Z Y : ℕ → Ω → V → ℝ}
    (hdyn : IsMixedWithStubbornDynamics r A att S ℱ P Z Y) :
    ∃ Z_inf : Ω → V → ℝ,
      (∀ i : V, StronglyMeasurable[mΩ] (fun ω ↦ Z_inf ω i)) ∧
      (∀ ω i, Z_inf ω i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂P, ∀ i : V, Tendsto (fun n ↦ Z n ω i) atTop (𝓝 (Z_inf ω i))) ∧
      (∀ i ∈ S, ∀ᵐ ω ∂P, Z_inf ω i = Z 0 ω i) ∧
      (∀ C : (interactionDigraph A).SCC, Disjoint C.carrier S →
        C ∈ sccAtLevel (interactionDigraph A) 0 →
        (∀ i ∈ C.carrier, att i = .cooperative) →
        ∃ Z_C : Ω → ℝ, StronglyMeasurable[mΩ] Z_C ∧ (∀ ω, Z_C ω ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ᵐ ω ∂P, ∀ i ∈ C.carrier, Z_inf ω i = Z_C ω) ∧
          (IsCondUncorrelated (finsetState Y C.finset) ℱ P →
            ¬ (∀ᵐ ω ∂P, ∀ i ∈ C.carrier, Z 0 ω i = 0) →
            ¬ (∀ᵐ ω ∂P, ∀ i ∈ C.carrier, Z 0 ω i = 1) →
            ∀ x ∈ Set.Icc (0 : ℝ) 1, P {ω | Z_C ω = x} < 1)) ∧
      (∀ C : (interactionDigraph A).SCC, Disjoint C.carrier S →
        C ∈ sccAtLevel (interactionDigraph A) 0 →
        (∀ i ∈ C.carrier, att i = .competitive) →
        (¬ (interactionGraph (finsetDiagBlock A C.finset)).IsBipartite →
          ∀ᵐ ω ∂P, ∀ i ∈ C.carrier, Z_inf ω i = (1 / 2 : ℝ)) ∧
        ∀ I J : Set C.finset, Disjoint I J → I ∪ J = Set.univ →
          (interactionGraph (finsetDiagBlock A C.finset)).IsBipartiteWith I J →
          ∃ Z_C : Ω → ℝ, StronglyMeasurable[mΩ] Z_C ∧ (∀ ω, Z_C ω ∈ Set.Icc (0 : ℝ) 1) ∧
            (∀ᵐ ω ∂P,
              (∀ i : C.finset, i ∈ I → Z_inf ω i.1 = Z_C ω) ∧
              (∀ i : C.finset, i ∈ J → Z_inf ω i.1 = 1 - Z_C ω)) ∧
            (IsCondUncorrelated (finsetState Y C.finset) ℱ P →
              ¬ (∀ᵐ ω ∂P,
                (∀ i : C.finset, i ∈ I → Z 0 ω i.1 = 0) ∧
                (∀ i : C.finset, i ∈ J → Z 0 ω i.1 = 1)) →
              ¬ (∀ᵐ ω ∂P,
                (∀ i : C.finset, i ∈ I → Z 0 ω i.1 = 1) ∧
                (∀ i : C.finset, i ∈ J → Z 0 ω i.1 = 0)) →
              ∀ x ∈ Set.Icc (0 : ℝ) 1, P {ω | Z_C ω = x} < 1)) ∧
      (∀ m : ℕ, ∀ C ∈ sccAtLevel (interactionDigraph A) (m + 1),
        Disjoint C.carrier S ∧
        IsUnit (competitiveK (finsetDiagBlock A C.finset)) ∧
        IsUnit (cooperativeK (finsetDiagBlock A C.finset)) ∧
        ((∀ i ∈ C.carrier, att i = .competitive) →
          ∀ᵐ ω ∂P, (fun i : C.finset ↦ Z_inf ω i.1) =
            -((competitiveK (finsetDiagBlock A C.finset))⁻¹ *ᵥ
              ((fun i : C.finset ↦ 1 - A i.1 i.1) -
                ∑ t ∈ Finset.range (m + 1),
                  ∑ C' ∈ sccAtLevelFinset (interactionDigraph A) t,
                    finsetInfluenceBlock A C.finset C'.finset *ᵥ
                      (fun j : C'.finset ↦ Z_inf ω j.1)))) ∧
        ((∀ i ∈ C.carrier, att i = .cooperative) →
          ∀ᵐ ω ∂P, (fun i : C.finset ↦ Z_inf ω i.1) =
            -((cooperativeK (finsetDiagBlock A C.finset))⁻¹ *ᵥ
              (∑ t ∈ Finset.range (m + 1),
                ∑ C' ∈ sccAtLevelFinset (interactionDigraph A) t,
                  finsetInfluenceBlock A C.finset C'.finset *ᵥ
                    (fun j : C'.finset ↦ Z_inf ω j.1))))) := by
  classical
  let D := interactionDigraph A
  have hstub_out : ∀ i ∈ S, ∀ j ≠ i, A i j = 0 := fun i hi ↦ (hdyn.1 i hi).2
  obtain ⟨Z_inf, hZ_meas, hZ_Icc, hZ_le⟩ :=
    exists_level_le_limit_stubborn hr hA hclass_att hdyn (Fintype.card V)
  have htend : ∀ᵐ ω ∂P, ∀ i : V, Tendsto (fun n ↦ Z n ω i) atTop (𝓝 (Z_inf ω i)) :=
    hZ_le.mono fun ω hω i ↦ hω i (sccLevel_lt_card D (D.toSCC i)).le
  refine ⟨Z_inf, hZ_meas, hZ_Icc, htend, fun i hiS ↦ ?_, fun C hdisj hC hcoop ↦ ?_,
    fun C hdisj hC hcomp ↦ ?_, fun m C hC ↦ ?_⟩
  · refine htend.mono fun ω hω ↦ ?_
    have hconst : (fun n ↦ Z n ω i) = fun _ ↦ Z 0 ω i := funext fun n ↦ (hdyn.1 i hiS).1.2.2 n ω
    exact tendsto_nhds_unique (hω i) (hconst ▸ tendsto_const_nhds)
  · have : Nonempty C.finset := C.finset_nonempty.to_subtype
    obtain ⟨hA_C, hirr_C⟩ := isStochasticMatrix_finsetDiagBlock_of_level_zero hA hC
    have hdyn_C := isCooperativeDynamics_finsetState_stubborn_level_zero hdyn hC hdisj hcoop
    by_cases hhyp : IsCondUncorrelated (finsetState Y C.finset) ℱ P ∧
        ¬ (∀ᵐ ω ∂P, ∀ i ∈ C.carrier, Z 0 ω i = 0) ∧
        ¬ (∀ᵐ ω ∂P, ∀ i ∈ C.carrier, Z 0 ω i = 1)
    · have hnot0 : ¬ (∀ᵐ ω ∂P, ∀ i : C.finset, finsetState Z C.finset 0 ω i = 0) := by
        simp only [finsetState_apply]
        exact fun h ↦ hhyp.2.1 (h.mono fun ω hω i hi ↦
          hω ⟨i, Digraph.SCC.mem_finset.mpr (Digraph.SCC.mem_carrier.mp hi)⟩)
      have hnot1 : ¬ (∀ᵐ ω ∂P, ∀ i : C.finset, finsetState Z C.finset 0 ω i = 1) := by
        simp only [finsetState_apply]
        exact fun h ↦ hhyp.2.2 (h.mono fun ω hω i hi ↦
          hω ⟨i, Digraph.SCC.mem_finset.mpr (Digraph.SCC.mem_carrier.mp hi)⟩)
      obtain ⟨Z_C, hZC_meas, hZC_Icc, htend_C, hndeg⟩ :=
        cooperative_convergence_and_nondegenerate hr hA_C hirr_C hdyn_C hhyp.1 hnot0 hnot1
      exact ⟨Z_C, hZC_meas, hZC_Icc, ae_eq_sync_of_tendsto htend htend_C, fun _ _ _ ↦ hndeg⟩
    · obtain ⟨Z_C, hZC_meas, hZC_Icc, htend_C, _⟩ :=
        cooperative_ae_synchronization hr hA_C hirr_C hdyn_C
      exact ⟨Z_C, hZC_meas, hZC_Icc, ae_eq_sync_of_tendsto htend htend_C,
        fun h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ hhyp⟩
  · have : Nonempty C.finset := C.finset_nonempty.to_subtype
    obtain ⟨hA_C, hirr_C⟩ := isStochasticMatrix_finsetDiagBlock_of_level_zero hA hC
    have hdyn_C := isCompetitiveDynamics_finsetState_stubborn_level_zero hdyn hC hdisj hcomp
    refine ⟨fun hnbip ↦ ?_, fun I J hdisjIJ huniv hbip ↦ ?_⟩
    · have htend_half :=
        competitive_ae_tendsto_half_of_not_isBipartite hr hA_C hirr_C hnbip hdyn_C
      filter_upwards [htend, htend_half] with ω hω1 hω2 i hi
      have h2 := hω2 ⟨i, Digraph.SCC.mem_finset.mpr (Digraph.SCC.mem_carrier.mp hi)⟩
      simp only [finsetState_apply] at h2
      exact tendsto_nhds_unique (hω1 i) h2
    · by_cases hhyp : IsCondUncorrelated (finsetState Y C.finset) ℱ P ∧
          ¬ (∀ᵐ ω ∂P,
            (∀ i : C.finset, i ∈ I → Z 0 ω i.1 = 0) ∧
            (∀ i : C.finset, i ∈ J → Z 0 ω i.1 = 1)) ∧
          ¬ (∀ᵐ ω ∂P,
            (∀ i : C.finset, i ∈ I → Z 0 ω i.1 = 1) ∧
            (∀ i : C.finset, i ∈ J → Z 0 ω i.1 = 0))
      · have hnot0_fs : ¬ (∀ᵐ ω ∂P,
            (∀ i ∈ I, finsetState Z C.finset 0 ω i = 0) ∧
            (∀ i ∈ J, finsetState Z C.finset 0 ω i = 1)) := by
          simp only [finsetState_apply]; exact hhyp.2.1
        have hnot1_fs : ¬ (∀ᵐ ω ∂P,
            (∀ i ∈ I, finsetState Z C.finset 0 ω i = 1) ∧
            (∀ i ∈ J, finsetState Z C.finset 0 ω i = 0)) := by
          simp only [finsetState_apply]; exact hhyp.2.2
        obtain ⟨Z_C, hZC_meas, hZC_Icc, htend_C, hndeg⟩ :=
          competitive_bipartite_convergence_and_nondegenerate hr hA_C hirr_C hdisjIJ huniv hbip
            hdyn_C hhyp.1 hnot0_fs hnot1_fs
        exact ⟨Z_C, hZC_meas, hZC_Icc, ae_eq_bipartite_of_tendsto htend htend_C,
          fun _ _ _ ↦ hndeg⟩
      · obtain ⟨Z_C, hZC_meas, hZC_Icc, htend_C⟩ :=
          competitive_bipartite_ae_synchronization hr hA_C hirr_C hdisjIJ huniv hbip hdyn_C
        exact ⟨Z_C, hZC_meas, hZC_Icc, ae_eq_bipartite_of_tendsto htend htend_C,
          fun h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ hhyp⟩
  · have hdisj := disjoint_stubborn_of_level_succ hstub_out hC
    obtain ⟨hsub, _, _, hreach⟩ :=
      isRowSubstochastic_and_taussky_finsetDiagBlock_of_level_succ hA hC
    have hunit_comp : IsUnit (competitiveK (finsetDiagBlock A C.finset)) :=
      isUnit_competitiveK_of_taussky hsub hreach
    have hunit_coop : IsUnit (cooperativeK (finsetDiagBlock A C.finset)) :=
      isUnit_cooperativeK_of_taussky hsub hreach
    refine ⟨hdisj, hunit_comp, hunit_coop, fun hcomp ↦ ?_, fun hcoop ↦ ?_⟩
    · have hdyn_C := isCompetitiveForcingDynamics_finsetState_stubborn hr hA hdyn C hdisj hcomp
      let qLim : Ω → C.finset → ℝ := fun ω i ↦
        finsetCompetitiveForcing A C.finset (fun _ _ ↦ Z_inf ω) 0 ω i
      have hq_ae : ∀ᵐ ω ∂P, ∀ i : C.finset,
          Tendsto (fun n ↦ finsetCompetitiveForcing A C.finset Z n ω i) atTop (𝓝 (qLim ω i)) :=
        htend.mono fun ω hω i ↦
          tendsto_finsetCompetitiveForcing_of_lower_tendsto C (fun j _ ↦ hω j) i
      have hfor := competitiveForcing_isUnit_and_ae_tendsto hr hsub hreach hdyn_C hq_ae
      filter_upwards [htend, hfor.2.2] with ω hω1 hω2
      ext i
      have h2 := hω2 i; simp only [finsetState_apply] at h2
      have huniq : Z_inf ω i.1 =
          (-((competitiveK (finsetDiagBlock A C.finset))⁻¹ *ᵥ
            competitiveForcingC (finsetDiagBlock A C.finset) (qLim ω))) i :=
        tendsto_nhds_unique (hω1 i.1) h2
      have hq_eq : qLim ω = finsetCompetitiveForcing A C.finset (fun _ _ ↦ Z_inf ω) 0 () := by
        ext k; simp only [qLim, finsetCompetitiveForcing_apply]
      have hvec : competitiveForcingC (finsetDiagBlock A C.finset) (qLim ω) =
          (fun i : C.finset ↦ 1 - A i.1 i.1) -
            ∑ t ∈ Finset.range (m + 1),
              ∑ C' ∈ sccAtLevelFinset D t,
                finsetInfluenceBlock A C.finset C'.finset *ᵥ
                  (fun j : C'.finset ↦ Z_inf ω j.1) := by
        rw [hq_eq]; ext j
        simpa [Pi.sub_apply, Finset.sum_apply] using
          competitiveForcingC_finsetCompetitiveForcing_eq hA hC (Z_inf ω) j
      rw [huniq, hvec]
    · have hdyn_C := isCooperativeForcingDynamics_finsetState_stubborn hr hA hdyn C hdisj hcoop
      let qLim : Ω → C.finset → ℝ := fun ω i ↦
        finsetCooperativeForcing A C.finset (fun _ _ ↦ Z_inf ω) 0 ω i
      have hq_ae : ∀ᵐ ω ∂P, ∀ i : C.finset,
          Tendsto (fun n ↦ finsetCooperativeForcing A C.finset Z n ω i) atTop (𝓝 (qLim ω i)) :=
        htend.mono fun ω hω i ↦
          tendsto_finsetCooperativeForcing_of_lower_tendsto C (fun j _ ↦ hω j) i
      have hfor := cooperativeForcing_isUnit_and_ae_tendsto hr hsub hreach hdyn_C hq_ae
      filter_upwards [htend, hfor.2.2] with ω hω1 hω2
      ext i
      have h2 := hω2 i; simp only [finsetState_apply] at h2
      have huniq : Z_inf ω i.1 =
          (-((cooperativeK (finsetDiagBlock A C.finset))⁻¹ *ᵥ
            cooperativeForcingC (finsetDiagBlock A C.finset) (qLim ω))) i :=
        tendsto_nhds_unique (hω1 i.1) h2
      have hq_eq : qLim ω = finsetCooperativeForcing A C.finset (fun _ _ ↦ Z_inf ω) 0 () := by
        ext k; simp only [qLim, finsetCooperativeForcing_apply]
      have hvec : cooperativeForcingC (finsetDiagBlock A C.finset) (qLim ω) =
          ∑ t ∈ Finset.range (m + 1),
            ∑ C' ∈ sccAtLevelFinset D t,
              finsetInfluenceBlock A C.finset C'.finset *ᵥ
                (fun j : C'.finset ↦ Z_inf ω j.1) := by
        rw [hq_eq]; ext j
        simpa [Finset.sum_apply] using
          cooperativeForcingC_finsetCooperativeForcing_eq hA hC (Z_inf ω) j
      rw [huniq, hvec]

end StubbornMainTheorem

/-! ### 4. Intended-Domain Non-Vacuity Witness on `Fin 3` -/

section StubbornNonVacuity

private lemma stubborn_witness_reach_zero {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h01 : A 0 1 = 0) (h02 : A 0 2 = 0) :
    ∀ a : Fin 3, Relation.ReflTransGen (interactionDigraph A).Adj 0 a → a = 0 := by
  intro a ha
  induction ha with
  | refl => rfl
  | @tail b c _ hbc ih =>
    subst ih
    rw [interactionDigraph_adj] at hbc
    fin_cases c <;> simp_all

private lemma stubborn_witness_reach_two {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h02 : A 0 2 = 0) (h12 : A 1 2 = 0) :
    ∀ a : Fin 3, Relation.ReflTransGen (interactionDigraph A).Adj a 2 → a = 2 := by
  intro a ha
  induction ha using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head x y hxy _ ih =>
    subst ih
    rw [interactionDigraph_adj] at hxy
    fin_cases x <;> simp_all

private lemma stubborn_witness_reach_one {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h01 : A 0 1 = 0) (h02 : A 0 2 = 0) (h12 : A 1 2 = 0) :
    ∀ a : Fin 3, Relation.ReflTransGen (interactionDigraph A).Adj 1 a → a = 0 ∨ a = 1 := by
  intro a ha
  induction ha with
  | refl => exact Or.inr rfl
  | @tail b c _ hbc ih =>
    rw [interactionDigraph_adj] at hbc
    rcases ih with rfl | rfl <;> fin_cases c <;> simp_all

/-- **Intended-domain non-vacuity witness for `reducible_mixed_with_stubborn_ae_convergence`**:
on `V = Fin 3` and `Ω = Bool`, the matrix `![![1, 0, 0], ![1, 0, 0], ![1 / 2, 1 / 2, 0]]` with
stubborn set `S = {0}` has level-`0` stubborn agent `0` holding the non-constant random state
`Z 0 true 0 = 1`, `Z 0 false 0 = 0`, level-`1` cooperative agent `1` forced by `0`, and level-`2`
competitive agent `2` forced by `0` and `1`, jointly satisfying every hypothesis of
`reducible_mixed_with_stubborn_ae_convergence`. -/
theorem exists_stubborn_mixed_nonvacuous_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (att : Fin 3 → Attitude) (S : Set (Fin 3))
      (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (r : ℕ → ℝ) (Z Y : ℕ → Bool → Fin 3 → ℝ),
      S = {0} ∧
      IsStepSize r ∧
      IsStochasticMatrix A ∧
      (∀ C : (interactionDigraph A).SCC, Disjoint C.carrier S →
        (∀ i ∈ C.carrier, att i = .competitive) ∨
        (∀ i ∈ C.carrier, att i = .cooperative)) ∧
      (∃ C1 C2 : (interactionDigraph A).SCC,
        C1 ∈ sccAtLevel (interactionDigraph A) 1 ∧
        C2 ∈ sccAtLevel (interactionDigraph A) 2 ∧
        Disjoint C1.carrier S ∧
        Disjoint C2.carrier S ∧
        (∀ i ∈ C1.carrier, att i = .cooperative) ∧
        (∀ i ∈ C2.carrier, att i = .competitive)) ∧
      IsMixedWithStubbornDynamics r A att S ℱ P Z Y ∧
      Z 0 true 0 = 1 ∧ Z 0 false 0 = 0 ∧ Z 0 true 0 ≠ Z 0 false 0 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1, 0, 0], ![1, 0, 0], ![1 / 2, 1 / 2, 0]]
  let att : Fin 3 → Attitude := ![.competitive, .cooperative, .competitive]
  let S : Set (Fin 3) := {0}
  let P : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
      ENNReal.div_self (by norm_num) (by simp)]⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    Filtration.const ℕ inferInstance le_rfl
  let r : ℕ → ℝ := urnStepSize 1
  let v0 : Bool → Fin 3 → ℝ := fun b ↦ if b then ![1, 1, 0] else ![0, 0, 1]
  let Z : ℕ → Bool → Fin 3 → ℝ := fun _ b ↦ v0 b
  let Y : ℕ → Bool → Fin 3 → ℝ := fun _ b ↦ v0 b
  have hA01 : A 0 1 = 0 := by simp [A]
  have hA02 : A 0 2 = 0 := by simp [A]
  have hA12 : A 1 2 = 0 := by simp [A]
  have hreach0 := stubborn_witness_reach_zero hA01 hA02
  have hreach2 := stubborn_witness_reach_two hA02 hA12
  have hreach1 := stubborn_witness_reach_one hA01 hA02 hA12
  have hA_stoch : IsStochasticMatrix A := by
    rw [isStochasticMatrix_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [A]
    · fin_cases i <;> simp [A, Fin.sum_univ_three]; norm_num
  let D := interactionDigraph A
  have hne10 : D.toSCC 1 ≠ D.toSCC 0 := fun h ↦ by
    have h01 : Relation.ReflTransGen D.Adj 0 1 := (Digraph.toSCC_eq_iff.mp h).2
    exact absurd (hreach0 1 h01) (by decide)
  have hne20 : D.toSCC 2 ≠ D.toSCC 0 := fun h ↦ by
    have h02 : Relation.ReflTransGen D.Adj 0 2 := (Digraph.toSCC_eq_iff.mp h).2
    exact absurd (hreach0 2 h02) (by decide)
  have hne21 : D.toSCC 2 ≠ D.toSCC 1 := fun h ↦ by
    have h12 : Relation.ReflTransGen D.Adj 1 2 := (Digraph.toSCC_eq_iff.mp h).2
    rcases hreach1 2 h12 with h0 | h1 <;> contradiction
  have hC0_car : (D.toSCC 0).carrier = {0} := by
    ext i
    simp only [Digraph.SCC.mem_carrier, Set.mem_singleton_iff]
    refine ⟨fun hi ↦ hreach0 i (Digraph.toSCC_eq_iff.mp hi).2, fun hi ↦ hi ▸ rfl⟩
  have hC1_car : (D.toSCC 1).carrier = {1} := by
    ext i
    simp only [Digraph.SCC.mem_carrier, Set.mem_singleton_iff]
    refine ⟨fun hi ↦ ?_, fun hi ↦ hi ▸ rfl⟩
    rcases hreach1 i (Digraph.toSCC_eq_iff.mp hi).2 with rfl | rfl
    · exact absurd hi hne10.symm
    · rfl
  have hC2_car : (D.toSCC 2).carrier = {2} := by
    ext i
    simp only [Digraph.SCC.mem_carrier, Set.mem_singleton_iff]
    exact ⟨fun hi ↦ hreach2 i (Digraph.toSCC_eq_iff.mp hi).1, fun hi ↦ hi ▸ rfl⟩
  have hlev0 : D.toSCC 0 ∈ sccAtLevel D 0 := by
    rw [mem_sccAtLevel_zero_iff_closed]
    intro i hi j hj
    rw [hC0_car] at hi hj
    have hi0 : i = 0 := hi
    subst hi0
    fin_cases j
    · exact absurd rfl hj
    · exact hA01
    · exact hA02
  have hlev1 : D.toSCC 1 ∈ sccAtLevel D 1 := by
    rw [mem_sccAtLevel_succ_iff]
    refine ⟨fun i hi j hj ↦ ?_, 1, rfl, D.toSCC 0, hlev0, hne10.symm, 0, rfl, by simp [A]⟩
    rw [hC1_car] at hi
    have hi1 : i = 1 := hi
    subst hi1
    fin_cases j
    · exfalso; apply hj; right
      exact Set.mem_biUnion (sccAtLevel_subset_sccUpToLevel D 0 hlev0) rfl
    · exfalso; apply hj; left; rw [hC1_car]; rfl
    · exact hA12
  have hlev2 : D.toSCC 2 ∈ sccAtLevel D 2 := by
    rw [mem_sccAtLevel_succ_iff]
    refine ⟨fun i hi j hj ↦ ?_, 2, rfl, D.toSCC 1, hlev1, hne21.symm, 1, rfl, by simp [A]⟩
    rw [hC2_car] at hi
    have hi2 : i = 2 := hi
    subst hi2
    fin_cases j
    · exfalso; apply hj; right
      exact Set.mem_biUnion (sccAtLevel_subset_sccUpToLevel_of_le (Nat.zero_le 1) hlev0) rfl
    · exfalso; apply hj; right
      exact Set.mem_biUnion (sccAtLevel_subset_sccUpToLevel D 1 hlev1) rfl
    · exfalso; apply hj; left; rw [hC2_car]; rfl
  have hclass_att : ∀ C : D.SCC, Disjoint C.carrier S →
      (∀ i ∈ C.carrier, att i = .competitive) ∨ (∀ i ∈ C.carrier, att i = .cooperative) := by
    intro C hdisj
    obtain ⟨v, hv⟩ := C.carrier_nonempty
    have hC_eq : C = D.toSCC v := (Digraph.SCC.mem_carrier.mp hv).symm
    subst hC_eq
    have hv_cases : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> simp
    rcases hv_cases with rfl | rfl | rfl
    · exact absurd (Set.disjoint_left.mp hdisj hv (Set.mem_singleton 0)) id
    · right; intro i hi; rw [hC1_car] at hi; rw [show i = 1 from hi]; rfl
    · left; intro i hi; rw [hC2_car] at hi; rw [show i = 2 from hi]; rfl
  have hmeas_bool : ∀ f : Bool → ℝ, StronglyMeasurable[inferInstance] f :=
    fun f ↦ Measurable.stronglyMeasurable (measurable_of_finite f)
  have hdyn : IsMixedWithStubbornDynamics r A att S ℱ P Z Y := by
    rw [isMixedWithStubbornDynamics_iff]
    refine ⟨fun i hi ↦ ?_, fun _ _ ↦ hmeas_bool _, fun _ _ _ ↦ hmeas_bool _,
      fun b i _ ↦ ?_, fun _ b i _ ↦ ?_, fun _ b i _ ↦ ?_, fun n i hiS ↦ ?_⟩
    · have hi0 : i = 0 := hi
      subst hi0
      refine ⟨⟨hmeas_bool _, fun b ↦ by cases b <;> simp [Z, v0], fun _ _ ↦ rfl⟩, fun j hj ↦ ?_⟩
      fin_cases j <;> simp [A] at hj ⊢
    · cases b <;> fin_cases i <;> simp [Z, v0]
    · cases b <;> fin_cases i <;> simp [Y, v0]
    · dsimp only [Z, Y]; ring
    · have hce : P[fun ω ↦ Y (n + 1) ω i | ℱ n] = fun ω ↦ Y (n + 1) ω i :=
        condExp_of_stronglyMeasurable (ℱ.le n) (hmeas_bool _) (Integrable.of_finite (μ := P))
      have hi_ne0 : i ≠ 0 := hiS
      fin_cases i
      · exact absurd rfl hi_ne0
      · simp only [att]
        rw [hce]
        refine ae_of_all P fun b ↦ ?_
        cases b <;> simp [A, Y, Z, v0, Fin.sum_univ_three]
      · simp only [att]
        rw [hce]
        refine ae_of_all P fun b ↦ ?_
        have herase : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
        cases b <;> simp [A, Y, Z, v0, herase]; norm_num
  refine ⟨A, att, S, P, hP_prob, ℱ, r, Z, Y, rfl, isStepSize_urnStepSize le_rfl, hA_stoch,
    hclass_att, ⟨D.toSCC 1, D.toSCC 2, hlev1, hlev2, ?_, ?_, ?_, ?_⟩, hdyn, ?_, ?_, ?_⟩
  · rw [hC1_car, Set.disjoint_singleton]; decide
  · rw [hC2_car, Set.disjoint_singleton]; decide
  · intro i hi; rw [hC1_car] at hi; rw [show i = 1 from hi]; rfl
  · intro i hi; rw [hC2_car] at hi; rw [show i = 2 from hi]; rfl
  · simp [Z, v0]
  · simp [Z, v0]
  · simp [Z, v0]

end StubbornNonVacuity

end Papers.arxiv_2509_13493
