module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krause, Lars Gottesbüren, Nikolai
   Maas, "Deterministic Parallel High-Quality Hypergraph Partitioning", arXiv:2504.12013v2,
   https://arxiv.org/abs/2504.12013v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import CslibFrontier.Algorithms.Lean.GomoryHu.WeightedCut
public import CslibFrontier.Algorithms.Lean.MaxFlow.Preflow
public import Papers.arxiv_2504_12013.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Deterministic Two-Way Flow-Based Refinement

This module formalizes Section 4.1 (`\label{sec:flows:2way}`, Algorithm 3
`pseudocode:flowcutter`, `main.tex:515-633`) of Krause–Gottesbüren–Maas,
*Deterministic Parallel High-Quality Hypergraph Partitioning* (`arXiv:2504.12013`), building on
the canonical flow-network and preflow carriers in `CslibFrontier.Algorithms.Lean.MaxFlow` and
the submodular uncrossing results in `CslibFrontier.Algorithms.Lean.GomoryHu`.

## Main definitions

- `Papers.«arxiv-2504.12013».minimalMinCut`, `maximalMinCut`: unique inclusion-minimal and
  inclusion-maximal minimum `s`-`t` cuts of a finite directed flow network (`main.tex:585-590`).
- `Papers.«arxiv-2504.12013».flowRevReachableCut`, `IsMaxPreflow`, `preflowSourceReachableCut`,
  `preflowRevReachableCut`: residual reachability cuts for maximum flows and maximum preflows
  (`main.tex:574, 585`).
- `Papers.«arxiv-2504.12013».LawlerNode`, `lawlerNetwork`, `liftCutToLawler`, `projLawlerCut`,
  `IsHypergraphSTCut`, `IsHypergraphMinSTCut`: Lawler flow-network reduction for hypergraph
  `S`-`T` cuts (`main.tex:536, 573-574`).
- `Papers.«arxiv-2504.12013».cutBoundaryVertices`, `boundarySort`, `sinkSetExcess`,
  `postPiercingTerminationCheck`, `MaxPreflowOracle`, `flowCutterLoop`: boundary vertex sorting,
  piercing excess accounting, post-piercing termination bug model, and Algorithm 3
  (`Incremental Bipartitioning`) with the fixed pre-piercing termination check
  (`main.tex:538-552, 597-631`).

## Main results

- `Papers.«arxiv-2504.12013».isSubmodular_cutCapacity`, `isMinCut_inter`, `isMinCut_union`:
  Picard–Queyranne lattice closure of minimum `s`-`t` cuts (`main.tex:587-591`).
- `Papers.«arxiv-2504.12013».isMinCut_minimalMinCut`, `isMinCut_maximalMinCut`,
  `eq_minimalMinCut_of_subset_all`, `eq_maximalMinCut_of_all_subset`: existence and uniqueness
  of inclusion-minimal and inclusion-maximal minimum `s`-`t` cuts (`main.tex:585, 590`).
- `Papers.«arxiv-2504.12013».flow_reachableCut_eq_minimalMinCut`,
  `flow_compl_revReachableCut_eq_maximalMinCut`, `preflowSourceReachableCut_eq_minimalMinCut`,
  `preflow_compl_revReachableCut_eq_maximalMinCut`, `preflow_cuts_deterministic`: invariance of
  both inspected bipartitions `S_r` and `T_r` across arbitrary non-deterministic maximum flows
  and maximum preflows (`main.tex:583-591`).
- `Papers.«arxiv-2504.12013».lawler_cutCapacity_liftCut`,
  `lawler_hypergraphCut_proj_le`, `lawler_proj_minimalMinCut_is_minimal`,
  `lawler_proj_maximalMinCut_is_maximal`: exact equivalence between hypergraph minimum `S`-`T`
  cuts and Lawler network minimum cuts (`main.tex:536, 573-591`).
- `Papers.«arxiv-2504.12013».boundarySort_perm_invariant`: a posteriori vertex-ID sorting makes
  boundary candidate order independent of residual-BFS discovery order (`main.tex:599-602`).
- `Papers.«arxiv-2504.12013».piercing_sink_flow_jump` and
  `postPiercing_termination_nondeterministic`: exact piercing excess flow jump and a concrete
  `Fin 4` witness proving the post-piercing termination check is non-deterministic under
  non-deterministic maximum preflows (`main.tex:613-625`).
- `Papers.«arxiv-2504.12013».hypergraph_minCut_mono_terminals` and
  `flowCutterLoop_deterministic`: cut monotonicity and full inductive determinism of Algorithm 3
  with the fixed pre-piercing termination check under arbitrary non-deterministic
  `MaxPreflowOracle`s (`main.tex:573, 626-628`).
-/

public section

namespace Papers.arxiv_2504_12013

open scoped Finset
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.Submodular
open Cslib.Algorithms.Lean.GomoryHu
open Cslib.WeightedCut

/-! ### Part A: Picard–Queyranne Lattice & Unique Extremal Min-Cuts (`main.tex:585-591`) -/

section MinCutLattice

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `Network.cutCapacity` coincides with `Cslib.WeightedCut.cutWeight N.cap`. -/
theorem cutCapacity_eq_cutWeight (N : Network V) (S : Finset V) :
    N.cutCapacity S = cutWeight N.cap S := by
  unfold Network.cutCapacity cutWeight
  simp

/-- Directed cut capacity `N.cutCapacity` is submodular (`main.tex:587-589`), reusing
`Cslib.WeightedCut.isSubmodular_cutWeight`. -/
theorem isSubmodular_cutCapacity (N : Network V) : IsSubmodular N.cutCapacity := by
  intro A B
  simpa only [cutCapacity_eq_cutWeight] using isSubmodular_cutWeight N.cap A B

/-- `N.IsMinCut S` coincides with `Cslib.Algorithms.Lean.GomoryHu.IsMinCutBetween`. -/
theorem isMinCut_iff_isMinCutBetween (N : Network V) (S : Finset V) :
    N.IsMinCut S ↔ IsMinCutBetween N.cutCapacity N.s N.t S := by
  unfold Network.IsMinCut Network.IsCut IsMinCutBetween
  tauto

/-- **Picard–Queyranne intersection closure** (`main.tex:588-589`): if `X` and `Y` are minimum
`s`-`t` cuts, then `X ∩ Y` is also a minimum `s`-`t` cut. -/
theorem isMinCut_inter {N : Network V} {X Y : Finset V}
    (hX : N.IsMinCut X) (hY : N.IsMinCut Y) : N.IsMinCut (X ∩ Y) := by
  rw [isMinCut_iff_isMinCutBetween] at hX hY ⊢
  exact hX.inter (isSubmodular_cutCapacity N) hY hY.left_mem hX.right_notMem

/-- **Picard–Queyranne union closure** (`main.tex:588-589`): if `X` and `Y` are minimum `s`-`t`
cuts, then `X ∪ Y` is also a minimum `s`-`t` cut. -/
theorem isMinCut_union {N : Network V} {X Y : Finset V}
    (hX : N.IsMinCut X) (hY : N.IsMinCut Y) : N.IsMinCut (X ∪ Y) := by
  rw [isMinCut_iff_isMinCutBetween] at hX hY ⊢
  exact hX.union (isSubmodular_cutCapacity N) hY hX.left_mem

/-- The canonical inclusion-minimal minimum `s`-`t` cut: intersection of all minimum `s`-`t` cuts
(`main.tex:590`). -/
noncomputable def minimalMinCut (N : Network V) : Finset V :=
  @Finset.filter V (fun v ↦ ∀ X : Finset V, N.IsMinCut X → v ∈ X) (Classical.decPred _)
    Finset.univ

/-- The canonical inclusion-maximal minimum `s`-`t` cut: union of all minimum `s`-`t` cuts
(`main.tex:590`). -/
noncomputable def maximalMinCut (N : Network V) : Finset V :=
  @Finset.filter V (fun v ↦ ∃ X : Finset V, N.IsMinCut X ∧ v ∈ X) (Classical.decPred _)
    Finset.univ

/-- Membership characterization of `minimalMinCut N`. -/
theorem mem_minimalMinCut_iff (N : Network V) (v : V) :
    v ∈ minimalMinCut N ↔ ∀ X : Finset V, N.IsMinCut X → v ∈ X := by
  classical
  simp [minimalMinCut]

/-- Membership characterization of `maximalMinCut N`. -/
theorem mem_maximalMinCut_iff (N : Network V) (v : V) :
    v ∈ maximalMinCut N ↔ ∃ X : Finset V, N.IsMinCut X ∧ v ∈ X := by
  classical
  simp [maximalMinCut]

/-- `minimalMinCut N` is a subset of every minimum `s`-`t` cut. -/
theorem minimalMinCut_subset {N : Network V} {X : Finset V} (hX : N.IsMinCut X) :
    minimalMinCut N ⊆ X := fun v hv ↦
  (mem_minimalMinCut_iff N v).mp hv X hX

/-- Every minimum `s`-`t` cut is a subset of `maximalMinCut N`. -/
theorem subset_maximalMinCut {N : Network V} {X : Finset V} (hX : N.IsMinCut X) :
    X ⊆ maximalMinCut N := fun v hv ↦
  (mem_maximalMinCut_iff N v).mpr ⟨X, hX, hv⟩

/-- When `N.s ≠ N.t`, `minimalMinCut N` is itself a minimum `s`-`t` cut (`main.tex:585, 590`). -/
theorem isMinCut_minimalMinCut {N : Network V} (hst : N.s ≠ N.t) :
    N.IsMinCut (minimalMinCut N) := by
  classical
  let allMin : Finset (Finset V) := Finset.univ.filter fun X ↦ N.IsMinCut X
  obtain ⟨_, S₀, _, hS₀, _⟩ := N.exists_maxFlow_eq_minCut hst
  have hne : allMin.Nonempty := ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₀⟩⟩
  have hfold : ∀ (fs : Finset (Finset V)), fs.Nonempty →
      (∀ X ∈ fs, N.IsMinCut X) →
      ∃ I : Finset V, N.IsMinCut I ∧ ∀ v : V, v ∈ I ↔ ∀ X ∈ fs, v ∈ X := by
    intro fs
    induction fs using Finset.induction_on with
    | empty => intro h; exact absurd h Finset.not_nonempty_empty
    | @insert A s hAs ih =>
      intro _ hall
      have hA : N.IsMinCut A := hall A (Finset.mem_insert_self A s)
      by_cases hs : s.Nonempty
      · obtain ⟨I, hI, hI_iff⟩ := ih hs fun X hX ↦ hall X (Finset.mem_insert_of_mem hX)
        refine ⟨A ∩ I, isMinCut_inter hA hI, fun v ↦ ?_⟩
        simp only [Finset.mem_inter, hI_iff, Finset.mem_insert, forall_eq_or_imp]
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        exact ⟨A, hA, fun v ↦ by simp⟩
  obtain ⟨I, hI, hI_iff⟩ := hfold allMin hne fun X hX ↦ (Finset.mem_filter.mp hX).2
  have heq : I = minimalMinCut N := by
    ext v
    rw [hI_iff, mem_minimalMinCut_iff]
    simp [allMin]
  exact heq ▸ hI

/-- When `N.s ≠ N.t`, `maximalMinCut N` is itself a minimum `s`-`t` cut (`main.tex:585, 590`). -/
theorem isMinCut_maximalMinCut {N : Network V} (hst : N.s ≠ N.t) :
    N.IsMinCut (maximalMinCut N) := by
  classical
  let allMin : Finset (Finset V) := Finset.univ.filter fun X ↦ N.IsMinCut X
  obtain ⟨_, S₀, _, hS₀, _⟩ := N.exists_maxFlow_eq_minCut hst
  have hne : allMin.Nonempty := ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₀⟩⟩
  have hfold : ∀ (fs : Finset (Finset V)), fs.Nonempty →
      (∀ X ∈ fs, N.IsMinCut X) →
      ∃ U : Finset V, N.IsMinCut U ∧ ∀ v : V, v ∈ U ↔ ∃ X ∈ fs, v ∈ X := by
    intro fs
    induction fs using Finset.induction_on with
    | empty => intro h; exact absurd h Finset.not_nonempty_empty
    | @insert A s hAs ih =>
      intro _ hall
      have hA : N.IsMinCut A := hall A (Finset.mem_insert_self A s)
      by_cases hs : s.Nonempty
      · obtain ⟨U, hU, hU_iff⟩ := ih hs fun X hX ↦ hall X (Finset.mem_insert_of_mem hX)
        refine ⟨A ∪ U, isMinCut_union hA hU, fun v ↦ ?_⟩
        simp only [Finset.mem_union, hU_iff, Finset.mem_insert, exists_eq_or_imp]
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        exact ⟨A, hA, fun v ↦ by simp⟩
  obtain ⟨U, hU, hU_iff⟩ := hfold allMin hne fun X hX ↦ (Finset.mem_filter.mp hX).2
  have heq : U = maximalMinCut N := by
    ext v
    rw [hU_iff, mem_maximalMinCut_iff]
    simp [allMin]
  exact heq ▸ hU

/-- Uniqueness of the inclusion-minimal minimum `s`-`t` cut (`main.tex:585, 590`). -/
theorem eq_minimalMinCut_of_subset_all {N : Network V} (hst : N.s ≠ N.t) {S : Finset V}
    (hS : N.IsMinCut S) (hmin : ∀ X, N.IsMinCut X → S ⊆ X) : S = minimalMinCut N :=
  Finset.Subset.antisymm (hmin _ (isMinCut_minimalMinCut hst)) (minimalMinCut_subset hS)

/-- Uniqueness of the inclusion-maximal minimum `s`-`t` cut (`main.tex:585, 590`). -/
theorem eq_maximalMinCut_of_all_subset {N : Network V} (hst : N.s ≠ N.t) {S : Finset V}
    (hS : N.IsMinCut S) (hmax : ∀ X, N.IsMinCut X → X ⊆ S) : S = maximalMinCut N :=
  Finset.Subset.antisymm (subset_maximalMinCut hS) (hmax _ (isMinCut_maximalMinCut hst))

end MinCutLattice

/-! ### Part B: Determinism Across Maximum Flows and Maximum Preflows (`main.tex:583-591`) -/

section FlowAndPreflowDeterminism

variable {V : Type*} [Fintype V]

/-- Reverse-reachable sink-side cut `T_r(f) = {v | v ⇝_f t}` of a feasible flow `f`
(`main.tex:574`). -/
noncomputable def flowRevReachableCut {N : Network V} (f : N.Flow) : Finset V :=
  @Finset.filter V (fun v ↦ f.ResReachable v N.t) (Classical.decPred _) Finset.univ

/-- Membership characterization of `flowRevReachableCut`. -/
theorem mem_flowRevReachableCut_iff {N : Network V} (f : N.Flow) (v : V) :
    v ∈ flowRevReachableCut f ↔ f.ResReachable v N.t := by
  classical
  simp [flowRevReachableCut]

/-- Every maximum flow saturates all forward arcs and carries zero backward flow across every
minimum `s`-`t` cut `X`, so no residual arc crosses from `X` to `univ \ X`. -/
theorem flow_resCap_eq_zero_of_isMaxFlow_of_isMinCut [DecidableEq V] {N : Network V}
    (hst : N.s ≠ N.t) {f : N.Flow} (hf : f.IsMaxFlow) {X : Finset V} (hX : N.IsMinCut X)
    {u v : V} (hu : u ∈ X) (hv : v ∈ Finset.univ \ X) : f.resCap u v = 0 := by
  obtain ⟨g, S, _, hS, hval⟩ := N.exists_maxFlow_eq_minCut hst
  have hcap_eq : N.cutCapacity X = N.cutCapacity S :=
    le_antisymm (hX.2 S hS.1) (hS.2 X hX.1)
  have hf_val : f.value = (N.cutCapacity X : ℤ) := by
    have h1 : f.value ≤ (N.cutCapacity X : ℤ) := f.value_le_cutCapacity hX.1
    have h2 : g.value ≤ f.value := hf g
    omega
  rw [f.value_eq_netFlow_across_cut hX.1] at hf_val
  have hres_sum :
      ∑ a ∈ X, ∑ b ∈ Finset.univ \ X, (f.resCap a b : ℤ) =
        (N.cutCapacity X : ℤ) -
          ((∑ a ∈ X, ∑ b ∈ Finset.univ \ X, (f a b : ℤ)) -
            ∑ a ∈ X, ∑ b ∈ Finset.univ \ X, (f b a : ℤ)) := by
    simp only [Network.Flow.resCap_coe, Network.cutCapacity, Nat.cast_sum, Finset.sum_sub_distrib]
  have hzero : ∑ a ∈ X, ∑ b ∈ Finset.univ \ X, (f.resCap a b : ℤ) = 0 := by omega
  have hinner : ∑ b ∈ Finset.univ \ X, (f.resCap u b : ℤ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ Int.natCast_nonneg _).mp hzero u hu
  have hpt : (f.resCap u v : ℤ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ Int.natCast_nonneg _).mp hinner v hv
  exact Int.ofNat.inj hpt

/-- **Source-side residual cut equals `minimalMinCut N`** (`main.tex:585-590`): for every maximum
flow `f`, `f.reachableCut` is the unique inclusion-minimal minimum `s`-`t` cut. -/
theorem flow_reachableCut_eq_minimalMinCut [DecidableEq V] {N : Network V} (hst : N.s ≠ N.t)
    {f : N.Flow} (hf : f.IsMaxFlow) : f.reachableCut = minimalMinCut N := by
  have hno := (f.isMaxFlow_iff_not_exists_augmentingPath hst).mp hf
  have hmin : N.IsMinCut f.reachableCut :=
    f.isMinCut_of_value_eq_cutCapacity (f.reachableCut_isCut hno)
      (f.value_eq_cutCapacity_reachableCut hno)
  refine eq_minimalMinCut_of_subset_all hst hmin fun X hX v hv ↦ ?_
  have hreach : f.ResReachable N.s v := (f.mem_reachableCut_iff v).mp hv
  clear hv
  induction hreach with
  | refl => exact hX.1.1
  | @tail a b _ hab ih =>
    by_contra hbX
    have hb_sdiff : b ∈ Finset.univ \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbX⟩
    have h0 := flow_resCap_eq_zero_of_isMaxFlow_of_isMinCut hst hf hX ih hb_sdiff
    omega

/-- **Sink-side reverse-reachable cut complement equals `maximalMinCut N`** (`main.tex:585-590`):
for every maximum flow `f`, `univ \ flowRevReachableCut f` is the unique inclusion-maximal
minimum `s`-`t` cut. -/
theorem flow_compl_revReachableCut_eq_maximalMinCut [DecidableEq V] {N : Network V}
    (hst : N.s ≠ N.t) {f : N.Flow} (hf : f.IsMaxFlow) :
    Finset.univ \ flowRevReachableCut f = maximalMinCut N := by
  have hno := (f.isMaxFlow_iff_not_exists_augmentingPath hst).mp hf
  let U := Finset.univ \ flowRevReachableCut f
  have hU_cut : N.IsCut U := by
    refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [mem_flowRevReachableCut_iff, ← f.exists_augmentingPath_iff_resReachable]
      exact hno
    · intro ht
      exact (Finset.mem_sdiff.mp ht).2 ((mem_flowRevReachableCut_iff f N.t).mpr .refl)
  have hU_zero : ∀ u ∈ U, ∀ v ∈ Finset.univ \ U, f.resCap u v = 0 := by
    intro u hu v hv
    have hv_rev : f.ResReachable v N.t := by
      rw [Finset.mem_sdiff] at hv
      have hnot : ¬ (v ∉ flowRevReachableCut f) := fun h ↦
        hv.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
      exact (mem_flowRevReachableCut_iff f v).mp (not_not.mp hnot)
    by_contra hpos
    have hu_rev : f.ResReachable u N.t := .head (Nat.pos_of_ne_zero hpos) hv_rev
    exact (Finset.mem_sdiff.mp hu).2 ((mem_flowRevReachableCut_iff f u).mpr hu_rev)
  have hU_min : N.IsMinCut U :=
    f.isMinCut_of_value_eq_cutCapacity hU_cut
      (f.value_eq_cutCapacity_of_resCap_eq_zero hU_cut hU_zero)
  refine eq_maximalMinCut_of_all_subset hst hU_min fun X hX v hvX ↦ ?_
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
  intro hv_rev
  have hreach : f.ResReachable v N.t := (mem_flowRevReachableCut_iff f v).mp hv_rev
  have hstay : ∀ w, f.ResReachable v w → w ∈ X := by
    intro w hr
    induction hr with
    | refl => exact hvX
    | @tail a b _ hab ih =>
      by_contra hbX
      have hb_sdiff : b ∈ Finset.univ \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbX⟩
      have h0 := flow_resCap_eq_zero_of_isMaxFlow_of_isMinCut hst hf hX ih hb_sdiff
      omega
  exact hX.1.2 (hstay N.t hreach)

/-- **Determinism across arbitrary maximum flows** (`main.tex:583-586`): any two maximum flows
`f₁, f₂` induce the exact same source-side and sink-side bipartitions. -/
theorem flow_cuts_deterministic {N : Network V} (hst : N.s ≠ N.t)
    {f₁ f₂ : N.Flow} (hf₁ : f₁.IsMaxFlow) (hf₂ : f₂.IsMaxFlow) :
    f₁.reachableCut = f₂.reachableCut ∧ flowRevReachableCut f₁ = flowRevReachableCut f₂ := by
  classical
  refine ⟨?_, ?_⟩
  · rw [flow_reachableCut_eq_minimalMinCut hst hf₁, flow_reachableCut_eq_minimalMinCut hst hf₂]
  · have h1 := flow_compl_revReachableCut_eq_maximalMinCut hst hf₁
    have h2 := flow_compl_revReachableCut_eq_maximalMinCut hst hf₂
    ext v
    have heq : (v ∈ Finset.univ \ flowRevReachableCut f₁) ↔
        (v ∈ Finset.univ \ flowRevReachableCut f₂) := by rw [h1, h2]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at heq
    tauto

/-! #### Maximum Preflows (`main.tex:585`) -/

/-- A preflow `f : N.Preflow` is a *maximum preflow* if neither the source `N.s` nor any active
vertex (`u ≠ N.t ∧ 0 < f.excess u`) can reach the sink `N.t` in the residual network (matching
phase-1 termination of push–relabel, `main.tex:585`). -/
def IsMaxPreflow {N : Network V} (f : N.Preflow) : Prop :=
  ∀ u : V, (u = N.s ∨ (u ≠ N.t ∧ 0 < f.excess u)) → ¬ f.ResReachable u N.t

/-- Any preflow with a valid labeling `h` where every active vertex has height at least `|V|` is
a maximum preflow (connecting `CslibFrontier`'s `IsValidLabeling` directly to `IsMaxPreflow`). -/
theorem isMaxPreflow_of_validLabeling {N : Network V} {f : N.Preflow} {h : V → ℕ}
    (hh : f.IsValidLabeling h) (hact : ∀ u, f.IsActive u → Fintype.card V ≤ h u) :
    IsMaxPreflow f := by
  intro u hu hreach
  have hle := hh.le_add_card hreach
  rw [hh.sink] at hle
  rcases hu with rfl | ⟨hnt, hpos⟩
  · rw [hh.source] at hle; omega
  · by_cases hns : u = N.s
    · subst hns; rw [hh.source] at hle; omega
    · have := hact u ⟨hns, hnt, hpos⟩
      omega

/-- Source-side residual cut `S_r(f)` of a preflow `f`: all vertices reachable in the residual
network from `N.s` or from any overflowing non-sink vertex (`main.tex:585`). -/
noncomputable def preflowSourceReachableCut {N : Network V} (f : N.Preflow) : Finset V :=
  @Finset.filter V
    (fun v ↦ ∃ u : V, (u = N.s ∨ (u ≠ N.t ∧ 0 < f.excess u)) ∧ f.ResReachable u v)
    (Classical.decPred _) Finset.univ

/-- Sink-side reverse-reachable cut `T_r(f) = {v | v ⇝_f t}` of a preflow `f`
(`main.tex:574, 585`). -/
noncomputable def preflowRevReachableCut {N : Network V} (f : N.Preflow) : Finset V :=
  @Finset.filter V (fun v ↦ f.ResReachable v N.t) (Classical.decPred _) Finset.univ

/-- Membership characterization of `preflowSourceReachableCut`. -/
theorem mem_preflowSourceReachableCut_iff {N : Network V} (f : N.Preflow) (v : V) :
    v ∈ preflowSourceReachableCut f ↔
      ∃ u : V, (u = N.s ∨ (u ≠ N.t ∧ 0 < f.excess u)) ∧ f.ResReachable u v := by
  classical
  simp [preflowSourceReachableCut]

/-- Membership characterization of `preflowRevReachableCut`. -/
theorem mem_preflowRevReachableCut_iff {N : Network V} (f : N.Preflow) (v : V) :
    v ∈ preflowRevReachableCut f ↔ f.ResReachable v N.t := by
  classical
  simp [preflowRevReachableCut]

private theorem sum_excess_compl_eq_netFlow [DecidableEq V] {N : Network V} (f : N.Preflow)
    (X : Finset V) :
    (∑ v ∈ Finset.univ \ X, f.excess v) =
      (∑ u ∈ X, ∑ v ∈ Finset.univ \ X, (f u v : ℤ)) -
        ∑ u ∈ X, ∑ v ∈ Finset.univ \ X, (f v u : ℤ) := by
  have hsplit : ∀ k : V → V → ℤ,
      ∑ v ∈ Finset.univ \ X, ∑ x : V, k v x =
        (∑ v ∈ Finset.univ \ X, ∑ x ∈ X, k v x) +
          ∑ v ∈ Finset.univ \ X, ∑ x ∈ Finset.univ \ X, k v x := fun k ↦ by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ X)]
  simp only [Network.Preflow.excess, Finset.sum_sub_distrib,
    hsplit (fun v x ↦ (f x v : ℤ)), hsplit (fun v x ↦ (f v x : ℤ))]
  have hcomm_in : (∑ v ∈ Finset.univ \ X, ∑ x ∈ Finset.univ \ X, (f x v : ℤ)) =
      ∑ v ∈ Finset.univ \ X, ∑ x ∈ Finset.univ \ X, (f v x : ℤ) := Finset.sum_comm
  have hcomm_cross₁ : (∑ v ∈ Finset.univ \ X, ∑ u ∈ X, (f u v : ℤ)) =
      ∑ u ∈ X, ∑ v ∈ Finset.univ \ X, (f u v : ℤ) := Finset.sum_comm
  have hcomm_cross₂ : (∑ v ∈ Finset.univ \ X, ∑ u ∈ X, (f v u : ℤ)) =
      ∑ u ∈ X, ∑ v ∈ Finset.univ \ X, (f v u : ℤ) := Finset.sum_comm
  omega

/-- Weak duality with excess slack for any preflow `f` and `s`-`t` cut `X`:
`f.excess t + ∑_{v ∈ (univ \ X) \ {t}} f.excess v + ∑_{u ∈ X, v ∉ X} f.resCap u v` equals
`cutCapacity X`. -/
theorem preflow_cut_balance [DecidableEq V] {N : Network V} (f : N.Preflow) {X : Finset V}
    (hX : N.IsCut X) :
    f.excess N.t + (∑ v ∈ (Finset.univ \ X).erase N.t, f.excess v) +
        (∑ u ∈ X, ∑ v ∈ Finset.univ \ X, (f.resCap u v : ℤ)) =
      (N.cutCapacity X : ℤ) := by
  have ht_mem : N.t ∈ Finset.univ \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hX.2⟩
  have hsum_t : (∑ v ∈ Finset.univ \ X, f.excess v) =
      f.excess N.t + ∑ v ∈ (Finset.univ \ X).erase N.t, f.excess v :=
    (Finset.add_sum_erase _ _ ht_mem).symm
  have hnet := sum_excess_compl_eq_netFlow f X
  have hres : (∑ u ∈ X, ∑ v ∈ Finset.univ \ X, (f.resCap u v : ℤ)) =
      (N.cutCapacity X : ℤ) -
        ((∑ u ∈ X, ∑ v ∈ Finset.univ \ X, (f u v : ℤ)) -
          ∑ u ∈ X, ∑ v ∈ Finset.univ \ X, (f v u : ℤ)) := by
    simp only [Network.Preflow.resCap_coe, Network.cutCapacity, Nat.cast_sum,
      Finset.sum_sub_distrib]
  omega

/-- Weak duality for preflows: the flow entering `N.t` never exceeds the capacity of any `s`-`t`
cut `X`. -/
theorem preflow_excess_sink_le_cutCapacity [DecidableEq V] {N : Network V} (f : N.Preflow)
    {X : Finset V} (hX : N.IsCut X) : f.excess N.t ≤ (N.cutCapacity X : ℤ) := by
  have hbal := preflow_cut_balance f hX
  have hexc_nn : 0 ≤ ∑ v ∈ (Finset.univ \ X).erase N.t, f.excess v :=
    Finset.sum_nonneg fun v hv ↦ f.excess_nonneg fun hs ↦
      (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hv)).2 (hs ▸ hX.1)
  have hres_nn : 0 ≤ ∑ u ∈ X, ∑ v ∈ Finset.univ \ X, (f.resCap u v : ℤ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
  omega

/-- For any maximum preflow `f`, `preflowSourceReachableCut f` is a minimum `s`-`t` cut with
capacity equal to `f.excess N.t`. -/
theorem isMinCut_preflowSourceReachableCut [DecidableEq V] {N : Network V} {f : N.Preflow}
    (hf : IsMaxPreflow f) :
    N.IsMinCut (preflowSourceReachableCut f) ∧
      f.excess N.t = (N.cutCapacity (preflowSourceReachableCut f) : ℤ) := by
  let S := preflowSourceReachableCut f
  have hS_cut : N.IsCut S := by
    refine ⟨(mem_preflowSourceReachableCut_iff f N.s).mpr ⟨N.s, Or.inl rfl, .refl⟩, ?_⟩
    intro ht
    rcases (mem_preflowSourceReachableCut_iff f N.t).mp ht with ⟨u, hu, hr⟩
    exact hf u hu hr
  have hres0 : ∀ u ∈ S, ∀ v ∈ Finset.univ \ S, f.resCap u v = 0 := by
    intro u hu v hv
    rcases (mem_preflowSourceReachableCut_iff f u).mp hu with ⟨w, hw, hwu⟩
    by_contra hpos
    have hmem : v ∈ S :=
      (mem_preflowSourceReachableCut_iff f v).mpr ⟨w, hw, hwu.tail (Nat.pos_of_ne_zero hpos)⟩
    exact (Finset.mem_sdiff.mp hv).2 hmem
  have hexc0 : ∀ v ∈ (Finset.univ \ S).erase N.t, f.excess v = 0 := by
    intro v hv
    have hv_nt : v ≠ N.t := (Finset.mem_erase.mp hv).1
    have hv_notS : v ∉ S := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv).2).2
    have hv_ns : v ≠ N.s := fun hs ↦ hv_notS (hs ▸ hS_cut.1)
    have hnn : 0 ≤ f.excess v := f.excess_nonneg hv_ns
    by_contra hne
    have hpos : 0 < f.excess v := lt_of_le_of_ne hnn (Ne.symm hne)
    exact hv_notS ((mem_preflowSourceReachableCut_iff f v).mpr ⟨v, Or.inr ⟨hv_nt, hpos⟩, .refl⟩)
  have hbal := preflow_cut_balance f hS_cut
  have hsum_e : ∑ v ∈ (Finset.univ \ S).erase N.t, f.excess v = 0 :=
    Finset.sum_eq_zero hexc0
  have hsum_r : ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (f.resCap u v : ℤ) = 0 :=
    Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ by simp [hres0 u hu v hv]
  have hval : f.excess N.t = (N.cutCapacity S : ℤ) := by omega
  refine ⟨⟨hS_cut, fun T hT ↦ ?_⟩, hval⟩
  have hle := preflow_excess_sink_le_cutCapacity f hT
  change N.cutCapacity S ≤ N.cutCapacity T
  omega

/-- For any maximum preflow `f` and any minimum `s`-`t` cut `X`, every overflowing non-sink vertex
lies in `X` and no residual arc crosses out of `X`. -/
theorem preflow_tight_on_isMinCut [DecidableEq V] {N : Network V} {f : N.Preflow}
    (hf : IsMaxPreflow f) {X : Finset V} (hX : N.IsMinCut X) :
    (∀ v ∈ (Finset.univ \ X).erase N.t, f.excess v = 0) ∧
      (∀ u ∈ X, ∀ v ∈ Finset.univ \ X, f.resCap u v = 0) := by
  obtain ⟨hS_min, hval⟩ := isMinCut_preflowSourceReachableCut hf
  have hcap_eq : N.cutCapacity X = N.cutCapacity (preflowSourceReachableCut f) :=
    le_antisymm (hX.2 _ hS_min.1) (hS_min.2 _ hX.1)
  have hbal := preflow_cut_balance f hX.1
  have hexc_nn : ∀ v ∈ (Finset.univ \ X).erase N.t, 0 ≤ f.excess v := fun v hv ↦
    f.excess_nonneg fun hs ↦ (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hv)).2 (hs ▸ hX.1.1)
  have hsum_e_nn : 0 ≤ ∑ v ∈ (Finset.univ \ X).erase N.t, f.excess v :=
    Finset.sum_nonneg hexc_nn
  have hsum_r_nn : 0 ≤ ∑ u ∈ X, ∑ v ∈ Finset.univ \ X, (f.resCap u v : ℤ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
  have hsum_e0 : ∑ v ∈ (Finset.univ \ X).erase N.t, f.excess v = 0 := by omega
  have hsum_r0 : ∑ u ∈ X, ∑ v ∈ Finset.univ \ X, (f.resCap u v : ℤ) = 0 := by omega
  refine ⟨(Finset.sum_eq_zero_iff_of_nonneg hexc_nn).mp hsum_e0, fun u hu v hv ↦ ?_⟩
  have hinner : ∑ b ∈ Finset.univ \ X, (f.resCap u b : ℤ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ Int.natCast_nonneg _).mp hsum_r0 u hu
  have hpt : (f.resCap u v : ℤ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ Int.natCast_nonneg _).mp hinner v hv
  exact Int.ofNat.inj hpt

/-- **Preflow source-side cut equals `minimalMinCut N`** (`main.tex:585-590`): for every maximum
preflow `f`, `preflowSourceReachableCut f` is the unique inclusion-minimal minimum `s`-`t` cut. -/
theorem preflowSourceReachableCut_eq_minimalMinCut [DecidableEq V] {N : Network V}
    (hst : N.s ≠ N.t) {f : N.Preflow} (hf : IsMaxPreflow f) :
    preflowSourceReachableCut f = minimalMinCut N := by
  obtain ⟨hS_min, _⟩ := isMinCut_preflowSourceReachableCut hf
  refine eq_minimalMinCut_of_subset_all hst hS_min fun X hX v hv ↦ ?_
  obtain ⟨hexc0, hres0⟩ := preflow_tight_on_isMinCut hf hX
  rcases (mem_preflowSourceReachableCut_iff f v).mp hv with ⟨u, hu, hreach⟩
  have huX : u ∈ X := by
    rcases hu with rfl | ⟨hnt, hpos⟩
    · exact hX.1.1
    · by_contra hu_notX
      have hmem : u ∈ (Finset.univ \ X).erase N.t :=
        Finset.mem_erase.mpr ⟨hnt, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_notX⟩⟩
      have := hexc0 u hmem
      omega
  clear hv
  induction hreach with
  | refl => exact huX
  | @tail a b _ hab ih =>
    by_contra hbX
    have hb_sdiff : b ∈ Finset.univ \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbX⟩
    have h0 := hres0 a ih b hb_sdiff
    omega

/-- **Preflow sink-side cut complement equals `maximalMinCut N`** (`main.tex:585-590`): for every
maximum preflow `f`, `univ \ preflowRevReachableCut f` is the unique inclusion-maximal minimum
`s`-`t` cut. -/
theorem preflow_compl_revReachableCut_eq_maximalMinCut [DecidableEq V] {N : Network V}
    (hst : N.s ≠ N.t) {f : N.Preflow} (hf : IsMaxPreflow f) :
    Finset.univ \ preflowRevReachableCut f = maximalMinCut N := by
  let U := Finset.univ \ preflowRevReachableCut f
  have hU_cut : N.IsCut U := by
    refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [mem_preflowRevReachableCut_iff]
      exact hf N.s (Or.inl rfl)
    · intro ht
      exact (Finset.mem_sdiff.mp ht).2 ((mem_preflowRevReachableCut_iff f N.t).mpr .refl)
  have hres0 : ∀ u ∈ U, ∀ v ∈ Finset.univ \ U, f.resCap u v = 0 := by
    intro u hu v hv
    have hv_rev : f.ResReachable v N.t := by
      rw [Finset.mem_sdiff] at hv
      have hnot : ¬ (v ∉ preflowRevReachableCut f) := fun h ↦
        hv.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
      exact (mem_preflowRevReachableCut_iff f v).mp (not_not.mp hnot)
    by_contra hpos
    exact (Finset.mem_sdiff.mp hu).2
      ((mem_preflowRevReachableCut_iff f u).mpr (.head (Nat.pos_of_ne_zero hpos) hv_rev))
  have hexc0 : ∀ v ∈ (Finset.univ \ U).erase N.t, f.excess v = 0 := by
    intro v hv
    have hv_nt : v ≠ N.t := (Finset.mem_erase.mp hv).1
    have hv_notU : v ∉ U := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv).2).2
    have hv_ns : v ≠ N.s := fun hs ↦ hv_notU (hs ▸ hU_cut.1)
    have hv_rev : f.ResReachable v N.t := by
      have hnot : ¬ (v ∉ preflowRevReachableCut f) := fun h ↦
        hv_notU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
      exact (mem_preflowRevReachableCut_iff f v).mp (not_not.mp hnot)
    have hnn : 0 ≤ f.excess v := f.excess_nonneg hv_ns
    by_contra hne
    exact hf v (Or.inr ⟨hv_nt, lt_of_le_of_ne hnn (Ne.symm hne)⟩) hv_rev
  have hbal := preflow_cut_balance f hU_cut
  have hsum_e : ∑ v ∈ (Finset.univ \ U).erase N.t, f.excess v = 0 := Finset.sum_eq_zero hexc0
  have hsum_r : ∑ u ∈ U, ∑ v ∈ Finset.univ \ U, (f.resCap u v : ℤ) = 0 :=
    Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ by simp [hres0 u hu v hv]
  have hU_min : N.IsMinCut U := ⟨hU_cut, fun T hT ↦ by
    have hle := preflow_excess_sink_le_cutCapacity f hT
    omega⟩
  refine eq_maximalMinCut_of_all_subset hst hU_min fun X hX v hvX ↦ ?_
  obtain ⟨_, hX_res0⟩ := preflow_tight_on_isMinCut hf hX
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
  intro hv_rev
  have hreach : f.ResReachable v N.t := (mem_preflowRevReachableCut_iff f v).mp hv_rev
  have hstay : ∀ w, f.ResReachable v w → w ∈ X := by
    intro w hr
    induction hr with
    | refl => exact hvX
    | @tail a b _ hab ih =>
      by_contra hbX
      have hb_sdiff : b ∈ Finset.univ \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbX⟩
      have h0 := hX_res0 a ih b hb_sdiff
      omega
  exact hX.1.2 (hstay N.t hreach)

/-- **Determinism across arbitrary maximum preflows** (`main.tex:585-591`): any two maximum
preflows `f₁, f₂` (e.g. from a non-deterministic parallel max-flow algorithm) produce the exact
same source-side cut `S_r`, sink-side cut `T_r`, and maximum flow value `excess t`. -/
theorem preflow_cuts_deterministic {N : Network V} (hst : N.s ≠ N.t)
    {f₁ f₂ : N.Preflow} (hf₁ : IsMaxPreflow f₁) (hf₂ : IsMaxPreflow f₂) :
    preflowSourceReachableCut f₁ = preflowSourceReachableCut f₂ ∧
      preflowRevReachableCut f₁ = preflowRevReachableCut f₂ ∧
      f₁.excess N.t = f₂.excess N.t := by
  classical
  have hS1 := preflowSourceReachableCut_eq_minimalMinCut hst hf₁
  have hS2 := preflowSourceReachableCut_eq_minimalMinCut hst hf₂
  have hT1 := preflow_compl_revReachableCut_eq_maximalMinCut hst hf₁
  have hT2 := preflow_compl_revReachableCut_eq_maximalMinCut hst hf₂
  have hv1 := (isMinCut_preflowSourceReachableCut hf₁).2
  have hv2 := (isMinCut_preflowSourceReachableCut hf₂).2
  refine ⟨hS1.trans hS2.symm, ?_, ?_⟩
  · ext v
    have heq : (v ∈ Finset.univ \ preflowRevReachableCut f₁) ↔
        (v ∈ Finset.univ \ preflowRevReachableCut f₂) := by rw [hT1, hT2]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at heq
    tauto
  · rw [hv1, hv2, hS1, hS2]

end FlowAndPreflowDeterminism

/-! ### Part C: Lawler Hypergraph Flow Network (`main.tex:536, 573-591`) -/

section LawlerReduction

/-- Vertex type of the Lawler directed flow network associated to a hypergraph `H = (V, E)`:
super-source, super-sink, original vertices, and split hyperedge entry and exit nodes. -/
inductive LawlerNode (V E : Type*) where
  /-- Super-source connected to source terminals `S`. -/
  | source
  /-- Super-sink connected from sink terminals `T`. -/
  | sink
  /-- Original hypergraph vertex `v ∈ V`. -/
  | orig (v : V)
  /-- Hyperedge entry node `e_in` for `e ∈ E`. -/
  | edgeIn (e : E)
  /-- Hyperedge exit node `e_out` for `e ∈ E`. -/
  | edgeOut (e : E)
  deriving DecidableEq

/-- Explicit equivalence witnessing `Fintype (LawlerNode V E)` from `Fintype V` and `Fintype E`. -/
def lawlerNodeEquiv (V E : Type*) :
    LawlerNode V E ≃ Unit ⊕ Unit ⊕ V ⊕ E ⊕ E where
  toFun
    | .source => .inl ()
    | .sink => .inr (.inl ())
    | .orig v => .inr (.inr (.inl v))
    | .edgeIn e => .inr (.inr (.inr (.inl e)))
    | .edgeOut e => .inr (.inr (.inr (.inr e)))
  invFun
    | .inl () => .source
    | .inr (.inl ()) => .sink
    | .inr (.inr (.inl v)) => .orig v
    | .inr (.inr (.inr (.inl e))) => .edgeIn e
    | .inr (.inr (.inr (.inr e))) => .edgeOut e
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨⟩ | v | e | e <;> rfl

instance instFintypeLawlerNode {V E : Type*} [Fintype V] [Fintype E] :
    Fintype (LawlerNode V E) :=
  Fintype.ofEquiv _ (lawlerNodeEquiv V E).symm

variable {V E : Type*}

/-- Valid hypergraph `S`-`T` cut: a vertex subset `X ⊆ V(H)` containing `S` and disjoint from `T`
(`main.tex:573-576`). -/
def IsHypergraphSTCut (H : WeightedHypergraph V E) (S T X : Finset V) : Prop :=
  S ⊆ X ∧ X ⊆ H.verts ∧ Disjoint X T

/-- Characterization of `IsHypergraphSTCut`. -/
theorem isHypergraphSTCut_iff (H : WeightedHypergraph V E) (S T X : Finset V) :
    IsHypergraphSTCut H S T X ↔ S ⊆ X ∧ X ⊆ H.verts ∧ Disjoint X T :=
  Iff.rfl

/-- Minimum hypergraph `S`-`T` cut minimizing `H.hypergraphCut` (`main.tex:573, 588`). -/
def IsHypergraphMinSTCut [DecidableEq V] (H : WeightedHypergraph V E) (S T X : Finset V) : Prop :=
  IsHypergraphSTCut H S T X ∧ ∀ Y, IsHypergraphSTCut H S T Y → H.hypergraphCut X ≤ H.hypergraphCut Y

/-- Characterization of `IsHypergraphMinSTCut`. -/
theorem isHypergraphMinSTCut_iff [DecidableEq V] (H : WeightedHypergraph V E)
    (S T X : Finset V) :
    IsHypergraphMinSTCut H S T X ↔
      IsHypergraphSTCut H S T X ∧
        ∀ Y, IsHypergraphSTCut H S T Y → H.hypergraphCut X ≤ H.hypergraphCut Y :=
  Iff.rfl

/-- Strictly dominating "infinite" arc capacity `1 + ∑_{e ∈ E} ω(e)` for the Lawler network. -/
def lawlerBigM (H : WeightedHypergraph V E) : ℕ :=
  1 + H.setEdgeWeight H.edges

/-- Lawler directed flow network for computing minimum `S`-`T` hypergraph cuts of `H`
(`main.tex:536, 573-574`). -/
def lawlerNetwork [DecidableEq V] [DecidableEq E] (H : WeightedHypergraph V E) (S T : Finset V) :
    Network (LawlerNode V E) where
  s := .source
  t := .sink
  cap x y :=
    match x, y with
    | .source, .orig v => if v ∈ S then lawlerBigM H else 0
    | .orig v, .sink => if v ∈ T then lawlerBigM H else 0
    | .orig v, .edgeIn e => if e ∈ H.edges ∧ v ∈ H.inc e then lawlerBigM H else 0
    | .edgeOut e, .orig v => if e ∈ H.edges ∧ v ∈ H.inc e then lawlerBigM H else 0
    | .edgeIn e₁, .edgeOut e₂ => if e₁ = e₂ ∧ e₁ ∈ H.edges then H.edgeWeight e₁ else 0
    | _, _ => 0

/-- Source and sink of `lawlerNetwork` are distinct. -/
theorem lawlerNetwork_source_ne_sink [DecidableEq V] [DecidableEq E]
    (H : WeightedHypergraph V E) (S T : Finset V) :
    (lawlerNetwork H S T).s ≠ (lawlerNetwork H S T).t := by
  intro h
  cases h

/-- Canonical lift of a hypergraph `S`-`T` cut `X` to an `s`-`t` cut of `lawlerNetwork H S T`. -/
noncomputable def liftCutToLawler [Fintype V] [Fintype E] [DecidableEq V]
    (H : WeightedHypergraph V E) (X : Finset V) : Finset (LawlerNode V E) :=
  @Finset.filter (LawlerNode V E)
    (fun node ↦
      match node with
      | .source => True
      | .sink => False
      | .orig v => v ∈ X
      | .edgeIn e => (H.inc e ∩ X).Nonempty
      | .edgeOut e => e ∈ H.edges ∧ H.inc e ⊆ X)
    (Classical.decPred _) Finset.univ

/-- Projection of a Lawler network cut `U` back to hypergraph vertices `V(H)`. -/
def projLawlerCut [DecidableEq V] [DecidableEq E] (H : WeightedHypergraph V E)
    (U : Finset (LawlerNode V E)) : Finset V :=
  H.verts.filter fun v ↦ LawlerNode.orig v ∈ U

/-- Membership characterization of `projLawlerCut`. -/
theorem mem_projLawlerCut_iff [DecidableEq V] [DecidableEq E] (H : WeightedHypergraph V E)
    (U : Finset (LawlerNode V E)) (v : V) :
    v ∈ projLawlerCut H U ↔ v ∈ H.verts ∧ LawlerNode.orig v ∈ U :=
  Finset.mem_filter

private theorem mem_liftCutToLawler_iff [Fintype V] [Fintype E] [DecidableEq V]
    (H : WeightedHypergraph V E) (X : Finset V) (node : LawlerNode V E) :
    node ∈ liftCutToLawler H X ↔
      match node with
      | .source => True
      | .sink => False
      | .orig v => v ∈ X
      | .edgeIn e => (H.inc e ∩ X).Nonempty
      | .edgeOut e => e ∈ H.edges ∧ H.inc e ⊆ X := by
  classical
  simp [liftCutToLawler]

/-- Lifting and projecting a vertex subset `X ⊆ V(H)` recovers `X`. -/
theorem projLawlerCut_liftCut [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : WeightedHypergraph V E) {X : Finset V} (hX : X ⊆ H.verts) :
    projLawlerCut H (liftCutToLawler H X) = X := by
  ext v
  rw [mem_projLawlerCut_iff, mem_liftCutToLawler_iff]
  exact ⟨fun h ↦ h.2, fun hv ↦ ⟨hX hv, hv⟩⟩

/-- Lifting any hypergraph `S`-`T` cut produces an `s`-`t` cut of `lawlerNetwork H S T`. -/
theorem isCut_liftCutToLawler [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : WeightedHypergraph V E) (S T X : Finset V) :
    (lawlerNetwork H S T).IsCut (liftCutToLawler H X) := by
  refine ⟨?_, ?_⟩
  · change LawlerNode.source ∈ liftCutToLawler H X
    rw [mem_liftCutToLawler_iff]
    trivial
  · change LawlerNode.sink ∉ liftCutToLawler H X
    rw [mem_liftCutToLawler_iff]
    exact id

/-- Every hypergraph cut weight is strictly smaller than `lawlerBigM H`. -/
theorem hypergraphCut_lt_lawlerBigM [DecidableEq V] (H : WeightedHypergraph V E) (X : Finset V) :
    H.hypergraphCut X < lawlerBigM H := by
  rw [H.hypergraphCut_eq_sum, lawlerBigM, H.setEdgeWeight_eq_sum]
  have hle : (∑ e ∈ H.edges with (H.inc e ∩ X).Nonempty ∧ (H.inc e \ X).Nonempty,
      H.edgeWeight e) ≤ ∑ e ∈ H.edges, H.edgeWeight e :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  omega

/-- **Exact cut-capacity preservation under Lawler lift** (`main.tex:536, 573`): for every valid
hypergraph `S`-`T` cut `X`, the cut capacity of `liftCutToLawler H X` in `lawlerNetwork H S T`
equals `H.hypergraphCut X`. -/
theorem lawler_cutCapacity_liftCut [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : WeightedHypergraph V E) {S T X : Finset V} (hX : IsHypergraphSTCut H S T X) :
    (lawlerNetwork H S T).cutCapacity (liftCutToLawler H X) = H.hypergraphCut X := by
  unfold Network.cutCapacity
  let U := liftCutToLawler H X
  have hmemU := mem_liftCutToLawler_iff H X
  have hpair : (∑ u ∈ U, ∑ v ∈ Finset.univ \ U, (lawlerNetwork H S T).cap u v) =
      ∑ u : LawlerNode V E, ∑ v : LawlerNode V E,
        if u ∈ U ∧ v ∉ U then (lawlerNetwork H S T).cap u v else 0 := by
    have hinner : ∀ u ∈ U,
        (∑ v ∈ Finset.univ \ U, (lawlerNetwork H S T).cap u v) =
          ∑ v : LawlerNode V E, if u ∈ U ∧ v ∉ U then (lawlerNetwork H S T).cap u v else 0 := by
      intro u hu
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext v
      simp [hu]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_subset (Finset.subset_univ U)]
    intro u _ hu
    exact Finset.sum_eq_zero fun v _ ↦ by simp [hu]
  change (∑ u ∈ U, ∑ v ∈ Finset.univ \ U, (lawlerNetwork H S T).cap u v) = H.hypergraphCut X
  rw [hpair]
  have hzero_other : ∀ u : LawlerNode V E,
      (∑ v : LawlerNode V E,
        if u ∈ U ∧ v ∉ U then (lawlerNetwork H S T).cap u v else 0) =
      match u with
      | .edgeIn e =>
        if e ∈ H.edges ∧ (H.inc e ∩ X).Nonempty ∧ (H.inc e \ X).Nonempty then H.edgeWeight e else 0
      | _ => 0 := by
    intro u
    cases u with
    | source =>
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      cases v with
      | orig w =>
        simp only [lawlerNetwork]
        by_cases h1 : LawlerNode.source ∈ U ∧ LawlerNode.orig w ∉ U
        · by_cases h2 : w ∈ S
          · exfalso
            exact h1.2 ((hmemU (.orig w)).mpr (hX.1 h2))
          · simp [h1, h2]
        · simp [h1]
      | _ => simp [lawlerNetwork]
    | sink =>
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      simp [lawlerNetwork]
    | orig w =>
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      cases v with
      | sink =>
        simp only [lawlerNetwork]
        by_cases h1 : LawlerNode.orig w ∈ U ∧ LawlerNode.sink ∉ U
        · by_cases h2 : w ∈ T
          · exfalso
            have hwX : w ∈ X := (hmemU (.orig w)).mp h1.1
            exact Finset.disjoint_left.mp hX.2.2 hwX h2
          · simp [h1, h2]
        · simp [h1]
      | edgeIn e =>
        simp only [lawlerNetwork]
        by_cases h1 : LawlerNode.orig w ∈ U ∧ LawlerNode.edgeIn e ∉ U
        · by_cases h2 : e ∈ H.edges ∧ w ∈ H.inc e
          · exfalso
            have hwX : w ∈ X := (hmemU (.orig w)).mp h1.1
            exact h1.2 ((hmemU (.edgeIn e)).mpr ⟨w, Finset.mem_inter.mpr ⟨h2.2, hwX⟩⟩)
          · simp [h1, h2]
        · simp [h1]
      | _ => simp [lawlerNetwork]
    | edgeOut e =>
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      cases v with
      | orig w =>
        simp only [lawlerNetwork]
        by_cases h1 : LawlerNode.edgeOut e ∈ U ∧ LawlerNode.orig w ∉ U
        · by_cases h2 : e ∈ H.edges ∧ w ∈ H.inc e
          · exfalso
            have heX : e ∈ H.edges ∧ H.inc e ⊆ X := (hmemU (.edgeOut e)).mp h1.1
            exact h1.2 ((hmemU (.orig w)).mpr (heX.2 h2.2))
          · simp [h1, h2]
        · simp [h1]
      | _ => simp [lawlerNetwork]
    | edgeIn e =>
      rw [Finset.sum_eq_single (.edgeOut e)]
      · simp only [lawlerNetwork, true_and]
        have hcut_iff : (LawlerNode.edgeIn e ∈ U ∧ LawlerNode.edgeOut e ∉ U ∧ e ∈ H.edges) ↔
            (e ∈ H.edges ∧ (H.inc e ∩ X).Nonempty ∧ (H.inc e \ X).Nonempty) := by
          rw [hmemU, hmemU]
          constructor
          · rintro ⟨hin, hout, he⟩
            have hnotSub : ¬ H.inc e ⊆ X := fun hs ↦ hout ⟨he, hs⟩
            rw [Finset.not_subset] at hnotSub
            obtain ⟨w, hwe, hwX⟩ := hnotSub
            exact ⟨he, hin, ⟨w, Finset.mem_sdiff.mpr ⟨hwe, hwX⟩⟩⟩
          · rintro ⟨he, hin, ⟨w, hw⟩⟩
            rw [Finset.mem_sdiff] at hw
            exact ⟨hin, fun h ↦ hw.2 (h.2 hw.1), he⟩
        by_cases hcut : e ∈ H.edges ∧ (H.inc e ∩ X).Nonempty ∧ (H.inc e \ X).Nonempty
        · have hleft := hcut_iff.mpr hcut
          simp [hcut, hleft.1, hleft.2.1]
        · simp only [hcut, ↓reduceIte]
          by_cases h1 : LawlerNode.edgeIn e ∈ U ∧ LawlerNode.edgeOut e ∉ U
          · by_cases h2 : e ∈ H.edges
            · exact absurd (hcut_iff.mp ⟨h1.1, h1.2, h2⟩) hcut
            · simp [h1, h2]
          · simp [h1]
      · intro v _ hv
        cases v with
        | edgeOut e₂ =>
          have hne : e ≠ e₂ := fun h ↦ hv (h ▸ rfl)
          simp [lawlerNetwork, hne]
        | _ => simp [lawlerNetwork]
      · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hzero_other]
  have hsum_inj :
      (∑ u : LawlerNode V E,
        match u with
        | .edgeIn e =>
          if e ∈ H.edges ∧ (H.inc e ∩ X).Nonempty ∧ (H.inc e \ X).Nonempty then H.edgeWeight e
          else 0
        | _ => 0) =
      ∑ e : E,
        if e ∈ H.edges ∧ (H.inc e ∩ X).Nonempty ∧ (H.inc e \ X).Nonempty then H.edgeWeight e
        else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image LawlerNode.edgeIn))]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ LawlerNode.edgeIn.inj h)]
    · intro u _ hu
      cases u with
      | edgeIn e => exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ e)) hu
      | _ => rfl
  rw [hsum_inj, H.hypergraphCut_eq_sum, Finset.sum_filter,
    ← Finset.sum_subset (Finset.subset_univ H.edges)]
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    simp [he]
  · intro e _ he
    simp [he]

/-- **Cut projection bound for finite-capacity Lawler cuts** (`main.tex:536, 573`): any `s`-`t` cut
`U` of `lawlerNetwork H S T` with capacity strictly below `lawlerBigM H` projects to a valid
hypergraph `S`-`T` cut `projLawlerCut H U` of weight at most `cutCapacity U`. -/
theorem lawler_hypergraphCut_proj_le [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : WeightedHypergraph V E) {S T : Finset V} (hS : S ⊆ H.verts)
    {U : Finset (LawlerNode V E)} (hU : (lawlerNetwork H S T).IsCut U)
    (hlt : (lawlerNetwork H S T).cutCapacity U < lawlerBigM H) :
    IsHypergraphSTCut H S T (projLawlerCut H U) ∧
      H.hypergraphCut (projLawlerCut H U) ≤ (lawlerNetwork H S T).cutCapacity U := by
  have harc_le : ∀ x ∈ U, ∀ y ∉ U, (lawlerNetwork H S T).cap x y < lawlerBigM H := by
    intro x hx y hy
    have hle : (lawlerNetwork H S T).cap x y ≤ (lawlerNetwork H S T).cutCapacity U := by
      unfold Network.cutCapacity
      have h1 : (lawlerNetwork H S T).cap x y ≤
          ∑ v ∈ Finset.univ \ U, (lawlerNetwork H S T).cap x v :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩)
      have h2 : (∑ v ∈ Finset.univ \ U, (lawlerNetwork H S T).cap x v) ≤
          ∑ u ∈ U, ∑ v ∈ Finset.univ \ U, (lawlerNetwork H S T).cap u v :=
        Finset.single_le_sum (f := fun u ↦ ∑ v ∈ Finset.univ \ U, (lawlerNetwork H S T).cap u v)
          (fun _ _ ↦ Nat.zero_le _) hx
      exact le_trans h1 h2
    omega
  have hS_sub : S ⊆ projLawlerCut H U := by
    intro v hv
    rw [mem_projLawlerCut_iff]
    refine ⟨hS hv, ?_⟩
    by_contra hvU
    have hcap := harc_le .source hU.1 (.orig v) hvU
    simp [lawlerNetwork, hv] at hcap
  have hT_disj : Disjoint (projLawlerCut H U) T := by
    rw [Finset.disjoint_left]
    intro v hv hvT
    have hvU : LawlerNode.orig v ∈ U := ((mem_projLawlerCut_iff H U v).mp hv).2
    have hcap := harc_le (.orig v) hvU .sink hU.2
    simp [lawlerNetwork, hvT] at hcap
  refine ⟨⟨hS_sub, Finset.filter_subset _ _, hT_disj⟩, ?_⟩
  let cutE := H.edges.filter fun e ↦
    (H.inc e ∩ projLawlerCut H U).Nonempty ∧ (H.inc e \ projLawlerCut H U).Nonempty
  have hcut_arcs : ∀ e ∈ cutE, LawlerNode.edgeIn e ∈ U ∧ LawlerNode.edgeOut e ∉ U := by
    intro e he
    have hmem := Finset.mem_filter.mp he
    obtain ⟨u, hu⟩ := hmem.2.1
    obtain ⟨w, hw⟩ := hmem.2.2
    rw [Finset.mem_inter, mem_projLawlerCut_iff] at hu
    rw [Finset.mem_sdiff, mem_projLawlerCut_iff] at hw
    have hw_notU : LawlerNode.orig w ∉ U := fun h ↦
      hw.2 ⟨H.inc_subset_verts hmem.1 hw.1, h⟩
    refine ⟨?_, ?_⟩
    · by_contra hin
      have hcap := harc_le (.orig u) hu.2.2 (.edgeIn e) hin
      simp [lawlerNetwork, hmem.1, hu.1] at hcap
    · intro hout
      have hcap := harc_le (.edgeOut e) hout (.orig w) hw_notU
      simp [lawlerNetwork, hmem.1, hw.1] at hcap
  rw [H.hypergraphCut_eq_sum]
  unfold Network.cutCapacity
  have hsub : cutE.image LawlerNode.edgeIn ⊆ U := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
    exact (hcut_arcs e he).1
  calc ∑ e ∈ cutE, H.edgeWeight e
      = ∑ e ∈ cutE, (lawlerNetwork H S T).cap (.edgeIn e) (.edgeOut e) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        simp [lawlerNetwork, (Finset.mem_filter.mp he).1]
    _ ≤ ∑ e ∈ cutE, ∑ v ∈ Finset.univ \ U, (lawlerNetwork H S T).cap (.edgeIn e) v := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hcut_arcs e he).2⟩)
    _ = ∑ u ∈ cutE.image LawlerNode.edgeIn, ∑ v ∈ Finset.univ \ U,
          (lawlerNetwork H S T).cap u v := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ LawlerNode.edgeIn.inj h)]
    _ ≤ ∑ u ∈ U, ∑ v ∈ Finset.univ \ U, (lawlerNetwork H S T).cap u v :=
        Finset.sum_le_sum_of_subset hsub

/-- **Lawler projection of `minimalMinCut` is the unique inclusion-minimal hypergraph min-cut**
(`main.tex:585-591`). -/
theorem lawler_proj_minimalMinCut_is_minimal [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : WeightedHypergraph V E) {S T : Finset V} (hS : S ⊆ H.verts) (hST : Disjoint S T) :
    let Xmin := projLawlerCut H (minimalMinCut (lawlerNetwork H S T))
    IsHypergraphMinSTCut H S T Xmin ∧ ∀ Y, IsHypergraphMinSTCut H S T Y → Xmin ⊆ Y := by
  intro Xmin
  have hst := lawlerNetwork_source_ne_sink H S T
  have hmin := isMinCut_minimalMinCut (N := lawlerNetwork H S T) hst
  have hS_cut : IsHypergraphSTCut H S T S := ⟨Finset.Subset.refl _, hS, hST⟩
  have hcap_lt : (lawlerNetwork H S T).cutCapacity (minimalMinCut (lawlerNetwork H S T)) <
      lawlerBigM H := by
    have hle := hmin.2 (liftCutToLawler H S) (isCut_liftCutToLawler H S T S)
    rw [lawler_cutCapacity_liftCut H hS_cut] at hle
    exact lt_of_le_of_lt hle (hypergraphCut_lt_lawlerBigM H S)
  obtain ⟨hXmin_st, hXmin_le⟩ := lawler_hypergraphCut_proj_le H hS hmin.1 hcap_lt
  have hXmin_min : IsHypergraphMinSTCut H S T Xmin := by
    refine ⟨hXmin_st, fun Y hY ↦ ?_⟩
    have hle := hmin.2 (liftCutToLawler H Y) (isCut_liftCutToLawler H S T Y)
    rw [lawler_cutCapacity_liftCut H hY] at hle
    exact le_trans hXmin_le hle
  refine ⟨hXmin_min, fun Y hY ↦ ?_⟩
  have hY_net_min : (lawlerNetwork H S T).IsMinCut (liftCutToLawler H Y) := by
    refine ⟨isCut_liftCutToLawler H S T Y, fun U hU ↦ ?_⟩
    rw [lawler_cutCapacity_liftCut H hY.1]
    by_cases hUlt : (lawlerNetwork H S T).cutCapacity U < lawlerBigM H
    · obtain ⟨hU_st, hU_le⟩ := lawler_hypergraphCut_proj_le H hS hU hUlt
      exact le_trans (hY.2 _ hU_st) hU_le
    · exact le_of_lt (lt_of_lt_of_le (hypergraphCut_lt_lawlerBigM H Y) (not_lt.mp hUlt))
  have hsub := minimalMinCut_subset hY_net_min
  intro v hv
  have hv' := (mem_projLawlerCut_iff H _ v).mp hv
  exact (mem_liftCutToLawler_iff H Y (.orig v)).mp (hsub hv'.2)

/-- **Lawler projection of `maximalMinCut` is the unique inclusion-maximal hypergraph min-cut**
(`main.tex:585-591`). -/
theorem lawler_proj_maximalMinCut_is_maximal [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : WeightedHypergraph V E) {S T : Finset V} (hS : S ⊆ H.verts) (hST : Disjoint S T) :
    let Xmax := projLawlerCut H (maximalMinCut (lawlerNetwork H S T))
    IsHypergraphMinSTCut H S T Xmax ∧ ∀ Y, IsHypergraphMinSTCut H S T Y → Y ⊆ Xmax := by
  intro Xmax
  have hst := lawlerNetwork_source_ne_sink H S T
  have hmax := isMinCut_maximalMinCut (N := lawlerNetwork H S T) hst
  have hS_cut : IsHypergraphSTCut H S T S := ⟨Finset.Subset.refl _, hS, hST⟩
  have hcap_lt : (lawlerNetwork H S T).cutCapacity (maximalMinCut (lawlerNetwork H S T)) <
      lawlerBigM H := by
    have hle := hmax.2 (liftCutToLawler H S) (isCut_liftCutToLawler H S T S)
    rw [lawler_cutCapacity_liftCut H hS_cut] at hle
    exact lt_of_le_of_lt hle (hypergraphCut_lt_lawlerBigM H S)
  obtain ⟨hXmax_st, hXmax_le⟩ := lawler_hypergraphCut_proj_le H hS hmax.1 hcap_lt
  have hXmax_min : IsHypergraphMinSTCut H S T Xmax := by
    refine ⟨hXmax_st, fun Y hY ↦ ?_⟩
    have hle := hmax.2 (liftCutToLawler H Y) (isCut_liftCutToLawler H S T Y)
    rw [lawler_cutCapacity_liftCut H hY] at hle
    exact le_trans hXmax_le hle
  refine ⟨hXmax_min, fun Y hY ↦ ?_⟩
  have hY_net_min : (lawlerNetwork H S T).IsMinCut (liftCutToLawler H Y) := by
    refine ⟨isCut_liftCutToLawler H S T Y, fun U hU ↦ ?_⟩
    rw [lawler_cutCapacity_liftCut H hY.1]
    by_cases hUlt : (lawlerNetwork H S T).cutCapacity U < lawlerBigM H
    · obtain ⟨hU_st, hU_le⟩ := lawler_hypergraphCut_proj_le H hS hU hUlt
      exact le_trans (hY.2 _ hU_st) hU_le
    · exact le_of_lt (lt_of_lt_of_le (hypergraphCut_lt_lawlerBigM H Y) (not_lt.mp hUlt))
  have hsub := subset_maximalMinCut hY_net_min
  intro v hvY
  rw [mem_projLawlerCut_iff]
  exact ⟨hY.1.2.1 hvY, hsub ((mem_liftCutToLawler_iff H Y (.orig v)).mpr hvY)⟩

/-- **Cut monotonicity under terminal-set growth** (`main.tex:573`): growing terminal sets
`S ⊆ S'`, `T ⊆ T'` (with `S' ⊆ V(H)` disjoint from `T'`) can only increase the minimum `S`-`T`
hypergraph cut weight. -/
theorem hypergraph_minCut_mono_terminals [DecidableEq V] (H : WeightedHypergraph V E)
    {S T S' T' X X' : Finset V} (hSS' : S ⊆ S') (hTT' : T ⊆ T')
    (hX : IsHypergraphMinSTCut H S T X) (hX' : IsHypergraphMinSTCut H S' T' X') :
    H.hypergraphCut X ≤ H.hypergraphCut X' := by
  refine hX.2 X' ⟨hSS'.trans hX'.1.1, hX'.1.2.1, ?_⟩
  exact Finset.disjoint_of_subset_right hTT' hX'.1.2.2

end LawlerReduction

/-! ### Part D: Piercing, Termination Check Bug/Fix & Algorithm 3 Determinism -/

section PiercingAndFlowCutter

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM

/-- Boundary vertices of a bipartition cut `C`: vertices in `V(H)` incident to at least one
hyperedge cut by `C` (`main.tex:599`). -/
def cutBoundaryVertices {V E : Type*} [DecidableEq V] (H : WeightedHypergraph V E)
    (C : Finset V) : Finset V :=
  H.verts.filter fun v ↦
    ∃ e ∈ H.edges, v ∈ H.inc e ∧ (H.inc e ∩ C).Nonempty ∧ (H.inc e \ C).Nonempty

/-- A posteriori vertex-ID sorting of BFS-discovered boundary piercing candidates via
`Cslib.Algorithms.Lean.TimeM.mergeSort` (`main.tex:600-602`). -/
def boundarySort {V : Type} [LinearOrder V] (discovered : List V) : List V :=
  (mergeSort discovered).ret

/-- **Determinism of boundary piercing candidate ordering** (`main.tex:601-602`): sorting any two
BFS discovery orders (permutations of the same boundary vertex set) produces the exact same
canonical candidate array. -/
theorem boundarySort_perm_invariant {V : Type} [LinearOrder V] {l₁ l₂ : List V}
    (hperm : List.Perm l₁ l₂) : boundarySort l₁ = boundarySort l₂ :=
  ((mergeSort_perm l₁).trans (hperm.trans (mergeSort_perm l₂).symm)).eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) (mergeSort_sorted l₁) (mergeSort_sorted l₂)

/-- Total flow entering a sink terminal set `T` under a preflow `f` (`main.tex:614`). -/
def sinkSetExcess {V : Type*} [Fintype V] {N : Network V} (f : N.Preflow) (T : Finset V) : ℤ :=
  ∑ v ∈ T, f.excess v

/-- **Piercing excess flow jump** (`main.tex:614-615`): adding a vertex `u ∉ T` into the sink
terminal set increases the flow entering the sink set by exactly `f.excess u`. -/
theorem piercing_sink_flow_jump {V : Type*} [Fintype V] [DecidableEq V] {N : Network V}
    (f : N.Preflow) {T : Finset V} {u : V} (hu : u ∉ T) :
    sinkSetExcess f (insert u T) = sinkSetExcess f T + f.excess u := by
  unfold sinkSetExcess
  rw [Finset.sum_insert hu, add_comm]

/-- Post-piercing termination check of the buggy implementation (`main.tex:620-624`): terminates
before flow augmentation whenever `oldCut ≤ flowVal + excessAtPierced`. -/
def postPiercingTerminationCheck (flowVal excessAtPierced oldCut : ℤ) : Bool :=
  decide (oldCut ≤ flowVal + excessAtPierced)

/-- Concrete `Fin 4` network witnessing the post-piercing termination non-determinism bug
(`main.tex:613-625`): `0 → 1` (cap `2`), `1 → 2` (cap `1`), `2 → 3` (cap `1`). -/
def piercingBugNetwork : Network (Fin 4) where
  s := 0
  t := 3
  cap u v :=
    if u = 0 ∧ v = 1 then 2
    else if u = 1 ∧ v = 2 then 1
    else if u = 2 ∧ v = 3 then 1
    else 0

private def piercingBugPreflowWithExcess : piercingBugNetwork.Preflow where
  toFun u v :=
    if u = 0 ∧ v = 1 then 2
    else if u = 1 ∧ v = 2 then 1
    else if u = 2 ∧ v = 3 then 1
    else 0
  le_cap u v := by fin_cases u <;> fin_cases v <;> decide
  out_le_in v hv := by fin_cases v <;> simp_all [piercingBugNetwork]

private def piercingBugPreflowZeroExcess : piercingBugNetwork.Preflow where
  toFun u v :=
    if u = 0 ∧ v = 1 then 1
    else if u = 1 ∧ v = 2 then 1
    else if u = 2 ∧ v = 3 then 1
    else 0
  le_cap u v := by fin_cases u <;> fin_cases v <;> decide
  out_le_in v hv := by fin_cases v <;> simp_all [piercingBugNetwork]

/-- **Concrete witness of post-piercing termination non-determinism** (`main.tex:613-625`): on
`piercingBugNetwork` with `oldCut = 2` and pierced node `u = 1`, there exist two valid maximum
preflows `f₁, f₂` with identical sink flow (`1`) and identical residual cuts, yet
`postPiercingTerminationCheck` fires (`true`, skipping augmentation and missing an equal-cut
solution) under `f₁` and does not fire (`false`, continuing to augmentation) under `f₂`. -/
theorem postPiercing_termination_nondeterministic :
    ∃ f₁ f₂ : piercingBugNetwork.Preflow,
      IsMaxPreflow f₁ ∧ IsMaxPreflow f₂ ∧
      f₁.excess piercingBugNetwork.t = f₂.excess piercingBugNetwork.t ∧
      postPiercingTerminationCheck (f₁.excess piercingBugNetwork.t) (f₁.excess 1) 2 = true ∧
      postPiercingTerminationCheck (f₂.excess piercingBugNetwork.t) (f₂.excess 1) 2 = false := by
  refine ⟨piercingBugPreflowWithExcess, piercingBugPreflowZeroExcess, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu hreach
    have h0 : ∀ x, piercingBugPreflowWithExcess.ResReachable x 3 → x = 3 := by
      intro x hr
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | @head a b hab _ ih =>
        subst ih
        exfalso
        fin_cases a <;>
          simp [Network.Preflow.resCap, piercingBugNetwork, piercingBugPreflowWithExcess] at hab
    have hu3 : u = 3 := h0 u hreach
    rcases hu with rfl | ⟨hnt, _⟩
    · exact absurd hu3 (by decide)
    · exact hnt hu3
  · intro u hu hreach
    have h0 : ∀ x, piercingBugPreflowZeroExcess.ResReachable x 3 → x = 3 := by
      intro x hr
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | @head a b hab _ ih =>
        subst ih
        exfalso
        fin_cases a <;>
          simp [Network.Preflow.resCap, piercingBugNetwork, piercingBugPreflowZeroExcess] at hab
    have hu3 : u = 3 := h0 u hreach
    rcases hu with rfl | ⟨hnt, _⟩
    · exact absurd hu3 (by decide)
    · exact hnt hu3
  · simp [Network.Preflow.excess, piercingBugNetwork, piercingBugPreflowWithExcess,
      piercingBugPreflowZeroExcess]
  · simp [postPiercingTerminationCheck, Network.Preflow.excess, piercingBugNetwork,
      piercingBugPreflowWithExcess]
  · simp [postPiercingTerminationCheck, Network.Preflow.excess, piercingBugNetwork,
      piercingBugPreflowZeroExcess]

/-- Arbitrary (possibly non-deterministic) maximum-preflow oracle for hypergraph `H`: for every
pair of terminal sets `(S, T)`, supplies some maximum preflow on `lawlerNetwork H S T`
(`main.tex:541, 583-585`). -/
structure MaxPreflowOracle {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (H : WeightedHypergraph V E) where
  /-- Maximum preflow returned for terminal sets `(S, T)`. -/
  preflow : (S T : Finset V) → (lawlerNetwork H S T).Preflow
  /-- Validity certificate that the returned preflow is maximal. -/
  isMax : ∀ S T, IsMaxPreflow (preflow S T)

/-- Algorithm 3 (`Incremental Bipartitioning`, `pseudocode:flowcutter`, `main.tex:538-552`) with
the fixed pre-piercing termination check (`main.tex:626-628`): parameterized by an arbitrary
maximum-preflow oracle `oracle`, a deterministic piercing selector `pierce`, a balance predicate
`isBalancedSide`, cut bound `oldCut`, and iteration fuel. -/
noncomputable def flowCutterLoop {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (H : WeightedHypergraph V E) (oracle : MaxPreflowOracle H)
    (pierce : Finset V → Finset V → Finset V → Finset V → Option V)
    (isBalancedSide : Finset V → Bool) (oldCut : ℕ) :
    ℕ → Finset V → Finset V → Option (Finset V)
  | 0, _, _ => none
  | fuel + 1, S, T =>
    let f := oracle.preflow S T
    let Sr := projLawlerCut H (preflowSourceReachableCut f)
    let Tr := H.verts \ projLawlerCut H (Finset.univ \ preflowRevReachableCut f)
    let flowVal := (f.excess .sink).toNat
    if oldCut < flowVal then
      none
    else if isBalancedSide Sr then
      some Sr
    else if isBalancedSide (H.verts \ Tr) then
      some (H.verts \ Tr)
    else if oldCut ≤ flowVal then
      none
    else
      match pierce S T Sr Tr with
      | none => none
      | some u =>
        if H.setVertexWeight Sr ≤ H.setVertexWeight Tr then
          flowCutterLoop H oracle pierce isBalancedSide oldCut fuel (insert u Sr) T
        else
          flowCutterLoop H oracle pierce isBalancedSide oldCut fuel S (insert u Tr)

/-- **Full inductive determinism of Algorithm 3 (`Incremental Bipartitioning`)**
(`main.tex:581-591, 626-628`): with the fixed pre-piercing termination check and deterministic
piercing selection, two runs using completely arbitrary (non-deterministic) maximum-preflow
oracles `O₁, O₂` produce the exact same bipartition result. -/
theorem flowCutterLoop_deterministic {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (H : WeightedHypergraph V E) (O₁ O₂ : MaxPreflowOracle H)
    (pierce : Finset V → Finset V → Finset V → Finset V → Option V)
    (isBalancedSide : Finset V → Bool) (oldCut fuel : ℕ) (S T : Finset V) :
    flowCutterLoop H O₁ pierce isBalancedSide oldCut fuel S T =
      flowCutterLoop H O₂ pierce isBalancedSide oldCut fuel S T := by
  induction fuel generalizing S T with
  | zero => rfl
  | succ fuel ih =>
    have hdet := preflow_cuts_deterministic (lawlerNetwork_source_ne_sink H S T)
      (O₁.isMax S T) (O₂.isMax S T)
    have hval : (O₁.preflow S T).excess .sink = (O₂.preflow S T).excess .sink := hdet.2.2
    unfold flowCutterLoop
    dsimp only
    rw [hdet.1, hdet.2.1, hval]
    split_ifs <;> try rfl
    · cases pierce S T _ _ with
      | none => rfl
      | some u => exact ih _ _
    · cases pierce S T _ _ with
      | none => rfl
      | some u => exact ih _ _

end PiercingAndFlowCutter

end Papers.arxiv_2504_12013
