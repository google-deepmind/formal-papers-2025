module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamara Broderick, Ali Jadbabaie, Vanessa
   Lin, Manuel Quintero, Arnab Sarker, Sean R. Sinclair, "Network and Risk Analysis of Surety
   Bonds", arXiv:2511.05691 (v2), https://arxiv.org/abs/2511.05691. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05691.Defs

/-!
# In-Neighbor Topological Layers on Contractor Digraphs

This module formalizes Definition 2 (`\label{def:in-layers}`) and the structural properties of
in-neighbor topological layers `Δ_in^k` illustrated in Figure 5 (`\label{fig:dag_level_sets}`) in
Section 4.1 (`parts/stochastic_process.tex`, lines 139–172 and 188) of `arXiv:2511.05691v2`.

## Main declarations

- `Papers.«arxiv-2511.05691».ContractorNetwork.inLayerSet`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.inLayerFinset`
- `Papers.«arxiv-2511.05691».ContractorNetwork.mem_inLayerSet_iff_exists_arrowWalk`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.mem_inLayerSet_iff_exists_isPath_of_isAcyclic`
- `Papers.«arxiv-2511.05691».ContractorNetwork.inLayerSet_antitone`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.inLayerFinset_ssubset_of_le_maxPathLength`
- `Papers.«arxiv-2511.05691».ContractorNetwork.isPrincipal_of_mem_inLayerSet`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.isPurePrincipal_of_mem_inLayerSet_maxPathLength`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.inLayerSet_eq_empty_of_gt_maxPathLength`

## Source correspondence

- `parts/stochastic_process.tex` (lines 139–172 and 188):
  `\label{fig:dag_level_sets}` and `\label{def:in-layers}`.
- `figures/dag_level_sets.tex`: nested topological level sets
  `Δ_in^1 ⊃ ⋯ ⊃ Δ_in^d` excluding pure obligees.

-/

public section

namespace Papers.arxiv_2511_05691

open Finset

/-! ### 1. In-Neighbor Topological Layers (`def:in-layers`) -/

private lemma arrowWalk_comp_len {V : Type*} {D : Digraph V} {u j : V}
    (p₁ : TauCeti.ArrowWalk D.AdjHom u j) :
    ∀ {i : V} (p₂ : TauCeti.ArrowWalk D.AdjHom j i),
      (p₁.comp p₂).length = p₁.length + p₂.length
  | _, .nil _ => (Nat.add_zero _).symm
  | _, .cons r e => by
    change (p₁.comp r).length + 1 = p₁.length + (r.length + 1)
    rw [arrowWalk_comp_len p₁ r, Nat.add_assoc]

private lemma arrowWalk_split_at {V : Type*} {D : Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    ∀ {k : ℕ}, k ≤ p.length →
      ∃ w : V, ∃ (p₁ : TauCeti.ArrowWalk D.AdjHom u w) (p₂ : TauCeti.ArrowWalk D.AdjHom w v),
        p₁.length = p.length - k ∧ p₂.length = k := by
  induction p with
  | nil =>
    intro k hk
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    exact ⟨u, TauCeti.ArrowWalk.nil (Q := D.AdjHom) u,
      TauCeti.ArrowWalk.nil (Q := D.AdjHom) u, rfl, rfl⟩
  | @cons y z q e ih =>
    intro k hk
    cases k with
    | zero =>
      exact ⟨z, TauCeti.ArrowWalk.cons q e,
        TauCeti.ArrowWalk.nil (Q := D.AdjHom) z, Nat.sub_zero _, rfl⟩
    | succ k =>
      obtain ⟨w, p₁, p₂, hp₁, hp₂⟩ := ih (Nat.le_of_succ_le_succ hk)
      refine ⟨w, p₁, p₂.cons e, ?_, ?_⟩
      · change p₁.length = (TauCeti.ArrowWalk.length q + 1) - (k + 1)
        omega
      · change p₂.length + 1 = k + 1
        omega

namespace ContractorNetwork

section InLayers

variable {V : Type*} [Fintype V] (net : ContractorNetwork V)

/-- Recursive in-neighbor layers `Δ_in^k`, indexed from `Δ_in^0 = V`
with `Δ_in^{k+1} = ⋃_{i ∈ Δ_in^k} δ_in(i)`. -/
def inLayerSet : ℕ → Set V
  | 0 => Set.univ
  | k + 1 => ⋃ i ∈ inLayerSet k, net.digraph.inNeighborSet i

@[simp, grind =]
lemma inLayerSet_zero : net.inLayerSet 0 = Set.univ := by rfl

/-- Step-`k` recursive identity `Δ_in^{k+1} = ⋃_{i ∈ Δ_in^k} δ_in(i)`. -/
lemma inLayerSet_succ (k : ℕ) :
    net.inLayerSet (k + 1) = ⋃ i ∈ net.inLayerSet k, net.digraph.inNeighborSet i := by rfl

/-- First in-neighbor layer `Δ_in^1 = ⋃_{i ∈ V} δ_in(i)`. -/
@[simp]
lemma inLayerSet_one : net.inLayerSet 1 = ⋃ i : V, net.digraph.inNeighborSet i := by
  simp [inLayerSet_succ]

/-- Finite-set counterpart of the `k`-th in-neighbor layer `Δ_in^k`. -/
noncomputable def inLayerFinset : ℕ → Finset V
  | 0 => Finset.univ
  | k + 1 =>
    let _ := Classical.decEq V
    (inLayerFinset k).biUnion net.inNeighborFinset

@[simp, grind =]
lemma inLayerFinset_zero : net.inLayerFinset 0 = Finset.univ := by rfl

lemma inLayerFinset_succ [DecidableEq V] (k : ℕ) :
    net.inLayerFinset (k + 1) = (net.inLayerFinset k).biUnion net.inNeighborFinset := by
  ext j
  simp [inLayerFinset]

@[simp, grind =]
lemma mem_inLayerFinset {k : ℕ} {j : V} :
    j ∈ net.inLayerFinset k ↔ j ∈ net.inLayerSet k := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    simp [inLayerFinset, inLayerSet_succ, ih, Digraph.inNeighborSet_def]

private lemma mem_inLayerSet_add_of_arrowWalk {j i : V}
    (p : TauCeti.ArrowWalk net.digraph.AdjHom j i) :
    ∀ {m : ℕ}, i ∈ net.inLayerSet m → j ∈ net.inLayerSet (p.length + m) := by
  induction p with
  | nil =>
    intro m hi
    simpa using hi
  | @cons y z q e ih =>
    intro m hi
    have hy : y ∈ net.inLayerSet (m + 1) := by
      rw [inLayerSet_succ]
      exact Set.mem_biUnion hi e.1
    have hstep := ih hy
    change j ∈ net.inLayerSet ((TauCeti.ArrowWalk.length q + 1) + m)
    rwa [Nat.add_right_comm]

/-- Directed-walk characterization of `Δ_in^k`: `j ∈ Δ_in^k` if and only
if there exists a directed walk of length `k` from `j` to some node `i ∈ V`. -/
theorem mem_inLayerSet_iff_exists_arrowWalk {k : ℕ} {j : V} :
    j ∈ net.inLayerSet k ↔
      ∃ i : V, ∃ p : TauCeti.ArrowWalk net.digraph.AdjHom j i, p.length = k := by
  refine ⟨?_, fun ⟨i, p, hp⟩ ↦ ?_⟩
  · induction k generalizing j with
    | zero => exact fun _ ↦ ⟨j, TauCeti.ArrowWalk.nil j, rfl⟩
    | succ k ih =>
      intro hj
      rw [inLayerSet_succ, Set.mem_iUnion₂] at hj
      obtain ⟨x, hx, hadj⟩ := hj
      obtain ⟨i, q, hq⟩ := ih hx
      refine ⟨i, ((TauCeti.ArrowWalk.nil j).cons ⟨hadj⟩).comp q, ?_⟩
      rw [arrowWalk_comp_len, hq]
      change 1 + k = k + 1
      omega
  · subst hp
    have hi0 : i ∈ net.inLayerSet 0 := net.inLayerSet_zero.symm ▸ Set.mem_univ i
    simpa using net.mem_inLayerSet_add_of_arrowWalk p hi0

/-- Simple-path characterization of `Δ_in^k` on a directed acyclic contractor network. -/
theorem mem_inLayerSet_iff_exists_isPath_of_isAcyclic (hDAG : net.digraph.IsAcyclic)
    {k : ℕ} {j : V} :
    j ∈ net.inLayerSet k ↔
      ∃ i : V, ∃ p : TauCeti.ArrowWalk net.digraph.AdjHom j i, p.IsPath ∧ p.length = k := by
  rw [net.mem_inLayerSet_iff_exists_arrowWalk]
  exact ⟨fun ⟨i, p, hp⟩ ↦ ⟨i, p, hDAG.isPath_arrowWalk p, hp⟩,
    fun ⟨i, p, _, hp⟩ ↦ ⟨i, p, hp⟩⟩

/-- The in-neighbor layers form a nested decreasing chain `Δ_in^{k+1} ⊆ Δ_in^k`. -/
theorem inLayerSet_antitone : Antitone net.inLayerSet := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  induction k with
  | zero => exact Set.subset_univ _
  | succ k ih =>
    intro j hj
    rw [inLayerSet_succ, Set.mem_iUnion₂] at hj ⊢
    obtain ⟨i, hi, hadj⟩ := hj
    exact ⟨i, ih hi, hadj⟩

/-- Finite-set antitonicity `inLayerFinset (k + 1) ⊆ inLayerFinset k`. -/
theorem inLayerFinset_antitone : Antitone net.inLayerFinset :=
  fun _ _ hmn _ hj ↦ net.mem_inLayerFinset.mpr (net.inLayerSet_antitone hmn
    (net.mem_inLayerFinset.mp hj))

/-- Layer `Δ_in^1` consists precisely of nodes that act as principals (`N = V \ O`). -/
theorem mem_inLayerSet_one_iff_isPrincipal {j : V} :
    j ∈ net.inLayerSet 1 ↔ net.IsPrincipal j := by
  simp [inLayerSet_one, Digraph.inNeighborSet_def, Set.eq_empty_iff_forall_notMem,
    Digraph.outNeighborSet_def]

/-- Every layer `Δ_in^k` (`k ≥ 1`) consists solely of principals, excluding pure obligees. -/
theorem isPrincipal_of_mem_inLayerSet {k : ℕ} (hk : 1 ≤ k) {j : V}
    (hj : j ∈ net.inLayerSet k) :
    net.IsPrincipal j :=
  net.mem_inLayerSet_one_iff_isPrincipal.mp (net.inLayerSet_antitone hk hj)

/-- Any incoming neighbor `j` of a node `i ∈ Δ_in^k` belongs to `Δ_in^{k+1}`. -/
lemma inNeighbor_mem_inLayerFinset_succ {k : ℕ} {i j : V}
    (hi : i ∈ net.inLayerFinset k) (hadj : net.digraph.Adj j i) :
    j ∈ net.inLayerFinset (k + 1) := by
  rw [mem_inLayerFinset, inLayerSet_succ]
  exact Set.mem_biUnion (net.mem_inLayerFinset.mp hi) hadj

/-- On a directed acyclic contractor network, every node in the terminal layer `Δ_in^d` (`d` =
`maxPathLength`) is a pure principal. -/
theorem isPurePrincipal_of_mem_inLayerSet_maxPathLength (hDAG : net.digraph.IsAcyclic)
    {j : V} (hj : j ∈ net.inLayerSet net.maxPathLength) :
    net.IsPurePrincipal j := by
  rw [isPurePrincipal_iff, Set.eq_empty_iff_forall_notMem]
  intro u hu
  have hu_mem : u ∈ net.inLayerSet (net.maxPathLength + 1) := by
    rw [inLayerSet_succ]
    exact Set.mem_biUnion hj hu
  obtain ⟨i, p, hp⟩ := net.mem_inLayerSet_iff_exists_arrowWalk.mp hu_mem
  have hle := length_le_maxPathLength_of_isAcyclic hDAG p
  rw [ ← maxPathLength_def] at hle
  omega

/-- On a directed acyclic contractor network, all in-neighbor layers strictly beyond
`maxPathLength` are empty. -/
theorem inLayerSet_eq_empty_of_gt_maxPathLength (hDAG : net.digraph.IsAcyclic)
    {k : ℕ} (hk : net.maxPathLength < k) :
    net.inLayerSet k = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro j hj
  obtain ⟨i, p, hp⟩ := net.mem_inLayerSet_iff_exists_arrowWalk.mp hj
  have hle := length_le_maxPathLength_of_isAcyclic hDAG p
  rw [← maxPathLength_def] at hle
  omega

/-- Finite-set emptiness `inLayerFinset k = ∅` for `k > maxPathLength` on DAGs. -/
theorem inLayerFinset_eq_empty_of_gt_maxPathLength (hDAG : net.digraph.IsAcyclic)
    {k : ℕ} (hk : net.maxPathLength < k) :
    net.inLayerFinset k = ∅ := by
  simp [Finset.eq_empty_iff_forall_notMem, net.inLayerSet_eq_empty_of_gt_maxPathLength hDAG hk]

/-- On a nonempty directed acyclic contractor network, the layers `Δ_in^k` strictly decrease in
size at every step `0 ≤ k ≤ d`. -/
theorem inLayerFinset_ssubset_of_le_maxPathLength [Nonempty V] (hDAG : net.digraph.IsAcyclic)
    {k : ℕ} (hk : k ≤ net.maxPathLength) :
    net.inLayerFinset (k + 1) ⊂ net.inLayerFinset k := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨net.inLayerFinset_antitone (Nat.le_succ k), fun heq ↦ ?_⟩
  obtain ⟨u, v, p, _, hp⟩ := exists_isPath_length_eq_maxPathLength net.digraph
  rw [← maxPathLength_def] at hp
  obtain ⟨w, p₁, p₂, hp₁, hp₂⟩ := arrowWalk_split_at p (hp.symm ▸ hk)
  have hw_k : w ∈ net.inLayerFinset k :=
    net.mem_inLayerFinset.mpr (net.mem_inLayerSet_iff_exists_arrowWalk.mpr ⟨v, p₂, hp₂⟩)
  have hw_succ : w ∈ net.inLayerSet (k + 1) := net.mem_inLayerFinset.mp (heq ▸ hw_k)
  obtain ⟨z, q, hq⟩ := net.mem_inLayerSet_iff_exists_arrowWalk.mp hw_succ
  have hcomp := length_le_maxPathLength_of_isAcyclic hDAG (p₁.comp q)
  rw [arrowWalk_comp_len, hp₁, hp, hq, ← maxPathLength_def] at hcomp
  omega

end InLayers

end ContractorNetwork

end Papers.arxiv_2511_05691
