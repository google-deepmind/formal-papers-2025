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

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Components
public import Papers.arxiv_2509_13493.Defs

import Mathlib.Data.Set.Card

/-!
# Hierarchical Strongly Connected Component Decomposition for Reducible Interaction Graphs

This module constructs the hierarchical level decomposition of strongly connected communicating
classes for reducible agent interaction graphs and proves the associated lower block-triangular
matrix structure, principal block stochasticity/substochasticity, and Taussky reachability
properties under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_13493.sccAtLevel`, `Papers.arxiv_2509_13493.sccUpToLevel`:
  inductive level sets of strongly connected components of a digraph `D`, starting from sink
  components at level `0` and iteratively collecting remaining components whose outgoing
  condensation arcs land strictly in lower levels.
- `Papers.arxiv_2509_13493.nonempty_sccAtLevel_zero`,
  `Papers.arxiv_2509_13493.mem_sccAtLevel_zero_iff_closed`,
  `Papers.arxiv_2509_13493.mem_sccAtLevel_succ_iff`,
  `Papers.arxiv_2509_13493.mem_sccAtLevel_succ_iff_pos`:
  nonemptiness of level `0` on finite nonempty vertex sets and entrywise matrix characterizations
  of closed communicating classes of level `0` and higher-level classes of level `m + 1`.
- `Papers.arxiv_2509_13493.exists_mem_sccAtLevel`,
  `Papers.arxiv_2509_13493.existsUnique_mem_sccAtLevel`,
  `Papers.arxiv_2509_13493.sccLevel`,
  `Papers.arxiv_2509_13493.condensation_adj_imp_sccLevel_lt`:
  finite exhaustion of all communicating classes in fewer than `Fintype.card V` levels and strict
  decrease of `sccLevel` along condensation arcs.
- `Papers.arxiv_2509_13493.diagBlock`, `Papers.arxiv_2509_13493.influenceBlock`,
  `Papers.arxiv_2509_13493.influenceBlock_eq_zero_of_sccLevel_le`,
  `Papers.arxiv_2509_13493.isStochasticMatrix_diagBlock_of_level_zero`,
  `Papers.arxiv_2509_13493.isRowSubstochastic_and_taussky_diagBlock_of_level_succ`,
  `Papers.arxiv_2509_13493.sum_row_eq_diagBlock_add_lower_levels`:
  principal and inter-class block submatrices, vanishing of off-diagonal and upper blocks,
  row-stochasticity at level `0`, strict row-substochasticity with Taussky reachability at levels
  `m + 1`, and row-sum decomposition into self-interaction plus lower-level forcing.

## Source correspondence

- `Main-arxiv.tex` (`arXiv:2509.13493`, Section
  `\label{sec:reducble_graph}`, subsection *Reducible graphs*, lines 419–512).

## Formalization Notes

None in this module.
-/

public section

open Finset Function ProbabilityTheory Relation
open scoped Matrix

namespace Papers.arxiv_2509_13493

/-! ### 1. Level Sets of Strongly Connected Communicating Classes -/

section LevelSets
variable {V : Type*}

/-- Cumulative set of strongly connected components of `D` of level at most `m`: level `0`
consists of sink components of `D.condensation`, and each successor step adjoins remaining
components whose outgoing condensation arcs enter `sccUpToLevel D m`. -/
def sccUpToLevel (D : Digraph V) : ℕ → Set D.SCC
  | 0 => {C : D.SCC | D.condensation.IsSink C}
  | m + 1 => sccUpToLevel D m ∪
      {C : D.SCC | C ∉ sccUpToLevel D m ∧ ∀ C', D.condensation.Adj C C' → C' ∈ sccUpToLevel D m}

/-- Definitional unfolding of `sccUpToLevel`. -/
theorem sccUpToLevel_def (D : Digraph V) (m : ℕ) :
    sccUpToLevel D m = match m with
      | 0 => {C : D.SCC | D.condensation.IsSink C}
      | m + 1 => sccUpToLevel D m ∪ {C : D.SCC |
          C ∉ sccUpToLevel D m ∧ ∀ C', D.condensation.Adj C C' → C' ∈ sccUpToLevel D m} := by
  cases m <;> rfl

/-- Set of strongly connected components of `D` at exact level `m`: sink components of
`D.condensation` at `m = 0`, and components outside `sccUpToLevel D m` whose outgoing condensation
arcs all enter `sccUpToLevel D m` at `m + 1`. -/
def sccAtLevel (D : Digraph V) : ℕ → Set D.SCC
  | 0 => {C : D.SCC | D.condensation.IsSink C}
  | m + 1 =>
      {C : D.SCC | C ∉ sccUpToLevel D m ∧ ∀ C', D.condensation.Adj C C' → C' ∈ sccUpToLevel D m}

/-- Definitional unfolding of `sccAtLevel`. -/
theorem sccAtLevel_def (D : Digraph V) (m : ℕ) :
    sccAtLevel D m = match m with
      | 0 => {C : D.SCC | D.condensation.IsSink C}
      | m + 1 => {C : D.SCC |
          C ∉ sccUpToLevel D m ∧ ∀ C', D.condensation.Adj C C' → C' ∈ sccUpToLevel D m} := by
  cases m <;> rfl

/-- Components of level `0` are the sinks of `D.condensation`. -/
theorem sccAtLevel_zero (D : Digraph V) :
    sccAtLevel D 0 = {C : D.SCC | D.condensation.IsSink C} := by rfl

/-- Components of level `m + 1` are those outside `sccUpToLevel D m` with all outgoing
condensation arcs entering `sccUpToLevel D m`. -/
theorem sccAtLevel_succ (D : Digraph V) (m : ℕ) :
    sccAtLevel D (m + 1) = {C : D.SCC |
      C ∉ sccUpToLevel D m ∧ ∀ C', D.condensation.Adj C C' → C' ∈ sccUpToLevel D m} := by rfl

/-- Membership in `sccAtLevel D 0` is equivalent to `D.condensation.IsSink C`. -/
@[simp, grind =] theorem mem_sccAtLevel_zero_iff_isSink {D : Digraph V} {C : D.SCC} :
    C ∈ sccAtLevel D 0 ↔ D.condensation.IsSink C := by rfl

/-- Membership in `sccAtLevel D 0` is equivalent to `Digraph.SCC.IsSink C`. -/
theorem mem_sccAtLevel_zero_iff_sccIsSink {D : Digraph V} {C : D.SCC} :
    C ∈ sccAtLevel D 0 ↔ C.IsSink := by
  rw [mem_sccAtLevel_zero_iff_isSink, Digraph.SCC.isSink_def]

/-- Condensation-level characterization of membership in `sccAtLevel D (m + 1)`. -/
@[simp, grind =]
theorem mem_sccAtLevel_succ_iff_condensation {D : Digraph V} {m : ℕ} {C : D.SCC} :
    C ∈ sccAtLevel D (m + 1) ↔
      C ∉ sccUpToLevel D m ∧ ∀ C', D.condensation.Adj C C' → C' ∈ sccUpToLevel D m := by rfl

/-- At level `0`, `sccUpToLevel` coincides with `sccAtLevel`. -/
@[simp, grind =] theorem sccUpToLevel_zero (D : Digraph V) :
    sccUpToLevel D 0 = sccAtLevel D 0 := by rfl

/-- Successor step of `sccUpToLevel` as the union with `sccAtLevel D (m + 1)`. -/
theorem sccUpToLevel_succ (D : Digraph V) (m : ℕ) :
    sccUpToLevel D (m + 1) = sccUpToLevel D m ∪ sccAtLevel D (m + 1) := by rfl

/-- Membership in `sccUpToLevel D (m + 1)` splits into lower levels or `sccAtLevel D (m + 1)`. -/
@[simp, grind =] theorem mem_sccUpToLevel_succ {D : Digraph V} {m : ℕ} {C : D.SCC} :
    C ∈ sccUpToLevel D (m + 1) ↔ C ∈ sccUpToLevel D m ∨ C ∈ sccAtLevel D (m + 1) := by rfl

/-- Every level set `sccAtLevel D m` is contained in `sccUpToLevel D m`. -/
theorem sccAtLevel_subset_sccUpToLevel (D : Digraph V) (m : ℕ) :
    sccAtLevel D m ⊆ sccUpToLevel D m := by
  cases m with
  | zero => exact Set.Subset.rfl
  | succ m => rw [sccUpToLevel_succ]; exact Set.subset_union_right

/-- Cumulative level sets `sccUpToLevel D` are monotone in the level index. -/
theorem sccUpToLevel_mono (D : Digraph V) : Monotone (sccUpToLevel D) :=
  monotone_nat_of_le_succ fun m ↦ by rw [sccUpToLevel_succ]; exact Set.subset_union_left

/-- Whenever `t ≤ m`, `sccAtLevel D t` is contained in `sccUpToLevel D m`. -/
theorem sccAtLevel_subset_sccUpToLevel_of_le {D : Digraph V} {t m : ℕ} (htm : t ≤ m) :
    sccAtLevel D t ⊆ sccUpToLevel D m :=
  (sccAtLevel_subset_sccUpToLevel D t).trans (sccUpToLevel_mono D htm)

/-- `sccUpToLevel D m` and `sccAtLevel D (m + 1)` are disjoint. -/
theorem disjoint_sccUpToLevel_sccAtLevel_succ (D : Digraph V) (m : ℕ) :
    Disjoint (sccUpToLevel D m) (sccAtLevel D (m + 1)) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (mem_sccAtLevel_succ_iff_condensation.mp h₂).1 h₁

/-- `C ∈ sccUpToLevel D m` holds iff `C ∈ sccAtLevel D t` for some `t ≤ m`. -/
theorem mem_sccUpToLevel_iff_exists_le {D : Digraph V} {m : ℕ} {C : D.SCC} :
    C ∈ sccUpToLevel D m ↔ ∃ t ≤ m, C ∈ sccAtLevel D t := by
  induction m with
  | zero => simp only [sccUpToLevel_zero, Nat.le_zero, exists_eq_left]
  | succ m ih =>
    rw [mem_sccUpToLevel_succ, ih]
    refine ⟨?_, ?_⟩
    · rintro (⟨t, htm, ht⟩ | hsucc)
      · exact ⟨t, Nat.le_succ_of_le htm, ht⟩
      · exact ⟨m + 1, le_rfl, hsucc⟩
    · rintro ⟨t, htm, ht⟩
      rcases Nat.of_le_succ htm with hle | rfl
      · exact Or.inl ⟨t, hle, ht⟩
      · exact Or.inr ht

/-- `sccUpToLevel D m` equals the bounded union `⋃ t ≤ m, sccAtLevel D t`. -/
theorem sccUpToLevel_eq_biUnion (D : Digraph V) (m : ℕ) :
    sccUpToLevel D m = ⋃ t ≤ m, sccAtLevel D t := by
  ext C; simp [mem_sccUpToLevel_iff_exists_le]

/-- Level sets of strictly ordered indices are disjoint. -/
theorem disjoint_sccAtLevel_of_lt {D : Digraph V} {s m : ℕ} (hsm : s < m) :
    Disjoint (sccAtLevel D s) (sccAtLevel D m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hsm))
  exact (disjoint_sccUpToLevel_sccAtLevel_succ D k).mono_left
    (sccAtLevel_subset_sccUpToLevel_of_le (Nat.lt_succ_iff.mp hsm))

/-- Distinct level sets of strongly connected components are pairwise disjoint. -/
theorem disjoint_sccAtLevel_of_ne {D : Digraph V} {s m : ℕ} (hne : s ≠ m) :
    Disjoint (sccAtLevel D s) (sccAtLevel D m) := by
  rcases lt_trichotomy s m with hlt | rfl | hgt
  · exact disjoint_sccAtLevel_of_lt hlt
  · exact (hne rfl).elim
  · exact (disjoint_sccAtLevel_of_lt hgt).symm

/-- Each cumulative level set `sccUpToLevel D m` is closed under outgoing condensation arcs. -/
theorem mem_sccUpToLevel_of_condensation_adj {D : Digraph V} {m : ℕ} {C C' : D.SCC}
    (hC : C ∈ sccUpToLevel D m) (hadj : D.condensation.Adj C C') :
    C' ∈ sccUpToLevel D m := by
  obtain ⟨t, htm, ht⟩ := mem_sccUpToLevel_iff_exists_le.mp hC
  cases t with
  | zero => exact (mem_sccAtLevel_zero_iff_isSink.mp ht C' hadj).elim
  | succ k =>
    exact sccUpToLevel_mono D (Nat.le_of_succ_le htm)
      ((mem_sccAtLevel_succ_iff_condensation.mp ht).2 C' hadj)

/-- Exact condensation characterization of `sccAtLevel D (m + 1)`: all outgoing condensation arcs
from `C` enter `sccUpToLevel D m`, and at least one outgoing arc enters `sccAtLevel D m`. -/
theorem mem_sccAtLevel_succ_iff_exists_adj {D : Digraph V} {m : ℕ} {C : D.SCC} :
    C ∈ sccAtLevel D (m + 1) ↔
      (∀ C', D.condensation.Adj C C' → C' ∈ sccUpToLevel D m) ∧
        ∃ C' ∈ sccAtLevel D m, D.condensation.Adj C C' := by
  rw [mem_sccAtLevel_succ_iff_condensation]
  refine ⟨fun ⟨hnot, hall⟩ ↦ ⟨hall, ?_⟩, fun ⟨hall, C', hC', hadj⟩ ↦ ⟨fun hC ↦ ?_, hall⟩⟩
  · by_contra! hno
    cases m with
    | zero => exact hnot fun C' hadj ↦ hno C' (hall C' hadj) hadj
    | succ k =>
      have hk : C ∈ sccAtLevel D (k + 1) := by
        rw [mem_sccAtLevel_succ_iff_condensation]
        refine ⟨fun hk ↦ hnot (sccUpToLevel_mono D (Nat.le_succ k) hk), fun C' hadj ↦ ?_⟩
        exact (mem_sccUpToLevel_succ.mp (hall C' hadj)).resolve_right fun heq ↦ hno C' heq hadj
      exact hnot (sccAtLevel_subset_sccUpToLevel D (k + 1) hk)
  · cases m with
    | zero => exact mem_sccAtLevel_zero_iff_isSink.mp hC C' hadj
    | succ k =>
      have hC'_le : C' ∈ sccUpToLevel D k := by
        rcases mem_sccUpToLevel_succ.mp hC with hle | heq
        · exact mem_sccUpToLevel_of_condensation_adj hle hadj
        · exact (mem_sccAtLevel_succ_iff_condensation.mp heq).2 C' hadj
      exact Set.disjoint_left.mp (disjoint_sccUpToLevel_sccAtLevel_succ D k) hC'_le hC'

end LevelSets

/-! ### 2. Matrix Characterizations of Level `0` and Level `m + 1` Communicating Classes -/

section MatrixCharacterizations
variable {V : Type*}

/-- Every digraph on a finite nonempty vertex set possesses at least one communicating class of
level `0` (closed communicating class). -/
theorem nonempty_sccAtLevel_zero [Finite V] [Nonempty V] (D : Digraph V) :
    (sccAtLevel D 0).Nonempty := by
  have : Finite D.SCC := Finite.of_surjective D.toSCC D.toSCC_surjective
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have : Nonempty D.SCC := ⟨D.toSCC v₀⟩
  exact D.isAcyclic_condensation.exists_isSink

/-- A communicating class `C` of `interactionDigraph A` has level `0` if and only if it is closed,
meaning `A i j = 0` for every `i ∈ C.carrier` and `j ∉ C.carrier`. -/
theorem mem_sccAtLevel_zero_iff_closed {A : Matrix V V ℝ} {C : (interactionDigraph A).SCC} :
    C ∈ sccAtLevel (interactionDigraph A) 0 ↔ ∀ i ∈ C.carrier, ∀ j ∉ C.carrier, A i j = 0 := by
  rw [mem_sccAtLevel_zero_iff_sccIsSink, Digraph.SCC.isSink_iff_forall_adj]
  refine ⟨fun hsink i hi j hj ↦ ?_, fun hclosed i hi j hadj ↦ ?_⟩
  · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
    by_contra hnz
    exact hj (hsink i hi j ((interactionDigraph_adj A i j).mpr ⟨hij, hnz⟩))
  · by_contra hj
    exact ((interactionDigraph_adj A i j).mp hadj).2 (hclosed i hi j hj)

/-- Rewrites condensation arcs leaving `C` into `sccUpToLevel` as entrywise vanishing of `A`. -/
private theorem forall_condensation_adj_mem_sccUpToLevel_iff {A : Matrix V V ℝ} {m : ℕ}
    {C : (interactionDigraph A).SCC} :
    (∀ C', (interactionDigraph A).condensation.Adj C C' →
        C' ∈ sccUpToLevel (interactionDigraph A) m) ↔
      ∀ i ∈ C.carrier,
        ∀ j ∉ C.carrier ∪ (⋃ C' ∈ sccUpToLevel (interactionDigraph A) m, C'.carrier),
          A i j = 0 := by
  let D := interactionDigraph A
  refine ⟨fun hall i hi j hj ↦ ?_, fun hzero (C' : D.SCC) ⟨hne, i, j, hi, hj, hadj_ij⟩ ↦ ?_⟩
  · have hjC : j ∉ C.carrier := fun h ↦ hj (Or.inl h)
    have hij : i ≠ j := fun h ↦ hjC (h ▸ hi)
    have hne_scc : C ≠ D.toSCC j := fun h ↦ hjC (Digraph.SCC.mem_carrier.mpr h.symm)
    by_contra hnz
    have hadj : D.condensation.Adj C (D.toSCC j) :=
      ⟨hne_scc, i, j, Digraph.SCC.mem_carrier.mp hi, rfl,
        (interactionDigraph_adj A i j).mpr ⟨hij, hnz⟩⟩
    exact hj (Or.inr (Set.mem_biUnion (hall (D.toSCC j) hadj) (Digraph.SCC.mem_carrier_self D j)))
  · have hiC : i ∈ C.carrier := Digraph.SCC.mem_carrier.mpr hi
    have hjC' : j ∈ C'.carrier := Digraph.SCC.mem_carrier.mpr hj
    have hj_not_C : j ∉ C.carrier :=
      Set.disjoint_right.mp (Digraph.SCC.disjoint_carrier_of_ne hne) hjC'
    by_contra hnot
    have hj_out : j ∉ C.carrier ∪ ⋃ C'' ∈ sccUpToLevel D m, C''.carrier := by
      rintro (hmemC | hmemU)
      · exact hj_not_C hmemC
      · obtain ⟨C'', hC'', hjC''⟩ := Set.mem_iUnion₂.mp hmemU
        exact hnot (((Digraph.SCC.mem_carrier.mp hjC'').symm.trans
          (Digraph.SCC.mem_carrier.mp hjC')) ▸ hC'')
    exact ((interactionDigraph_adj A i j).mp hadj_ij).2 (hzero i hiC j hj_out)

/-- Matrix-entry characterization of communicating classes of level `m + 1`: all entries from
`C.carrier` to agents outside `C.carrier` and classes of level at most `m` vanish, and at least
one nonzero interaction entry connects `C.carrier` to a distinct class of level `m`. -/
theorem mem_sccAtLevel_succ_iff {A : Matrix V V ℝ} {m : ℕ} {C : (interactionDigraph A).SCC} :
    C ∈ sccAtLevel (interactionDigraph A) (m + 1) ↔
      (∀ i ∈ C.carrier,
          ∀ j ∉ C.carrier ∪ (⋃ C' ∈ sccUpToLevel (interactionDigraph A) m, C'.carrier),
            A i j = 0) ∧
        (∃ i ∈ C.carrier, ∃ C' ∈ sccAtLevel (interactionDigraph A) m,
          C' ≠ C ∧ ∃ j ∈ C'.carrier, A i j ≠ 0) := by
  rw [mem_sccAtLevel_succ_iff_exists_adj, forall_condensation_adj_mem_sccUpToLevel_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨C', hC', hne, i, j, hi, hj, hadj⟩
    exact ⟨i, Digraph.SCC.mem_carrier.mpr hi, C', hC', hne.symm, j,
      Digraph.SCC.mem_carrier.mpr hj, ((interactionDigraph_adj A i j).mp hadj).2⟩
  · rintro ⟨i, hi, C', hC', hne, j, hj, hnz⟩
    have hij : i ≠ j := fun h ↦
      Set.disjoint_left.mp (Digraph.SCC.disjoint_carrier_of_ne hne) hj (h ▸ hi)
    exact ⟨C', hC', hne.symm, i, j, Digraph.SCC.mem_carrier.mp hi,
      Digraph.SCC.mem_carrier.mp hj, (interactionDigraph_adj A i j).mpr ⟨hij, hnz⟩⟩

/-- For an entrywise nonnegative interaction matrix `A`, a communicating class `C` has level
`m + 1` if and only if `A i j = 0` outside `C` and classes up to level `m`, and `0 < A i j` for
some `i ∈ C.carrier` and `j` in a distinct class `C'` of level `m`. -/
theorem mem_sccAtLevel_succ_iff_pos {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) {m : ℕ}
    {C : (interactionDigraph A).SCC} :
    C ∈ sccAtLevel (interactionDigraph A) (m + 1) ↔
      (∀ i ∈ C.carrier,
          ∀ j ∉ C.carrier ∪ (⋃ C' ∈ sccUpToLevel (interactionDigraph A) m, C'.carrier),
            A i j = 0) ∧
        (∃ i ∈ C.carrier, ∃ C' ∈ sccAtLevel (interactionDigraph A) m,
          C' ≠ C ∧ ∃ j ∈ C'.carrier, 0 < A i j) := by
  rw [mem_sccAtLevel_succ_iff]
  refine and_congr_right fun _ ↦
    exists_congr fun i ↦ and_congr_right fun _ ↦
      exists_congr fun C' ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ exists_congr fun j ↦ and_congr_right fun _ ↦
          ⟨fun hnz ↦ lt_of_le_of_ne (hA i j) hnz.symm, ne_of_gt⟩

/-- Equivalent characterization of `sccAtLevel (interactionDigraph A) (m + 1)` stating
disjointness `C ∉ sccUpToLevel (interactionDigraph A) m` explicitly alongside the matrix
conditions. -/
theorem mem_sccAtLevel_succ_iff_notMem {A : Matrix V V ℝ} {m : ℕ}
    {C : (interactionDigraph A).SCC} :
    C ∈ sccAtLevel (interactionDigraph A) (m + 1) ↔
      C ∉ sccUpToLevel (interactionDigraph A) m ∧
        (∀ i ∈ C.carrier,
            ∀ j ∉ C.carrier ∪ (⋃ C' ∈ sccUpToLevel (interactionDigraph A) m, C'.carrier),
              A i j = 0) ∧
          (∃ i ∈ C.carrier, ∃ C' ∈ sccAtLevel (interactionDigraph A) m,
            ∃ j ∈ C'.carrier, A i j ≠ 0) := by
  refine ⟨fun hC ↦ ?_, fun ⟨hnot, hzero, i, hi, C', hC', j, hj, hnz⟩ ↦ ?_⟩
  · obtain ⟨hzero, i, hi, C', hC', _, j, hj, hnz⟩ := mem_sccAtLevel_succ_iff.mp hC
    exact ⟨(mem_sccAtLevel_succ_iff_condensation.mp hC).1, hzero, i, hi, C', hC', j, hj, hnz⟩
  · have hne : C' ≠ C := fun hEq ↦
      hnot (sccAtLevel_subset_sccUpToLevel (interactionDigraph A) m (hEq ▸ hC'))
    exact mem_sccAtLevel_succ_iff.mpr ⟨hzero, i, hi, C', hC', hne, j, hj, hnz⟩

end MatrixCharacterizations

/-! ### 3. Finite Exhaustion and Unique Communicating Class Level `sccLevel` -/

section FiniteExhaustion
variable {V : Type*}

/-- On a finite vertex set, whenever some strongly connected component lies outside
`sccUpToLevel D m`, the next level `sccAtLevel D (m + 1)` is nonempty. -/
theorem nonempty_sccAtLevel_succ_of_compl_nonempty [Finite V] {D : Digraph V} {m : ℕ}
    (hcompl : (sccUpToLevel D m)ᶜ.Nonempty) : (sccAtLevel D (m + 1)).Nonempty := by
  have : Finite D.SCC := Finite.of_surjective D.toSCC D.toSCC_surjective
  let S : Set D.SCC := (sccUpToLevel D m)ᶜ
  have : Nonempty S := hcompl.to_subtype
  obtain ⟨⟨C, hC⟩, hsink⟩ := (D.isAcyclic_condensation.induce S).exists_isSink
  refine ⟨C, hC, fun C' hadj ↦ ?_⟩
  by_contra hC'
  exact hsink ⟨C', hC'⟩ (Digraph.induce_adj.mpr hadj)

/-- Either `sccUpToLevel D m` covers `Set.univ`, or its cardinality is at least `m + 1`. -/
private theorem le_ncard_sccUpToLevel_or_eq_univ [Finite V] (D : Digraph V) (m : ℕ) :
    m + 1 ≤ (sccUpToLevel D m).ncard ∨ sccUpToLevel D m = Set.univ := by
  have : Finite D.SCC := Finite.of_surjective D.toSCC D.toSCC_surjective
  induction m with
  | zero =>
    rcases isEmpty_or_nonempty V with hEmpty | _
    · exact Or.inr (Set.eq_univ_of_forall fun C ↦ (hEmpty.false C.carrier_nonempty.some).elim)
    · exact Or.inl (nonempty_sccAtLevel_zero D).ncard_pos
  | succ m ih =>
    rcases eq_or_ne (sccUpToLevel D m) Set.univ with huniv | hne_univ
    · exact Or.inr (Set.eq_univ_of_subset (sccUpToLevel_mono D (Nat.le_succ m)) huniv)
    · left
      have hm := ih.resolve_right hne_univ
      have hsucc :=
        (nonempty_sccAtLevel_succ_of_compl_nonempty (Set.nonempty_compl.mpr hne_univ)).ncard_pos
      rw [sccUpToLevel_succ, Set.ncard_union_eq (disjoint_sccUpToLevel_sccAtLevel_succ D m)]
      omega

/-- On a finite vertex set, `sccUpToLevel D (Fintype.card V - 1)` equals `Set.univ`. -/
theorem sccUpToLevel_card_sub_one_eq_univ [Fintype V] (D : Digraph V) :
    sccUpToLevel D (Fintype.card V - 1) = Set.univ := by
  have : Finite D.SCC := Finite.of_surjective D.toSCC D.toSCC_surjective
  rcases isEmpty_or_nonempty V with hEmpty | _
  · exact Set.eq_univ_of_forall fun C ↦ (hEmpty.false C.carrier_nonempty.some).elim
  · rcases le_ncard_sccUpToLevel_or_eq_univ D (Fintype.card V - 1) with hcard | huniv
    · have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
      have hle_scc : Nat.card D.SCC ≤ Fintype.card V := by
        rw [← Nat.card_eq_fintype_card (α := V)]
        exact Nat.card_le_card_of_surjective D.toSCC D.toSCC_surjective
      exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rw [Set.ncard_univ]; omega)
    · exact huniv

/-- Every strongly connected component of a digraph on a finite vertex set belongs to
`sccAtLevel D m` for some level `m < Fintype.card V`. -/
theorem exists_mem_sccAtLevel [Fintype V] (D : Digraph V) (C : D.SCC) :
    ∃ m < Fintype.card V, C ∈ sccAtLevel D m := by
  have : Nonempty V := ⟨C.carrier_nonempty.some⟩
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hmem : C ∈ sccUpToLevel D (Fintype.card V - 1) := by
    rw [sccUpToLevel_card_sub_one_eq_univ]; exact Set.mem_univ C
  obtain ⟨m, hm_le, hm⟩ := mem_sccUpToLevel_iff_exists_le.mp hmem
  exact ⟨m, by omega, hm⟩

/-- Every strongly connected component on a finite vertex set belongs to a unique level `m`. -/
theorem existsUnique_mem_sccAtLevel [Finite V] (D : Digraph V) (C : D.SCC) :
    ∃! m : ℕ, C ∈ sccAtLevel D m := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨m, _, hm⟩ := exists_mem_sccAtLevel D C
  refine ⟨m, hm, fun s hs ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_sccAtLevel_of_ne hne) hs hm

/-- The unique hierarchical level `m` of a strongly connected component `C : D.SCC` on a finite
vertex type. -/
noncomputable def sccLevel [Finite V] (D : Digraph V) (C : D.SCC) : ℕ :=
  (existsUnique_mem_sccAtLevel D C).choose

/-- Definitional unfolding of `sccLevel`. -/
theorem sccLevel_def [Finite V] (D : Digraph V) (C : D.SCC) :
    sccLevel D C = (existsUnique_mem_sccAtLevel D C).choose := by rfl

/-- Every strongly connected component `C` belongs to `sccAtLevel D (sccLevel D C)`. -/
@[simp] theorem sccLevel_spec [Finite V] (D : Digraph V) (C : D.SCC) :
    C ∈ sccAtLevel D (sccLevel D C) := by
  exact (existsUnique_mem_sccAtLevel D C).choose_spec.1

/-- `sccLevel D C = m` if and only if `C ∈ sccAtLevel D m`. -/
theorem sccLevel_eq_iff [Finite V] {D : Digraph V} {C : D.SCC} {m : ℕ} :
    sccLevel D C = m ↔ C ∈ sccAtLevel D m := by
  exact ⟨fun h ↦ h ▸ sccLevel_spec D C,
    fun hm ↦ ((existsUnique_mem_sccAtLevel D C).choose_spec.2 m hm).symm⟩

/-- Every component's level is strictly bounded by `Fintype.card V`. -/
theorem sccLevel_lt_card [Fintype V] (D : Digraph V) (C : D.SCC) :
    sccLevel D C < Fintype.card V := by
  obtain ⟨m, hlt, hm⟩ := exists_mem_sccAtLevel D C; rwa [sccLevel_eq_iff.mpr hm]

/-- `sccLevel D C = 0` if and only if `C` is a sink of `D.condensation`. -/
theorem sccLevel_eq_zero_iff [Finite V] {D : Digraph V} {C : D.SCC} :
    sccLevel D C = 0 ↔ D.condensation.IsSink C :=
  sccLevel_eq_iff.trans mem_sccAtLevel_zero_iff_isSink

/-- Every condensation arc `(C₁, C₂)` strictly decreases `sccLevel`: components at level `m` only
have outgoing arcs into components of strictly lower level `< m`. -/
theorem condensation_adj_imp_sccLevel_lt [Finite V] {D : Digraph V} {C₁ C₂ : D.SCC}
    (hadj : D.condensation.Adj C₁ C₂) : sccLevel D C₂ < sccLevel D C₁ := by
  have h₁ : C₁ ∈ sccAtLevel D (sccLevel D C₁) := sccLevel_spec D C₁
  rcases hEq : sccLevel D C₁ with _ | k
  · rw [hEq] at h₁; exact (mem_sccAtLevel_zero_iff_isSink.mp h₁ C₂ hadj).elim
  · rw [hEq] at h₁
    obtain ⟨t, htk, ht⟩ :=
      mem_sccUpToLevel_iff_exists_le.mp ((mem_sccAtLevel_succ_iff_condensation.mp h₁).2 C₂ hadj)
    rw [sccLevel_eq_iff.mpr ht]; omega

/-- Every component of level `m + 1` admits a condensation arc to a component of level `m`. -/
theorem exists_condensation_adj_sccLevel_eq [Finite V] {D : Digraph V} {C : D.SCC} {m : ℕ}
    (hm : sccLevel D C = m + 1) : ∃ C' : D.SCC, D.condensation.Adj C C' ∧ sccLevel D C' = m := by
  obtain ⟨_, C', hC', hadj⟩ := mem_sccAtLevel_succ_iff_exists_adj.mp (sccLevel_eq_iff.mp hm)
  exact ⟨C', hadj, sccLevel_eq_iff.mpr hC'⟩

/-- Finite set of strongly connected components of `D` at exact level `m`. -/
noncomputable def sccAtLevelFinset [Finite V] (D : Digraph V) (m : ℕ) : Finset D.SCC :=
  have : Finite D.SCC := Finite.of_surjective D.toSCC D.toSCC_surjective
  (sccAtLevel D m).toFinite.toFinset

/-- Definitional unfolding of `sccAtLevelFinset`. -/
theorem sccAtLevelFinset_def [Finite V] (D : Digraph V) (m : ℕ) :
    sccAtLevelFinset D m =
      (have : Finite D.SCC := Finite.of_surjective D.toSCC D.toSCC_surjective
      (sccAtLevel D m).toFinite.toFinset) := by rfl

/-- Membership in `sccAtLevelFinset D m` agrees with `sccAtLevel D m`. -/
@[simp, grind =] theorem mem_sccAtLevelFinset [Finite V] {D : Digraph V} {m : ℕ} {C : D.SCC} :
    C ∈ sccAtLevelFinset D m ↔ C ∈ sccAtLevel D m := by
  rw [sccAtLevelFinset_def]; exact Set.Finite.mem_toFinset _

end FiniteExhaustion

/-! ### 4. Principal & Off-Diagonal Block Submatrices and Taussky Reachability -/

section BlockSubmatrices
variable {V : Type*}

/-- Principal diagonal block submatrix `A_{S, S}` restricted to a subset `S : Set V` of agents. -/
def diagBlock (A : Matrix V V ℝ) (S : Set V) : Matrix S S ℝ := A.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `diagBlock`. -/
theorem diagBlock_def (A : Matrix V V ℝ) (S : Set V) :
    diagBlock A S = A.submatrix Subtype.val Subtype.val := by rfl

/-- Entry evaluation of `diagBlock A S`. -/
@[simp, grind =] theorem diagBlock_apply (A : Matrix V V ℝ) (S : Set V) (i j : S) :
    diagBlock A S i j = A i.1 j.1 := by rfl

/-- `diagBlock A S` coincides with `Matrix.submatrixClass A S`. -/
theorem diagBlock_eq_submatrixClass (A : Matrix V V ℝ) (S : Set V) :
    diagBlock A S = Matrix.submatrixClass A S := by rfl

/-- The interaction digraph of `diagBlock A S` equals `(interactionDigraph A).induce S`. -/
theorem interactionDigraph_diagBlock (A : Matrix V V ℝ) (S : Set V) :
    interactionDigraph (diagBlock A S) = (interactionDigraph A).induce S := by
  rw [diagBlock_def, interactionDigraph_submatrix_coe]

/-- For any strongly connected component `C` of `interactionDigraph A`, the interaction digraph of
its principal block `diagBlock A C.carrier` is strongly connected. -/
theorem isStronglyConnected_interactionDigraph_diagBlock (A : Matrix V V ℝ)
    (C : (interactionDigraph A).SCC) :
    (interactionDigraph (diagBlock A C.carrier)).IsStronglyConnected := by
  rw [interactionDigraph_diagBlock]; exact Digraph.isStronglyConnected_induce_scc C

/-- Rectangular off-diagonal block submatrix `B_{T, S} = (A_{i, j})_{i ∈ T, j ∈ S}` representing
how agents in `T` are influenced by agents in `S`. -/
def influenceBlock (A : Matrix V V ℝ) (T S : Set V) : Matrix T S ℝ :=
  A.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `influenceBlock`. -/
theorem influenceBlock_def (A : Matrix V V ℝ) (T S : Set V) :
    influenceBlock A T S = A.submatrix Subtype.val Subtype.val := by rfl

/-- Entry evaluation of `influenceBlock A T S`. -/
@[simp, grind =] theorem influenceBlock_apply (A : Matrix V V ℝ) (T S : Set V) (i : T) (j : S) :
    influenceBlock A T S i j = A i.1 j.1 := by rfl

/-- If `i ∈ C.carrier`, `j ∉ C.carrier`, and `sccLevel D C ≤ sccLevel D (D.toSCC j)`, then
`A i j = 0`. -/
theorem apply_eq_zero_of_notMem_of_sccLevel_le [Finite V] {A : Matrix V V ℝ}
    {C : (interactionDigraph A).SCC} {i j : V} (hi : i ∈ C.carrier) (hj : j ∉ C.carrier)
    (hle : sccLevel (interactionDigraph A) C ≤
      sccLevel (interactionDigraph A) ((interactionDigraph A).toSCC j)) :
    A i j = 0 := by
  by_contra hnz
  have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
  have hne_scc : C ≠ (interactionDigraph A).toSCC j :=
    fun h ↦ hj (Digraph.SCC.mem_carrier.mpr h.symm)
  have hadj : (interactionDigraph A).condensation.Adj C ((interactionDigraph A).toSCC j) :=
    ⟨hne_scc, i, j, Digraph.SCC.mem_carrier.mp hi, rfl,
      (interactionDigraph_adj A i j).mpr ⟨hij, hnz⟩⟩
  exact not_lt_of_ge hle (condensation_adj_imp_sccLevel_lt hadj)

/-- Lower block-triangular and block-diagonal vanishing: for distinct classes `C₁ ≠ C₂` with
`sccLevel C₁ ≤ sccLevel C₂`, `influenceBlock A C₁.carrier C₂.carrier = 0`. -/
theorem influenceBlock_eq_zero_of_sccLevel_le [Finite V] {A : Matrix V V ℝ}
    {C₁ C₂ : (interactionDigraph A).SCC} (hne : C₁ ≠ C₂)
    (hle : sccLevel (interactionDigraph A) C₁ ≤ sccLevel (interactionDigraph A) C₂) :
    influenceBlock A C₁.carrier C₂.carrier = 0 := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rw [influenceBlock_apply, Matrix.zero_apply]
  have hj_not : j ∉ C₁.carrier :=
    Set.disjoint_right.mp (Digraph.SCC.disjoint_carrier_of_ne hne) hj
  have hj_scc : (interactionDigraph A).toSCC j = C₂ := Digraph.SCC.mem_carrier.mp hj
  exact apply_eq_zero_of_notMem_of_sccLevel_le hi hj_not (hj_scc.symm ▸ hle)

/-- Rewrites a sum over a finite subtype `S : Set V` as a filtered sum over `Finset.univ`. -/
private theorem sum_subtype_eq_sum_filter [Fintype V] (S : Set V) [Fintype S]
    [DecidablePred (· ∈ S)] (g : V → ℝ) :
    (∑ j : S, g j.1) = ∑ j ∈ Finset.univ.filter (· ∈ S), g j :=
  Finset.sum_bij (fun (j : S) _ ↦ j.1) (fun j _ ↦ Finset.mem_filter.mpr ⟨mem_univ _, j.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- For a row-stochastic matrix `A` and any closed communicating class `C` of level `0`, the
principal submatrix `diagBlock A C.carrier` is row-stochastic and its interaction digraph is
strongly connected. -/
theorem isStochasticMatrix_diagBlock_of_level_zero [Fintype V] {A : Matrix V V ℝ}
    (hA : IsStochasticMatrix A) {C : (interactionDigraph A).SCC}
    (hC : C ∈ sccAtLevel (interactionDigraph A) 0) [Fintype C.carrier] :
    IsStochasticMatrix (diagBlock A C.carrier) ∧
      (interactionDigraph (diagBlock A C.carrier)).IsStronglyConnected := by
  classical
  refine ⟨(ProbabilityTheory.isStochasticMatrix_iff _).mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩,
    isStronglyConnected_interactionDigraph_diagBlock A C⟩
  · rw [diagBlock_apply]; exact hA.nonneg i.1 j.1
  · simp_rw [diagBlock_apply]
    have hclosed := mem_sccAtLevel_zero_iff_closed.mp hC
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (· ∈ C.carrier)
      (fun j ↦ A i.1 j)
    have hout : ∑ j ∈ Finset.univ.filter (· ∉ C.carrier), A i.1 j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hclosed i.1 i.2 j (Finset.mem_filter.mp hj).2
    have hsub := sum_subtype_eq_sum_filter C.carrier (fun j ↦ A i.1 j)
    linarith [hA.row_sum i.1]

/-- For a row-stochastic matrix `A` and any communicating class `C` of level `m + 1`, the
principal submatrix `diagBlock A C.carrier` is row-substochastic, has a strongly connected
interaction digraph, possesses at least one strictly substochastic row, and satisfies Taussky's
reachability condition from every `u : C.carrier` to a strictly substochastic row. -/
theorem isRowSubstochastic_and_taussky_diagBlock_of_level_succ [Fintype V] {A : Matrix V V ℝ}
    (hA : IsStochasticMatrix A) {m : ℕ} {C : (interactionDigraph A).SCC}
    (hC : C ∈ sccAtLevel (interactionDigraph A) (m + 1)) [Fintype C.carrier] :
    (diagBlock A C.carrier).IsRowSubstochastic ∧
      (interactionDigraph (diagBlock A C.carrier)).IsStronglyConnected ∧
      (∃ h : C.carrier, ∑ j : C.carrier, diagBlock A C.carrier h j < 1) ∧
      (∀ u : C.carrier, ∃ h : C.carrier,
        ReflTransGen (interactionDigraph (diagBlock A C.carrier)).Adj u h ∧
          ∑ j : C.carrier, diagBlock A C.carrier h j < 1) := by
  classical
  have hsub : (diagBlock A C.carrier).IsRowSubstochastic := by
    rw [diagBlock_eq_submatrixClass]
    exact (isRowSubstochastic_of_isStochasticMatrix hA).submatrixClass C.carrier
  have hconn := isStronglyConnected_interactionDigraph_diagBlock A C
  obtain ⟨_, i₀, hi₀, C', _, hne, j₀, hj₀, hpos⟩ :=
    (mem_sccAtLevel_succ_iff_pos hA.nonneg).mp hC
  have hj₀_not : j₀ ∉ C.carrier :=
    Set.disjoint_left.mp (Digraph.SCC.disjoint_carrier_of_ne hne) hj₀
  let h₀ : C.carrier := ⟨i₀, hi₀⟩
  have hstrict : ∑ j : C.carrier, diagBlock A C.carrier h₀ j < 1 := by
    simp_rw [diagBlock_apply]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (· ∈ C.carrier)
      (fun j ↦ A i₀ j)
    have hle_out : A i₀ j₀ ≤ ∑ j ∈ Finset.univ.filter (· ∉ C.carrier), A i₀ j :=
      Finset.single_le_sum (fun j _ ↦ hA.nonneg i₀ j)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_not⟩)
    have hsub_sum := sum_subtype_eq_sum_filter C.carrier (fun j ↦ A i₀ j)
    linarith [hA.row_sum i₀]
  exact ⟨hsub, hconn, ⟨h₀, hstrict⟩, fun u ↦ ⟨h₀, hconn.reflTransGen u h₀, hstrict⟩⟩

/-- Action of `influenceBlock A T C'.carrier` on restricted `f : V → ℝ` equals the sum over
`C'.finset`. -/
theorem influenceBlock_mulVec_apply [Fintype V] (A : Matrix V V ℝ) (T : Set V)
    (C' : (interactionDigraph A).SCC) [Fintype C'.carrier] (f : V → ℝ) (i : T) :
    (influenceBlock A T C'.carrier *ᵥ (fun j : C'.carrier ↦ f j.1)) i =
      ∑ j ∈ C'.finset, A i.1 j * f j := by
  classical
  simp only [Matrix.mulVec, dotProduct, influenceBlock_apply]
  rw [sum_subtype_eq_sum_filter C'.carrier (fun j ↦ A i.1 j * f j)]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext j; simp [Digraph.SCC.mem_finset, Digraph.SCC.mem_carrier]

/-- Row-sum decomposition of `∑ j : V, A i.1 j * f j` for `i ∈ C.carrier` into self-interaction
within `diagBlock A C.carrier` plus external forcing strictly from lower-level agents. -/
theorem sum_row_eq_diagBlock_add_lower_levels [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (C : (interactionDigraph A).SCC) [Fintype C.carrier] (i : C.carrier) (f : V → ℝ) :
    ∑ j : V, A i.1 j * f j =
      (∑ j : C.carrier, diagBlock A C.carrier i j * f j.1) +
        ∑ j ∈ Finset.univ.filter (fun j : V ↦
          j ∉ C.finset ∧
            sccLevel (interactionDigraph A) ((interactionDigraph A).toSCC j) <
              sccLevel (interactionDigraph A) C),
          A i.1 j * f j := by
  classical
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (· ∈ C.carrier)
    (fun j ↦ A i.1 j * f j)).symm
  simp_rw [diagBlock_apply]
  rw [hsplit, ← sum_subtype_eq_sum_filter C.carrier (fun j ↦ A i.1 j * f j)]
  refine congrArg ((∑ j : C.carrier, A i.1 j.1 * f j.1) + ·) ?_
  symm
  refine Finset.sum_subset (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩)
    (fun j hj hj_not ↦ ?_)
  · simpa [Digraph.SCC.mem_finset, Digraph.SCC.mem_carrier] using (Finset.mem_filter.mp hj).2.1
  · have hj_out : j ∉ C.carrier := (Finset.mem_filter.mp hj).2
    have hj_fin : j ∉ C.finset := by
      simpa [Digraph.SCC.mem_finset, Digraph.SCC.mem_carrier] using hj_out
    have hle : sccLevel (interactionDigraph A) C ≤
        sccLevel (interactionDigraph A) ((interactionDigraph A).toSCC j) := by
      by_contra! hlt
      exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_fin, hlt⟩)
    rw [apply_eq_zero_of_notMem_of_sccLevel_le i.2 hj_out hle, zero_mul]

/-- SCC-grouped row-sum decomposition summing over all components `C'` of strictly lower level
`sccLevel D C' < sccLevel D C`. -/
theorem sum_row_eq_diagBlock_add_sum_scc_lt [Fintype V] (A : Matrix V V ℝ)
    [Fintype (interactionDigraph A).SCC] (C : (interactionDigraph A).SCC) [Fintype C.carrier]
    (i : C.carrier) (f : V → ℝ) :
    ∑ j : V, A i.1 j * f j =
      (∑ j : C.carrier, diagBlock A C.carrier i j * f j.1) +
        ∑ C' ∈ Finset.univ.filter (fun C' : (interactionDigraph A).SCC ↦
          sccLevel (interactionDigraph A) C' < sccLevel (interactionDigraph A) C),
          ∑ j ∈ C'.finset, A i.1 j * f j := by
  classical
  let D := interactionDigraph A
  rw [sum_row_eq_diagBlock_add_lower_levels A C i f]
  refine congrArg ((∑ j : C.carrier, diagBlock A C.carrier i j * f j.1) + ·) ?_
  rw [← Finset.sum_biUnion (fun C₁ _ C₂ _ hne ↦ Digraph.SCC.disjoint_finset_of_ne hne)]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
    Digraph.SCC.mem_finset]
  exact ⟨fun ⟨_, hlt⟩ ↦ ⟨D.toSCC j, hlt, rfl⟩,
    fun ⟨C', hlt, hEq⟩ ↦ hEq ▸ ⟨fun hC ↦ (ne_of_lt hlt) (hC ▸ rfl), hlt⟩⟩

/-- Level-by-level row-sum decomposition grouping external influence by `t < sccLevel D C` and
`C' ∈ sccAtLevelFinset D t`. -/
theorem sum_row_eq_diagBlock_add_sum_levels [Fintype V] (A : Matrix V V ℝ)
    (C : (interactionDigraph A).SCC) [Fintype C.carrier] (i : C.carrier) (f : V → ℝ) :
    ∑ j : V, A i.1 j * f j =
      (∑ j : C.carrier, diagBlock A C.carrier i j * f j.1) +
        ∑ t ∈ Finset.range (sccLevel (interactionDigraph A) C),
          ∑ C' ∈ sccAtLevelFinset (interactionDigraph A) t,
            ∑ j ∈ C'.finset, A i.1 j * f j := by
  classical
  let D := interactionDigraph A
  have : Finite D.SCC := Finite.of_surjective D.toSCC D.toSCC_surjective
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  rw [sum_row_eq_diagBlock_add_sum_scc_lt A C i f]
  refine congrArg ((∑ j : C.carrier, diagBlock A C.carrier i j * f j.1) + ·) ?_
  symm
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext C'
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_sccAtLevelFinset, ← sccLevel_eq_iff,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨t, hlt, hEq⟩ ↦ hEq ▸ hlt, fun hlt ↦ ⟨sccLevel D C', hlt, rfl⟩⟩
  · intro t₁ _ t₂ _ hne
    refine Finset.disjoint_left.mpr fun C' h₁ h₂ ↦ ?_
    exact Set.disjoint_left.mp (disjoint_sccAtLevel_of_ne hne)
      (mem_sccAtLevelFinset.mp h₁) (mem_sccAtLevelFinset.mp h₂)

/-- Off-diagonal row-sum decomposition of `∑ j ∈ Finset.univ.erase i.1, A i.1 j * f j` for
competitive dynamics on a class `C`. -/
theorem sum_erase_row_eq_diagBlock_add_lower_levels [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (C : (interactionDigraph A).SCC) [Fintype C.carrier]
    [DecidableEq C.carrier] (i : C.carrier) (f : V → ℝ) :
    ∑ j ∈ Finset.univ.erase i.1, A i.1 j * f j =
      (∑ j ∈ (Finset.univ : Finset C.carrier).erase i, diagBlock A C.carrier i j * f j.1) +
        ∑ j ∈ Finset.univ.filter (fun j : V ↦
          j ∉ C.finset ∧
            sccLevel (interactionDigraph A) ((interactionDigraph A).toSCC j) <
              sccLevel (interactionDigraph A) C),
          A i.1 j * f j := by
  have hfull := sum_row_eq_diagBlock_add_lower_levels A C i f
  have hV := Finset.add_sum_erase (Finset.univ : Finset V) (fun j ↦ A i.1 j * f j)
    (Finset.mem_univ i.1)
  have hC := Finset.add_sum_erase (Finset.univ : Finset C.carrier)
    (fun j : C.carrier ↦ diagBlock A C.carrier i j * f j.1) (Finset.mem_univ i)
  rw [diagBlock_apply] at hC
  linarith

end BlockSubmatrices

end Papers.arxiv_2509_13493
