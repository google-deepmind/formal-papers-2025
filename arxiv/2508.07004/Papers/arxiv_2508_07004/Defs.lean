module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Fung, Johnny Lim, "On the spectrum
   and energy of digraphs with self-loops", arXiv:2508.07004 (arXiv:2508.07004v2),
   https://arxiv.org/abs/2508.07004. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.CycleFactor
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.LinearAlgebra.Matrix.PerronReducible

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Digraphs with Self-Loops: Combinatorial Parameters, Spectrum, Energy, and Complement

Foundational definitions and basic identities for digraphs with self-loops from *On the Spectrum
and Energy of Digraphs with Self-Loops* (`arXiv:2508.07004v2`), stated on canonical `Digraph V`
and `SimpleGraph V` carriers inside `namespace Papers.«arxiv-2508.07004»`:

1. **Combinatorial parameters**: `selfLoopSet` ($S$), `Digraph.loopCount` ($\sigma$, with
   specializations `loopCount_diagDigraph`, `loopCount_loopless`, and `loopCount_reverse`),
   `nonLoopArcCount` ($m$), `twoCycleCount` ($c_2$), `IsAcyclicWithLoops`,
   `selfLoopDegree` ($\mathrm{deg}_{G_S}(v)$), `IsSelfLoopBidegreed`, and symmetrization
   `toDigraphWithLoops` ($\overleftrightarrow{G_S}$).
2. **Complex spectrum, spectral radius, and energy**: `eigenvaluesC`, `spectralRadius`
   ($\rho(D_S)$), `energy` ($E(D_S)$), and `looplessEnergy` ($E(D)$).
3. **Self-loop complement**: `deltaSigma` ($\delta_\sigma$), `selfLoopComplement`
   ($\overline{D_S}$), adjacency-matrix decomposition $A(D_S) + A(\overline{D_S}) = J_n -
   \delta_\sigma I_n$, arc/loop counts, and $(n - r - \delta_\sigma)$-regularity.

## Main declarations

- `Papers.«arxiv-2508.07004».selfLoopSet`,
  `Papers.«arxiv-2508.07004».nonLoopArcCount`, `Papers.«arxiv-2508.07004».twoCycleCount`,
  `Papers.«arxiv-2508.07004».IsAcyclicWithLoops`
- `Papers.«arxiv-2508.07004».selfLoopDegree`, `Papers.«arxiv-2508.07004».IsSelfLoopBidegreed`,
  `Papers.«arxiv-2508.07004».toDigraphWithLoops`,
  `Papers.«arxiv-2508.07004».isRegularOfDegree_toDigraphWithLoops_iff`
- `Papers.«arxiv-2508.07004».eigenvaluesC`, `Papers.«arxiv-2508.07004».spectralRadius`,
  `Papers.«arxiv-2508.07004».energy`, `Papers.«arxiv-2508.07004».looplessEnergy`
- `Papers.«arxiv-2508.07004».deltaSigma`, `Papers.«arxiv-2508.07004».selfLoopComplement`,
  `Papers.«arxiv-2508.07004».adjMatrix_selfLoopComplement_add_adjMatrix`,
  `Papers.«arxiv-2508.07004».isRegularOfDegree_selfLoopComplement`

## Source correspondence

- `v4_Digraph_loop.tex` (`arXiv:2508.07004v2`):
  - `\label{sec1}` (lines 292–331): `selfLoopSet`, `Digraph.loopCount`, `nonLoopArcCount`,
    `twoCycleCount`, `IsAcyclicWithLoops`, `selfLoopDegree`, `IsSelfLoopBidegreed`,
    `toDigraphWithLoops`, `isRegularOfDegree_toDigraphWithLoops_iff`.
  - `\label{E(D_S)}` (lines 395–403): `energy`, `looplessEnergy`.
  - `\label{complement_def}` and following remark (lines 1106–1124): `deltaSigma`,
    `selfLoopComplement`, `adjMatrix_selfLoopComplement_add_adjMatrix`,
    `isRegularOfDegree_selfLoopComplement`.

-/

public section

namespace Papers.arxiv_2508_07004

open Finset Function Polynomial
open scoped Matrix

/-! ### 1. Combinatorial Parameters of Digraphs with Self-Loops -/

section Parameters

variable {V : Type*}

/-- The finite set $S$ of vertices of a digraph `D` carrying a directed self-loop `(v, v)`. -/
noncomputable def selfLoopSet [Fintype V] (D : Digraph V) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ D.Adj v v

theorem selfLoopSet_def [Fintype V] (D : Digraph V) [DecidablePred fun v ↦ D.Adj v v] :
    selfLoopSet D = Finset.univ.filter fun v ↦ D.Adj v v := by
  classical ext v; simp [selfLoopSet]

@[simp, grind =]
theorem mem_selfLoopSet_iff [Fintype V] {D : Digraph V} {v : V} :
    v ∈ selfLoopSet D ↔ D.Adj v v := by
  classical simp [selfLoopSet]

/-- `D.loopCount` equals `(selfLoopSet D).card`. -/
theorem loopCount_eq_card_selfLoopSet [Fintype V] (D : Digraph V) :
    D.loopCount = (selfLoopSet D).card := by
  classical
  rw [D.loopCount_eq_card_filter, selfLoopSet_def]

/-- The self-loop count `D.loopCount` equals the trace of `D.adjMatrix ℕ`. -/
theorem loopCount_eq_trace_adjMatrix [Fintype V] (D : Digraph V) :
    D.loopCount = (D.adjMatrix ℕ).trace := by
  classical
  rw [loopCount_eq_card_selfLoopSet, selfLoopSet_def, Matrix.trace, Finset.card_filter]
  exact Finset.sum_congr rfl fun v _ ↦ by simp [Digraph.adjMatrix_apply]

theorem loopCount_eq_zero_iff_isLoopless [Finite V] (D : Digraph V) :
    D.loopCount = 0 ↔ D.IsLoopless := by
  let _ := Fintype.ofFinite V
  rw [loopCount_eq_card_selfLoopSet, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_selfLoopSet_iff, Digraph.isLoopless_iff]

/-- Every vertex of `Digraph.diagDigraph V` carries a self-loop, so its `loopCount` equals
`Fintype.card V`. -/
theorem loopCount_diagDigraph [Fintype V] :
    (Digraph.diagDigraph V).loopCount = Fintype.card V :=
  Digraph.loopCount_eq_card_iff.mpr fun _ ↦ rfl

/-- The underlying loopless digraph `D.loopless` has zero self-loops. -/
theorem loopCount_loopless (D : Digraph V) : D.loopless.loopCount = 0 := by
  rw [Digraph.loopCount_def]; simp

/-- Reversing all arcs preserves the self-loop count. -/
theorem loopCount_reverse (D : Digraph V) :
    D.reverse.loopCount = D.loopCount := by
  rw [Digraph.loopCount_def, Digraph.loopCount_def]; congr 1

/-- The size $m = |\mathcal{A}'|$ of `D`, counting directed arcs between distinct vertices. -/
noncomputable def nonLoopArcCount [Fintype V] (D : Digraph V) : ℕ :=
  D.loopless.arcCount

theorem nonLoopArcCount_def [Fintype V] (D : Digraph V) :
    nonLoopArcCount D = D.loopless.arcCount := by rfl

/-- Total directed arcs decompose into non-loop arcs plus self-loops: $m + \sigma = |\mathcal{A}|$.
-/
theorem nonLoopArcCount_add_loopCount_eq_arcCount [Fintype V] (D : Digraph V) :
    nonLoopArcCount D + D.loopCount = D.arcCount := by
  classical
  let diagEmb : V ↪ V × V := ⟨fun v ↦ (v, v), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  rw [nonLoopArcCount_def, loopCount_eq_card_selfLoopSet, D.loopless.arcCount_eq_card_filter,
    D.arcCount_eq_card_filter]
  have hdisj :
      Disjoint (Finset.univ.filter fun p : V × V ↦ D.loopless.Adj p.1 p.2)
        ((selfLoopSet D).map diagEmb) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter] at hp1
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hp2
    exact hp1.2.2 rfl
  have hunion :
      (Finset.univ.filter fun p : V × V ↦ D.loopless.Adj p.1 p.2) ∪
        ((selfLoopSet D).map diagEmb) =
        Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2 := by
    ext ⟨u, v⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Digraph.loopless_adj, Finset.mem_map, diagEmb, mem_selfLoopSet_iff]
    constructor
    · rintro (⟨h, _⟩ | ⟨w, hw, hw1⟩)
      · exact h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw1
        exact hw
    · intro h
      by_cases huv : u = v
      · subst huv; exact Or.inr ⟨u, h, rfl⟩
      · exact Or.inl ⟨h, huv⟩
  rw [← Finset.card_map diagEmb, ← Finset.card_union_of_disjoint hdisj, hunion]

/-- `nonLoopArcCount D` equals the sum of off-diagonal entries of `D.adjMatrix ℕ`. -/
theorem nonLoopArcCount_eq_sum_offDiag [Fintype V] [DecidableEq V] (D : Digraph V) :
    nonLoopArcCount D = ∑ u : V, ∑ v ∈ Finset.univ.erase u, D.adjMatrix ℕ u v := by
  have hsum := D.sum_adjMatrix ℕ
  rw [← nonLoopArcCount_add_loopCount_eq_arcCount, loopCount_eq_trace_adjMatrix,
    Matrix.trace] at hsum
  simp only [Matrix.diag_apply, Nat.cast_id] at hsum
  have hsplit : (∑ u : V, ∑ v : V, D.adjMatrix ℕ u v) =
      (∑ u : V, ∑ v ∈ Finset.univ.erase u, D.adjMatrix ℕ u v) +
        (∑ u : V, D.adjMatrix ℕ u u) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  exact Nat.add_right_cancel (hsum.symm.trans hsplit)

/-- `nonLoopArcCount D` is bounded above by `n * (n - 1)`. -/
theorem nonLoopArcCount_le_card_mul_pred [Fintype V] (D : Digraph V) :
    nonLoopArcCount D ≤ Fintype.card V * (Fintype.card V - 1) := by
  classical
  rw [nonLoopArcCount_eq_sum_offDiag]
  calc ∑ u : V, ∑ v ∈ Finset.univ.erase u, D.adjMatrix ℕ u v
      ≤ ∑ u : V, ∑ _v ∈ Finset.univ.erase u, 1 := by
        refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
        rw [Digraph.adjMatrix_apply]; split_ifs <;> omega
    _ = ∑ _u : V, (Fintype.card V - 1) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp only [Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    _ = Fintype.card V * (Fintype.card V - 1) := by simp

@[simp]
theorem nonLoopArcCount_bot [Fintype V] : nonLoopArcCount (⊥ : Digraph V) = 0 := by
  simp [nonLoopArcCount_def]

@[simp]
theorem nonLoopArcCount_diagDigraph [Fintype V] :
    nonLoopArcCount (Digraph.diagDigraph V) = 0 := by
  have h : (Digraph.diagDigraph V).loopless = ⊥ := by
    ext u v; simp [Digraph.loopless_adj]
  simp [nonLoopArcCount_def, h]

@[simp]
theorem nonLoopArcCount_loopless [Fintype V] (D : Digraph V) :
    nonLoopArcCount D.loopless = nonLoopArcCount D := by
  simp [nonLoopArcCount_def]

@[simp]
theorem nonLoopArcCount_reverse [Fintype V] (D : Digraph V) :
    nonLoopArcCount D.reverse = nonLoopArcCount D := by
  rw [nonLoopArcCount_def, nonLoopArcCount_def, ← Digraph.reverse_loopless,
    Digraph.arcCount_reverse]

/-- The number $c_2$ of non-loop closed walks of length two: ordered pairs `(u, v)` of distinct
vertices with both `D.Adj u v` and `D.Adj v u`. -/
noncomputable def twoCycleCount [Fintype V] (D : Digraph V) : ℕ := by
  classical exact #(Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ D.Adj p.1 p.2 ∧ D.Adj p.2 p.1)

theorem twoCycleCount_def [Fintype V] (D : Digraph V)
    [DecidablePred fun p : V × V ↦ p.1 ≠ p.2 ∧ D.Adj p.1 p.2 ∧ D.Adj p.2 p.1] :
    twoCycleCount D =
      #(Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ D.Adj p.1 p.2 ∧ D.Adj p.2 p.1) := by
  classical rw [twoCycleCount]; congr 1; ext p; simp

/-- Every 2-cycle walk `(u, v)` contributes a non-loop arc, so $c_2 \le m$. -/
theorem twoCycleCount_le_nonLoopArcCount [Fintype V] (D : Digraph V) :
    twoCycleCount D ≤ nonLoopArcCount D := by
  classical
  rw [twoCycleCount, nonLoopArcCount_def, D.loopless.arcCount_eq_card_filter]
  refine Finset.card_le_card fun ⟨u, v⟩ hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.loopless_adj, ne_eq] at hp ⊢
  exact ⟨hp.2.1, hp.1⟩

/-- Equality $c_2 = m$ holds if and only if `D` is symmetric (`D.IsSymmetric`). -/
theorem twoCycleCount_eq_nonLoopArcCount_iff_isSymmetric [Fintype V] (D : Digraph V) :
    twoCycleCount D = nonLoopArcCount D ↔ D.IsSymmetric := by
  classical
  rw [twoCycleCount, nonLoopArcCount_def, D.loopless.arcCount_eq_card_filter]
  have hsub :
      (Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ D.Adj p.1 p.2 ∧ D.Adj p.2 p.1) ⊆
        (Finset.univ.filter fun p : V × V ↦ D.loopless.Adj p.1 p.2) := by
    intro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.loopless_adj, ne_eq] at hp ⊢
    exact ⟨hp.2.1, hp.1⟩
  constructor
  · intro hcard u v huv
    by_cases heq : u = v
    · exact heq ▸ huv
    · have heqset := Finset.eq_of_subset_of_card_le hsub hcard.ge
      have hmem : (u, v) ∈ Finset.univ.filter fun p : V × V ↦ D.loopless.Adj p.1 p.2 := by
        simp [huv, heq]
      rw [← heqset, Finset.mem_filter] at hmem
      exact hmem.2.2.2
  · intro hsymm
    refine le_antisymm (Finset.card_le_card hsub) (Finset.card_le_card fun ⟨u, v⟩ hp ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.loopless_adj, ne_eq] at hp ⊢
    exact ⟨hp.2, hp.1, hsymm hp.1⟩

@[simp]
theorem twoCycleCount_bot [Fintype V] : twoCycleCount (⊥ : Digraph V) = 0 := by
  classical simp [twoCycleCount]

@[simp]
theorem twoCycleCount_diagDigraph [Fintype V] :
    twoCycleCount (Digraph.diagDigraph V) = 0 := by
  classical
  rw [twoCycleCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨u, v⟩ _ ⟨hne, h1, _⟩
  exact hne h1

@[simp]
theorem twoCycleCount_loopless [Fintype V] (D : Digraph V) :
    twoCycleCount D.loopless = twoCycleCount D := by
  classical
  rw [twoCycleCount, twoCycleCount]
  congr 1; ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.loopless_adj]
  tauto

@[simp]
theorem twoCycleCount_reverse [Fintype V] (D : Digraph V) :
    twoCycleCount D.reverse = twoCycleCount D := by
  classical
  rw [twoCycleCount, twoCycleCount]
  congr 1; ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.reverse_adj]
  tauto

/-- The trace of `(D.adjMatrix R) ^ 2` equals `twoCycleCount D + D.loopCount` in any semiring. -/
theorem trace_adjMatrix_sq [Fintype V] [DecidableEq V] (D : Digraph V) (R : Type*) [Semiring R] :
    ((D.adjMatrix R) ^ 2).trace = (twoCycleCount D : R) + (D.loopCount : R) := by
  classical
  have hnat : ((D.adjMatrix ℕ) ^ 2).trace = twoCycleCount D + D.loopCount := by
    rw [sq, Matrix.trace]
    have hdiag (u : V) :
        (D.adjMatrix ℕ * D.adjMatrix ℕ) u u =
          #(Finset.univ.filter fun v : V ↦ u ≠ v ∧ D.Adj u v ∧ D.Adj v u) +
            if D.Adj u u then 1 else 0 := by
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have hself : D.adjMatrix ℕ u u * D.adjMatrix ℕ u u = if D.Adj u u then 1 else 0 := by
        rw [Digraph.adjMatrix_apply]; split_ifs <;> simp
      have hoff : ∑ v ∈ Finset.univ.erase u, D.adjMatrix ℕ u v * D.adjMatrix ℕ v u =
          #(Finset.univ.filter fun v : V ↦ u ≠ v ∧ D.Adj u v ∧ D.Adj v u) := by
        rw [Finset.card_filter]
        have h1 : ∑ v ∈ Finset.univ.erase u, D.adjMatrix ℕ u v * D.adjMatrix ℕ v u =
            ∑ v : V, if u ≠ v then D.adjMatrix ℕ u v * D.adjMatrix ℕ v u else 0 := by
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext v; simp [ne_comm]) fun _ _ ↦ rfl
        rw [h1]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Digraph.adjMatrix_apply, Digraph.adjMatrix_apply]
        by_cases huv : u = v
        · simp [huv]
        · by_cases h1 : D.Adj u v <;> by_cases h2 : D.Adj v u <;> simp [huv, h1, h2]
      omega
    simp_rw [Matrix.diag_apply, hdiag, Finset.sum_add_distrib]
    congr 1
    · rw [twoCycleCount, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : u ≠ v ∧ D.Adj u v ∧ D.Adj v u <;> simp [hv]
    · rw [loopCount_eq_card_selfLoopSet, selfLoopSet_def, Finset.card_filter]
  have hmap : ((D.adjMatrix ℕ) ^ 2).map (Nat.cast : ℕ → R) = (D.adjMatrix R) ^ 2 := by
    ext i j; simp [sq, Matrix.mul_apply]
  have htr : (((D.adjMatrix ℕ) ^ 2).map (Nat.cast : ℕ → R)).trace =
      ((((D.adjMatrix ℕ) ^ 2).trace : ℕ) : R) := by
    simp [Matrix.trace, Matrix.diag_apply]
  rw [← hmap, htr, hnat, Nat.cast_add]

/-- A digraph with self-loops is acyclic if it contains no directed cycle of length at least `2`
(`D.loopless.IsAcyclic`). -/
def IsAcyclicWithLoops (D : Digraph V) : Prop := D.loopless.IsAcyclic

theorem isAcyclicWithLoops_def (D : Digraph V) :
    IsAcyclicWithLoops D = D.loopless.IsAcyclic := by rfl

@[simp, grind =]
theorem isAcyclicWithLoops_iff {D : Digraph V} :
    IsAcyclicWithLoops D ↔ D.loopless.IsAcyclic := by rfl

/-- The undirected self-loop degree $\mathrm{deg}_{G_S}(v)$ of `v` in a simple graph `G` with
self-loop vertex set `S`, where each undirected self-loop contributes `2` to the degree. -/
def selfLoopDegree [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) : ℕ :=
  G.degree v + if v ∈ S then 2 else 0

theorem selfLoopDegree_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) :
    selfLoopDegree G S v = G.degree v + if v ∈ S then 2 else 0 := by rfl

@[simp, grind =]
theorem selfLoopDegree_mem [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {v : V} (hv : v ∈ S) : selfLoopDegree G S v = G.degree v + 2 := by
  simp [selfLoopDegree, hv]

@[simp, grind =]
theorem selfLoopDegree_notMem [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {v : V} (hv : v ∉ S) : selfLoopDegree G S v = G.degree v := by
  simp [selfLoopDegree, hv]

/-- An undirected self-loop graph `G_S` is `(a, b)`-bidegreed if every vertex has `selfLoopDegree`
equal to `a` or `b`. -/
def IsSelfLoopBidegreed [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (a b : ℕ) : Prop :=
  ∀ v : V, selfLoopDegree G S v = a ∨ selfLoopDegree G S v = b

@[simp, grind =]
theorem isSelfLoopBidegreed_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {a b : ℕ} :
    IsSelfLoopBidegreed G S a b ↔
      ∀ v : V, selfLoopDegree G S v = a ∨ selfLoopDegree G S v = b := by rfl

/-- The symmetrization $\overleftrightarrow{G_S}$ of an undirected simple graph `G` with self-loop
vertex set `S`, replacing each undirected edge by a pair of opposite arcs and each loop in `S` by a
directed self-loop. -/
def toDigraphWithLoops (G : SimpleGraph V) (S : Set V) : Digraph V where
  Adj u v := G.Adj u v ∨ (u = v ∧ u ∈ S)

theorem toDigraphWithLoops_def (G : SimpleGraph V) (S : Set V) :
    toDigraphWithLoops G S = ⟨fun u v ↦ G.Adj u v ∨ (u = v ∧ u ∈ S)⟩ := by rfl

@[simp, grind =]
theorem toDigraphWithLoops_adj (G : SimpleGraph V) (S : Set V) (u v : V) :
    (toDigraphWithLoops G S).Adj u v ↔ G.Adj u v ∨ (u = v ∧ u ∈ S) := by rfl

/-- Every symmetrization `toDigraphWithLoops G S` is a symmetric digraph. -/
theorem isSymmetric_toDigraphWithLoops (G : SimpleGraph V) (S : Set V) :
    (toDigraphWithLoops G S).IsSymmetric := by
  rintro u v (h | ⟨rfl, h⟩)
  · exact Or.inl h.symm
  · exact Or.inr ⟨rfl, h⟩

@[simp]
theorem loopless_toDigraphWithLoops (G : SimpleGraph V) (S : Set V) :
    (toDigraphWithLoops G S).loopless = G.toDigraph := by
  ext u v
  simp only [Digraph.loopless_adj, toDigraphWithLoops_adj, SimpleGraph.toDigraph_adj]
  constructor
  · rintro ⟨h | ⟨rfl, _⟩, hne⟩; exacts [h, (hne rfl).elim]
  · intro h; exact ⟨Or.inl h, h.ne⟩

@[simp]
theorem selfLoopSet_toDigraphWithLoops [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    selfLoopSet (toDigraphWithLoops G (S : Set V)) = S := by
  ext v; simp

theorem loopCount_toDigraphWithLoops (G : SimpleGraph V) (S : Finset V) :
    (toDigraphWithLoops G (S : Set V)).loopCount = S.card := by
  rw [Digraph.loopCount_def, ← Set.ncard_coe_finset]
  exact congrArg Set.ncard (by ext v; simp)

@[simp]
theorem nonLoopArcCount_toDigraphWithLoops [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) :
    nonLoopArcCount (toDigraphWithLoops G S) = 2 * G.edgeFinset.card := by
  classical
  rw [nonLoopArcCount_def, loopless_toDigraphWithLoops,
    Digraph.arcCount_eq_card_filter, ← G.sum_degrees_eq_twice_card_edges]
  simp only [SimpleGraph.toDigraph_adj]
  have hsum : ∑ v : V, G.degree v =
      ∑ p : V × V, if G.Adj p.1 p.2 then 1 else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter]
  rw [Finset.card_filter, hsum]

@[simp]
theorem twoCycleCount_toDigraphWithLoops [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) :
    twoCycleCount (toDigraphWithLoops G S) = 2 * G.edgeFinset.card := by
  rw [(twoCycleCount_eq_nonLoopArcCount_iff_isSymmetric _).mpr
    (isSymmetric_toDigraphWithLoops G S), nonLoopArcCount_toDigraphWithLoops]

/-- The out-degree of `v` in `toDigraphWithLoops G S` equals `G.degree v + 1` if `v ∈ S`, else
`G.degree v`. -/
theorem outDegree_toDigraphWithLoops [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (v : V) :
    (toDigraphWithLoops G (S : Set V)).outDegree v = G.degree v + if v ∈ S then 1 else 0 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree,
    G.neighborFinset_eq_filter]
  have hpart : (Finset.univ.filter fun w : V ↦ G.Adj v w ∨ (v = w ∧ v ∈ S)) =
      (Finset.univ.filter fun w : V ↦ G.Adj v w) ∪ (if v ∈ S then {v} else ∅) := by
    ext w; by_cases hv : v ∈ S <;> simp [hv, eq_comm, or_comm]
  have hdisj : Disjoint (Finset.univ.filter fun w : V ↦ G.Adj v w)
      (if v ∈ S then {v} else ∅) := by
    by_cases hv : v ∈ S <;> simp [hv]
  have hfil : (Finset.univ.filter fun w : V ↦ (toDigraphWithLoops G (S : Set V)).Adj v w) =
      Finset.univ.filter fun w : V ↦ G.Adj v w ∨ (v = w ∧ v ∈ S) := by
    ext w; simp [toDigraphWithLoops_adj]
  rw [hfil, hpart, Finset.card_union_of_disjoint hdisj]
  by_cases hv : v ∈ S <;> simp [hv]

/-- The in-degree of `v` in `toDigraphWithLoops G S` equals `G.degree v + 1` if `v ∈ S`, else
`G.degree v`. -/
theorem inDegree_toDigraphWithLoops [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (v : V) :
    (toDigraphWithLoops G (S : Set V)).inDegree v = G.degree v + if v ∈ S then 1 else 0 := by
  rw [← Digraph.outDegree_reverse,
    (Digraph.isSymmetric_iff_reverse_eq.mp (isSymmetric_toDigraphWithLoops G (S : Set V))),
    outDegree_toDigraphWithLoops]

/-- Digraph `r`-regularity of `toDigraphWithLoops G S` is equivalent to `selfLoopDegree G S`
equaling `r + 1` on `S` and `r` off `S`. -/
theorem isRegularOfDegree_toDigraphWithLoops_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (r : ℕ) :
    (toDigraphWithLoops G (S : Set V)).IsRegularOfDegree r ↔
      ∀ v : V, selfLoopDegree G S v = if v ∈ S then r + 1 else r := by
  simp only [Digraph.isRegularOfDegree_iff, outDegree_toDigraphWithLoops,
    inDegree_toDigraphWithLoops, and_self, selfLoopDegree]
  refine forall_congr' fun v ↦ ?_
  by_cases hv : v ∈ S <;> simp [hv]

end Parameters

/-! ### 2. Complex Spectrum, Spectral Radius, Energy, and Complement -/

section SpectrumAndEnergy

variable {V : Type*}

/-- Complex eigenvalues of `D` counted with algebraic multiplicity as the multiset of roots of
`(D.adjMatrix ℂ).charpoly`. -/
noncomputable def eigenvaluesC [Fintype V] (D : Digraph V) : Multiset ℂ := by
  classical exact ((D.adjMatrix ℂ).charpoly).roots

theorem eigenvaluesC_def [Fintype V] [DecidableEq V] (D : Digraph V) :
    eigenvaluesC D = ((D.adjMatrix ℂ).charpoly).roots := by
  rw [eigenvaluesC]; convert rfl

/-- The total number of complex eigenvalues of `D` (with multiplicity) equals `Fintype.card V`. -/
@[simp]
theorem card_eigenvaluesC [Fintype V] (D : Digraph V) :
    (eigenvaluesC D).card = Fintype.card V := by
  classical
  rw [eigenvaluesC_def, IsAlgClosed.card_roots_eq_natDegree (p := (D.adjMatrix ℂ).charpoly),
    Matrix.charpoly_natDegree_eq_dim]

/-- A complex scalar `z` belongs to `eigenvaluesC D` iff it is a root of `(D.adjMatrix ℂ).charpoly`.
-/
theorem mem_eigenvaluesC_iff_eval_charpoly_eq_zero [Fintype V] [DecidableEq V] (D : Digraph V)
    (z : ℂ) :
    z ∈ eigenvaluesC D ↔ ((D.adjMatrix ℂ).charpoly).eval z = 0 := by
  rw [eigenvaluesC_def, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    Polynomial.IsRoot.def]

/-- A complex scalar `z` belongs to `eigenvaluesC D` iff `z ∈ spectrum ℂ (D.adjMatrix ℂ)`. -/
theorem mem_eigenvaluesC_iff_mem_spectrum [Fintype V] [DecidableEq V] (D : Digraph V) (z : ℂ) :
    z ∈ eigenvaluesC D ↔ z ∈ spectrum ℂ (D.adjMatrix ℂ) := by
  rw [mem_eigenvaluesC_iff_eval_charpoly_eq_zero,
    ← Polynomial.IsRoot.def, ← Matrix.mem_spectrum_iff_isRoot_charpoly]

/-- The spectral radius $\rho(D_S)$ of `D`, defined via `Matrix.perronRoot (D.adjMatrix ℝ)`. -/
noncomputable def spectralRadius [Fintype V] (D : Digraph V) : ℝ :=
  Matrix.perronRoot (D.adjMatrix ℝ)

theorem spectralRadius_def [Fintype V] (D : Digraph V) :
    spectralRadius D = Matrix.perronRoot (D.adjMatrix ℝ) := by rfl

/-- The spectral radius of any finite digraph is nonnegative. -/
theorem spectralRadius_nonneg [Fintype V] (D : Digraph V) : 0 ≤ spectralRadius D :=
  Matrix.perronRoot_nonneg _

/-- Every entry of `D.adjMatrix ℝ` is nonnegative. -/
theorem adjMatrix_nonneg (D : Digraph V) (u v : V) : 0 ≤ D.adjMatrix ℝ u v := by
  classical rw [Digraph.adjMatrix_apply]; split_ifs <;> norm_num

/-- Every complex eigenvalue `z ∈ eigenvaluesC D` satisfies `‖z‖ ≤ spectralRadius D`. -/
theorem norm_le_spectralRadius_of_mem_eigenvaluesC [Fintype V] {D : Digraph V} {z : ℂ}
    (hz : z ∈ eigenvaluesC D) : ‖z‖ ≤ spectralRadius D := by
  classical
  have hmem : z ∈ spectrum ℂ ((D.adjMatrix ℝ).map Complex.ofReal) := by
    have hmap : (D.adjMatrix ℝ).map Complex.ofReal = D.adjMatrix ℂ :=
      D.map_adjMatrix Complex.ofReal Complex.ofReal_zero Complex.ofReal_one
    rw [hmap]
    exact (mem_eigenvaluesC_iff_mem_spectrum D z).mp hz
  have hle : (‖z‖₊ : ENNReal) ≤ _root_.spectralRadius ℂ ((D.adjMatrix ℝ).map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le z hmem le_rfl
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot,
    ← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg _)).mp hle

/-- The energy $E(D_S) = \sum_{i=1}^n |\mathrm{Re}(\lambda_i) - \sigma / n|$ of a digraph with
self-loops. -/
noncomputable def energy [Fintype V] (D : Digraph V) : ℝ :=
  ((eigenvaluesC D).map fun z ↦ |z.re - (D.loopCount : ℝ) / (Fintype.card V : ℝ)|).sum

theorem energy_def [Fintype V] (D : Digraph V) :
    energy D =
      ((eigenvaluesC D).map fun z ↦ |z.re - (D.loopCount : ℝ) / (Fintype.card V : ℝ)|).sum := by
  rfl

/-- The digraph energy `energy D` is nonnegative. -/
theorem energy_nonneg [Fintype V] (D : Digraph V) : 0 ≤ energy D :=
  Multiset.sum_nonneg fun _ hx ↦ by
    obtain ⟨_, -, rfl⟩ := Multiset.mem_map.mp hx
    exact abs_nonneg _

/-- The Peña–Rada energy $E(D) = \sum_{i=1}^n |\mathrm{Re}(\lambda_i(D))|$ of the underlying
loopless simple digraph `D.loopless`. -/
noncomputable def looplessEnergy [Fintype V] (D : Digraph V) : ℝ :=
  ((eigenvaluesC D.loopless).map fun z ↦ |z.re|).sum

theorem looplessEnergy_def [Fintype V] (D : Digraph V) :
    looplessEnergy D = ((eigenvaluesC D.loopless).map fun z ↦ |z.re|).sum := by rfl

/-- The loopless energy `looplessEnergy D` is nonnegative. -/
theorem looplessEnergy_nonneg [Fintype V] (D : Digraph V) : 0 ≤ looplessEnergy D :=
  Multiset.sum_nonneg fun _ hx ↦ by
    obtain ⟨_, -, rfl⟩ := Multiset.mem_map.mp hx
    exact abs_nonneg _

/-- The indicator $\delta_\sigma$: `1` when `D.loopCount = 0`, and `0` when `D` has at least
one self-loop. -/
noncomputable def deltaSigma (D : Digraph V) : ℕ :=
  if D.loopCount = 0 then 1 else 0

theorem deltaSigma_def (D : Digraph V) :
    deltaSigma D = if D.loopCount = 0 then 1 else 0 := by rfl

@[simp, grind =]
theorem deltaSigma_of_loopCount_eq_zero {D : Digraph V}
    (h : D.loopCount = 0) : deltaSigma D = 1 := by simp [deltaSigma, h]

@[simp, grind =]
theorem deltaSigma_of_loopCount_pos {D : Digraph V}
    (h : 0 < D.loopCount) : deltaSigma D = 0 := by simp [deltaSigma, h.ne']

/-- The complement $\overline{D_S}$ of a digraph with self-loops: complements off-diagonal arcs,
complements self-loops $S \mapsto V \setminus S$ when $S \neq \emptyset$, and has no self-loops
when $S = \emptyset$. -/
def selfLoopComplement (D : Digraph V) : Digraph V where
  Adj u v := ¬ D.Adj u v ∧ (u = v → ∃ w : V, D.Adj w w)

theorem selfLoopComplement_def (D : Digraph V) :
    selfLoopComplement D = ⟨fun u v ↦ ¬ D.Adj u v ∧ (u = v → ∃ w : V, D.Adj w w)⟩ := by rfl

@[simp, grind =]
theorem selfLoopComplement_adj (D : Digraph V) (u v : V) :
    (selfLoopComplement D).Adj u v ↔ ¬ D.Adj u v ∧ (u = v → ∃ w : V, D.Adj w w) := by rfl

/-- When `D` has at least one self-loop, `selfLoopComplement D` coincides with `Dᶜ`. -/
theorem selfLoopComplement_eq_compl_of_exists_loop {D : Digraph V} (h : ∃ w : V, D.Adj w w) :
    selfLoopComplement D = Dᶜ := by
  ext u v; simp [selfLoopComplement_adj, h]

/-- When `D` is loopless, `selfLoopComplement D` coincides with `Dᶜ.loopless`. -/
theorem selfLoopComplement_eq_loopless_compl_of_isLoopless {D : Digraph V} (h : D.IsLoopless) :
    selfLoopComplement D = Dᶜ.loopless := by
  ext u v
  simp only [selfLoopComplement_adj, Digraph.loopless_adj, Digraph.compl_adj, ne_eq]
  constructor
  · rintro ⟨hn, hw⟩; refine ⟨hn, fun heq ↦ ?_⟩
    obtain ⟨w, hw'⟩ := hw heq; exact h w hw'
  · rintro ⟨hn, hne⟩; exact ⟨hn, fun heq ↦ (hne heq).elim⟩

/-- Fundamental adjacency-matrix decomposition $A(\overline{D_S}) + A(D_S) = J_n - \delta_\sigma
I_n$. -/
theorem adjMatrix_selfLoopComplement_add_adjMatrix [Finite V] [DecidableEq V] (D : Digraph V)
    (R : Type*) [Ring R] :
    (selfLoopComplement D).adjMatrix R + D.adjMatrix R =
      Matrix.of (fun _ _ : V ↦ (1 : R)) - (deltaSigma D : R) • (1 : Matrix V V R) := by
  classical
  let _ := Fintype.ofFinite V
  ext u v
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.one_apply, smul_eq_mul, Digraph.adjMatrix_apply, selfLoopComplement_adj]
  by_cases huv : u = v
  · subst huv
    by_cases hσ : D.loopCount = 0
    · have hloop : D.IsLoopless := (loopCount_eq_zero_iff_isLoopless D).mp hσ
      have hne : ¬ ∃ w : V, D.Adj w w := fun ⟨w, hw⟩ ↦ hloop w hw
      simp [hσ, hloop u, hne]
    · have hpos : 0 < D.loopCount := Nat.pos_of_ne_zero hσ
      rw [loopCount_eq_card_selfLoopSet, Finset.card_pos] at hpos
      obtain ⟨w, hw⟩ := hpos
      have hex : ∃ x : V, D.Adj x x := ⟨w, mem_selfLoopSet_iff.mp hw⟩
      rw [deltaSigma_of_loopCount_pos (Nat.pos_of_ne_zero hσ)]
      by_cases hu : D.Adj u u <;> simp [hu, hex]
  · by_cases hadj : D.Adj u v <;> simp [huv, hadj]

/-- When `D.loopCount > 0`, `selfLoopComplement D` has `Fintype.card V - D.loopCount`
self-loops. -/
theorem loopCount_selfLoopComplement_of_pos [Fintype V] {D : Digraph V}
    (h : 0 < D.loopCount) :
    (selfLoopComplement D).loopCount = Fintype.card V - D.loopCount := by
  classical
  rw [loopCount_eq_card_selfLoopSet, Finset.card_pos] at h
  obtain ⟨w, hw⟩ := h
  rw [selfLoopComplement_eq_compl_of_exists_loop ⟨w, mem_selfLoopSet_iff.mp hw⟩,
    loopCount_eq_card_selfLoopSet]
  have hset : selfLoopSet Dᶜ = (selfLoopSet D)ᶜ := by ext v; simp
  rw [hset, Finset.card_compl, loopCount_eq_card_selfLoopSet]

/-- When `D.loopCount = 0`, `selfLoopComplement D` also has zero self-loops. -/
theorem loopCount_selfLoopComplement_of_zero [Finite V] {D : Digraph V}
    (h : D.loopCount = 0) :
    (selfLoopComplement D).loopCount = 0 := by
  rw [selfLoopComplement_eq_loopless_compl_of_isLoopless
    ((loopCount_eq_zero_iff_isLoopless D).mp h), loopCount_loopless]

/-- The non-loop arc counts of `D` and `selfLoopComplement D` sum to `n * (n - 1)`. -/
theorem nonLoopArcCount_selfLoopComplement_add [Fintype V] (D : Digraph V) :
    nonLoopArcCount (selfLoopComplement D) + nonLoopArcCount D =
      Fintype.card V * (Fintype.card V - 1) := by
  classical
  have hdisj :
      Disjoint (Finset.univ.filter fun p : V × V ↦ (selfLoopComplement D).loopless.Adj p.1 p.2)
        (Finset.univ.filter fun p : V × V ↦ D.loopless.Adj p.1 p.2) := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.loopless_adj,
      selfLoopComplement_adj] at h1 h2
    exact h1.1.1 h2.1
  have hunion :
      (Finset.univ.filter fun p : V × V ↦ (selfLoopComplement D).loopless.Adj p.1 p.2) ∪
        (Finset.univ.filter fun p : V × V ↦ D.loopless.Adj p.1 p.2) =
        Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 := by
    ext ⟨u, v⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Digraph.loopless_adj, selfLoopComplement_adj, ne_eq]
    by_cases huv : u = v
    · simp [huv]
    · simp [huv, em']
  rw [nonLoopArcCount_def, nonLoopArcCount_def,
    (selfLoopComplement D).loopless.arcCount_eq_card_filter,
    D.loopless.arcCount_eq_card_filter, ← Finset.card_union_of_disjoint hdisj, hunion]
  let diagEmb : V ↪ V × V := ⟨fun v ↦ (v, v), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hcompl : (Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2) =
      Finset.univ \ (Finset.univ.map diagEmb) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_map,
      ne_eq]
    constructor
    · rintro h ⟨x, hx⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      exact h rfl
    · intro h heq
      subst heq
      exact h ⟨u, rfl⟩
  rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_map,
    Finset.card_univ, Finset.card_univ, Fintype.card_prod, Nat.mul_sub_left_distrib, mul_one]

/-- If `D` is `r`-regular, then `selfLoopComplement D` is `(n - r - deltaSigma D)`-regular. -/
theorem isRegularOfDegree_selfLoopComplement [Fintype V] {D : Digraph V} {r : ℕ}
    (hreg : D.IsRegularOfDegree r) :
    (selfLoopComplement D).IsRegularOfDegree (Fintype.card V - r - deltaSigma D) := by
  classical
  intro v
  have h1 := congrArg (fun M : Matrix V V ℤ ↦ ∑ w : V, M v w)
    (adjMatrix_selfLoopComplement_add_adjMatrix D ℤ)
  have h2 := congrArg (fun M : Matrix V V ℤ ↦ ∑ u : V, M u v)
    (adjMatrix_selfLoopComplement_add_adjMatrix D ℤ)
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Digraph.sum_adjMatrix_row, Digraph.sum_adjMatrix_col,
    hreg.outDegree_eq v, hreg.inDegree_eq v] at h1 h2
  have hle : r + deltaSigma D ≤ Fintype.card V := by
    by_cases hσ : D.loopCount = 0
    · have hloop := (loopCount_eq_zero_iff_isLoopless D).mp hσ
      rw [deltaSigma_of_loopCount_eq_zero hσ]
      have hlt : D.outDegree v < Fintype.card V := by
        rw [D.outDegree_eq_card_filter]
        refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
        have hvmem : v ∈ Finset.univ.filter fun w ↦ D.Adj v w := hsub (Finset.mem_univ v)
        exact hloop v (Finset.mem_filter.mp hvmem).2
      rw [← hreg.outDegree_eq v]; omega
    · rw [deltaSigma_of_loopCount_pos (Nat.pos_of_ne_zero hσ), add_zero]
      have : Nonempty V := ⟨v⟩
      exact hreg.le_card
  constructor <;> omega

end SpectrumAndEnergy

end Papers.arxiv_2508_07004
