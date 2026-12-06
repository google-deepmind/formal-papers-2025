module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijo S. Anand, Manoj Changat, Mitre C.
   Dourado, Prasanth G. Narasimha-Shenoi, Sabeer S. Ramla, "Partitions and covers in $\Delta$
   convexity", arXiv:2501.16960v2, https://arxiv.org/abs/2501.16960. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex
public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import Papers.arxiv_2501_16960.Defs
import Mathlib.Tactic.FinCases

/-!
# Delta-Convex Covers and Partitions of Graph Products

This module formalizes $\Delta$-convexity, $\Delta$-hull sets, and the $\Delta$-convex cover and
partition numbers $\Phi_c$ and $\Theta_c$ across the Cartesian product `G □ H`
(`SimpleGraph.boxProd`), the strong product `G ⊠ H` (`SimpleGraph.strongProd`), and the
lexicographic product `G.lexProd H` (`SimpleGraph.lexProd`), matching Section 3.1 of
`partition.tex` (`arXiv:2501.16960v2`, lines 500–550).

All declarations in this module rely strictly on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2501_16960.adj_triangle_boxProd_iff`,
  `Papers.arxiv_2501_16960.isDeltaExtreme_boxProd_iff`,
  `Papers.arxiv_2501_16960.deltaCoverNum_and_deltaPartitionNum_boxProd_of_both_isDeltaExtreme`:
  fiberwise triangle classification and $\Delta$-extreme vertices in `G □ H`.
- `Papers.arxiv_2501_16960.isDeltaConvex_boxProd_prod_univ`,
  `Papers.arxiv_2501_16960.IsDeltaConvexCover.boxProd_left`,
  `Papers.arxiv_2501_16960.IsDeltaConvexPartition.boxProd_left`: cylinder lifting to `G □ H`.
- `Papers.arxiv_2501_16960.deltaCoverNum_and_deltaPartitionNum_boxProd_of_isDeltaExtreme`:
  Theorem 11 ($\Phi_c = \Theta_c = 2$ when a factor has a $\Delta$-extreme vertex).
- `Papers.arxiv_2501_16960.deltaCoverNum_boxProd_eq_min`,
  `Papers.arxiv_2501_16960.deltaPartitionNum_boxProd_eq_min`:
  Theorem 12 ($\Phi_c(G \Box H) = \min\{\Phi_c(G), \Phi_c(H)\}$ and
  $\Theta_c(G \Box H) = \min\{\Theta_c(G), \Theta_c(H)\}$).
- `Papers.arxiv_2501_16960.deltaCoverNum_boxProd_eq_two_of_isCutVertex`:
  Corollary 13 ($\Phi_c(G \Box H) = 2$ when a factor has a cut vertex).
- `Papers.arxiv_2501_16960.deltaCoverNum_boxProd_completeGraph`,
  `Papers.arxiv_2501_16960.deltaCoverNum_boxProd_isTree`,
  `Papers.arxiv_2501_16960.deltaCoverNum_boxProd_cycleGraph_three`,
  `Papers.arxiv_2501_16960.deltaCoverNum_boxProd_cycleGraph_eq_two`:
  Corollary 14 items (1)–(3), including the exact counterexample $\Phi_c(C_3 \Box C_3) = 3 \neq 2$
  and the repaired condition $m \neq 3 \lor n \neq 3$.
- `Papers.arxiv_2501_16960.isDeltaHullSet_pair_strongProd`,
  `Papers.arxiv_2501_16960.isDeltaHullSet_pair_lexProd`:
  Theorem 15 (adjacent pairs form $\Delta$-hull sets in `G ⊠ H` and `G.lexProd H`).
- `Papers.arxiv_2501_16960.deltaCoverNum_and_deltaPartitionNum_strongProd`,
  `Papers.arxiv_2501_16960.deltaCoverNum_and_deltaPartitionNum_lexProd`:
  Theorem 16 ($\Phi_c = \Theta_c = \chi$ on `G ⊠ H` and `G.lexProd H`).

## Source correspondence

- `partition.tex` (`arXiv:2501.16960v2`, Section 3.1, lines 500–550):
  - Line 506: `isDeltaExtreme_boxProd_iff`, `exists_isDeltaExtreme_boxProd_iff`,
    `deltaCoverNum_and_deltaPartitionNum_boxProd_of_both_isDeltaExtreme`.
  - Theorem 11 (lines 508–513): `isDeltaConvexPartition_boxProd_fiber_of_isDeltaExtreme`,
    `deltaCoverNum_and_deltaPartitionNum_boxProd_of_isDeltaExtreme`.
  - Theorem 12 (lines 515–525): `deltaCoverNum_boxProd_eq_min`,
    `deltaPartitionNum_boxProd_eq_min` (with upper bounds `deltaCoverNum_boxProd_le_min`,
    `deltaPartitionNum_boxProd_le_min`).
  - Corollary 13 (lines 527–532): `exists_isDeltaConvexCover_two_of_isCutVertex`,
    `deltaCoverNum_boxProd_eq_two_of_isCutVertex`.
  - Corollary 14 (lines 533–540): `deltaCoverNum_boxProd_completeGraph`,
    `deltaCoverNum_boxProd_isTree`, `deltaCoverNum_boxProd_cycleGraph_three`,
    `deltaCoverNum_boxProd_cycleGraph_eq_two`.
  - Theorem 15 (lines 542–544): `isDeltaHullSet_pair_strongProd`, `isDeltaHullSet_pair_lexProd`.
  - Theorem 16 (lines 548–550): `deltaCoverNum_and_deltaPartitionNum_strongProd`,
    `deltaCoverNum_and_deltaPartitionNum_lexProd`.

## Formalization notes

- In Theorem 12 (`partition.tex`, lines 515–525), the manuscript's lower-bound proof attempts to
  project a $\Delta$-convex cover/partition of $G \Box H$ onto $G$ via $\pi_G$, which need not
  preserve $\Delta$-convexity or disjointness. Nonetheless, both equalities
  $\Phi_c(G \Box H) = \min\{\Phi_c(G), \Phi_c(H)\}$ and
  $\Theta_c(G \Box H) = \min\{\Theta_c(G), \Theta_c(H)\}$ are unconditionally true for all finite
  nontrivial graphs; we prove them via a fiberwise minimality argument on vertical slices and
  full-fiber subsets.
- In Corollary 14(3) (`partition.tex`, line 537), the manuscript claims
  $\Phi_c(C_m \Box C_n) = 2$ for all $m, n \ge 2$. Since $C_3 \cong K_3$ has $\Phi_c(C_3) = 3$,
  Theorem 12 gives $\Phi_c(C_3 \Box C_3) = 3 \neq 2$ (`deltaCoverNum_boxProd_cycleGraph_three`).
  For all $m, n \ge 2$ with $m \neq 3 \lor n \neq 3$, the claim holds
  (`deltaCoverNum_boxProd_cycleGraph_eq_two`).
-/

public section

namespace Papers.arxiv_2501_16960

open SimpleGraph Function

section CartesianStructure

variable {V W : Type*}

/-! ### Triangles, Delta-extreme vertices, and cylinder lifting in Cartesian products -/

/-- Three vertices `p, q, r` form a triangle in `G □ H` if and only if either their first
coordinates coincide and their second coordinates form a triangle in `H`, or their second
coordinates coincide and their first coordinates form a triangle in `G`. -/
theorem adj_triangle_boxProd_iff {G : SimpleGraph V} {H : SimpleGraph W} {p q r : V × W} :
    ((G □ H).Adj p q ∧ (G □ H).Adj p r ∧ (G □ H).Adj q r) ↔
      (p.1 = q.1 ∧ q.1 = r.1 ∧ H.Adj p.2 q.2 ∧ H.Adj p.2 r.2 ∧ H.Adj q.2 r.2) ∨
        (p.2 = q.2 ∧ q.2 = r.2 ∧ G.Adj p.1 q.1 ∧ G.Adj p.1 r.1 ∧ G.Adj q.1 r.1) := by
  simp only [boxProd_adj]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hpqG, hpq2⟩ | ⟨hpqH, hpq1⟩, ⟨hprG, hpr2⟩ | ⟨hprH, hpr1⟩,
      ⟨hqrG, hqr2⟩ | ⟨hqrH, hqr1⟩⟩
    · exact Or.inr ⟨hpq2, hqr2, hpqG, hprG, hqrG⟩
    · exact False.elim (H.ne_of_adj hqrH (hpq2.symm.trans hpr2))
    · exact False.elim (H.ne_of_adj hprH (hpq2.trans hqr2))
    · exact False.elim (G.ne_of_adj hpqG (hpr1.trans hqr1.symm))
    · exact False.elim (H.ne_of_adj hpqH (hpr2.trans hqr2.symm))
    · exact False.elim (G.ne_of_adj hprG (hpq1.trans hqr1))
    · exact False.elim (G.ne_of_adj hqrG (hpq1.symm.trans hpr1))
    · exact Or.inl ⟨hpq1, hqr1, hpqH, hprH, hqrH⟩
  · rintro (⟨h12, h23, ha, hb, hc⟩ | ⟨h12, h23, ha, hb, hc⟩)
    · exact ⟨Or.inr ⟨ha, h12⟩, Or.inr ⟨hb, h12.trans h23⟩, Or.inr ⟨hc, h23⟩⟩
    · exact ⟨Or.inl ⟨ha, h12⟩, Or.inl ⟨hb, h12.trans h23⟩, Or.inl ⟨hc, h23⟩⟩

/-- Every triangle in `G □ H` lies inside a single vertical or horizontal fiber. -/
theorem triangle_boxProd_cases {G : SimpleGraph V} {H : SimpleGraph W} {p q r : V × W}
    (hpq : (G □ H).Adj p q) (hpr : (G □ H).Adj p r) (hqr : (G □ H).Adj q r) :
    (p.1 = q.1 ∧ q.1 = r.1 ∧ H.Adj p.2 q.2 ∧ H.Adj p.2 r.2 ∧ H.Adj q.2 r.2) ∨
      (p.2 = q.2 ∧ q.2 = r.2 ∧ G.Adj p.1 q.1 ∧ G.Adj p.1 r.1 ∧ G.Adj q.1 r.1) :=
  adj_triangle_boxProd_iff.mp ⟨hpq, hpr, hqr⟩

/-- A vertex `p` is $\Delta$-extreme in `G □ H` iff `p.1` is $\Delta$-extreme in `G` and `p.2` is
$\Delta$-extreme in `H`. -/
theorem isDeltaExtreme_boxProd_iff {G : SimpleGraph V} {H : SimpleGraph W} {p : V × W} :
    IsDeltaExtreme (G □ H) p ↔ IsDeltaExtreme G p.1 ∧ IsDeltaExtreme H p.2 := by
  rcases p with ⟨p₁, p₂⟩
  simp only [isDeltaExtreme_iff_not_mem_triangle]
  refine ⟨fun hp ↦ ⟨fun u₁ u₂ hu₁ hu₂ hu₁₂ ↦
      @hp (u₁, p₂) (u₂, p₂) (boxProd_adj.mpr (Or.inl ⟨hu₁, rfl⟩))
        (boxProd_adj.mpr (Or.inl ⟨hu₂, rfl⟩)) (boxProd_adj.mpr (Or.inl ⟨hu₁₂, rfl⟩)),
    fun w₁ w₂ hw₁ hw₂ hw₁₂ ↦
      @hp (p₁, w₁) (p₁, w₂) (boxProd_adj.mpr (Or.inr ⟨hw₁, rfl⟩))
        (boxProd_adj.mpr (Or.inr ⟨hw₂, rfl⟩)) (boxProd_adj.mpr (Or.inr ⟨hw₁₂, rfl⟩))⟩,
    fun ⟨hp1, hp2⟩ q r hpq hpr hqr ↦ ?_⟩
  rcases triangle_boxProd_cases hpq hpr hqr with ⟨_, _, ha, hb, hc⟩ | ⟨_, _, ha, hb, hc⟩
  · exact hp2 ha hb hc
  · exact hp1 ha hb hc

/-- `G □ H` contains a $\Delta$-extreme vertex iff both `G` and `H` contain $\Delta$-extreme
vertices. -/
theorem exists_isDeltaExtreme_boxProd_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    (∃ p : V × W, IsDeltaExtreme (G □ H) p) ↔
      (∃ v : V, IsDeltaExtreme G v) ∧ (∃ w : W, IsDeltaExtreme H w) := by
  simp only [Prod.exists, isDeltaExtreme_boxProd_iff, exists_and_left, exists_and_right]

/-- If both `G` and `H` contain $\Delta$-extreme vertices and `V × W` is nontrivial, then `G □ H`
contains a $\Delta$-extreme vertex and satisfies `deltaCoverNum (G □ H) = 2` and
`deltaPartitionNum (G □ H) = 2`. -/
theorem deltaCoverNum_and_deltaPartitionNum_boxProd_of_both_isDeltaExtreme
    {G : SimpleGraph V} {H : SimpleGraph W} [Nontrivial (V × W)]
    (hG : ∃ v : V, IsDeltaExtreme G v) (hH : ∃ w : W, IsDeltaExtreme H w) :
    (∃ p : V × W, IsDeltaExtreme (G □ H) p) ∧
      deltaCoverNum (G □ H) = 2 ∧ deltaPartitionNum (G □ H) = 2 := by
  rcases hG, hH with ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
  have hp : IsDeltaExtreme (G □ H) (v, w) := isDeltaExtreme_boxProd_iff.mpr ⟨hv, hw⟩
  exact ⟨⟨(v, w), hp⟩, deltaCoverNum_eq_two_of_isDeltaExtreme hp,
    deltaPartitionNum_eq_two_of_isDeltaExtreme hp⟩

/-- If `S` is $\Delta$-convex in `G`, then `S ×ˢ Set.univ` is $\Delta$-convex in `G □ H`. -/
theorem isDeltaConvex_boxProd_prod_univ {G : SimpleGraph V} {H : SimpleGraph W} {S : Set V}
    (hS : IsDeltaConvex G S) : IsDeltaConvex (G □ H) (S ×ˢ (Set.univ : Set W)) := by
  rw [isDeltaConvex_iff_forall_triangle] at hS ⊢
  intro p q r hp hq hpq hpr hqr
  rcases triangle_boxProd_cases hpq hpr hqr with ⟨_, hqr1, -⟩ | ⟨_, _, ha, hb, hc⟩
  · exact ⟨hqr1 ▸ hq.1, Set.mem_univ _⟩
  · exact ⟨hS hp.1 hq.1 ha hb hc, Set.mem_univ _⟩

/-- If `T` is $\Delta$-convex in `H`, then `Set.univ ×ˢ T` is $\Delta$-convex in `G □ H`. -/
theorem isDeltaConvex_boxProd_univ_prod {G : SimpleGraph V} {H : SimpleGraph W} {T : Set W}
    (hT : IsDeltaConvex H T) : IsDeltaConvex (G □ H) ((Set.univ : Set V) ×ˢ T) := by
  rw [isDeltaConvex_iff_forall_triangle] at hT ⊢
  intro p q r hp hq hpq hpr hqr
  rcases triangle_boxProd_cases hpq hpr hqr with ⟨_, _, ha, hb, hc⟩ | ⟨_, hqr2, -⟩
  · exact ⟨Set.mem_univ _, hT hp.2 hq.2 ha hb hc⟩
  · exact ⟨Set.mem_univ _, hqr2 ▸ hq.2⟩

/-- Lifting a $\Delta$-convex `p`-cover of `G` to `G □ H` along `S ↦ S ×ˢ Set.univ`. -/
theorem IsDeltaConvexCover.boxProd_left {G : SimpleGraph V} (H : SimpleGraph W) [Nonempty W]
    {p : ℕ} {V_fam : Fin p → Set V} (h : IsDeltaConvexCover G p V_fam) :
    IsDeltaConvexCover (G □ H) p (fun i ↦ V_fam i ×ˢ (Set.univ : Set W)) := by
  rcases isDeltaConvexCover_iff.mp h with ⟨hc, hu, -⟩
  rw [isDeltaConvexCover_iff]
  refine ⟨fun i ↦ isDeltaConvex_boxProd_prod_univ (hc i), ?_, fun i hsub ↦ ?_⟩
  · ext ⟨v, w⟩
    simpa using Set.mem_iUnion.mp (hu.symm ▸ Set.mem_univ v)
  · rcases ‹Nonempty W› with ⟨w₀⟩
    rcases h.exists_mem_not_mem_other i with ⟨x, hxi, hxnot⟩
    have hmem := hsub (show (x, w₀) ∈ V_fam i ×ˢ Set.univ from ⟨hxi, Set.mem_univ w₀⟩)
    rcases Set.mem_iUnion₂.mp hmem with ⟨j, hji, hxj, -⟩
    exact hxnot j hji hxj

/-- Lifting a $\Delta$-convex `p`-cover of `H` to `G □ H` along `T ↦ Set.univ ×ˢ T`. -/
theorem IsDeltaConvexCover.boxProd_right (G : SimpleGraph V) {H : SimpleGraph W} [Nonempty V]
    {p : ℕ} {W_fam : Fin p → Set W} (h : IsDeltaConvexCover H p W_fam) :
    IsDeltaConvexCover (G □ H) p (fun i ↦ (Set.univ : Set V) ×ˢ W_fam i) := by
  rcases isDeltaConvexCover_iff.mp h with ⟨hc, hu, -⟩
  rw [isDeltaConvexCover_iff]
  refine ⟨fun i ↦ isDeltaConvex_boxProd_univ_prod (hc i), ?_, fun i hsub ↦ ?_⟩
  · ext ⟨v, w⟩
    simpa using Set.mem_iUnion.mp (hu.symm ▸ Set.mem_univ w)
  · rcases ‹Nonempty V› with ⟨v₀⟩
    rcases h.exists_mem_not_mem_other i with ⟨y, hyi, hynot⟩
    have hmem := hsub (show (v₀, y) ∈ Set.univ ×ˢ W_fam i from ⟨Set.mem_univ v₀, hyi⟩)
    rcases Set.mem_iUnion₂.mp hmem with ⟨j, hji, -, hyj⟩
    exact hynot j hji hyj

/-- Lifting a $\Delta$-convex `p`-partition of `G` to `G □ H` along `S ↦ S ×ˢ Set.univ`. -/
theorem IsDeltaConvexPartition.boxProd_left {G : SimpleGraph V} (H : SimpleGraph W) [Nonempty W]
    {p : ℕ} {V_fam : Fin p → Set V} (h : IsDeltaConvexPartition G p V_fam) :
    IsDeltaConvexPartition (G □ H) p (fun i ↦ V_fam i ×ˢ (Set.univ : Set W)) := by
  rcases isDeltaConvexPartition_iff.mp h with ⟨hconv, hne, hdisj, huniv⟩
  rw [isDeltaConvexPartition_iff]
  refine ⟨fun i ↦ isDeltaConvex_boxProd_prod_univ (hconv i),
    fun i ↦ (hne i).prod Set.univ_nonempty,
    fun i j hij ↦ Set.disjoint_left.mpr fun ⟨_, _⟩ hvi hvj ↦
      Set.disjoint_left.mp (hdisj hij) hvi.1 hvj.1, ?_⟩
  ext ⟨v, w⟩
  simpa using Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ v)

/-- Lifting a $\Delta$-convex `p`-partition of `H` to `G □ H` along `T ↦ Set.univ ×ˢ T`. -/
theorem IsDeltaConvexPartition.boxProd_right (G : SimpleGraph V) {H : SimpleGraph W} [Nonempty V]
    {p : ℕ} {W_fam : Fin p → Set W} (h : IsDeltaConvexPartition H p W_fam) :
    IsDeltaConvexPartition (G □ H) p (fun i ↦ (Set.univ : Set V) ×ˢ W_fam i) := by
  rcases isDeltaConvexPartition_iff.mp h with ⟨hconv, hne, hdisj, huniv⟩
  rw [isDeltaConvexPartition_iff]
  refine ⟨fun i ↦ isDeltaConvex_boxProd_univ_prod (hconv i),
    fun i ↦ Set.univ_nonempty.prod (hne i),
    fun i j hij ↦ Set.disjoint_left.mpr fun ⟨_, _⟩ hwi hwj ↦
      Set.disjoint_left.mp (hdisj hij) hwi.2 hwj.2, ?_⟩
  ext ⟨v, w⟩
  simpa using Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ w)

end CartesianStructure

section CartesianBoundsAndValues

variable {V W : Type*}

/-! ### Exact values and bounds for cover and partition numbers of Cartesian products -/

/-- If `x` is $\Delta$-extreme in a nontrivial graph `G` and `W` is nonempty, then the fiber
`{x} ×ˢ Set.univ` and its complement form a $\Delta$-convex `2`-partition of `G □ H`. -/
theorem isDeltaConvexPartition_boxProd_fiber_of_isDeltaExtreme {G : SimpleGraph V}
    (H : SimpleGraph W) [Nontrivial V] [Nonempty W] {x : V} (hx : IsDeltaExtreme G x) :
    IsDeltaConvexPartition (G □ H) 2
      (fun i : Fin 2 ↦
        if i = 0 then ({x} : Set V) ×ˢ (Set.univ : Set W)
        else (({x} : Set V) ×ˢ (Set.univ : Set W))ᶜ) := by
  rcases exists_ne x with ⟨y, hyx⟩
  have hpartG : IsDeltaConvexPartition G 2 (fun i : Fin 2 ↦ if i = 0 then {x} else {x}ᶜ) := by
    rw [isDeltaConvexPartition_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · fin_cases i
      · exact isDeltaConvex_singleton G x
      · exact isDeltaExtreme_iff.mp hx
    · fin_cases i
      · exact Set.singleton_nonempty x
      · exact ⟨y, hyx⟩
    · rw [Function.onFun]; fin_cases i <;> fin_cases j <;> simp_all
    · exact Set.eq_univ_of_forall fun z ↦ by
        by_cases hzx : z = x
        · exact Set.mem_iUnion.mpr ⟨0, by simp [hzx]⟩
        · exact Set.mem_iUnion.mpr ⟨1, by simp [hzx]⟩
  have heq : (fun i : Fin 2 ↦ (if i = 0 then ({x} : Set V) else {x}ᶜ) ×ˢ (Set.univ : Set W)) =
      fun i : Fin 2 ↦
        if i = 0 then ({x} : Set V) ×ˢ (Set.univ : Set W)
        else (({x} : Set V) ×ˢ (Set.univ : Set W))ᶜ := by
    funext i; fin_cases i <;> ext ⟨v, w⟩ <;> simp
  exact heq ▸ hpartG.boxProd_left H

private lemma deltaCoverNum_and_deltaPartitionNum_boxProd_of_left_isDeltaExtreme
    {G : SimpleGraph V} (H : SimpleGraph W) [Nontrivial V] [Nonempty W] {x : V}
    (hx : IsDeltaExtreme G x) :
    deltaCoverNum (G □ H) = 2 ∧ deltaPartitionNum (G □ H) = 2 := by
  have hpart := isDeltaConvexPartition_boxProd_fiber_of_isDeltaExtreme H hx
  have hcov := hpart.isDeltaConvexCover
  exact ⟨le_antisymm (hcov.deltaCoverNum_le le_rfl)
      (two_le_deltaCoverNum_of_exists ⟨2, le_rfl, _, hcov⟩),
    le_antisymm (hpart.deltaPartitionNum_le le_rfl)
      (two_le_deltaPartitionNum_of_exists ⟨2, le_rfl, _, hpart⟩)⟩

/-- If `G` and `H` are nontrivial graphs and at least one of them has a $\Delta$-extreme vertex,
then `deltaCoverNum (G □ H) = 2` and `deltaPartitionNum (G □ H) = 2`. Connectedness and finiteness
are not required; nontriviality of both factors is sharp (`K₁ □ K₃ ≃g K₃`). -/
theorem deltaCoverNum_and_deltaPartitionNum_boxProd_of_isDeltaExtreme
    {G : SimpleGraph V} {H : SimpleGraph W} [Nontrivial V] [Nontrivial W]
    (hex : (∃ v : V, IsDeltaExtreme G v) ∨ (∃ w : W, IsDeltaExtreme H w)) :
    deltaCoverNum (G □ H) = 2 ∧ deltaPartitionNum (G □ H) = 2 := by
  rcases hex with ⟨v, hv⟩ | ⟨w, hw⟩
  · exact deltaCoverNum_and_deltaPartitionNum_boxProd_of_left_isDeltaExtreme H hv
  · rw [deltaCoverNum_congr (boxProdComm G H), deltaPartitionNum_congr (boxProdComm G H)]
    exact deltaCoverNum_and_deltaPartitionNum_boxProd_of_left_isDeltaExtreme G hw

/-- If `G` contains a cut vertex `v`, then `G` admits an explicit $\Delta$-convex `2`-cover
`(insert v C₁, C₁ᶜ)` where `C₁` is a connected component of `G - v`. -/
theorem exists_isDeltaConvexCover_two_of_isCutVertex {G : SimpleGraph V} {v : V}
    (hv : G.IsCutVertex v) :
    ∃ V₁ V₂ : Set V,
      IsDeltaConvexCover G 2 (fun i : Fin 2 ↦ if i = 0 then V₁ else V₂) := by
  rcases isCutVertex_iff_exists_forall_walk_mem_support.mp hv with ⟨u, w, huv, hwv, -, hsep⟩
  let C₁ : Set V := {x : V | x ≠ v ∧ ∃ p : G.Walk u x, v ∉ p.support}
  have huC₁ : u ∈ C₁ := ⟨huv, Walk.nil, by simp [huv.symm]⟩
  have hwC₁ : w ∉ C₁ := fun ⟨_, p, hp⟩ ↦ hp (hsep p)
  have hstep : ∀ {x y : V}, x ∈ C₁ → y ≠ v → G.Adj x y → y ∈ C₁ := by
    rintro x y ⟨_, p, hp⟩ hyv hxy
    refine ⟨hyv, p.concat hxy, ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    exact fun h ↦ h.elim hp (fun hveq ↦ hyv hveq.symm)
  refine ⟨insert v C₁, C₁ᶜ, isDeltaConvexCover_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro i
    fin_cases i
    · change IsDeltaConvex G (insert v C₁)
      rw [isDeltaConvex_iff_forall_triangle]
      intro a b z ha hb hab haz hbz
      by_contra hz
      have hzv : z ≠ v := fun h ↦ hz (h ▸ Set.mem_insert v C₁)
      have hzC₁ : z ∉ C₁ := fun h ↦ hz (Set.mem_insert_of_mem v h)
      exact ha.elim (fun h ↦ hzC₁ (hstep (hb.resolve_left (h ▸ hab.ne.symm)) hzv hbz))
        (fun haC₁ ↦ hzC₁ (hstep haC₁ hzv haz))
    · change IsDeltaConvex G C₁ᶜ
      rw [isDeltaConvex_iff_forall_triangle]
      intro a b z ha hb hab haz hbz hzC₁
      by_cases hav : a = v
      · exact hb (hstep hzC₁ (hav ▸ hab.ne.symm) hbz.symm)
      · exact ha (hstep hzC₁ hav haz.symm)
  · exact Set.eq_univ_of_forall fun x ↦ by
      by_cases hx : x ∈ C₁
      · exact Set.mem_iUnion.mpr ⟨0, by simp [hx]⟩
      · exact Set.mem_iUnion.mpr ⟨1, by simp [hx]⟩
  · intro i hsub
    fin_cases i
    · rcases Set.mem_iUnion₂.mp (hsub (by simp [huC₁] : u ∈ _)) with ⟨j, hj0, huj⟩
      fin_cases j
      · exact hj0 rfl
      · exact huj huC₁
    · rcases Set.mem_iUnion₂.mp (hsub (by simp [hwC₁] : w ∈ _)) with ⟨j, hj1, hwj⟩
      fin_cases j
      · exact (hwj : w ∈ insert v C₁).elim hwv hwC₁
      · exact hj1 rfl

/-- If `G` and `H` are nonempty graphs and at least one of them contains a cut vertex, then
`deltaCoverNum (G □ H) = 2`. -/
theorem deltaCoverNum_boxProd_eq_two_of_isCutVertex {G : SimpleGraph V} {H : SimpleGraph W}
    [Nonempty V] [Nonempty W]
    (hcut : (∃ v : V, G.IsCutVertex v) ∨ (∃ w : W, H.IsCutVertex w)) :
    deltaCoverNum (G □ H) = 2 := by
  rcases hcut with ⟨v, hv⟩ | ⟨w, hw⟩
  · rcases exists_isDeltaConvexCover_two_of_isCutVertex hv with ⟨_, _, hcov⟩
    have hlift := hcov.boxProd_left H
    exact le_antisymm (hlift.deltaCoverNum_le le_rfl)
      (two_le_deltaCoverNum_of_exists ⟨2, le_rfl, _, hlift⟩)
  · rw [deltaCoverNum_congr (boxProdComm G H)]
    rcases exists_isDeltaConvexCover_two_of_isCutVertex hw with ⟨_, _, hcov⟩
    have hlift := hcov.boxProd_left G
    exact le_antisymm (hlift.deltaCoverNum_le le_rfl)
      (two_le_deltaCoverNum_of_exists ⟨2, le_rfl, _, hlift⟩)

private lemma two_le_natCard_of_nontrivial (X : Type*) [Finite X] [Nontrivial X] :
    2 ≤ Nat.card X := by
  cases nonempty_fintype X; rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card

private lemma deltaCoverNum_boxProd_le_left (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Nontrivial V] [Nonempty W] :
    deltaCoverNum (G □ H) ≤ deltaCoverNum G := by
  rcases exists_isDeltaConvexCover_deltaCoverNum G (two_le_natCard_of_nontrivial V) with
    ⟨hp2, _, hcov⟩
  exact (hcov.boxProd_left H).deltaCoverNum_le hp2

private lemma deltaPartitionNum_boxProd_le_left (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Nontrivial V] [Nonempty W] :
    deltaPartitionNum (G □ H) ≤ deltaPartitionNum G := by
  rcases exists_isDeltaConvexPartition_deltaPartitionNum G (two_le_natCard_of_nontrivial V) with
    ⟨hp2, _, hpart⟩
  exact (hpart.boxProd_left H).deltaPartitionNum_le hp2

/-- For finite nontrivial graphs `G` and `H`,
`deltaCoverNum (G □ H) ≤ min (deltaCoverNum G) (deltaCoverNum H)`. -/
theorem deltaCoverNum_boxProd_le_min (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] [Nontrivial V] [Nontrivial W] :
    deltaCoverNum (G □ H) ≤ min (deltaCoverNum G) (deltaCoverNum H) :=
  le_min (deltaCoverNum_boxProd_le_left G H)
    ((deltaCoverNum_congr (boxProdComm G H)).trans_le (deltaCoverNum_boxProd_le_left H G))

/-- For finite nontrivial graphs `G` and `H`,
`deltaPartitionNum (G □ H) ≤ min (deltaPartitionNum G) (deltaPartitionNum H)`. -/
theorem deltaPartitionNum_boxProd_le_min (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] [Nontrivial V] [Nontrivial W] :
    deltaPartitionNum (G □ H) ≤ min (deltaPartitionNum G) (deltaPartitionNum H) :=
  le_min (deltaPartitionNum_boxProd_le_left G H)
    ((deltaPartitionNum_congr (boxProdComm G H)).trans_le (deltaPartitionNum_boxProd_le_left H G))

private lemma isDeltaConvex_vertical_slice {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Set (V × W)} (hS : IsDeltaConvex (G □ H) S) (g : V) :
    IsDeltaConvex H {w : W | (g, w) ∈ S} := by
  rw [isDeltaConvex_iff_forall_triangle] at hS ⊢
  intro u v w hu hv huv huw hvw
  exact hS hu hv (boxProd_adj.mpr (Or.inr ⟨huv, rfl⟩))
    (boxProd_adj.mpr (Or.inr ⟨huw, rfl⟩)) (boxProd_adj.mpr (Or.inr ⟨hvw, rfl⟩))

private lemma isDeltaConvex_horizontal_slice {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Set (V × W)} (hS : IsDeltaConvex (G □ H) S) (w : W) :
    IsDeltaConvex G {g : V | (g, w) ∈ S} := by
  rw [isDeltaConvex_iff_forall_triangle] at hS ⊢
  intro u v z hu hv huv huz hvz
  exact hS hu hv (boxProd_adj.mpr (Or.inl ⟨huv, rfl⟩))
    (boxProd_adj.mpr (Or.inl ⟨huz, rfl⟩)) (boxProd_adj.mpr (Or.inl ⟨hvz, rfl⟩))

private lemma exists_eq_univ_of_card_lt_deltaCoverNum {X : Type*} [Nonempty X]
    {K : SimpleGraph X} {s : ℕ} {F : Fin s → Set X}
    (hconv : ∀ i, IsDeltaConvex K (F i)) (huniv : (⋃ i, F i) = Set.univ)
    (hlt : s < deltaCoverNum K) :
    ∃ i : Fin s, F i = Set.univ := by
  classical
  let P : Set ℕ := {k : ℕ | ∃ I : Finset (Fin s), I.card = k ∧ (⋃ i ∈ I, F i) = Set.univ}
  have hPs : s ∈ P := ⟨Finset.univ, by simp, by simpa using huniv⟩
  have hPne : P.Nonempty := ⟨s, hPs⟩
  set k := sInf P
  have hk_mem : k ∈ P := Nat.sInf_mem hPne
  have hk_le : k ≤ s := Nat.sInf_le hPs
  rcases hk_mem with ⟨I, hIcard, hIuniv⟩
  rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | hk2
  · have hk0' : k = 0 := by omega
    have hIempty : I = ∅ := Finset.card_eq_zero.mp (hIcard.trans hk0')
    subst hIempty
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at hIuniv
    obtain ⟨x⟩ := ‹Nonempty X›
    have hx : x ∈ (∅ : Set X) := hIuniv.symm ▸ Set.mem_univ x
    exact False.elim hx
  · rcases Finset.card_eq_one.mp (hIcard.trans hk1) with ⟨i₀, rfl⟩
    refine ⟨i₀, ?_⟩
    simpa using hIuniv
  · have hk2' : 2 ≤ k := by omega
    let e : Fin k ≃ {i : Fin s // i ∈ I} :=
      (Fintype.equivFinOfCardEq (by simp [hIcard])).symm
    let W_fam : Fin k → Set X := fun j ↦ F (e j).1
    have hWcov : IsDeltaConvexCover K k W_fam := by
      rw [isDeltaConvexCover_iff]
      refine ⟨fun j ↦ hconv (e j).1, ?_, ?_⟩
      · ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        rcases Set.mem_iUnion₂.mp (hIuniv.symm ▸ Set.mem_univ x) with ⟨i, hiI, hxi⟩
        exact ⟨e.symm ⟨i, hiI⟩, by simpa [W_fam] using hxi⟩
      · intro j₀ hsub
        let I' : Finset (Fin s) := I.erase (e j₀).1
        have hI'card : I'.card = k - 1 := by
          rw [Finset.card_erase_of_mem (e j₀).2, hIcard]
        have hI'univ : (⋃ i ∈ I', F i) = Set.univ := by
          ext x
          simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          rcases Set.mem_iUnion₂.mp (hIuniv.symm ▸ Set.mem_univ x) with ⟨i, hiI, hxi⟩
          by_cases hieq : i = (e j₀).1
          · subst hieq
            rcases Set.mem_iUnion₂.mp (hsub hxi) with ⟨j, hjne, hxj⟩
            have hne_val : (e j).1 ≠ (e j₀).1 := fun h ↦
              hjne (e.injective (Subtype.ext h))
            exact ⟨(e j).1, Finset.mem_erase.mpr ⟨hne_val, (e j).2⟩, hxj⟩
          · exact ⟨i, Finset.mem_erase.mpr ⟨hieq, hiI⟩, hxi⟩
        have hkle : k ≤ k - 1 := Nat.sInf_le ⟨I', hI'card, hI'univ⟩
        omega
    have hcov_le : deltaCoverNum K ≤ k := hWcov.deltaCoverNum_le hk2'
    omega

private lemma exists_eq_univ_of_card_lt_deltaPartitionNum {X : Type*} [Nonempty X]
    {K : SimpleGraph X} {s : ℕ} {F : Fin s → Set X}
    (hconv : ∀ i, IsDeltaConvex K (F i)) (hdisj : Pairwise (Disjoint on F))
    (huniv : (⋃ i, F i) = Set.univ) (hlt : s < deltaPartitionNum K) :
    ∃ i : Fin s, F i = Set.univ := by
  classical
  let I : Finset (Fin s) := Finset.univ.filter fun i ↦ (F i).Nonempty
  have hIle : I.card ≤ s := by
    simpa [Fintype.card_fin] using Finset.card_le_univ I
  have hIuniv : (⋃ i ∈ I, F i) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ x) with ⟨i, hxi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨x, hxi⟩⟩, hxi⟩
  rcases Nat.lt_trichotomy I.card 1 with hk0 | hk1 | hk2
  · have hIempty : I = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hIempty] at hIuniv
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at hIuniv
    obtain ⟨x⟩ := ‹Nonempty X›
    have hx : x ∈ (∅ : Set X) := hIuniv.symm ▸ Set.mem_univ x
    exact False.elim hx
  · rcases Finset.card_eq_one.mp hk1 with ⟨i₀, hIeq⟩
    refine ⟨i₀, ?_⟩
    rw [hIeq] at hIuniv
    simpa using hIuniv
  · have hk2' : 2 ≤ I.card := by omega
    let e : Fin I.card ≃ {i : Fin s // i ∈ I} :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    let W_fam : Fin I.card → Set X := fun j ↦ F (e j).1
    have hWpart : IsDeltaConvexPartition K I.card W_fam := by
      rw [isDeltaConvexPartition_iff]
      refine ⟨fun j ↦ hconv (e j).1, fun j ↦ (Finset.mem_filter.mp (e j).2).2,
        fun j₁ j₂ hj ↦ hdisj (fun h ↦ hj (e.injective (Subtype.ext h))), ?_⟩
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases Set.mem_iUnion₂.mp (hIuniv.symm ▸ Set.mem_univ x) with ⟨i, hiI, hxi⟩
      exact ⟨e.symm ⟨i, hiI⟩, by simpa [W_fam] using hxi⟩
    have hpart_le : deltaPartitionNum K ≤ I.card := hWpart.deltaPartitionNum_le hk2'
    omega

/-- **Theorem 12 (cover number)** (`partition.tex`, lines 515–525): for all finite nontrivial
graphs `G` and `H`, `deltaCoverNum (G □ H) = min (deltaCoverNum G) (deltaCoverNum H)`. -/
theorem deltaCoverNum_boxProd_eq_min (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] [Nontrivial V] [Nontrivial W] :
    deltaCoverNum (G □ H) = min (deltaCoverNum G) (deltaCoverNum H) := by
  refine le_antisymm (deltaCoverNum_boxProd_le_min G H) ?_
  by_contra hlt
  push Not at hlt
  set s := deltaCoverNum (G □ H)
  have hsG : s < deltaCoverNum G := lt_of_lt_of_le hlt (min_le_left _ _)
  have hsH : s < deltaCoverNum H := lt_of_lt_of_le hlt (min_le_right _ _)
  have hcardVW : 2 ≤ Nat.card (V × W) := two_le_natCard_of_nontrivial (V × W)
  rcases exists_isDeltaConvexCover_deltaCoverNum (G □ H) hcardVW with ⟨hs2, V_fam, hcov⟩
  rcases isDeltaConvexCover_iff.mp hcov with ⟨hconv, huniv, -⟩
  let A : Fin s → Set V := fun i ↦ {g : V | ∀ w : W, (g, w) ∈ V_fam i}
  have hAconv : ∀ i : Fin s, IsDeltaConvex G (A i) := by
    intro i
    have hEq : A i = ⋂ w : W, {g : V | (g, w) ∈ V_fam i} := by
      ext g; simp [A]
    rw [hEq]
    exact IsDeltaConvex.iInter fun w ↦ isDeltaConvex_horizontal_slice (hconv i) w
  have hAuniv : (⋃ i, A i) = Set.univ := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hslice_univ : (⋃ i : Fin s, {w : W | (g, w) ∈ V_fam i}) = Set.univ := by
      ext w
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ (g, w))
    rcases exists_eq_univ_of_card_lt_deltaCoverNum
        (fun i ↦ isDeltaConvex_vertical_slice (hconv i) g) hslice_univ hsH with ⟨i, hi⟩
    refine ⟨i, fun w ↦ ?_⟩
    have hw : w ∈ {w : W | (g, w) ∈ V_fam i} := hi.symm ▸ Set.mem_univ w
    exact hw
  rcases exists_eq_univ_of_card_lt_deltaCoverNum hAconv hAuniv hsG with ⟨i₀, hi₀⟩
  have hVi₀ : V_fam i₀ = Set.univ := by
    ext ⟨g, w⟩
    simp only [Set.mem_univ, iff_true]
    have hg : g ∈ A i₀ := hi₀.symm ▸ Set.mem_univ g
    exact hg w
  exact (hcov.ssubset_univ hs2 i₀).ne hVi₀

/-- **Theorem 12 (partition number)** (`partition.tex`, lines 515–525): for all finite nontrivial
graphs `G` and `H`, `deltaPartitionNum (G □ H) = min (deltaPartitionNum G) (deltaPartitionNum H)`.
-/
theorem deltaPartitionNum_boxProd_eq_min (G : SimpleGraph V) (H : SimpleGraph W)
    [Finite V] [Finite W] [Nontrivial V] [Nontrivial W] :
    deltaPartitionNum (G □ H) = min (deltaPartitionNum G) (deltaPartitionNum H) := by
  refine le_antisymm (deltaPartitionNum_boxProd_le_min G H) ?_
  by_contra hlt
  push Not at hlt
  set s := deltaPartitionNum (G □ H)
  have hsG : s < deltaPartitionNum G := lt_of_lt_of_le hlt (min_le_left _ _)
  have hsH : s < deltaPartitionNum H := lt_of_lt_of_le hlt (min_le_right _ _)
  have hcardVW : 2 ≤ Nat.card (V × W) := two_le_natCard_of_nontrivial (V × W)
  rcases exists_isDeltaConvexPartition_deltaPartitionNum (G □ H) hcardVW with ⟨hs2, V_fam, hpart⟩
  rcases isDeltaConvexPartition_iff.mp hpart with ⟨hconv, -, hdisj, huniv⟩
  let A : Fin s → Set V := fun i ↦ {g : V | ∀ w : W, (g, w) ∈ V_fam i}
  have hAconv : ∀ i : Fin s, IsDeltaConvex G (A i) := by
    intro i
    have hEq : A i = ⋂ w : W, {g : V | (g, w) ∈ V_fam i} := by
      ext g; simp [A]
    rw [hEq]
    exact IsDeltaConvex.iInter fun w ↦ isDeltaConvex_horizontal_slice (hconv i) w
  have hAdisj : Pairwise (Disjoint on A) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro g hgi hgj
    obtain ⟨w₀⟩ := ‹Nontrivial W›.to_nonempty
    exact Set.disjoint_left.mp (hdisj hij) (hgi w₀) (hgj w₀)
  have hAuniv : (⋃ i, A i) = Set.univ := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hslice_univ : (⋃ i : Fin s, {w : W | (g, w) ∈ V_fam i}) = Set.univ := by
      ext w
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ (g, w))
    have hslice_disj : Pairwise (Disjoint on fun i : Fin s ↦ {w : W | (g, w) ∈ V_fam i}) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro w hwi hwj
      exact Set.disjoint_left.mp (hdisj hij) hwi hwj
    rcases exists_eq_univ_of_card_lt_deltaPartitionNum
        (fun i ↦ isDeltaConvex_vertical_slice (hconv i) g) hslice_disj hslice_univ hsH with ⟨i, hi⟩
    refine ⟨i, fun w ↦ ?_⟩
    have hw : w ∈ {w : W | (g, w) ∈ V_fam i} := hi.symm ▸ Set.mem_univ w
    exact hw
  rcases exists_eq_univ_of_card_lt_deltaPartitionNum hAconv hAdisj hAuniv hsG with ⟨i₀, hi₀⟩
  have hVi₀ : V_fam i₀ = Set.univ := by
    ext ⟨g, w⟩
    simp only [Set.mem_univ, iff_true]
    have hg : g ∈ A i₀ := hi₀.symm ▸ Set.mem_univ g
    exact hg w
  exact (hpart.isDeltaConvexCover.ssubset_univ hs2 i₀).ne hVi₀

private lemma deltaPartitionNum_boxProd_eq_two_of_left {G : SimpleGraph V} (H : SimpleGraph W)
    [Nonempty W] (hG : deltaPartitionNum G = 2) :
    deltaPartitionNum (G □ H) = 2 := by
  let P : Set ℕ := {p : ℕ | 2 ≤ p ∧ ∃ V_fam : Fin p → Set V, IsDeltaConvexPartition G p V_fam}
  have hPne : P.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [deltaPartitionNum_def, show {p : ℕ | 2 ≤ p ∧ ∃ V_fam : Fin p → Set V,
      IsDeltaConvexPartition G p V_fam} = ∅ from hempty, Nat.sInf_empty] at hG
    omega
  have hmem : sInf P ∈ P := Nat.sInf_mem hPne
  rw [← deltaPartitionNum_def, hG] at hmem
  rcases hmem with ⟨-, _, hpart⟩
  have hlift := hpart.boxProd_left H
  exact le_antisymm (hlift.deltaPartitionNum_le le_rfl)
    (two_le_deltaPartitionNum_of_exists ⟨2, le_rfl, _, hlift⟩)

/-- If `G` and `H` are nonempty graphs and at least one of them has $\Delta$-convex partition
number equal to `2`, then `deltaPartitionNum (G □ H) = 2`. -/
theorem deltaPartitionNum_boxProd_eq_two {G : SimpleGraph V} {H : SimpleGraph W}
    [Nonempty V] [Nonempty W] (h : deltaPartitionNum G = 2 ∨ deltaPartitionNum H = 2) :
    deltaPartitionNum (G □ H) = 2 := by
  rcases h with hG | hH
  · exact deltaPartitionNum_boxProd_eq_two_of_left H hG
  · rw [deltaPartitionNum_congr (boxProdComm G H)]
    exact deltaPartitionNum_boxProd_eq_two_of_left G hH

/-! ### Corollary 14: Complete graphs, trees, and cycles -/

/-- **Corollary 14(1)** (`partition.tex`, line 535): for `m, n ≥ 2`,
`deltaCoverNum (completeGraph (Fin m) □ completeGraph (Fin n)) = min m n`. -/
theorem deltaCoverNum_boxProd_completeGraph {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    deltaCoverNum (completeGraph (Fin m) □ completeGraph (Fin n)) = min m n := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  rw [deltaCoverNum_boxProd_eq_min, deltaCoverNum_top (by simpa using hm),
    deltaCoverNum_top (by simpa using hn)]
  simp

/-- Every vertex of an acyclic graph is $\Delta$-extreme (an acyclic graph contains no triangles).
-/
theorem isDeltaExtreme_of_isAcyclic {G : SimpleGraph V} (hacyc : G.IsAcyclic) (v : V) :
    IsDeltaExtreme G v := by
  rw [isDeltaExtreme_iff_not_mem_triangle]
  intro u w hvu hvw huw
  let c : G.Walk v v := Walk.cons hvu (Walk.cons huw (Walk.cons hvw.symm Walk.nil))
  have hcyc : c.IsCycle := by
    refine Walk.IsCycle.mk (Walk.IsCircuit.mk ?_ (by simp [c])) ?_
    · rw [Walk.isTrail_def]
      simp [c, hvu.ne, hvu.ne.symm, hvw.ne, hvw.ne.symm, huw.ne]
    · simp [c, hvu.ne.symm, hvw.ne.symm, huw.ne]
  exact hacyc c hcyc

/-- **Corollary 14(2)** (`partition.tex`, line 536): for two finite nontrivial trees `T₁` and `T₂`,
`deltaCoverNum (T₁ □ T₂) = 2`. -/
theorem deltaCoverNum_boxProd_isTree {T₁ : SimpleGraph V} {T₂ : SimpleGraph W}
    [Nontrivial V] [Nontrivial W] (h₁ : T₁.IsTree) (_h₂ : T₂.IsTree) :
    deltaCoverNum (T₁ □ T₂) = 2 := by
  obtain ⟨v⟩ := ‹Nontrivial V›.to_nonempty
  exact (deltaCoverNum_and_deltaPartitionNum_boxProd_of_isDeltaExtreme
    (G := T₁) (H := T₂) (Or.inl ⟨v, isDeltaExtreme_of_isAcyclic h₁.isAcyclic v⟩)).1

/-- For `4 ≤ m`, every vertex of `cycleGraph m` is $\Delta$-extreme (`cycleGraph m` is
triangle-free). -/
theorem isDeltaExtreme_cycleGraph_of_four_le {m : ℕ} (hm : 4 ≤ m) (v : Fin m) :
    IsDeltaExtreme (cycleGraph m) v := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  rw [isDeltaExtreme_iff_not_mem_triangle]
  intro u w hvu hvw huw
  have hne : u ≠ w := huw.ne
  rw [cycleGraph_adj] at hvu hvw huw
  have hu : u = v - 1 ∨ u = v + 1 := by
    rcases hvu with h | h
    · left; rw [← h]; abel
    · right; rw [← h]; abel
  have hw : w = v - 1 ∨ w = v + 1 := by
    rcases hvw with h | h
    · left; rw [← h]; abel
    · right; rw [← h]; abel
  have h2_ne_1 : (2 : Fin (k + 4)) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    change 2 % (k + 4) = 1 % (k + 4) at hv
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have h2_ne_neg1 : (2 : Fin (k + 4)) ≠ -1 := by
    intro h
    have h3 : (3 : Fin (k + 4)) = 0 := by
      have := congrArg (· + 1) h
      simpa [show (2 : Fin (k + 4)) + 1 = 3 by rfl] using this
    have hv := congrArg Fin.val h3
    change 3 % (k + 4) = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
  · exact hne rfl
  · rcases huw with h | h
    · have hsub : (v - 1) - (v + 1) = -2 := by abel
      rw [hsub] at h
      exact h2_ne_neg1 (neg_eq_iff_eq_neg.mp h)
    · have hsub : (v + 1) - (v - 1) = 2 := by abel
      rw [hsub] at h
      exact h2_ne_1 h
  · rcases huw with h | h
    · have hsub : (v + 1) - (v - 1) = 2 := by abel
      rw [hsub] at h
      exact h2_ne_1 h
    · have hsub : (v - 1) - (v + 1) = -2 := by abel
      rw [hsub] at h
      exact h2_ne_neg1 (neg_eq_iff_eq_neg.mp h)
  · exact hne rfl

/-- `deltaCoverNum (cycleGraph 3) = 3`. -/
theorem deltaCoverNum_cycleGraph_three : deltaCoverNum (cycleGraph 3) = 3 := by
  rw [cycleGraph_three_eq_top, deltaCoverNum_top (by simp)]
  simp

/-- For `2 ≤ m` with `m ≠ 3`, `deltaCoverNum (cycleGraph m) = 2`. -/
theorem deltaCoverNum_cycleGraph_eq_two {m : ℕ} (hm : 2 ≤ m) (hm3 : m ≠ 3) :
    deltaCoverNum (cycleGraph m) = 2 := by
  by_cases hm2 : m = 2
  · subst hm2
    rw [cycleGraph_two_eq_top, deltaCoverNum_top (by simp)]
    simp
  · have hm4 : 4 ≤ m := by omega
    have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
    exact deltaCoverNum_eq_two_of_isDeltaExtreme
      (isDeltaExtreme_cycleGraph_of_four_le hm4 ⟨0, by omega⟩)

/-- Counterexample to **Corollary 14(3)** (`partition.tex`, line 537) at `m = n = 3`:
`deltaCoverNum (cycleGraph 3 □ cycleGraph 3) = 3` (not `2`). -/
theorem deltaCoverNum_boxProd_cycleGraph_three :
    deltaCoverNum (cycleGraph 3 □ cycleGraph 3) = 3 := by
  rw [deltaCoverNum_boxProd_eq_min, deltaCoverNum_cycleGraph_three, min_self]

/-- Repaired **Corollary 14(3)** (`partition.tex`, line 537): for `m, n ≥ 2` with `m ≠ 3 ∨ n ≠ 3`,
`deltaCoverNum (cycleGraph m □ cycleGraph n) = 2`. -/
theorem deltaCoverNum_boxProd_cycleGraph_eq_two {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hmn : m ≠ 3 ∨ n ≠ 3) :
    deltaCoverNum (cycleGraph m □ cycleGraph n) = 2 := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  rw [deltaCoverNum_boxProd_eq_min]
  rcases hmn with hm3 | hn3
  · rw [deltaCoverNum_cycleGraph_eq_two hm hm3]
    exact min_eq_left (two_le_deltaCoverNum (cycleGraph n) (by simpa using hn))
  · rw [deltaCoverNum_cycleGraph_eq_two hn hn3]
    exact min_eq_right (two_le_deltaCoverNum (cycleGraph m) (by simpa using hm))

end CartesianBoundsAndValues

section StrongAndLexProducts

variable {X V W : Type*}

/-! ### Hull sets, cover numbers, and partition numbers in strong and lexicographic products -/

/-- Monotonicity of `deltaInterval` with respect to spanning subgraphs (`G₁ ≤ G₂`). -/
theorem deltaInterval_mono_graph {G₁ G₂ : SimpleGraph X} (hle : G₁ ≤ G₂) (S : Set X) :
    deltaInterval G₁ S ⊆ deltaInterval G₂ S := by
  intro w hw
  rw [mem_deltaInterval_iff] at hw ⊢
  exact hw.imp id fun ⟨u, hu, v, hv, huv, huw, hvw⟩ ↦ ⟨u, hu, v, hv, hle huv, hle huw, hle hvw⟩

/-- If `G₁ ≤ G₂`, then every $\Delta$-convex set of `G₂` is also $\Delta$-convex in `G₁`. -/
theorem IsDeltaConvex.anti_graph {G₁ G₂ : SimpleGraph X} (hle : G₁ ≤ G₂) {S : Set X}
    (hS : IsDeltaConvex G₂ S) : IsDeltaConvex G₁ S :=
  isDeltaConvex_iff.mpr <| Set.Subset.antisymm
    ((deltaInterval_mono_graph hle S).trans (isDeltaConvex_iff.mp hS).subset)
    (subset_deltaInterval G₁ S)

/-- Monotonicity of `deltaHull` with respect to spanning subgraphs (`G₁ ≤ G₂`). -/
theorem deltaHull_mono_graph {G₁ G₂ : SimpleGraph X} (hle : G₁ ≤ G₂) (S : Set X) :
    deltaHull G₁ S ⊆ deltaHull G₂ S :=
  deltaHull_minimal (subset_deltaHull G₂ S) ((isDeltaConvex_deltaHull G₂ S).anti_graph hle)

/-- If `G₁ ≤ G₂`, then every $\Delta$-hull set of `G₁` is also a $\Delta$-hull set of `G₂`. -/
theorem IsDeltaHullSet.mono_graph {G₁ G₂ : SimpleGraph X} (hle : G₁ ≤ G₂) {S : Set X}
    (hS : IsDeltaHullSet G₁ S) : IsDeltaHullSet G₂ S :=
  isDeltaHullSet_iff.mpr <|
    Set.eq_univ_of_subset (deltaHull_mono_graph hle S) (isDeltaHullSet_iff.mp hS)

private lemma exists_adj_of_connected [Nontrivial X] {G : SimpleGraph X} (hG : G.Connected)
    (v : X) : ∃ u : X, G.Adj v u := by
  rcases exists_ne v with ⟨u, huv⟩
  rcases hG v u with ⟨p⟩
  cases p with
  | nil => exact False.elim (huv rfl)
  | cons hadj _ => exact ⟨_, hadj⟩

private lemma strongProd_vertical_step {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Set (V × W)} (hS : IsDeltaConvex (G ⊠ H) S) {g g' : V} {h₁ h₂ : W}
    (hh : H.Adj h₁ h₂) (hg : G.Adj g g') (hm₁ : (g, h₁) ∈ S) (hm₂ : (g, h₂) ∈ S) :
    (g', h₁) ∈ S ∧ (g', h₂) ∈ S := by
  have hconv := isDeltaConvex_iff_forall_triangle.mp hS
  have hadj12 : (G ⊠ H).Adj (g, h₁) (g, h₂) :=
    strongProd_adj_iff_three_cases.mpr (Or.inl ⟨rfl, hh⟩)
  exact ⟨hconv hm₁ hm₂ hadj12 (strongProd_adj_iff_three_cases.mpr (Or.inr (Or.inl ⟨rfl, hg⟩)))
      (strongProd_adj_iff_three_cases.mpr (Or.inr (Or.inr ⟨hg, hh.symm⟩))),
    hconv hm₁ hm₂ hadj12 (strongProd_adj_iff_three_cases.mpr (Or.inr (Or.inr ⟨hg, hh⟩)))
      (strongProd_adj_iff_three_cases.mpr (Or.inr (Or.inl ⟨rfl, hg⟩)))⟩

private lemma strongProd_vertical_walk {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Set (V × W)} (hS : IsDeltaConvex (G ⊠ H) S) {h₁ h₂ : W} (hh : H.Adj h₁ h₂)
    {g x : V} (p : G.Walk g x) (hm₁ : (g, h₁) ∈ S) (hm₂ : (g, h₂) ∈ S) :
    (x, h₁) ∈ S ∧ (x, h₂) ∈ S := by
  induction p with
  | nil => exact ⟨hm₁, hm₂⟩
  | cons hadj _ ih => exact (strongProd_vertical_step hS hh hadj hm₁ hm₂).elim ih

private lemma strongProd_horizontal_step {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Set (V × W)} (hS : IsDeltaConvex (G ⊠ H) S) {g₁ g₂ : V} {h h' : W}
    (hg : G.Adj g₁ g₂) (hh : H.Adj h h') (hm₁ : (g₁, h) ∈ S) (hm₂ : (g₂, h) ∈ S) :
    (g₁, h') ∈ S ∧ (g₂, h') ∈ S := by
  have hconv := isDeltaConvex_iff_forall_triangle.mp hS
  have hadj12 : (G ⊠ H).Adj (g₁, h) (g₂, h) :=
    strongProd_adj_iff_three_cases.mpr (Or.inr (Or.inl ⟨rfl, hg⟩))
  exact ⟨hconv hm₁ hm₂ hadj12 (strongProd_adj_iff_three_cases.mpr (Or.inl ⟨rfl, hh⟩))
      (strongProd_adj_iff_three_cases.mpr (Or.inr (Or.inr ⟨hg.symm, hh⟩))),
    hconv hm₁ hm₂ hadj12 (strongProd_adj_iff_three_cases.mpr (Or.inr (Or.inr ⟨hg, hh⟩)))
      (strongProd_adj_iff_three_cases.mpr (Or.inl ⟨rfl, hh⟩))⟩

private lemma strongProd_horizontal_walk {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Set (V × W)} (hS : IsDeltaConvex (G ⊠ H) S) {g₁ g₂ : V} (hg : G.Adj g₁ g₂)
    {h y : W} (q : H.Walk h y) (hm₁ : (g₁, h) ∈ S) (hm₂ : (g₂, h) ∈ S) :
    (g₁, y) ∈ S ∧ (g₂, y) ∈ S := by
  induction q with
  | nil => exact ⟨hm₁, hm₂⟩
  | cons hadj _ ih => exact (strongProd_horizontal_step hS hg hadj hm₁ hm₂).elim ih

private lemma strongProd_eq_univ_of_vertical_edge {G : SimpleGraph V} {H : SimpleGraph W}
    [Nontrivial V] (hG : G.Connected) (hH : H.Connected) {S : Set (V × W)}
    (hS : IsDeltaConvex (G ⊠ H) S) {g : V} {h₁ h₂ : W} (hh : H.Adj h₁ h₂)
    (hm₁ : (g, h₁) ∈ S) (hm₂ : (g, h₂) ∈ S) : S = Set.univ := by
  refine Set.eq_univ_of_forall fun ⟨x, y⟩ ↦ ?_
  rcases exists_adj_of_connected hG x with ⟨x', hxx'⟩
  rcases hG g x, hG g x', hH h₁ y with ⟨⟨p₁⟩, ⟨p₂⟩, ⟨q⟩⟩
  exact (strongProd_horizontal_walk hS hxx' q
    (strongProd_vertical_walk hS hh p₁ hm₁ hm₂).1
    (strongProd_vertical_walk hS hh p₂ hm₁ hm₂).1).1

/-- In the strong product `G ⊠ H` of two connected nontrivial graphs `G` and `H`, every pair of
adjacent vertices `{p, q}` is a $\Delta$-hull set. -/
theorem isDeltaHullSet_pair_strongProd {G : SimpleGraph V} {H : SimpleGraph W}
    [Nontrivial V] [Nontrivial W] (hG : G.Connected) (hH : H.Connected) {p q : V × W}
    (hpq : (G ⊠ H).Adj p q) : IsDeltaHullSet (G ⊠ H) {p, q} := by
  rw [isDeltaHullSet_iff]
  set S : Set (V × W) := deltaHull (G ⊠ H) {p, q}
  have hS : IsDeltaConvex (G ⊠ H) S := isDeltaConvex_deltaHull (G ⊠ H) {p, q}
  have hp : p ∈ S := subset_deltaHull (G ⊠ H) {p, q} (by simp)
  have hq : q ∈ S := subset_deltaHull (G ⊠ H) {p, q} (by simp)
  rcases p, q with ⟨⟨g₁, h₁⟩, ⟨g₂, h₂⟩⟩
  rcases strongProd_adj_iff_three_cases.mp hpq with ⟨hg, hh⟩ | ⟨hh, hg⟩ | ⟨hg, hh⟩
  · subst hg; exact strongProd_eq_univ_of_vertical_edge hG hH hS hh hp hq
  · subst hh
    rcases exists_adj_of_connected hH h₁ with ⟨h', hh'⟩
    exact strongProd_eq_univ_of_vertical_edge hG hH hS hh' hp
      (strongProd_horizontal_step hS hg hh' hp hq).1
  · have hr : (g₁, h₂) ∈ S := isDeltaConvex_iff_forall_triangle.mp hS hp hq hpq
      (strongProd_adj_iff_three_cases.mpr (Or.inl ⟨rfl, hh⟩))
      (strongProd_adj_iff_three_cases.mpr (Or.inr (Or.inl ⟨rfl, hg.symm⟩)))
    exact strongProd_eq_univ_of_vertical_edge hG hH hS hh hp hr

/-- In the lexicographic product `G.lexProd H` of two connected nontrivial graphs `G` and `H`,
every pair of adjacent vertices `{p, q}` is a $\Delta$-hull set. -/
theorem isDeltaHullSet_pair_lexProd {G : SimpleGraph V} {H : SimpleGraph W}
    [Nontrivial V] [Nontrivial W] (hG : G.Connected) (hH : H.Connected) {p q : V × W}
    (hpq : (G.lexProd H).Adj p q) : IsDeltaHullSet (G.lexProd H) {p, q} := by
  rcases lexProd_adj.mp hpq with hg | ⟨hg, hh⟩
  · rw [isDeltaHullSet_iff]
    set S : Set (V × W) := deltaHull (G.lexProd H) {p, q}
    have hS_lex : IsDeltaConvex (G.lexProd H) S := isDeltaConvex_deltaHull (G.lexProd H) {p, q}
    have hS_strong : IsDeltaConvex (G ⊠ H) S := hS_lex.anti_graph (strongProd_le_lexProd G H)
    have hp : p ∈ S := subset_deltaHull (G.lexProd H) {p, q} (by simp)
    have hq : q ∈ S := subset_deltaHull (G.lexProd H) {p, q} (by simp)
    rcases exists_adj_of_connected hH p.2 with ⟨w', hw'⟩
    have hr : (p.1, w') ∈ S := isDeltaConvex_iff_forall_triangle.mp hS_lex hp hq hpq
      (lexProd_adj.mpr (Or.inr ⟨rfl, hw'⟩)) (lexProd_adj.mpr (Or.inl hg.symm))
    have hpr_strong : (G ⊠ H).Adj p (p.1, w') :=
      strongProd_adj_iff_three_cases.mpr (Or.inl ⟨rfl, hw'⟩)
    exact Set.eq_univ_of_subset
      (deltaHull_minimal (Set.pair_subset_iff.mpr ⟨hp, hr⟩) hS_strong)
      (isDeltaHullSet_iff.mp (isDeltaHullSet_pair_strongProd hG hH hpr_strong))
  · exact (isDeltaHullSet_pair_strongProd hG hH
      (strongProd_adj_iff_three_cases.mpr (Or.inl ⟨hg, hh⟩))).mono_graph
      (strongProd_le_lexProd G H)

/-- In any graph `K` where every adjacent pair is a $\Delta$-hull set, every proper
$\Delta$-convex set `S ≠ Set.univ` is an independent set. -/
theorem isIndepSet_of_isDeltaConvex_of_forall_adj_isDeltaHullSet {K : SimpleGraph X}
    (hadj : ∀ ⦃x y : X⦄, K.Adj x y → IsDeltaHullSet K {x, y}) {S : Set X}
    (hS : IsDeltaConvex K S) (hne : S ≠ Set.univ) : K.IsIndepSet S := fun _ hx _ hy _ hxy ↦
  hne <| Set.eq_univ_of_subset (deltaHull_minimal (Set.pair_subset_iff.mpr ⟨hx, hy⟩) hS)
    (isDeltaHullSet_iff.mp (hadj hxy))

/-- In any graph `K` where every adjacent pair is a $\Delta$-hull set, every $\Delta$-convex
`p`-cover with `2 ≤ p` induces a proper `p`-coloring of `K`. -/
theorem colorable_of_isDeltaConvexCover_of_forall_adj_isDeltaHullSet {K : SimpleGraph X}
    (hadj : ∀ ⦃x y : X⦄, K.Adj x y → IsDeltaHullSet K {x, y}) {p : ℕ}
    {V_fam : Fin p → Set X} (hp : 2 ≤ p) (hcov : IsDeltaConvexCover K p V_fam) :
    K.Colorable p := by
  classical
  rcases isDeltaConvexCover_iff.mp hcov with ⟨hc, hu, -⟩
  have hindep : ∀ i : Fin p, K.IsIndepSet (V_fam i) := fun i ↦
    isIndepSet_of_isDeltaConvex_of_forall_adj_isDeltaHullSet hadj (hc i)
      (hcov.ssubset_univ hp i).ne
  have hex : ∀ x : X, ∃ i : Fin p, x ∈ V_fam i := fun x ↦
    Set.mem_iUnion.mp (hu.symm ▸ Set.mem_univ x)
  exact ⟨Coloring.mk (fun x ↦ Classical.choose (hex x)) fun {x y} hxy heq ↦
    hindep (Classical.choose (hex x)) (Classical.choose_spec (hex x))
      (heq ▸ Classical.choose_spec (hex y)) hxy.ne hxy⟩

/-- In any finite graph `K ≠ ⊥` where every adjacent pair is a $\Delta$-hull set, both
`(deltaCoverNum K : ℕ∞)` and `(deltaPartitionNum K : ℕ∞)` equal `K.chromaticNumber`, and
`deltaCoverNum K = deltaPartitionNum K`. -/
theorem deltaCoverNum_and_deltaPartitionNum_eq_chromaticNumber_of_forall_adj_isDeltaHullSet
    [Finite X] {K : SimpleGraph X} (hK : K ≠ ⊥)
    (hadj : ∀ ⦃x y : X⦄, K.Adj x y → IsDeltaHullSet K {x, y}) :
    (deltaCoverNum K : ℕ∞) = K.chromaticNumber ∧
      (deltaPartitionNum K : ℕ∞) = K.chromaticNumber ∧
      deltaCoverNum K = deltaPartitionNum K := by
  have hex_edge : ∃ x y : X, K.Adj x y := by
    by_contra hno; push Not at hno; exact hK (by ext x y; simp [hno x y])
  rcases hex_edge with ⟨x₀, y₀, hxy₀⟩
  have : Nontrivial X := ⟨⟨x₀, y₀, hxy₀.ne⟩⟩
  have hcard : 2 ≤ Nat.card X := two_le_natCard_of_nontrivial X
  rcases exists_isDeltaConvexCover_deltaCoverNum K hcard with ⟨hp2, _, hcov⟩
  have hchi_le_cov : K.chromaticNumber ≤ (deltaCoverNum K : ℕ∞) :=
    (colorable_of_isDeltaConvexCover_of_forall_adj_isDeltaHullSet hadj hp2
      hcov).chromaticNumber_le
  have hcov_le_part : (deltaCoverNum K : ℕ∞) ≤ (deltaPartitionNum K : ℕ∞) :=
    Nat.cast_le.mpr (deltaCoverNum_le_deltaPartitionNum K hcard)
  have hpart_le_chi := deltaPartitionNum_le_chromaticNumber hK
  have hcov_eq := le_antisymm (hcov_le_part.trans hpart_le_chi) hchi_le_cov
  have hpart_eq := le_antisymm hpart_le_chi (hchi_le_cov.trans hcov_le_part)
  exact ⟨hcov_eq, hpart_eq, Nat.cast_injective (hcov_eq.trans hpart_eq.symm)⟩

/-- For finite connected nontrivial graphs `G` and `H`, the $\Delta$-convex cover and partition
numbers of `G ⊠ H` both coincide with `(G ⊠ H).chromaticNumber`. -/
theorem deltaCoverNum_and_deltaPartitionNum_strongProd {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite V] [Finite W] [Nontrivial V] [Nontrivial W]
    (hG : G.Connected) (hH : H.Connected) :
    (deltaCoverNum (G ⊠ H) : ℕ∞) = (G ⊠ H).chromaticNumber ∧
      (deltaPartitionNum (G ⊠ H) : ℕ∞) = (G ⊠ H).chromaticNumber ∧
      deltaCoverNum (G ⊠ H) = deltaPartitionNum (G ⊠ H) := by
  rcases exists_pair_ne V, exists_pair_ne W with ⟨⟨u, _, _⟩, ⟨w, _, _⟩⟩
  rcases exists_adj_of_connected hG u with ⟨u', hu'⟩
  have hne_bot : G ⊠ H ≠ ⊥ := fun hbot ↦ by
    have hadj : (G ⊠ H).Adj (u, w) (u', w) :=
      strongProd_adj_iff_three_cases.mpr (Or.inr (Or.inl ⟨rfl, hu'⟩))
    rw [hbot] at hadj; exact hadj
  exact deltaCoverNum_and_deltaPartitionNum_eq_chromaticNumber_of_forall_adj_isDeltaHullSet
    hne_bot (fun _ _ hadj ↦ isDeltaHullSet_pair_strongProd hG hH hadj)

/-- For finite connected nontrivial graphs `G` and `H`, the $\Delta$-convex cover and partition
numbers of `G.lexProd H` both coincide with `(G.lexProd H).chromaticNumber`. -/
theorem deltaCoverNum_and_deltaPartitionNum_lexProd {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite V] [Finite W] [Nontrivial V] [Nontrivial W]
    (hG : G.Connected) (hH : H.Connected) :
    (deltaCoverNum (G.lexProd H) : ℕ∞) = (G.lexProd H).chromaticNumber ∧
      (deltaPartitionNum (G.lexProd H) : ℕ∞) = (G.lexProd H).chromaticNumber ∧
      deltaCoverNum (G.lexProd H) = deltaPartitionNum (G.lexProd H) := by
  rcases exists_pair_ne V, exists_pair_ne W with ⟨⟨u, _, _⟩, ⟨w, _, _⟩⟩
  rcases exists_adj_of_connected hG u with ⟨u', hu'⟩
  have hne_bot : G.lexProd H ≠ ⊥ := fun hbot ↦ by
    have hadj : (G.lexProd H).Adj (u, w) (u', w) := lexProd_adj.mpr (Or.inl hu')
    rw [hbot] at hadj; exact hadj
  exact deltaCoverNum_and_deltaPartitionNum_eq_chromaticNumber_of_forall_adj_isDeltaHullSet
    hne_bot (fun _ _ hadj ↦ isDeltaHullSet_pair_lexProd hG hH hadj)

end StrongAndLexProducts

section NonVacuity

/-! ### Concrete intended-domain non-vacuity witnesses -/

/-- Endpoint `0` of `pathGraph 3` is a $\Delta$-extreme vertex. -/
theorem isDeltaExtreme_pathGraph_three_zero : IsDeltaExtreme (pathGraph 3) 0 := by
  rw [isDeltaExtreme_iff_not_mem_triangle]
  intro u w hu hw huw; fin_cases u <;> fin_cases w <;> simp_all [pathGraph_adj]

/-- No vertex of `completeGraph (Fin 3)` is $\Delta$-extreme. -/
theorem not_isDeltaExtreme_completeGraph_fin_three (v : Fin 3) :
    ¬ IsDeltaExtreme (completeGraph (Fin 3)) v := by
  rw [isDeltaExtreme_iff_not_mem_triangle]; push Not
  fin_cases v <;> [exact ⟨1, 2, by decide, by decide, by decide⟩;
    exact ⟨0, 2, by decide, by decide, by decide⟩; exact ⟨0, 1, by decide, by decide, by decide⟩]

/-- The middle vertex `1` of `pathGraph 3` is a cut vertex. -/
theorem isCutVertex_pathGraph_three_one : (pathGraph 3).IsCutVertex 1 := by
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨0, 2, by decide, by decide, (connected_pathGraph.mpr (by decide)) 0 2, fun p ↦ ?_⟩
  cases p with
  | @cons _ y _ hadj rest =>
    have hy : y = 1 := by fin_cases y <;> simp_all [pathGraph_adj]
    exact hy ▸ List.mem_cons_of_mem _ rest.start_mem_support

/-- Concrete intended-domain check on `pathGraph 3` and `completeGraph (Fin 3)` jointly exercising
all graph-product results on genuine finite connected nontrivial graphs, including exact values
`deltaCoverNum = deltaPartitionNum = 2` on `pathGraph 3 □ completeGraph (Fin 3)` and
`deltaCoverNum = deltaPartitionNum = 6` on the strong and lexicographic products. -/
theorem product_theorems_witness_pathGraph_three_completeGraph_three :
    (pathGraph 3).Connected ∧ (completeGraph (Fin 3)).Connected ∧
      (deltaCoverNum (pathGraph 3 □ pathGraph 3) = 2 ∧
        deltaPartitionNum (pathGraph 3 □ pathGraph 3) = 2) ∧
      deltaCoverNum (pathGraph 3 □ completeGraph (Fin 3)) = 2 ∧
      deltaPartitionNum (pathGraph 3 □ completeGraph (Fin 3)) = 2 ∧
      deltaCoverNum (pathGraph 3 □ completeGraph (Fin 3)) ≤
        min (deltaCoverNum (pathGraph 3)) (deltaCoverNum (completeGraph (Fin 3))) ∧
      deltaPartitionNum (pathGraph 3 □ completeGraph (Fin 3)) ≤
        min (deltaPartitionNum (pathGraph 3)) (deltaPartitionNum (completeGraph (Fin 3))) ∧
      IsDeltaHullSet (pathGraph 3 ⊠ completeGraph (Fin 3)) {(0, 0), (1, 1)} ∧
      IsDeltaHullSet ((pathGraph 3).lexProd (completeGraph (Fin 3))) {(0, 0), (1, 1)} ∧
      deltaCoverNum (pathGraph 3 ⊠ completeGraph (Fin 3)) = 6 ∧
      deltaPartitionNum (pathGraph 3 ⊠ completeGraph (Fin 3)) = 6 ∧
      deltaCoverNum ((pathGraph 3).lexProd (completeGraph (Fin 3))) = 6 ∧
      deltaPartitionNum ((pathGraph 3).lexProd (completeGraph (Fin 3))) = 6 := by
  have hP3 : (pathGraph 3).Connected := connected_pathGraph.mpr (by decide)
  have hK3 : (completeGraph (Fin 3)).Connected := connected_top
  have hextP : IsDeltaExtreme (pathGraph 3) 0 := isDeltaExtreme_pathGraph_three_zero
  have hboth := (deltaCoverNum_and_deltaPartitionNum_boxProd_of_both_isDeltaExtreme
    ⟨0, hextP⟩ ⟨0, hextP⟩).2
  have _ := deltaCoverNum_and_deltaPartitionNum_boxProd_of_isDeltaExtreme
    (G := pathGraph 3) (H := completeGraph (Fin 3)) (Or.inl ⟨0, hextP⟩)
  have hcut_cov := deltaCoverNum_boxProd_eq_two_of_isCutVertex
    (G := pathGraph 3) (H := completeGraph (Fin 3)) (Or.inl ⟨1, isCutVertex_pathGraph_three_one⟩)
  have hpart2 := deltaPartitionNum_boxProd_eq_two (G := pathGraph 3) (H := completeGraph (Fin 3))
    (Or.inl (deltaPartitionNum_eq_two_of_isDeltaExtreme hextP))
  have hadj_strong : (pathGraph 3 ⊠ completeGraph (Fin 3)).Adj (0, 0) (1, 1) :=
    strongProd_adj_iff_three_cases.mpr (Or.inr (Or.inr ⟨by simp [pathGraph_adj], by decide⟩))
  have hadj_lex : ((pathGraph 3).lexProd (completeGraph (Fin 3))).Adj (0, 0) (1, 1) :=
    strongProd_le_lexProd (pathGraph 3) (completeGraph (Fin 3)) hadj_strong
  have hcol_lex : ((pathGraph 3).lexProd (completeGraph (Fin 3))).Colorable 6 := by
    refine ⟨Coloring.mk (fun p : Fin 3 × Fin 3 ↦
      ⟨(if p.1 = 1 then 3 else 0) + p.2.1, by have := p.2.isLt; split_ifs <;> omega⟩) ?_⟩
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hadj heq; have hval := congrArg Fin.val heq
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp_all [lexProd_adj, pathGraph_adj]
  have h6_le_strong : (6 : ℕ∞) ≤ (pathGraph 3 ⊠ completeGraph (Fin 3)).chromaticNumber := by
    let S : Finset (Fin 3 × Fin 3) := {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)}
    have hcliq : (pathGraph 3 ⊠ completeGraph (Fin 3)).IsClique (S : Set (Fin 3 × Fin 3)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact False.elim (hxy rfl) |
          (rw [strongProd_adj_iff_three_cases]; simp [pathGraph_adj])
    exact (by decide : (S.card : ℕ∞) = 6) ▸ hcliq.card_le_chromaticNumber
  have hstrong_le_lex := chromaticNumber_mono _
    (strongProd_le_lexProd (pathGraph 3) (completeGraph (Fin 3)))
  have hchi_strong : (pathGraph 3 ⊠ completeGraph (Fin 3)).chromaticNumber = 6 :=
    le_antisymm (hstrong_le_lex.trans hcol_lex.chromaticNumber_le) h6_le_strong
  have hchi_lex : ((pathGraph 3).lexProd (completeGraph (Fin 3))).chromaticNumber = 6 :=
    le_antisymm hcol_lex.chromaticNumber_le (h6_le_strong.trans hstrong_le_lex)
  rcases deltaCoverNum_and_deltaPartitionNum_strongProd hP3 hK3 with ⟨hcS, hpS, -⟩
  rcases deltaCoverNum_and_deltaPartitionNum_lexProd hP3 hK3 with ⟨hcL, hpL, -⟩
  exact ⟨hP3, hK3, hboth, hcut_cov, hpart2,
    deltaCoverNum_boxProd_le_min (pathGraph 3) (completeGraph (Fin 3)),
    deltaPartitionNum_boxProd_le_min (pathGraph 3) (completeGraph (Fin 3)),
    isDeltaHullSet_pair_strongProd hP3 hK3 hadj_strong,
    isDeltaHullSet_pair_lexProd hP3 hK3 hadj_lex,
    Nat.cast_injective (R := ℕ∞) (hcS.trans hchi_strong),
    Nat.cast_injective (R := ℕ∞) (hpS.trans hchi_strong),
    Nat.cast_injective (R := ℕ∞) (hcL.trans hchi_lex),
    Nat.cast_injective (R := ℕ∞) (hpL.trans hchi_lex)⟩

end NonVacuity

end Papers.arxiv_2501_16960
