module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parth Brahmbhatt, David L. Cole, Victor M.
   Zavala, Styliani Avraamidou, "Benders Decomposition using Graph Modeling and Multi-Parametric
   Programming", arXiv:2508.01100, https://arxiv.org/abs/2508.01100. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Benders.Basic
public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linter.Style

/-!
# Graph Modeling and Classical Benders Decomposition (`arXiv:2508.01100`, Sections 2.1–2.2)

Formalization of the OptiGraph abstraction, two-level tree Benders reformulation, copy-variable
subproblems, polyhedral Benders cut validity, multi-cut versus single-cut master problems, and
Algorithm 1 bound/convergence guarantees from Brahmbhatt, Cole, Zavala, and Avraamidou
(`arXiv:2508.01100`, `main.tex` Sections 2.1–2.2).

## Main declarations

- `OptiGraph`, `OptiGraph.IsFeasible`, `OptiGraph.optVal`,
  `OptiGraph.DependsOnlyOnEdgeNodes`: hypergraph-structured optimization problem (Eq. (1)).
- `StructuredBendersLP`, `StructuredBendersLP.toOptiGraph`,
  `StructuredBendersLP.toOptiGraph_optVal_eq`: structured two-level LP (Eq. (2)) and its exact
  equivalence with a star-shaped `OptiGraph`.
- `StructuredBendersLP.SubproblemFeasible`, `StructuredBendersLP.subproblemVal`,
  `StructuredBendersLP.subproblemVal_eq_infimalValue`,
  `StructuredBendersLP.monolithic_optVal_eq_recourse_optVal`: copy-variable subproblem
  (Eq. (4)), canonical `Optimization.infimalValue` bridge, and monolithic-to-recourse
  equivalence.
- `PolyhedralSubproblem`, `PolyhedralSubproblem.IsDualFeasible`,
  `PolyhedralSubproblem.isBendersCut_classicalCut`,
  `PolyhedralSubproblem.isDualFeasible_iff_unrestrictedIneqDualFeasible`: polyhedral Benders
  subproblems, LP dual feasibility bridged to `LinearProgramming.IsUnrestrictedIneqDualFeasible`,
  and global Benders cut validity (`Optimization.IsBendersCut`).
- `MultiCutMasterFeasible`, `multiCutMasterLowerBound`, `singleCutMasterLowerBound`,
  `singleCutMasterLowerBound_le_multiCutMasterLowerBound`, `BendersIterate`,
  `MultiCutBendersIterate`, `MultiCutBendersIterate.lowerBound_mono_step`,
  `MultiCutBendersIterate.ub_antitone_step`, `MultiCutBendersIterate.bounds_bracket`,
  `MultiCutBendersIterate.eps_optimal_of_gap_le`: multi-cut vs. single-cut dominance and
  Algorithm 1 (`main.tex:221-241`) monotonicity and termination certificates via
  `PaperLib.Optimization.Benders.Basic`.

## Source correspondence

- `main.tex` (`arXiv:2508.01100`), Section 2.1 (Eq. (1a)–(1c), Figure 1), Section 2.2
  (Eq. (2), Eq. (3), Eq. (4), Algorithm 1), and Figure 2.

## Formalization Notes

None for the mathematical statements formalized in this module (note the routine typographical index
`\lambda^i_m` in `main.tex:217`, denoting `\lambda^i_w` as in `main.tex:214` and `main.tex:231`).
-/

public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2508_01100

open PaperLib

/-! ### 1. OptiGraph Abstraction (Eq. (1), Section 2.1) -/

section OptiGraphSection

/-- Graph-structured optimization problem (OptiGraph abstraction): nodes `n : N` hold local
decision variables `nVar n → ℝ` with feasible sets `nodeSet n`, hyperedges `e : E` connect node
subsets `edgeNodes e` via linking constraints `0 ≤ edgeCon e x`, and `obj x` is minimized. -/
structure OptiGraph (N E : Type*) (nVar : N → Type*) where
  /-- Feasible set `𝒳_n` for node `n`. -/
  nodeSet : ∀ n : N, Set (nVar n → ℝ)
  /-- Incident node set `𝒩(e)` for hyperedge `e`. -/
  edgeNodes : E → Finset N
  /-- Global objective function `f({x_n})`. -/
  obj : (∀ n : N, nVar n → ℝ) → ℝ
  /-- Linking constraint functional `g_e({x_n}) ≥ 0` on edge `e`. -/
  edgeCon : E → (∀ n : N, nVar n → ℝ) → ℝ

namespace OptiGraph

variable {N E : Type*} {nVar : N → Type*}

/-- Feasibility of a node-variable assignment `x` in an `OptiGraph`: all node constraints and
edge linking constraints `0 ≤ g_e(x)` hold. -/
@[expose] def IsFeasible (G : OptiGraph N E nVar) (x : ∀ n : N, nVar n → ℝ) : Prop :=
  (∀ n : N, x n ∈ G.nodeSet n) ∧ ∀ e : E, 0 ≤ G.edgeCon e x

lemma isFeasible_def (G : OptiGraph N E nVar) (x : ∀ n : N, nVar n → ℝ) :
    G.IsFeasible x = ((∀ n : N, x n ∈ G.nodeSet n) ∧ ∀ e : E, 0 ≤ G.edgeCon e x) := rfl

@[simp, grind =]
theorem isFeasible_iff {G : OptiGraph N E nVar} {x : ∀ n : N, nVar n → ℝ} :
    G.IsFeasible x ↔ (∀ n : N, x n ∈ G.nodeSet n) ∧ ∀ e : E, 0 ≤ G.edgeCon e x := Iff.rfl

theorem IsFeasible.node_mem {G : OptiGraph N E nVar} {x : ∀ n : N, nVar n → ℝ}
    (hx : G.IsFeasible x) (n : N) : x n ∈ G.nodeSet n := hx.left n

theorem IsFeasible.edge_nonneg {G : OptiGraph N E nVar} {x : ∀ n : N, nVar n → ℝ}
    (hx : G.IsFeasible x) (e : E) : 0 ≤ G.edgeCon e x := hx.right e

/-- The feasible set `{x | G.IsFeasible x}` of `G`. -/
@[expose] def feasibleSet (G : OptiGraph N E nVar) : Set (∀ n : N, nVar n → ℝ) :=
  {x | G.IsFeasible x}

lemma feasibleSet_def (G : OptiGraph N E nVar) :
    G.feasibleSet = {x | G.IsFeasible x} := rfl

@[simp, grind =]
theorem mem_feasibleSet_iff {G : OptiGraph N E nVar} {x : ∀ n : N, nVar n → ℝ} :
    x ∈ G.feasibleSet ↔ G.IsFeasible x := Iff.rfl

/-- Hyperedge locality predicate: each linking constraint `G.edgeCon e` depends only on the
decision variables of nodes `n ∈ G.edgeNodes e`. -/
@[expose] def DependsOnlyOnEdgeNodes (G : OptiGraph N E nVar) : Prop :=
  ∀ e : E, ∀ x y : (∀ n : N, nVar n → ℝ),
    (∀ n ∈ G.edgeNodes e, x n = y n) → G.edgeCon e x = G.edgeCon e y

lemma dependsOnlyOnEdgeNodes_def (G : OptiGraph N E nVar) :
    G.DependsOnlyOnEdgeNodes =
      (∀ e : E, ∀ x y : (∀ n : N, nVar n → ℝ),
        (∀ n ∈ G.edgeNodes e, x n = y n) → G.edgeCon e x = G.edgeCon e y) := rfl

@[simp, grind =]
theorem dependsOnlyOnEdgeNodes_iff {G : OptiGraph N E nVar} :
    G.DependsOnlyOnEdgeNodes ↔
      ∀ e : E, ∀ x y : (∀ n : N, nVar n → ℝ),
        (∀ n ∈ G.edgeNodes e, x n = y n) → G.edgeCon e x = G.edgeCon e y := Iff.rfl

/-- Optimal objective value `sInf (G.obj '' G.feasibleSet)` of `G`. -/
@[expose] noncomputable def optVal (G : OptiGraph N E nVar) : ℝ :=
  sInf (G.obj '' G.feasibleSet)

lemma optVal_def (G : OptiGraph N E nVar) :
    G.optVal = sInf (G.obj '' G.feasibleSet) := rfl

theorem optVal_le {G : OptiGraph N E nVar} {x : ∀ n : N, nVar n → ℝ}
    (hBdd : BddBelow (G.obj '' G.feasibleSet)) (hx : G.IsFeasible x) :
    G.optVal ≤ G.obj x :=
  csInf_le hBdd ⟨x, hx, rfl⟩

theorem le_optVal {G : OptiGraph N E nVar} {m : ℝ}
    (hNe : G.feasibleSet.Nonempty) (hLe : ∀ x, G.IsFeasible x → m ≤ G.obj x) :
    m ≤ G.optVal :=
  le_csInf (hNe.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hLe x hx)

end OptiGraph

end OptiGraphSection

/-! ### 2. Structured Two-Level Benders LP and Star-Graph Reduction (Eq. (2)) -/

section StructuredBenders

universe u

/-- Node variable dimension map for a two-level star graph with root `none` (`nm`) and leaves
`some w` (`nw w`). -/
@[expose] def starNodeVar (nm : Type u) {W : Type*} (nw : W → Type u) : Option W → Type u
  | none => nm
  | some w => nw w

@[simp]
theorem starNodeVar_none (nm : Type u) {W : Type*} (nw : W → Type u) :
    starNodeVar nm nw none = nm := rfl

@[simp]
theorem starNodeVar_some (nm : Type u) {W : Type*} (nw : W → Type u) (w : W) :
    starNodeVar nm nw (some w) = nw w := rfl

/-- Node assignment builder on a two-level star graph from master vector `xm` and subproblem
vectors `xw`. -/
@[expose] def starAssign {nm : Type u} {W : Type*} {nw : W → Type u}
    (xm : nm → ℝ) (xw : ∀ w : W, nw w → ℝ) : ∀ n : Option W, starNodeVar nm nw n → ℝ
  | none => xm
  | some w => xw w

@[simp]
theorem starAssign_none {nm : Type u} {W : Type*} {nw : W → Type u}
    (xm : nm → ℝ) (xw : ∀ w : W, nw w → ℝ) :
    starAssign xm xw none = xm := rfl

@[simp]
theorem starAssign_some {nm : Type u} {W : Type*} {nw : W → Type u}
    (xm : nm → ℝ) (xw : ∀ w : W, nw w → ℝ) (w : W) :
    starAssign xm xw (some w) = xw w := rfl

/-- Structured block-separable linear program (Eq. (2)) with master variables `x_m ∈ 𝒳_m`,
subproblem variables `x_w ∈ 𝒳_w`, and linking constraints `C_w x_m + D_w x_w ≤ q_w` for `w ∈ W`.
-/
structure StructuredBendersLP (nm W : Type*) (nw mLink : W → Type*) where
  /-- Master objective vector `c_m`. -/
  cm : nm → ℝ
  /-- Master feasible region `𝒳_m`. -/
  Xm : Set (nm → ℝ)
  /-- Subproblem objective vectors `c_w`. -/
  cw : ∀ w : W, nw w → ℝ
  /-- Subproblem feasible regions `𝒳_w`. -/
  Xw : ∀ w : W, Set (nw w → ℝ)
  /-- Master coupling matrices `C_w`. -/
  Cw : ∀ w : W, Matrix (mLink w) nm ℝ
  /-- Subproblem coupling matrices `D_w`. -/
  Dw : ∀ w : W, Matrix (mLink w) (nw w) ℝ
  /-- Linking right-hand side vectors `q_w`. -/
  qw : ∀ w : W, mLink w → ℝ

namespace StructuredBendersLP

variable {nm W : Type*} {nw mLink : W → Type*}

/-- Monolithic feasibility of `(xm, xw)` for `StructuredBendersLP` (Eq. (2)). -/
@[expose] def IsFeasible [Fintype nm] [∀ w, Fintype (nw w)]
    (P : StructuredBendersLP nm W nw mLink) (xm : nm → ℝ) (xw : ∀ w : W, nw w → ℝ) : Prop :=
  xm ∈ P.Xm ∧ (∀ w, xw w ∈ P.Xw w) ∧
    ∀ w i, (P.Cw w *ᵥ xm + P.Dw w *ᵥ xw w) i ≤ P.qw w i

lemma isFeasible_def [Fintype nm] [∀ w, Fintype (nw w)]
    (P : StructuredBendersLP nm W nw mLink) (xm : nm → ℝ) (xw : ∀ w : W, nw w → ℝ) :
    P.IsFeasible xm xw = (xm ∈ P.Xm ∧ (∀ w, xw w ∈ P.Xw w) ∧
      ∀ w i, (P.Cw w *ᵥ xm + P.Dw w *ᵥ xw w) i ≤ P.qw w i) := rfl

@[simp, grind =]
theorem isFeasible_iff [Fintype nm] [∀ w, Fintype (nw w)]
    {P : StructuredBendersLP nm W nw mLink} {xm : nm → ℝ} {xw : ∀ w : W, nw w → ℝ} :
    P.IsFeasible xm xw ↔ xm ∈ P.Xm ∧ (∀ w, xw w ∈ P.Xw w) ∧
      ∀ w i, (P.Cw w *ᵥ xm + P.Dw w *ᵥ xw w) i ≤ P.qw w i := Iff.rfl

/-- Monolithic objective `c_mᵀ x_m + ∑ w, c_wᵀ x_w`. -/
@[expose] def obj [Fintype nm] [Fintype W] [∀ w, Fintype (nw w)]
    (P : StructuredBendersLP nm W nw mLink) (xm : nm → ℝ) (xw : ∀ w : W, nw w → ℝ) : ℝ :=
  P.cm ⬝ᵥ xm + ∑ w : W, P.cw w ⬝ᵥ xw w

lemma obj_def [Fintype nm] [Fintype W] [∀ w, Fintype (nw w)]
    (P : StructuredBendersLP nm W nw mLink) (xm : nm → ℝ) (xw : ∀ w : W, nw w → ℝ) :
    P.obj xm xw = P.cm ⬝ᵥ xm + ∑ w : W, P.cw w ⬝ᵥ xw w := rfl

@[simp, grind =]
theorem obj_apply [Fintype nm] [Fintype W] [∀ w, Fintype (nw w)]
    (P : StructuredBendersLP nm W nw mLink) (xm : nm → ℝ) (xw : ∀ w : W, nw w → ℝ) :
    P.obj xm xw = P.cm ⬝ᵥ xm + ∑ w : W, P.cw w ⬝ᵥ xw w := rfl

/-- Monolithic optimal value `sInf` of `P.obj` over feasible `(xm, xw)`. -/
@[expose] noncomputable def optVal [Fintype nm] [Fintype W] [∀ w, Fintype (nw w)]
    (P : StructuredBendersLP nm W nw mLink) : ℝ :=
  sInf {z : ℝ | ∃ xm xw, P.IsFeasible xm xw ∧ z = P.obj xm xw}

lemma optVal_def [Fintype nm] [Fintype W] [∀ w, Fintype (nw w)]
    (P : StructuredBendersLP nm W nw mLink) :
    P.optVal = sInf {z : ℝ | ∃ xm xw, P.IsFeasible xm xw ∧ z = P.obj xm xw} := rfl

/-- Star-graph `OptiGraph` representation of `P` (Figure 2, `main.tex:488-493`):
root node `none` holds master variables `x_m`, leaf nodes `some w` hold subproblem variables `x_w`,
and edge `⟨w, i⟩` connects `{none, some w}` with `q_{w,i} - (C_w x_m + D_w x_w)_i ≥ 0`. -/
@[expose] def toOptiGraph {nm : Type u} {W : Type*} {nw : W → Type u} {mLink : W → Type*}
    [Fintype nm] [Fintype W] [∀ w, Fintype (nw w)] [DecidableEq W]
    (P : StructuredBendersLP nm W nw mLink) :
    OptiGraph (Option W) (Σ w : W, mLink w) (starNodeVar nm nw) where
  nodeSet
    | none => P.Xm
    | some w => P.Xw w
  edgeNodes e := {none, some e.fst}
  obj x := P.obj (x none) (fun w ↦ x (some w))
  edgeCon e x := P.qw e.fst e.snd - (P.Cw e.fst *ᵥ x none + P.Dw e.fst *ᵥ x (some e.fst)) e.snd

/-- Every edge constraint of `P.toOptiGraph` depends only on the two incident nodes `{none,
some e.fst}`. -/
theorem toOptiGraph_dependsOnlyOnEdgeNodes {nm : Type u} {W : Type*} {nw : W → Type u}
    {mLink : W → Type*} [Fintype nm] [Fintype W] [∀ w, Fintype (nw w)] [DecidableEq W]
    (P : StructuredBendersLP nm W nw mLink) :
    P.toOptiGraph.DependsOnlyOnEdgeNodes := by
  intro ⟨w, i⟩ x y hxy
  have h0 : x none = y none := hxy none (by simp [toOptiGraph])
  have hw : x (some w) = y (some w) := hxy (some w) (by simp [toOptiGraph])
  dsimp [toOptiGraph]
  rw [h0, hw]

/-- Exact feasibility equivalence between `P.toOptiGraph` and `P`. -/
theorem toOptiGraph_isFeasible_iff {nm : Type u} {W : Type*} {nw : W → Type u}
    {mLink : W → Type*} [Fintype nm] [Fintype W] [∀ w, Fintype (nw w)] [DecidableEq W]
    (P : StructuredBendersLP nm W nw mLink)
    (x : ∀ n : Option W, starNodeVar nm nw n → ℝ) :
    P.toOptiGraph.IsFeasible x ↔ P.IsFeasible (x none) (fun w ↦ x (some w)) := by
  constructor
  · rintro ⟨hNodes, hEdges⟩
    refine ⟨hNodes none, fun w ↦ hNodes (some w), fun w i ↦ ?_⟩
    simpa [toOptiGraph, sub_nonneg] using hEdges ⟨w, i⟩
  · rintro ⟨hm, hw, hlink⟩
    refine ⟨?_, ?_⟩
    · rintro (_ | w)
      · exact hm
      · exact hw w
    · rintro ⟨w, i⟩
      simpa [toOptiGraph, sub_nonneg] using hlink w i

/-- Exact objective-value equality between `P.toOptiGraph` and `P`. -/
theorem toOptiGraph_optVal_eq {nm : Type u} {W : Type*} {nw : W → Type u} {mLink : W → Type*}
    [Fintype nm] [Fintype W] [∀ w, Fintype (nw w)] [DecidableEq W]
    (P : StructuredBendersLP nm W nw mLink) :
    P.toOptiGraph.optVal = P.optVal := by
  rw [OptiGraph.optVal_def, optVal_def]
  congr 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x none, fun w ↦ x (some w), (P.toOptiGraph_isFeasible_iff x).mp hx, rfl⟩
  · rintro ⟨xm, xw, hx, rfl⟩
    refine ⟨starAssign xm xw, (P.toOptiGraph_isFeasible_iff _).mpr ?_, rfl⟩
    simpa using hx

/-! ### 3. Copy-Variable Subproblems and Monolithic-to-Recourse Equivalence (Eq. (4)) -/

/-- Feasibility of `(xw, zw)` in the copy-variable subproblem `w` at fixed master decision
`xmBar` (Eq. (4)): `xw ∈ 𝒳_w`, `C_w z_w + D_w x_w ≤ q_w`, and `z_w = \bar{x}_m`. -/
@[expose] def SubproblemFeasible [Fintype nm] (P : StructuredBendersLP nm W nw mLink) (w : W)
    [Fintype (nw w)] (xmBar : nm → ℝ) (xw : nw w → ℝ) (zw : nm → ℝ) : Prop :=
  xw ∈ P.Xw w ∧ (∀ i, (P.Cw w *ᵥ zw + P.Dw w *ᵥ xw) i ≤ P.qw w i) ∧ zw = xmBar

lemma subproblemFeasible_def [Fintype nm] (P : StructuredBendersLP nm W nw mLink) (w : W)
    [Fintype (nw w)] (xmBar : nm → ℝ) (xw : nw w → ℝ) (zw : nm → ℝ) :
    P.SubproblemFeasible w xmBar xw zw =
      (xw ∈ P.Xw w ∧ (∀ i, (P.Cw w *ᵥ zw + P.Dw w *ᵥ xw) i ≤ P.qw w i) ∧ zw = xmBar) := rfl

@[simp, grind =]
theorem subproblemFeasible_iff [Fintype nm] {P : StructuredBendersLP nm W nw mLink} {w : W}
    [Fintype (nw w)] {xmBar : nm → ℝ} {xw : nw w → ℝ} {zw : nm → ℝ} :
    P.SubproblemFeasible w xmBar xw zw ↔
      xw ∈ P.Xw w ∧ (∀ i, (P.Cw w *ᵥ zw + P.Dw w *ᵥ xw) i ≤ P.qw w i) ∧ zw = xmBar := Iff.rfl

/-- Eliminating the copy variable `z_w = \bar{x}_m` recovers the direct subproblem feasible set. -/
theorem exists_subproblemFeasible_zw_iff [Fintype nm] {P : StructuredBendersLP nm W nw mLink}
    {w : W} [Fintype (nw w)] {xmBar : nm → ℝ} {xw : nw w → ℝ} :
    (∃ zw, P.SubproblemFeasible w xmBar xw zw) ↔
      xw ∈ P.Xw w ∧ ∀ i, (P.Cw w *ᵥ xmBar + P.Dw w *ᵥ xw) i ≤ P.qw w i := by
  constructor
  · rintro ⟨zw, hxw, hlink, rfl⟩
    exact ⟨hxw, hlink⟩
  · rintro ⟨hxw, hlink⟩
    exact ⟨xmBar, hxw, hlink, rfl⟩

/-- Optimal value `\overline{φ}_w(\bar{x}_m)` of the copy-variable subproblem `w` (Eq. (4)). -/
@[expose]
noncomputable def subproblemVal [Fintype nm] (P : StructuredBendersLP nm W nw mLink) (w : W)
    [Fintype (nw w)] (xmBar : nm → ℝ) : ℝ :=
  sInf ((fun p : (nw w → ℝ) × (nm → ℝ) ↦ P.cw w ⬝ᵥ p.fst) ''
    {p | P.SubproblemFeasible w xmBar p.fst p.snd})

lemma subproblemVal_def [Fintype nm] (P : StructuredBendersLP nm W nw mLink) (w : W)
    [Fintype (nw w)] (xmBar : nm → ℝ) :
    P.subproblemVal w xmBar =
      sInf ((fun p : (nw w → ℝ) × (nm → ℝ) ↦ P.cw w ⬝ᵥ p.fst) ''
        {p | P.SubproblemFeasible w xmBar p.fst p.snd}) := rfl

/-- Bridge from `StructuredBendersLP.subproblemVal` to `Optimization.infimalValue`
(`PaperLib.Optimization.Benders.Basic`). -/
theorem subproblemVal_eq_infimalValue [Fintype nm] (P : StructuredBendersLP nm W nw mLink)
    (w : W) [Fintype (nw w)] (xmBar : nm → ℝ) :
    P.subproblemVal w xmBar =
      Optimization.infimalValue
        {p : (nm → ℝ) × (nw w → ℝ) |
          p.snd ∈ P.Xw w ∧ ∀ i, (P.Cw w *ᵥ p.fst + P.Dw w *ᵥ p.snd) i ≤ P.qw w i}
        (fun p ↦ P.cw w ⬝ᵥ p.snd) xmBar := by
  rw [subproblemVal_def, Optimization.infimalValue_apply]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨xw, zw⟩, ⟨hxw, hlink, rfl⟩, rfl⟩
    exact ⟨xw, ⟨hxw, hlink⟩, rfl⟩
  · rintro ⟨xw, ⟨hxw, hlink⟩, rfl⟩
    exact ⟨(xw, xmBar), ⟨hxw, hlink, rfl⟩, rfl⟩

theorem subproblemVal_le [Fintype nm] {P : StructuredBendersLP nm W nw mLink} {w : W}
    [Fintype (nw w)] {xm : nm → ℝ} {xw : nw w → ℝ}
    (hBdd : BddBelow ((fun p : (nw w → ℝ) × (nm → ℝ) ↦ P.cw w ⬝ᵥ p.fst) ''
      {p | P.SubproblemFeasible w xm p.fst p.snd}))
    (hxw : xw ∈ P.Xw w) (hlink : ∀ i, (P.Cw w *ᵥ xm + P.Dw w *ᵥ xw) i ≤ P.qw w i) :
    P.subproblemVal w xm ≤ P.cw w ⬝ᵥ xw :=
  csInf_le hBdd ⟨(xw, xm), ⟨hxw, hlink, rfl⟩, rfl⟩

theorem le_subproblemVal [Fintype nm] {P : StructuredBendersLP nm W nw mLink} {w : W}
    [Fintype (nw w)] {xm : nm → ℝ} {m : ℝ}
    (hNe : {p : (nw w → ℝ) × (nm → ℝ) | P.SubproblemFeasible w xm p.fst p.snd}.Nonempty)
    (hLe : ∀ xw zw, P.SubproblemFeasible w xm xw zw → m ≤ P.cw w ⬝ᵥ xw) :
    m ≤ P.subproblemVal w xm :=
  le_csInf (hNe.image _) (by rintro _ ⟨⟨xw, zw⟩, hp, rfl⟩; exact hLe xw zw hp)

open scoped Pointwise in
private lemma sInf_eq_of_nonempty_iff_of_lowerBounds_eq {A B : Set ℝ}
    (hNe : A.Nonempty ↔ B.Nonempty) (hLb : lowerBounds A = lowerBounds B) :
    sInf A = sInf B := by
  have hNegNe : (-A).Nonempty ↔ (-B).Nonempty := by
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := hNe.mp ⟨-x, hx⟩
      exact ⟨-y, by simpa using hy⟩
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := hNe.mpr ⟨-x, hx⟩
      exact ⟨-y, by simpa using hy⟩
  have hUb : upperBounds (-A) = upperBounds (-B) := by
    ext x
    simp only [mem_upperBounds, Set.mem_neg]
    have hx : -x ∈ lowerBounds A ↔ -x ∈ lowerBounds B := by rw [hLb]
    simpa [mem_lowerBounds, neg_le] using hx
  have hBdd : BddAbove (-A) ↔ BddAbove (-B) := by
    simp [BddAbove, hUb]
  rw [Real.sInf_def, Real.sInf_def]
  congr 1
  rw [Real.sSup_def, Real.sSup_def]
  split_ifs with h1 h2 h3
  · have h1LUB := Classical.choose_spec (Real.exists_isLUB h1.1 h1.2)
    have h2LUB := Classical.choose_spec (Real.exists_isLUB h2.1 h2.2)
    have h2LUB' : IsLUB (-A) (Classical.choose (Real.exists_isLUB h2.1 h2.2)) := by
      simpa [IsLUB, IsLeast, hUb] using h2LUB
    exact h1LUB.unique h2LUB'
  · exact absurd ⟨hNegNe.mp h1.1, hBdd.mp h1.2⟩ h2
  · exact absurd ⟨hNegNe.mpr h3.1, hBdd.mpr h3.2⟩ h1
  · rfl

/-- **Monolithic-to-recourse equivalence**: the monolithic infimal value of `P` equals the
infimal value of `c_mᵀ x_m + ∑ w, P.subproblemVal w x_m` over master points `x_m ∈ P.Xm`
admitting feasible subproblem completions, when each subproblem is bounded below. -/
theorem monolithic_optVal_eq_recourse_optVal [Fintype nm] [Fintype W] [∀ w, Fintype (nw w)]
    (P : StructuredBendersLP nm W nw mLink)
    (hBdd : ∀ (xm : nm → ℝ) (w : W),
      {p : (nw w → ℝ) × (nm → ℝ) | P.SubproblemFeasible w xm p.fst p.snd}.Nonempty →
      BddBelow ((fun p : (nw w → ℝ) × (nm → ℝ) ↦ P.cw w ⬝ᵥ p.fst) ''
        {p | P.SubproblemFeasible w xm p.fst p.snd})) :
    P.optVal =
      sInf ((fun xm ↦ P.cm ⬝ᵥ xm + ∑ w : W, P.subproblemVal w xm) ''
        {xm ∈ P.Xm | ∀ w : W, ∃ xw zw, P.SubproblemFeasible w xm xw zw}) := by
  classical
  let M : Set (nm → ℝ) := {xm ∈ P.Xm | ∀ w : W, ∃ xw zw, P.SubproblemFeasible w xm xw zw}
  let f : (nm → ℝ) → ℝ := fun xm ↦ P.cm ⬝ᵥ xm + ∑ w : W, P.subproblemVal w xm
  let Z : Set ℝ := {z : ℝ | ∃ xm xw, P.IsFeasible xm xw ∧ z = P.obj xm xw}
  rw [optVal_def]
  change sInf Z = sInf (f '' M)
  have hNe : Z.Nonempty ↔ (f '' M).Nonempty := by
    constructor
    · rintro ⟨_, xm, xw, hFeas, rfl⟩
      have hxM : xm ∈ M :=
        ⟨hFeas.left, fun w ↦ ⟨xw w, xm, hFeas.right.left w, hFeas.right.right w, rfl⟩⟩
      exact ⟨f xm, xm, hxM, rfl⟩
    · rintro ⟨_, xm, ⟨hxm, hsub⟩, rfl⟩
      choose xw zw hsub_eq using hsub
      refine ⟨P.obj xm xw, xm, xw, ⟨hxm, fun w ↦ (hsub_eq w).left, fun w i ↦ ?_⟩, rfl⟩
      rcases hsub_eq w with ⟨_, hlink, hzw⟩
      simpa [hzw] using hlink i
  have hLb : lowerBounds Z = lowerBounds (f '' M) := by
    ext L
    simp only [mem_lowerBounds]
    constructor
    · rintro hL _ ⟨xm, ⟨hxm, hsub⟩, rfl⟩
      have hSubNe : ∀ w,
          {p : (nw w → ℝ) × (nm → ℝ) | P.SubproblemFeasible w xm p.fst p.snd}.Nonempty := by
        intro w
        rcases hsub w with ⟨xw, zw, hp⟩
        exact ⟨(xw, zw), hp⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let δ : ℝ := ε / ((Fintype.card W : ℝ) + 1)
      have hδ : 0 < δ := div_pos hε (by positivity)
      have hPick : ∀ w : W, ∃ xw : nw w → ℝ,
          (∃ zw, P.SubproblemFeasible w xm xw zw) ∧
            P.cw w ⬝ᵥ xw < P.subproblemVal w xm + δ := by
        intro w
        obtain ⟨_, ⟨⟨xw, zw⟩, hp, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
          ((hSubNe w).image (fun p : (nw w → ℝ) × (nm → ℝ) ↦ P.cw w ⬝ᵥ p.fst))
          (lt_add_of_pos_right _ hδ)
        rw [← P.subproblemVal_def w xm] at hlt
        exact ⟨xw, ⟨zw, hp⟩, hlt⟩
      choose xw hxw_feas hxw_lt using hPick
      have hFeas : P.IsFeasible xm xw := by
        refine ⟨hxm, fun w ↦ (exists_subproblemFeasible_zw_iff.mp (hxw_feas w)).left,
          fun w i ↦ ?_⟩
        exact (exists_subproblemFeasible_zw_iff.mp (hxw_feas w)).right i
      have hL_le : L ≤ P.obj xm xw := hL (P.obj xm xw) ⟨xm, xw, hFeas, rfl⟩
      have hSum_lt : ∑ w : W, P.cw w ⬝ᵥ xw w ≤
          ∑ w : W, (P.subproblemVal w xm + δ) :=
        Finset.sum_le_sum fun w _ ↦ (hxw_lt w).le
      have hCard_mul : (Fintype.card W : ℝ) * δ ≤ ε := by
        dsimp [δ]
        have hpos : (0 : ℝ) < (Fintype.card W : ℝ) + 1 := by positivity
        rw [mul_div_assoc', div_le_iff₀ hpos]
        nlinarith
      have hObj_le : P.obj xm xw ≤ f xm + ε := by
        rw [obj_apply]
        dsimp [f]
        calc P.cm ⬝ᵥ xm + ∑ w : W, P.cw w ⬝ᵥ xw w
            ≤ P.cm ⬝ᵥ xm + ∑ w : W, (P.subproblemVal w xm + δ) := add_le_add_right hSum_lt _
          _ = P.cm ⬝ᵥ xm + ((∑ w : W, P.subproblemVal w xm) +
                (Fintype.card W : ℝ) * δ) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ f xm + ε := by dsimp [f]; linarith
      linarith
    · rintro hL _ ⟨xm, xw, hFeas, rfl⟩
      have hxM : xm ∈ M :=
        ⟨hFeas.left, fun w ↦ ⟨xw w, xm, hFeas.right.left w, hFeas.right.right w, rfl⟩⟩
      have hSubNe : ∀ w,
          {p : (nw w → ℝ) × (nm → ℝ) | P.SubproblemFeasible w xm p.fst p.snd}.Nonempty :=
        fun w ↦ ⟨(xw w, xm), hFeas.right.left w, hFeas.right.right w, rfl⟩
      have hf_le : f xm ≤ P.obj xm xw := by
        dsimp [f]
        refine add_le_add_right (Finset.sum_le_sum fun w _ ↦ ?_) _
        exact P.subproblemVal_le (hBdd xm w (hSubNe w))
          (hFeas.right.left w) (hFeas.right.right w)
      exact le_trans (hL (f xm) ⟨xm, hxM, rfl⟩) hf_le
  exact sInf_eq_of_nonempty_iff_of_lowerBounds_eq hNe hLb

end StructuredBendersLP

example : Nonempty (StructuredBendersLP (Fin 1) (Fin 1) (fun _ ↦ Fin 1) (fun _ ↦ Fin 1)) :=
  ⟨⟨0, Set.univ, fun _ ↦ 0, fun _ ↦ Set.univ, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩⟩

end StructuredBenders

/-! ### 4. Polyhedral Subproblems, Dual Multipliers, and Classical Benders Cuts -/

section PolyhedralSubproblemSection

/-- Polyhedral copy-variable Benders subproblem (Eq. (4) with `𝒳_w = {x_w | A_w x_w ≤ b_w}`):
`min { c_wᵀ x_w | A_w x_w ≤ b_w, D_w x_w + C_w z_w ≤ q_w, z_w = \bar{x}_m }`. -/
structure PolyhedralSubproblem (nm nw mAw mLink : Type*) where
  /-- Subproblem objective vector `c_w`. -/
  cw : nw → ℝ
  /-- Subproblem local inequality matrix `A_w`. -/
  Aw : Matrix mAw nw ℝ
  /-- Subproblem local right-hand side `b_w`. -/
  bw : mAw → ℝ
  /-- Master linking matrix `C_w`. -/
  Cw : Matrix mLink nm ℝ
  /-- Subproblem linking matrix `D_w`. -/
  Dw : Matrix mLink nw ℝ
  /-- Linking right-hand side `q_w`. -/
  qw : mLink → ℝ

namespace PolyhedralSubproblem

variable {nm nw mAw mLink : Type*}

/-- Primal feasibility of `(xw, zw)` at fixed master vector `xmBar`. -/
@[expose] def IsPrimalFeasible [Fintype nm] [Fintype nw]
    (S : PolyhedralSubproblem nm nw mAw mLink) (xmBar : nm → ℝ)
    (xw : nw → ℝ) (zw : nm → ℝ) : Prop :=
  (∀ r, (S.Aw *ᵥ xw) r ≤ S.bw r) ∧
    (∀ i, (S.Dw *ᵥ xw + S.Cw *ᵥ zw) i ≤ S.qw i) ∧ zw = xmBar

lemma isPrimalFeasible_def [Fintype nm] [Fintype nw]
    (S : PolyhedralSubproblem nm nw mAw mLink) (xmBar : nm → ℝ)
    (xw : nw → ℝ) (zw : nm → ℝ) :
    S.IsPrimalFeasible xmBar xw zw =
      ((∀ r, (S.Aw *ᵥ xw) r ≤ S.bw r) ∧
        (∀ i, (S.Dw *ᵥ xw + S.Cw *ᵥ zw) i ≤ S.qw i) ∧ zw = xmBar) := rfl

@[simp, grind =]
theorem isPrimalFeasible_iff [Fintype nm] [Fintype nw]
    {S : PolyhedralSubproblem nm nw mAw mLink} {xmBar : nm → ℝ}
    {xw : nw → ℝ} {zw : nm → ℝ} :
    S.IsPrimalFeasible xmBar xw zw ↔
      (∀ r, (S.Aw *ᵥ xw) r ≤ S.bw r) ∧
        (∀ i, (S.Dw *ᵥ xw + S.Cw *ᵥ zw) i ≤ S.qw i) ∧ zw = xmBar := Iff.rfl

/-- Subproblem optimal value function `\overline{φ}_w(x_m)`. -/
@[expose] noncomputable def valueFun [Fintype nm] [Fintype nw]
    (S : PolyhedralSubproblem nm nw mAw mLink) (xm : nm → ℝ) : ℝ :=
  sInf ((fun p : (nw → ℝ) × (nm → ℝ) ↦ S.cw ⬝ᵥ p.fst) ''
    {p | S.IsPrimalFeasible xm p.fst p.snd})

lemma valueFun_def [Fintype nm] [Fintype nw]
    (S : PolyhedralSubproblem nm nw mAw mLink) (xm : nm → ℝ) :
    S.valueFun xm = sInf ((fun p : (nw → ℝ) × (nm → ℝ) ↦ S.cw ⬝ᵥ p.fst) ''
      {p | S.IsPrimalFeasible xm p.fst p.snd}) := rfl

/-- Dual feasibility for `PolyhedralSubproblem`: multipliers `muA ≥ 0`, `muC ≥ 0`, and linking
sensitivity vector `lam` (corresponding to `z_w = \bar{x}_m` in the Benders cut
`φ̄_w + lamᵀ (x_m - \bar{x}_m)`) satisfying `A_wᵀ *ᵥ muA + D_wᵀ *ᵥ muC + c_w = 0` and
`C_wᵀ *ᵥ muC = lam`. -/
@[expose] def IsDualFeasible [Fintype mAw] [Fintype mLink]
    (S : PolyhedralSubproblem nm nw mAw mLink)
    (muA : mAw → ℝ) (muC : mLink → ℝ) (lam : nm → ℝ) : Prop :=
  (∀ r, 0 ≤ muA r) ∧ (∀ i, 0 ≤ muC i) ∧
    S.Awᵀ *ᵥ muA + S.Dwᵀ *ᵥ muC + S.cw = 0 ∧ S.Cwᵀ *ᵥ muC = lam

lemma isDualFeasible_def [Fintype mAw] [Fintype mLink]
    (S : PolyhedralSubproblem nm nw mAw mLink)
    (muA : mAw → ℝ) (muC : mLink → ℝ) (lam : nm → ℝ) :
    S.IsDualFeasible muA muC lam =
      ((∀ r, 0 ≤ muA r) ∧ (∀ i, 0 ≤ muC i) ∧
        S.Awᵀ *ᵥ muA + S.Dwᵀ *ᵥ muC + S.cw = 0 ∧ S.Cwᵀ *ᵥ muC = lam) := rfl

@[simp, grind =]
theorem isDualFeasible_iff [Fintype mAw] [Fintype mLink]
    {S : PolyhedralSubproblem nm nw mAw mLink}
    {muA : mAw → ℝ} {muC : mLink → ℝ} {lam : nm → ℝ} :
    S.IsDualFeasible muA muC lam ↔
      (∀ r, 0 ≤ muA r) ∧ (∀ i, 0 ≤ muC i) ∧
        S.Awᵀ *ᵥ muA + S.Dwᵀ *ᵥ muC + S.cw = 0 ∧ S.Cwᵀ *ᵥ muC = lam := Iff.rfl

private theorem dotProduct_transpose_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (u : α → ℝ) (v : β → ℝ) :
    (Mᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]

/-- Dual objective value `-(muA ⬝ᵥ b_w + muC ⬝ᵥ q_w - lam ⬝ᵥ x_m)` evaluated at `x_m`. -/
@[expose] def dualObj [Fintype nm] [Fintype mAw] [Fintype mLink]
    (S : PolyhedralSubproblem nm nw mAw mLink)
    (muA : mAw → ℝ) (muC : mLink → ℝ) (lam : nm → ℝ) (xm : nm → ℝ) : ℝ :=
  -(muA ⬝ᵥ S.bw + muC ⬝ᵥ S.qw - lam ⬝ᵥ xm)

lemma dualObj_def [Fintype nm] [Fintype mAw] [Fintype mLink]
    (S : PolyhedralSubproblem nm nw mAw mLink)
    (muA : mAw → ℝ) (muC : mLink → ℝ) (lam : nm → ℝ) (xm : nm → ℝ) :
    S.dualObj muA muC lam xm = -(muA ⬝ᵥ S.bw + muC ⬝ᵥ S.qw - lam ⬝ᵥ xm) := rfl

@[simp, grind =]
theorem dualObj_apply [Fintype nm] [Fintype mAw] [Fintype mLink]
    (S : PolyhedralSubproblem nm nw mAw mLink)
    (muA : mAw → ℝ) (muC : mLink → ℝ) (lam : nm → ℝ) (xm : nm → ℝ) :
    S.dualObj muA muC lam xm = -(muA ⬝ᵥ S.bw + muC ⬝ᵥ S.qw - lam ⬝ᵥ xm) := rfl

/-- Weak LP duality for `PolyhedralSubproblem`: for any primal feasible `(xw, zw)` at `xm` and any
dual feasible `(muA, muC, lam)`, `S.dualObj muA muC lam xm ≤ S.cw ⬝ᵥ xw`. -/
theorem weak_duality [Fintype nm] [Fintype nw] [Fintype mAw] [Fintype mLink]
    {S : PolyhedralSubproblem nm nw mAw mLink} {xm : nm → ℝ} {xw : nw → ℝ} {zw : nm → ℝ}
    {muA : mAw → ℝ} {muC : mLink → ℝ} {lam : nm → ℝ}
    (hp : S.IsPrimalFeasible xm xw zw) (hd : S.IsDualFeasible muA muC lam) :
    S.dualObj muA muC lam xm ≤ S.cw ⬝ᵥ xw := by
  rcases hp with ⟨hAw, hDw, rfl⟩
  rcases hd with ⟨hmuA, hmuC, hstat, hlam⟩
  have h1 : muA ⬝ᵥ (S.Aw *ᵥ xw) ≤ muA ⬝ᵥ S.bw :=
    Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hAw r) (hmuA r)
  have h2 : muC ⬝ᵥ (S.Dw *ᵥ xw + S.Cw *ᵥ zw) ≤ muC ⬝ᵥ S.qw :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hDw i) (hmuC i)
  have hstat_dot : (S.Awᵀ *ᵥ muA + S.Dwᵀ *ᵥ muC + S.cw) ⬝ᵥ xw = 0 := by
    rw [hstat, zero_dotProduct]
  have hlam_dot : (S.Cwᵀ *ᵥ muC) ⬝ᵥ zw = lam ⬝ᵥ zw := by rw [hlam]
  rw [add_dotProduct, add_dotProduct, dotProduct_transpose_mulVec,
    dotProduct_transpose_mulVec] at hstat_dot
  rw [dotProduct_transpose_mulVec] at hlam_dot
  rw [dotProduct_add] at h2
  rw [dualObj_apply]
  linarith

/-- Bridge to `LinearProgramming.IsUnrestrictedIneqDualFeasible`
(`PaperLib.Optimization.LinearProgramming.UnrestrictedDual`) via stacked constraint matrix
`fromRows (fromCols (-Aw) 0) (fromRows (fromCols (-Dw) (-Cw)) (fromCols 0 1))` and equality
splitting `muEq = lam⁺ - lam⁻`. -/
theorem isDualFeasible_iff_unrestrictedIneqDualFeasible [Fintype nm]
    [Fintype mAw] [Fintype mLink] [DecidableEq nm]
    (S : PolyhedralSubproblem nm nw mAw mLink)
    (muA : mAw → ℝ) (muC : mLink → ℝ) (lam : nm → ℝ) :
    S.IsDualFeasible muA muC lam ↔
      ∃ lamPos lamNeg : nm → ℝ,
        (∀ j, lam j = lamPos j - lamNeg j) ∧
        LinearProgramming.IsUnrestrictedIneqDualFeasible
          (Matrix.fromRows (Matrix.fromCols (-S.Aw) (0 : Matrix mAw nm ℝ))
            (Matrix.fromRows (Matrix.fromCols (-S.Dw) (-S.Cw))
              (Matrix.fromRows (Matrix.fromCols (0 : Matrix nm nw ℝ) (1 : Matrix nm nm ℝ))
                (Matrix.fromCols (0 : Matrix nm nw ℝ) (-1 : Matrix nm nm ℝ)))))
          (Sum.elim S.cw (0 : nm → ℝ))
          (Sum.elim muA (Sum.elim muC (Sum.elim lamPos lamNeg))) := by
  classical
  constructor
  · rintro ⟨hmuA, hmuC, hstat, hlam⟩
    refine ⟨fun j ↦ max (lam j) 0, fun j ↦ max (-lam j) 0, fun j ↦ ?_, ?_⟩
    · rcases le_total (lam j) 0 with hj | hj <;> simp [hj]
    · rw [LinearProgramming.isUnrestrictedIneqDualFeasible_fromRows_iff]
      refine ⟨?_, hmuA, ?_⟩
      · rw [LinearProgramming.fromRows_transpose_mulVec,
          LinearProgramming.fromRows_transpose_mulVec]
        ext (j | j)
        · have h := congrFun hstat j
          simp only [Matrix.transpose_fromCols, Matrix.fromRows_mulVec, Matrix.transpose_neg,
            Matrix.transpose_zero, Matrix.neg_mulVec, Matrix.zero_mulVec, Pi.add_apply,
            Pi.neg_apply, Pi.zero_apply, Sum.elim_inl] at h ⊢
          linarith
        · have h := congrFun hlam j
          have hpos_neg : max (lam j) 0 - max (-lam j) 0 = lam j := by
            rcases le_total (lam j) 0 with hj | hj <;> simp [hj]
          simp only [Matrix.transpose_fromCols, Matrix.fromRows_mulVec, Matrix.transpose_neg,
            Matrix.transpose_zero, Matrix.transpose_one, Matrix.neg_mulVec, Matrix.zero_mulVec,
            Matrix.one_mulVec, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Sum.elim_inr] at h ⊢
          linarith
      · simp only [Sum.forall]
        exact ⟨hmuC, fun j ↦ le_max_right _ _, fun j ↦ le_max_right _ _⟩
  · rintro ⟨lamPos, lamNeg, hdiff, hdu⟩
    rw [LinearProgramming.isUnrestrictedIneqDualFeasible_fromRows_iff] at hdu
    rcases hdu with ⟨hEq, hmuA, hRest⟩
    rw [Sum.forall, Sum.forall] at hRest
    rcases hRest with ⟨hmuC, _, _⟩
    rw [LinearProgramming.fromRows_transpose_mulVec,
      LinearProgramming.fromRows_transpose_mulVec] at hEq
    refine ⟨hmuA, hmuC, ?_, ?_⟩
    · ext j
      have hj := congrFun hEq (.inl j)
      simp only [Matrix.transpose_fromCols, Matrix.fromRows_mulVec, Matrix.transpose_neg,
        Matrix.transpose_zero, Matrix.neg_mulVec, Matrix.zero_mulVec, Pi.add_apply,
        Pi.neg_apply, Pi.zero_apply, Sum.elim_inl] at hj ⊢
      linarith
    · ext j
      have hj := congrFun hEq (.inr j)
      have hd := hdiff j
      simp only [Matrix.transpose_fromCols, Matrix.fromRows_mulVec, Matrix.transpose_neg,
        Matrix.transpose_zero, Matrix.transpose_one, Matrix.neg_mulVec, Matrix.zero_mulVec,
        Matrix.one_mulVec, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Sum.elim_inr] at hj ⊢
      linarith

/-- **Classical Benders cut validity (`Optimization.IsBendersCut`)**: if `(muA, muC, lam)` is
dual feasible for `S` and attains exact dual value `phiBar = S.dualObj muA muC lam xmBar` at
`xmBar`, then `xm ↦ phiBar + lam ⬝ᵥ (xm - xmBar)` globally underestimates `S.valueFun` on the
feasible master domain `P`. -/
theorem isBendersCut_classicalCut [Fintype nm] [Fintype nw] [Fintype mAw] [Fintype mLink]
    {S : PolyhedralSubproblem nm nw mAw mLink} {P : Set (nm → ℝ)}
    {xmBar : nm → ℝ} {phiBar : ℝ} {muA : mAw → ℝ} {muC : mLink → ℝ} {lam : nm → ℝ}
    (hd : S.IsDualFeasible muA muC lam)
    (hExact : phiBar = S.dualObj muA muC lam xmBar)
    (hFeas : ∀ xm ∈ P, ∃ xw zw, S.IsPrimalFeasible xm xw zw) :
    Optimization.IsBendersCut P S.valueFun (fun xm ↦ phiBar + lam ⬝ᵥ (xm - xmBar)) := by
  intro xm hx
  dsimp only
  have hEq : phiBar + lam ⬝ᵥ (xm - xmBar) = S.dualObj muA muC lam xm := by
    rw [hExact, dualObj_apply, dualObj_apply, dotProduct_sub]
    ring
  rw [hEq, valueFun_def]
  rcases hFeas xm hx with ⟨xw₀, zw₀, hp₀⟩
  refine le_csInf ⟨S.cw ⬝ᵥ xw₀, (xw₀, zw₀), hp₀, rfl⟩ ?_
  rintro _ ⟨⟨xw, zw⟩, hp, rfl⟩
  exact S.weak_duality hp hd

end PolyhedralSubproblem

end PolyhedralSubproblemSection

/-! ### 5. Multi-Cut vs. Single-Cut Master and Algorithm 1 Convergence (Eq. (3), Alg. 1) -/

section MasterAndAlgorithm1

variable {X ι : Type*}

/-- Feasibility of `(x, αw)` in the multi-cut Benders master problem (Eq. (3)) with cut
families `cuts w : ι → X → ℝ` for each subproblem `w : W`. -/
@[expose] def MultiCutMasterFeasible {W : Type*} (P : Set X) (cuts : W → ι → X → ℝ)
    (x : X) (α : W → ℝ) : Prop :=
  x ∈ P ∧ ∀ w : W, ∀ ℓ : ι, cuts w ℓ x ≤ α w

lemma multiCutMasterFeasible_def {W : Type*} (P : Set X) (cuts : W → ι → X → ℝ)
    (x : X) (α : W → ℝ) :
    MultiCutMasterFeasible P cuts x α = (x ∈ P ∧ ∀ w : W, ∀ ℓ : ι, cuts w ℓ x ≤ α w) := rfl

@[simp, grind =]
theorem multiCutMasterFeasible_iff {W : Type*} {P : Set X} {cuts : W → ι → X → ℝ}
    {x : X} {α : W → ℝ} :
    MultiCutMasterFeasible P cuts x α ↔ x ∈ P ∧ ∀ w : W, ∀ ℓ : ι, cuts w ℓ x ≤ α w := Iff.rfl

/-- Multi-cut master objective `c x + ∑ w, α w`. -/
@[expose] def multiCutMasterObj {W : Type*} [Fintype W] (c : X → ℝ) (x : X) (α : W → ℝ) : ℝ :=
  c x + ∑ w : W, α w

lemma multiCutMasterObj_def {W : Type*} [Fintype W] (c : X → ℝ) (x : X) (α : W → ℝ) :
    multiCutMasterObj c x α = c x + ∑ w : W, α w := rfl

@[simp, grind =]
theorem multiCutMasterObj_apply {W : Type*} [Fintype W] (c : X → ℝ) (x : X) (α : W → ℝ) :
    multiCutMasterObj c x α = c x + ∑ w : W, α w := rfl

/-- Optimal value (lower bound) of the multi-cut Benders master problem (Eq. (3)). -/
@[expose] noncomputable def multiCutMasterLowerBound {W : Type*} [Fintype W]
    (P : Set X) (c : X → ℝ) (cuts : W → ι → X → ℝ) : ℝ :=
  sInf {z : ℝ | ∃ x α, MultiCutMasterFeasible P cuts x α ∧ z = multiCutMasterObj c x α}

lemma multiCutMasterLowerBound_def {W : Type*} [Fintype W]
    (P : Set X) (c : X → ℝ) (cuts : W → ι → X → ℝ) :
    multiCutMasterLowerBound P c cuts =
      sInf {z : ℝ | ∃ x α, MultiCutMasterFeasible P cuts x α ∧ z = multiCutMasterObj c x α} :=
  rfl

/-- Aggregated single-cut family `ℓ ↦ x ↦ ∑ w, cuts w ℓ x` (Section 2.2, line 219). -/
@[expose] def aggregatedCutFamily {W : Type*} [Fintype W] (cuts : W → ι → X → ℝ) : ι → X → ℝ :=
  fun ℓ x ↦ ∑ w : W, cuts w ℓ x

lemma aggregatedCutFamily_def {W : Type*} [Fintype W] (cuts : W → ι → X → ℝ) :
    aggregatedCutFamily cuts = fun ℓ x ↦ ∑ w : W, cuts w ℓ x := rfl

@[simp, grind =]
theorem aggregatedCutFamily_apply {W : Type*} [Fintype W] (cuts : W → ι → X → ℝ)
    (ℓ : ι) (x : X) :
    aggregatedCutFamily cuts ℓ x = ∑ w : W, cuts w ℓ x := rfl

/-- Aggregating valid per-subproblem cuts yields a valid Benders cut family for `x ↦ ∑ w, v w x`.
-/
theorem isBendersCutFamily_aggregatedCutFamily {W : Type*} [Fintype W]
    {P : Set X} {v : W → X → ℝ} {cuts : W → ι → X → ℝ}
    (hCuts : ∀ w, Optimization.IsBendersCutFamily P (v w) (cuts w)) :
    Optimization.IsBendersCutFamily P (fun x ↦ ∑ w : W, v w x) (aggregatedCutFamily cuts) := by
  intro ℓ x hx
  rw [aggregatedCutFamily_apply]
  exact Finset.sum_le_sum fun w _ ↦ hCuts w ℓ x hx

/-- Every multi-cut feasible tuple `(x, α)` induces a single-cut feasible pair `(x, ∑ w, α w)`
with the exact same master objective. -/
theorem MultiCutMasterFeasible.to_bendersMasterFeasible {W : Type*} [Fintype W]
    {P : Set X} {cuts : W → ι → X → ℝ} {x : X} {α : W → ℝ}
    (h : MultiCutMasterFeasible P cuts x α) :
    Optimization.BendersMasterFeasible P (aggregatedCutFamily cuts) x (∑ w : W, α w) := by
  refine ⟨h.left, fun ℓ ↦ ?_⟩
  rw [aggregatedCutFamily_apply]
  exact Finset.sum_le_sum fun w _ ↦ h.right w ℓ

/-- **Multi-cut vs. single-cut lower-bound dominance**: the multi-cut master relaxation produces
a lower bound at least as tight as the aggregated single-cut master relaxation, while remaining a
valid lower bound on the true objective. -/
theorem singleCutMasterLowerBound_le_multiCutMasterLowerBound {W : Type*} [Fintype W]
    {P : Set X} {c : X → ℝ} {cuts : W → ι → X → ℝ}
    (hNe : ∃ x α, MultiCutMasterFeasible P cuts x α)
    (hBdd : BddBelow {z : ℝ |
      ∃ x α, Optimization.BendersMasterFeasible P (aggregatedCutFamily cuts) x α ∧
        z = Optimization.bendersMasterObj c x α}) :
    Optimization.bendersMasterLowerBound P c (aggregatedCutFamily cuts) ≤
      multiCutMasterLowerBound P c cuts := by
  rw [Optimization.bendersMasterLowerBound_apply, multiCutMasterLowerBound_def]
  refine csInf_le_csInf hBdd ?_ ?_
  · rcases hNe with ⟨x, α, h⟩
    exact ⟨multiCutMasterObj c x α, x, α, h, rfl⟩
  · rintro z ⟨x, α, h, rfl⟩
    exact ⟨x, ∑ w : W, α w, h.to_bendersMasterFeasible, rfl⟩

theorem multiCutMasterLowerBound_le_sInf_true_obj {W : Type*} [Fintype W]
    {P : Set X} {c : X → ℝ} {v : W → X → ℝ} {cuts : W → ι → X → ℝ}
    (hCuts : ∀ w, Optimization.IsBendersCutFamily P (v w) (cuts w))
    (hNe : P.Nonempty)
    (hBdd : BddBelow {z : ℝ | ∃ x α, MultiCutMasterFeasible P cuts x α ∧
      z = multiCutMasterObj c x α}) :
    multiCutMasterLowerBound P c cuts ≤
      sInf ((fun x ↦ c x + ∑ w : W, v w x) '' P) := by
  rw [multiCutMasterLowerBound_def]
  refine le_csInf (hNe.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact csInf_le hBdd ⟨x, fun w ↦ v w x, ⟨hx, fun w ℓ ↦ hCuts w ℓ x hx⟩, rfl⟩

/-- Abstract single-cut iterate for Classical Benders Decomposition (Algorithm 1,
`main.tex:221-241`): tracks the finite index `nCuts` of accumulated cuts, the cut functions `cuts`,
and the current incumbent upper bound `ub`. -/
structure BendersIterate (X : Type*) where
  /-- Number of accumulated cuts. -/
  nCuts : ℕ
  /-- Accumulated Benders optimality cuts. -/
  cuts : Fin nCuts → X → ℝ
  /-- Current incumbent upper bound `UB`. -/
  ub : ℝ

namespace BendersIterate

/-- Lower bound `LB` associated with a `BendersIterate`. -/
@[expose] noncomputable def lowerBound (s : BendersIterate X) (P : Set X) (c : X → ℝ) : ℝ :=
  Optimization.bendersMasterLowerBound P c s.cuts

lemma lowerBound_def (s : BendersIterate X) (P : Set X) (c : X → ℝ) :
    s.lowerBound P c = Optimization.bendersMasterLowerBound P c s.cuts := rfl

@[simp, grind =]
theorem lowerBound_apply (s : BendersIterate X) (P : Set X) (c : X → ℝ) :
    s.lowerBound P c = Optimization.bendersMasterLowerBound P c s.cuts := rfl

/-- One iteration of single-cut Algorithm 1 (`main.tex:221-241`): appends a newly generated cut
`newCut` and updates the upper bound using `Optimization.bendersUpperBoundUpdate`. -/
@[expose] def step (s : BendersIterate X) (newCut : X → ℝ) (candObj : ℝ) : BendersIterate X where
  nCuts := s.nCuts + 1
  cuts := Fin.snoc s.cuts newCut
  ub := Optimization.bendersUpperBoundUpdate s.ub candObj

@[simp]
theorem step_ub (s : BendersIterate X) (newCut : X → ℝ) (candObj : ℝ) :
    (s.step newCut candObj).ub = Optimization.bendersUpperBoundUpdate s.ub candObj := rfl

/-- Adding a cut in Algorithm 1 cannot decrease the master lower bound `LB`. -/
theorem lowerBound_mono_step (s : BendersIterate X) (P : Set X) (c : X → ℝ)
    (newCut : X → ℝ) (candObj : ℝ)
    (hNe : (Optimization.bendersMasterFeasibleSet P (s.step newCut candObj).cuts).Nonempty)
    (hBdd : BddBelow {z | ∃ x α,
      Optimization.BendersMasterFeasible P s.cuts x α ∧ z = c x + α}) :
    s.lowerBound P c ≤ (s.step newCut candObj).lowerBound P c := by
  rw [lowerBound_apply, lowerBound_apply]
  refine Optimization.bendersMasterLowerBound_mono_cuts Fin.castSucc ?_ hNe hBdd
  intro k
  simp [step, Fin.snoc_castSucc]

/-- Updating the incumbent upper bound `UB` in Algorithm 1 cannot increase `UB`. -/
theorem ub_antitone_step (s : BendersIterate X) (newCut : X → ℝ) (candObj : ℝ) :
    (s.step newCut candObj).ub ≤ s.ub := by
  rw [s.step_ub, Optimization.bendersUpperBoundUpdate_apply]
  exact min_le_left s.ub candObj

/-- Validity of the Algorithm 1 bracket `LB ≤ z* ≤ UB` when `s.cuts` is a valid cut family and
`z* ≤ s.ub`. -/
theorem bounds_bracket {P : Set X} {c v : X → ℝ} (s : BendersIterate X)
    (hCuts : Optimization.IsBendersCutFamily P v s.cuts) (hNe : P.Nonempty)
    (hBdd : BddBelow {z | ∃ x α,
      Optimization.BendersMasterFeasible P s.cuts x α ∧ z = c x + α})
    (hUb : sInf ((fun x ↦ c x + v x) '' P) ≤ s.ub) :
    s.lowerBound P c ≤ sInf ((fun x ↦ c x + v x) '' P) ∧
      sInf ((fun x ↦ c x + v x) '' P) ≤ s.ub :=
  ⟨Optimization.bendersMasterLowerBound_le_sInf_true_obj hCuts hNe hBdd, hUb⟩

/-- When Algorithm 1 reaches `s.ub - s.lowerBound P c ≤ ε` (or relative gap `≤ ε`), the
incumbent upper bound certifies `ε`-optimality of the true optimal value `z*`. -/
theorem eps_optimal_of_gap_le {P : Set X} {c v : X → ℝ} {ε : ℝ} (s : BendersIterate X)
    (hCuts : Optimization.IsBendersCutFamily P v s.cuts) (hNe : P.Nonempty)
    (hBdd : BddBelow {z | ∃ x α,
      Optimization.BendersMasterFeasible P s.cuts x α ∧ z = c x + α})
    (hUb : sInf ((fun x ↦ c x + v x) '' P) ≤ s.ub)
    (hGap : s.ub - s.lowerBound P c ≤ ε) :
    s.ub - sInf ((fun x ↦ c x + v x) '' P) ≤ ε := by
  have hLb := (s.bounds_bracket hCuts hNe hBdd hUb).left
  linarith

/-- Relative-gap `ε`-optimality termination via
`Optimization.eps_optimal_of_relativeOptimalityGap_le`. -/
theorem rel_eps_optimal {P : Set X} {c v : X → ℝ} {ε : ℝ} (s : BendersIterate X)
    (hCuts : Optimization.IsBendersCutFamily P v s.cuts) (hNe : P.Nonempty)
    (hBdd : BddBelow {z | ∃ x α,
      Optimization.BendersMasterFeasible P s.cuts x α ∧ z = c x + α})
    (hUb : sInf ((fun x ↦ c x + v x) '' P) ≤ s.ub)
    (hPos : 0 < s.ub)
    (hGap : Optimization.relativeOptimalityGap s.ub (s.lowerBound P c) ≤ ε) :
    (1 - ε) * s.ub ≤ sInf ((fun x ↦ c x + v x) '' P) ∧
      s.ub - sInf ((fun x ↦ c x + v x) '' P) ≤ ε * s.ub ∧
      0 ≤ s.ub - sInf ((fun x ↦ c x + v x) '' P) :=
  Optimization.eps_optimal_of_relativeOptimalityGap_le hPos
    (s.bounds_bracket hCuts hNe hBdd hUb).left hUb hGap

end BendersIterate

/-- Abstract batch multi-cut iterate for Classical Benders Decomposition (Algorithm 1,
`main.tex:221-241`): tracks the outer iteration count `nIters`, the per-subproblem cut families
`cuts w : Fin nIters → X → ℝ` (`|W|` cuts added per iteration), and the incumbent upper bound
`ub`. -/
structure MultiCutBendersIterate (X W : Type*) where
  /-- Number of completed outer Benders iterations. -/
  nIters : ℕ
  /-- Per-subproblem accumulated Benders optimality cuts. -/
  cuts : W → Fin nIters → X → ℝ
  /-- Current incumbent upper bound `UB`. -/
  ub : ℝ

namespace MultiCutBendersIterate

/-- Multi-cut master lower bound `LB` associated with a `MultiCutBendersIterate` (Eq. (3),
`main.tex:201-207`). -/
@[expose] noncomputable def lowerBound {W : Type*} [Fintype W] (s : MultiCutBendersIterate X W)
    (P : Set X) (c : X → ℝ) : ℝ :=
  multiCutMasterLowerBound P c s.cuts

lemma lowerBound_def {W : Type*} [Fintype W] (s : MultiCutBendersIterate X W)
    (P : Set X) (c : X → ℝ) :
    s.lowerBound P c = multiCutMasterLowerBound P c s.cuts := rfl

@[simp, grind =]
theorem lowerBound_apply {W : Type*} [Fintype W] (s : MultiCutBendersIterate X W)
    (P : Set X) (c : X → ℝ) :
    s.lowerBound P c = multiCutMasterLowerBound P c s.cuts := rfl

/-- One batch multi-cut iteration of Algorithm 1 (`main.tex:227-238`): for every subproblem
`w : W`, appends `newCuts w` to `s.cuts w`, and updates `UB` via
`Optimization.bendersUpperBoundUpdate`. -/
@[expose]
def step {W : Type*} (s : MultiCutBendersIterate X W) (newCuts : W → X → ℝ) (candObj : ℝ) :
    MultiCutBendersIterate X W where
  nIters := s.nIters + 1
  cuts := fun w ↦ Fin.snoc (s.cuts w) (newCuts w)
  ub := Optimization.bendersUpperBoundUpdate s.ub candObj

@[simp]
theorem step_ub {W : Type*} (s : MultiCutBendersIterate X W) (newCuts : W → X → ℝ)
    (candObj : ℝ) :
    (s.step newCuts candObj).ub = Optimization.bendersUpperBoundUpdate s.ub candObj := rfl

@[simp]
theorem step_nIters {W : Type*} (s : MultiCutBendersIterate X W) (newCuts : W → X → ℝ)
    (candObj : ℝ) :
    (s.step newCuts candObj).nIters = s.nIters + 1 := rfl

@[simp]
theorem step_cuts {W : Type*} (s : MultiCutBendersIterate X W) (newCuts : W → X → ℝ)
    (candObj : ℝ) (w : W) :
    (s.step newCuts candObj).cuts w = Fin.snoc (s.cuts w) (newCuts w) := rfl

/-- Adding a batch of `|W|` cuts in Algorithm 1 cannot decrease the multi-cut master lower bound
`LB`. -/
theorem lowerBound_mono_step {W : Type*} [Fintype W] (s : MultiCutBendersIterate X W)
    (P : Set X) (c : X → ℝ) (newCuts : W → X → ℝ) (candObj : ℝ)
    (hNe : ∃ x α, MultiCutMasterFeasible P (s.step newCuts candObj).cuts x α)
    (hBdd : BddBelow {z : ℝ | ∃ x α, MultiCutMasterFeasible P s.cuts x α ∧
      z = multiCutMasterObj c x α}) :
    s.lowerBound P c ≤ (s.step newCuts candObj).lowerBound P c := by
  rw [lowerBound_apply, lowerBound_apply, multiCutMasterLowerBound_def,
    multiCutMasterLowerBound_def]
  refine csInf_le_csInf hBdd ?_ ?_
  · rcases hNe with ⟨x, α, hx⟩
    exact ⟨multiCutMasterObj c x α, x, α, hx, rfl⟩
  · rintro z ⟨x, α, hx, rfl⟩
    refine ⟨x, α, ⟨hx.left, fun w ℓ ↦ ?_⟩, rfl⟩
    have hCut := hx.right w (Fin.castSucc ℓ)
    simpa [step, Fin.snoc_castSucc] using hCut

/-- Updating the incumbent upper bound `UB` in multi-cut Algorithm 1 cannot increase `UB`. -/
theorem ub_antitone_step {W : Type*} (s : MultiCutBendersIterate X W) (newCuts : W → X → ℝ)
    (candObj : ℝ) :
    (s.step newCuts candObj).ub ≤ s.ub := by
  rw [s.step_ub, Optimization.bendersUpperBoundUpdate_apply]
  exact min_le_left s.ub candObj

/-- The multi-cut iterate lower bound dominates the aggregated single-cut master lower bound. -/
theorem aggregatedLowerBound_le_lowerBound {W : Type*} [Fintype W]
    (s : MultiCutBendersIterate X W) (P : Set X) (c : X → ℝ)
    (hNe : ∃ x α, MultiCutMasterFeasible P s.cuts x α)
    (hBdd : BddBelow {z : ℝ |
      ∃ x α, Optimization.BendersMasterFeasible P (aggregatedCutFamily s.cuts) x α ∧
        z = Optimization.bendersMasterObj c x α}) :
    Optimization.bendersMasterLowerBound P c (aggregatedCutFamily s.cuts) ≤
      s.lowerBound P c := by
  rw [s.lowerBound_apply]
  exact singleCutMasterLowerBound_le_multiCutMasterLowerBound hNe hBdd

/-- Validity of the multi-cut Algorithm 1 bracket `LB ≤ z* ≤ UB` when `s.cuts w` is a valid
cut family for each `w` and `z* ≤ s.ub`. -/
theorem bounds_bracket {W : Type*} [Fintype W] {P : Set X} {c : X → ℝ} {v : W → X → ℝ}
    (s : MultiCutBendersIterate X W)
    (hCuts : ∀ w, Optimization.IsBendersCutFamily P (v w) (s.cuts w)) (hNe : P.Nonempty)
    (hBdd : BddBelow {z : ℝ | ∃ x α, MultiCutMasterFeasible P s.cuts x α ∧
      z = multiCutMasterObj c x α})
    (hUb : sInf ((fun x ↦ c x + ∑ w : W, v w x) '' P) ≤ s.ub) :
    s.lowerBound P c ≤ sInf ((fun x ↦ c x + ∑ w : W, v w x) '' P) ∧
      sInf ((fun x ↦ c x + ∑ w : W, v w x) '' P) ≤ s.ub :=
  ⟨multiCutMasterLowerBound_le_sInf_true_obj hCuts hNe hBdd, hUb⟩

/-- When multi-cut Algorithm 1 reaches `s.ub - s.lowerBound P c ≤ ε`, the incumbent upper bound
certifies `ε`-optimality of the true optimal value `z*`. -/
theorem eps_optimal_of_gap_le {W : Type*} [Fintype W] {P : Set X} {c : X → ℝ} {v : W → X → ℝ}
    {ε : ℝ} (s : MultiCutBendersIterate X W)
    (hCuts : ∀ w, Optimization.IsBendersCutFamily P (v w) (s.cuts w)) (hNe : P.Nonempty)
    (hBdd : BddBelow {z : ℝ | ∃ x α, MultiCutMasterFeasible P s.cuts x α ∧
      z = multiCutMasterObj c x α})
    (hUb : sInf ((fun x ↦ c x + ∑ w : W, v w x) '' P) ≤ s.ub)
    (hGap : s.ub - s.lowerBound P c ≤ ε) :
    s.ub - sInf ((fun x ↦ c x + ∑ w : W, v w x) '' P) ≤ ε := by
  have hLb := (s.bounds_bracket hCuts hNe hBdd hUb).left
  linarith

/-- Relative-gap `ε`-optimality termination for multi-cut Algorithm 1 via
`Optimization.eps_optimal_of_relativeOptimalityGap_le`. -/
theorem rel_eps_optimal {W : Type*} [Fintype W] {P : Set X} {c : X → ℝ} {v : W → X → ℝ}
    {ε : ℝ} (s : MultiCutBendersIterate X W)
    (hCuts : ∀ w, Optimization.IsBendersCutFamily P (v w) (s.cuts w)) (hNe : P.Nonempty)
    (hBdd : BddBelow {z : ℝ | ∃ x α, MultiCutMasterFeasible P s.cuts x α ∧
      z = multiCutMasterObj c x α})
    (hUb : sInf ((fun x ↦ c x + ∑ w : W, v w x) '' P) ≤ s.ub)
    (hPos : 0 < s.ub)
    (hGap : Optimization.relativeOptimalityGap s.ub (s.lowerBound P c) ≤ ε) :
    (1 - ε) * s.ub ≤ sInf ((fun x ↦ c x + ∑ w : W, v w x) '' P) ∧
      s.ub - sInf ((fun x ↦ c x + ∑ w : W, v w x) '' P) ≤ ε * s.ub ∧
      0 ≤ s.ub - sInf ((fun x ↦ c x + ∑ w : W, v w x) '' P) :=
  Optimization.eps_optimal_of_relativeOptimalityGap_le hPos
    (s.bounds_bracket hCuts hNe hBdd hUb).left hUb hGap

end MultiCutBendersIterate

end MasterAndAlgorithm1

attribute [nolint defsWithUnderscore]
  OptiGraph.nodeSet OptiGraph.edgeNodes OptiGraph.obj OptiGraph.edgeCon OptiGraph.IsFeasible
  OptiGraph.feasibleSet OptiGraph.DependsOnlyOnEdgeNodes OptiGraph.optVal starNodeVar starAssign
  StructuredBendersLP.cm StructuredBendersLP.Xm StructuredBendersLP.cw StructuredBendersLP.Xw
  StructuredBendersLP.Cw StructuredBendersLP.Dw StructuredBendersLP.qw
  StructuredBendersLP.IsFeasible StructuredBendersLP.obj StructuredBendersLP.optVal
  StructuredBendersLP.toOptiGraph StructuredBendersLP.SubproblemFeasible
  StructuredBendersLP.subproblemVal PolyhedralSubproblem.cw PolyhedralSubproblem.Aw
  PolyhedralSubproblem.bw PolyhedralSubproblem.Cw PolyhedralSubproblem.Dw
  PolyhedralSubproblem.qw PolyhedralSubproblem.IsPrimalFeasible PolyhedralSubproblem.valueFun
  PolyhedralSubproblem.IsDualFeasible PolyhedralSubproblem.dualObj MultiCutMasterFeasible
  multiCutMasterObj multiCutMasterLowerBound aggregatedCutFamily BendersIterate.nCuts
  BendersIterate.cuts BendersIterate.ub BendersIterate.lowerBound BendersIterate.step
  MultiCutBendersIterate.nIters MultiCutBendersIterate.cuts MultiCutBendersIterate.ub
  MultiCutBendersIterate.lowerBound MultiCutBendersIterate.step

end Papers.arxiv_2508_01100
