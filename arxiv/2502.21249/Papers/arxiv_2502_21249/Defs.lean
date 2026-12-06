module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Machado Pacheco, Pedro Marcolin
   Antunes, Eduardo Camponogara, Laio Oriel Seman, Vinícius Ramos Rosa, Bruno Ferreira Vieira,
   Cesar Longhi, "A relax-fix-and-exclude algorithm for an MINLP problem with multilinear
   interpolations", arXiv:2502.21249 (v2), https://arxiv.org/abs/2502.21249, DOI:
   https://doi.org/10.1007/s10898-026-01603-y. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Benders.Basic
public import PaperLib.Optimization.IntegerProgramming.MultilinearEnvelope

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Problem Statement and Extended-Space Formulations (`arXiv:2502.21249v2`, Sections 2–3)

Core mathematical definitions and foundational feasibility/boundedness lemmas for mixed-integer
nonlinear programs with multilinearly interpolated black-box lookup tables:

1. **Baseline MIP, `MINLP` ($\mathcal{P}$), and `MILP` relaxation ($\overline{\mathcal{P}}$)**:
   `MultilinearMINLP`, coordinate map `coordOfWeights`, original and extended-space objectives
   `origObj` and `interpObj`, original feasibility `OrigFeasible`, `MINLP` feasibility
   `MinlpFeasible`, marginal `MILP` feasibility `MilpFeasible`, and extended binary-selector `MILP`
   feasibility `ExtMilpFeasible`, together with their feasible regions and extended-real optimal
   values (`erealOrigBoxOpt`, `erealMinlpOpt`, `erealMilpOpt`, `erealExtMilpOpt`).
2. **Subproblem fixing, exclusion cuts, and algorithm outcomes**: fixed subproblems `fixedMinlpSet`,
   `fixedMilpSet`, and `fixedExtMilpSet`, combinatorial no-good cut expression `noGoodCutExpr`,
   cut-filtered feasible sets `excludedExtMilpSet` and `excludedMilpSet`, `incumbentVal`, and
   tri-state algorithm outcome `RfeOutcome` (`infeasible`, `unbounded`, `optimal`).
3. **Foundational coordinate and boundedness properties**: automatic `[0, 1]` bounds on `ξ` in
   `MilpFeasible` without explicit nonnegativity constraints, `coordOfWeights ∈ grid.box`, and
   uniform lower bounds proving `erealMinlpOpt ≠ ⊥` and `erealMilpOpt ≠ ⊥`.

## Main declarations

- **Problem & objectives**: `Papers.arxiv_2502_21249.MultilinearMINLP`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.HasGridInDomain`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.coordOfWeights`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.origObj`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.interpObj`.
- **Feasibility & optimal values**: `Papers.arxiv_2502_21249.MultilinearMINLP.OrigFeasible`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.MinlpFeasible`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.MilpFeasible`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.ExtMilpFeasible`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.erealOrigBoxOpt`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.erealMinlpOpt`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.erealMilpOpt`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.erealMinlpOpt_ne_bot`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.erealMilpOpt_ne_bot`.
- **Fixing, cuts & outcomes**: `Papers.arxiv_2502_21249.MultilinearMINLP.fixedMinlpSet`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.fixedMilpSet`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.fixedExtMilpSet`,
  `Papers.arxiv_2502_21249.noGoodCutExpr`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.excludedExtMilpSet`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.excludedMilpSet`,
  `Papers.arxiv_2502_21249.MultilinearMINLP.incumbentVal`,
  `Papers.arxiv_2502_21249.RfeOutcome`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.21249v2`):
- Section 2: baseline problem Eq. (1), SOS2 input constraints Eq. (12), product weights Eq. (13),
  multilinear interpolant Eq. (14), and `MINLP` formulation ($\mathcal{P}$).
- Section 3: marginal constraints Eq. (15), `MILP` relaxation ($\overline{\mathcal{P}}$), binary
  SOS2 formulation Eq. (19), fixed subproblem Eq. (20), and exclusion cuts Eq. (24) and Eq. (25).

## Formalization Notes

None in the definitions of this module; see `README.md#formalization-notes`,
`Papers.arxiv_2502_21249.CutParameterization`, and `Papers.arxiv_2502_21249.Algorithm` for the
interior-breakpoint cut parameterization analysis in Algorithm 1.
-/

public section

namespace Papers.arxiv_2502_21249

open Optimization Optimization.MultilinearInterp

/-! ### 1. Baseline MIP, `MINLP`, `MILP`, and extended-selector formulations -/

/-- Mixed-integer nonlinear program with `m` inequality constraints involving multilinearly
interpolated black-box functions over `RectGrid n dims` and `p` binary variables. -/
@[ext]
structure MultilinearMINLP (n : ℕ) (dims : Fin n → ℕ) (m p : ℕ) where
  /-- Non-uniform rectangular breakpoint grid
  $\mathcal{B} = \mathcal{B}_1 \times \dots \times \mathcal{B}_n$. -/
  grid : RectGrid n dims
  /-- Continuous domain constraint set $X \subseteq \mathbb{R}^n$. -/
  X : Set (Fin n → ℝ)
  /-- Black-box objective function $f_0 : \mathbb{R}^n \to \mathbb{R}$ evaluated at grid
  vertices. -/
  objFunc : (Fin n → ℝ) → ℝ
  /-- Linear objective cost vector $\bm{c} = \bm{a}_0 \in \mathbb{R}^p$ on binary variables. -/
  objBin : Fin p → ℝ
  /-- Black-box constraint functions $f_i : \mathbb{R}^n \to \mathbb{R}$ ($i = 1, \dots, m$). -/
  constrFunc : Fin m → (Fin n → ℝ) → ℝ
  /-- Linear constraint coefficients $\bm{a}_i \in \mathbb{R}^p$ on binary variables. -/
  constrBin : Fin m → Fin p → ℝ
  /-- Constraint right-hand sides $b_i \in \mathbb{R}$ ($i = 1, \dots, m$). -/
  rhs : Fin m → ℝ

/-- Algebraic no-good / exclusion cut expression
$\sum_j \sum_k (1 - \zeta^j_{0,k})\zeta^j_k + \sum_l (y_{0,l}(1 - y_l) + (1 - y_{0,l})y_l)$. -/
def noGoodCutExpr {n p : ℕ} {dims : Fin n → ℕ}
    (ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y₀ : Fin p → ℝ)
    (ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y : Fin p → ℝ) : ℝ :=
  (∑ j : Fin n, ∑ i : Fin (dims j + 1), (1 - ζ₀ j i) * ζ j i) +
    ∑ l : Fin p, (y₀ l * (1 - y l) + (1 - y₀ l) * y l)

/-- Definitional equality for `noGoodCutExpr`. -/
lemma noGoodCutExpr_def {n p : ℕ} {dims : Fin n → ℕ}
    (ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y₀ : Fin p → ℝ)
    (ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y : Fin p → ℝ) :
    noGoodCutExpr ζ₀ y₀ ζ y =
      (∑ j : Fin n, ∑ i : Fin (dims j + 1), (1 - ζ₀ j i) * ζ j i) +
        ∑ l : Fin p, (y₀ l * (1 - y l) + (1 - y₀ l) * y l) :=
  by rfl

@[simp, grind =]
lemma noGoodCutExpr_apply {n p : ℕ} {dims : Fin n → ℕ}
    (ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y₀ : Fin p → ℝ)
    (ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y : Fin p → ℝ) :
    noGoodCutExpr ζ₀ y₀ ζ y =
      (∑ j : Fin n, ∑ i : Fin (dims j + 1), (1 - ζ₀ j i) * ζ j i) +
        ∑ l : Fin p, (y₀ l * (1 - y l) + (1 - y₀ l) * y l) :=
  by rfl

/-- Tri-state return type for the Relax-Fix-and-Exclude algorithm: `infeasible` ($+\infty$),
`unbounded` ($-\infty$), or `optimal ξ y` returning an extended-space solution
$(\bm{\xi}, \bm{y})$. -/
inductive RfeOutcome (n : ℕ) (dims : Fin n → ℕ) (p : ℕ)
  | /-- Problem certified infeasible ($+\infty$). -/
    infeasible : RfeOutcome n dims p
  | /-- Problem certified unbounded below ($-\infty$). -/
    unbounded : RfeOutcome n dims p
  | /-- Candidate / optimal solution $(\bm{\xi}^\star, \bm{y}^\star)$. -/
    optimal (ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y : Fin p → ℝ) : RfeOutcome n dims p

namespace MultilinearMINLP

section ProgramDefs

variable {n m p : ℕ} {dims : Fin n → ℕ} (P : MultilinearMINLP n dims m p)

/-- Standing domain inclusion condition $\mathcal{B} \subseteq X$ asserting that all grid vertices
belong to the continuous domain $X$. -/
def HasGridInDomain : Prop :=
  P.grid.gridPoints ⊆ P.X

/-- Definitional equality for `HasGridInDomain`. -/
lemma hasGridInDomain_def :
    P.HasGridInDomain = (P.grid.gridPoints ⊆ P.X) :=
  by rfl

@[simp, grind =]
lemma hasGridInDomain_iff :
    P.HasGridInDomain ↔ P.grid.gridPoints ⊆ P.X :=
  by rfl

/-- Continuous coordinates $x_j = \sum_{k \in \mathcal{I}_j} \xi^j_k \hat{x}^k_j$ induced by
per-axis weights $\bm{\xi}$. -/
def coordOfWeights (ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (j : Fin n) : ℝ :=
  ∑ i : Fin (dims j + 1), ξ j i * (P.grid.axis j).point i

/-- Definitional equality for `coordOfWeights`. -/
lemma coordOfWeights_def (ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (j : Fin n) :
    P.coordOfWeights ξ j = ∑ i : Fin (dims j + 1), ξ j i * (P.grid.axis j).point i :=
  by rfl

@[simp, grind =]
lemma coordOfWeights_apply (ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (j : Fin n) :
    P.coordOfWeights ξ j = ∑ i : Fin (dims j + 1), ξ j i * (P.grid.axis j).point i :=
  by rfl

/-- Objective function $\widetilde{f}_0(\bm{x}) + \bm{c}^T \bm{y}$ in original $(\bm{x}, \bm{y})$
coordinates. -/
noncomputable def origObj (x : Fin n → ℝ) (y : Fin p → ℝ) : ℝ :=
  multilinearInterp P.grid P.objFunc x + ∑ l : Fin p, P.objBin l * y l

/-- Definitional equality for `origObj`. -/
lemma origObj_def (x : Fin n → ℝ) (y : Fin p → ℝ) :
    P.origObj x y = multilinearInterp P.grid P.objFunc x + ∑ l : Fin p, P.objBin l * y l :=
  by rfl

@[simp, grind =]
lemma origObj_apply (x : Fin n → ℝ) (y : Fin p → ℝ) :
    P.origObj x y = multilinearInterp P.grid P.objFunc x + ∑ l : Fin p, P.objBin l * y l :=
  by rfl

/-- Objective function $\sum_{\bm{k} \in \mathcal{I}} \lambda_{\bm{k}} f_0(\hat{\bm{x}}^{\bm{k}}) +
\bm{c}^T \bm{y}$ in extended $(\bm{\lambda}, \bm{y})$ coordinates. -/
def interpObj (lam : MultiIdx dims → ℝ) (y : Fin p → ℝ) : ℝ :=
  multilinearEval (fun k ↦ P.objFunc (P.grid.vertex k)) lam + ∑ l : Fin p, P.objBin l * y l

/-- Definitional equality for `interpObj`. -/
lemma interpObj_def (lam : MultiIdx dims → ℝ) (y : Fin p → ℝ) :
    P.interpObj lam y =
      multilinearEval (fun k ↦ P.objFunc (P.grid.vertex k)) lam + ∑ l : Fin p, P.objBin l * y l :=
  by rfl

@[simp, grind =]
lemma interpObj_apply (lam : MultiIdx dims → ℝ) (y : Fin p → ℝ) :
    P.interpObj lam y =
      multilinearEval (fun k ↦ P.objFunc (P.grid.vertex k)) lam + ∑ l : Fin p, P.objBin l * y l :=
  by rfl

/-- Baseline feasibility of $(\bm{x}, \bm{y})$ in original coordinates using multilinear
interpolants $\widetilde{f}_i(\bm{x}) + \bm{a}_i^T \bm{y} \le b_i$. -/
def OrigFeasible (x : Fin n → ℝ) (y : Fin p → ℝ) : Prop :=
  x ∈ P.X ∧ IsBinaryVec y ∧
    ∀ i : Fin m,
      multilinearInterp P.grid (P.constrFunc i) x + ∑ l : Fin p, P.constrBin i l * y l ≤ P.rhs i

/-- Definitional equality for `OrigFeasible`. -/
lemma origFeasible_def (x : Fin n → ℝ) (y : Fin p → ℝ) :
    P.OrigFeasible x y =
      (x ∈ P.X ∧ IsBinaryVec y ∧
        ∀ i : Fin m,
          multilinearInterp P.grid (P.constrFunc i) x +
            ∑ l : Fin p, P.constrBin i l * y l ≤ P.rhs i) :=
  by rfl

@[simp, grind =]
lemma origFeasible_iff {x : Fin n → ℝ} {y : Fin p → ℝ} :
    P.OrigFeasible x y ↔
      x ∈ P.X ∧ IsBinaryVec y ∧
        ∀ i : Fin m,
          multilinearInterp P.grid (P.constrFunc i) x +
            ∑ l : Fin p, P.constrBin i l * y l ≤ P.rhs i :=
  by rfl

/-- Extended-space `MINLP` ($\mathcal{P}$) feasibility of $(\bm{\xi}, \bm{y})$ with
$\bm{\xi}^j \ge 0$, $\sum_k \xi^j_k = 1$, $\bm{\xi}^j \in \mathrm{SOS2}(\mathcal{I}_j)$, and
$\lambda_{\bm{k}} = \prod_j \xi^j_{k_j}$. -/
def MinlpFeasible (ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y : Fin p → ℝ) : Prop :=
  (∀ j : Fin n, (∀ i : Fin (dims j + 1), 0 ≤ ξ j i) ∧
      (∑ i : Fin (dims j + 1), ξ j i = 1) ∧ IsSOS2 (ξ j)) ∧
    P.coordOfWeights ξ ∈ P.X ∧ IsBinaryVec y ∧
    ∀ i : Fin m,
      multilinearEval (fun k ↦ P.constrFunc i (P.grid.vertex k)) (prodWeights ξ) +
        ∑ l : Fin p, P.constrBin i l * y l ≤ P.rhs i

/-- Definitional equality for `MinlpFeasible`. -/
lemma minlpFeasible_def (ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y : Fin p → ℝ) :
    P.MinlpFeasible ξ y =
      ((∀ j : Fin n, (∀ i : Fin (dims j + 1), 0 ≤ ξ j i) ∧
          (∑ i : Fin (dims j + 1), ξ j i = 1) ∧ IsSOS2 (ξ j)) ∧
        P.coordOfWeights ξ ∈ P.X ∧ IsBinaryVec y ∧
        ∀ i : Fin m,
          multilinearEval (fun k ↦ P.constrFunc i (P.grid.vertex k)) (prodWeights ξ) +
            ∑ l : Fin p, P.constrBin i l * y l ≤ P.rhs i) :=
  by rfl

@[simp, grind =]
lemma minlpFeasible_iff {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y : Fin p → ℝ} :
    P.MinlpFeasible ξ y ↔
      (∀ j : Fin n, (∀ i : Fin (dims j + 1), 0 ≤ ξ j i) ∧
          (∑ i : Fin (dims j + 1), ξ j i = 1) ∧ IsSOS2 (ξ j)) ∧
        P.coordOfWeights ξ ∈ P.X ∧ IsBinaryVec y ∧
        ∀ i : Fin m,
          multilinearEval (fun k ↦ P.constrFunc i (P.grid.vertex k)) (prodWeights ξ) +
            ∑ l : Fin p, P.constrBin i l * y l ≤ P.rhs i :=
  by rfl

/-- Extended-space `MILP` relaxation ($\overline{\mathcal{P}}$) feasibility of
$(\bm{\xi}, \bm{\lambda}, \bm{y})$ replacing product weights by marginal constraints
$\xi^j_{\hat{k}_j} = \sum_{k_j = \hat{k}_j} \lambda_{\bm{k}}$ and
$\bm{\lambda} \in [0, 1]^{|\mathcal{I}|}$ (with $\bm{\xi}^j \ge 0$ omitted from the definition
and derived from $\bm{\lambda} \ge 0$). -/
def MilpFeasible (ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (lam : MultiIdx dims → ℝ)
    (y : Fin p → ℝ) : Prop :=
  (∀ j : Fin n, (∑ i : Fin (dims j + 1), ξ j i = 1) ∧ IsSOS2 (ξ j)) ∧
    (∀ k : MultiIdx dims, lam k ∈ Set.Icc (0 : ℝ) 1) ∧
    IsMarginalConstraints ξ lam ∧
    P.coordOfWeights ξ ∈ P.X ∧ IsBinaryVec y ∧
    ∀ i : Fin m,
      multilinearEval (fun k ↦ P.constrFunc i (P.grid.vertex k)) lam +
        ∑ l : Fin p, P.constrBin i l * y l ≤ P.rhs i

/-- Definitional equality for `MilpFeasible`. -/
lemma milpFeasible_def (ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (lam : MultiIdx dims → ℝ)
    (y : Fin p → ℝ) :
    P.MilpFeasible ξ lam y =
      ((∀ j : Fin n, (∑ i : Fin (dims j + 1), ξ j i = 1) ∧ IsSOS2 (ξ j)) ∧
        (∀ k : MultiIdx dims, lam k ∈ Set.Icc (0 : ℝ) 1) ∧
        IsMarginalConstraints ξ lam ∧
        P.coordOfWeights ξ ∈ P.X ∧ IsBinaryVec y ∧
        ∀ i : Fin m,
          multilinearEval (fun k ↦ P.constrFunc i (P.grid.vertex k)) lam +
            ∑ l : Fin p, P.constrBin i l * y l ≤ P.rhs i) :=
  by rfl

@[simp, grind =]
lemma milpFeasible_iff {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam : MultiIdx dims → ℝ}
    {y : Fin p → ℝ} :
    P.MilpFeasible ξ lam y ↔
      (∀ j : Fin n, (∑ i : Fin (dims j + 1), ξ j i = 1) ∧ IsSOS2 (ξ j)) ∧
        (∀ k : MultiIdx dims, lam k ∈ Set.Icc (0 : ℝ) 1) ∧
        IsMarginalConstraints ξ lam ∧
        P.coordOfWeights ξ ∈ P.X ∧ IsBinaryVec y ∧
        ∀ i : Fin m,
          multilinearEval (fun k ↦ P.constrFunc i (P.grid.vertex k)) lam +
            ∑ l : Fin p, P.constrBin i l * y l ≤ P.rhs i :=
  by rfl

/-- Extended-space `MILP` feasibility with explicit binary `SOS2` selector variables $\bm{\zeta}$
satisfying $\bm{\xi}^j \le \bm{\zeta}^j$ and $\bm{\zeta}^j \in \mathrm{SOS2}(\mathcal{I}_j) \cap
\{0, 1\}^{|\mathcal{B}_j|}$. -/
def ExtMilpFeasible (ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (lam : MultiIdx dims → ℝ)
    (ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y : Fin p → ℝ) : Prop :=
  (∀ j : Fin n, ∑ i : Fin (dims j + 1), ξ j i = 1) ∧
    IsSOS2Selector ζ ∧
    (∀ j : Fin n, ξ j ≤ ζ j) ∧
    (∀ k : MultiIdx dims, lam k ∈ Set.Icc (0 : ℝ) 1) ∧
    IsMarginalConstraints ξ lam ∧
    P.coordOfWeights ξ ∈ P.X ∧ IsBinaryVec y ∧
    ∀ i : Fin m,
      multilinearEval (fun k ↦ P.constrFunc i (P.grid.vertex k)) lam +
        ∑ l : Fin p, P.constrBin i l * y l ≤ P.rhs i

/-- Definitional equality for `ExtMilpFeasible`. -/
lemma extMilpFeasible_def (ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (lam : MultiIdx dims → ℝ)
    (ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y : Fin p → ℝ) :
    P.ExtMilpFeasible ξ lam ζ y =
      ((∀ j : Fin n, ∑ i : Fin (dims j + 1), ξ j i = 1) ∧
        IsSOS2Selector ζ ∧
        (∀ j : Fin n, ξ j ≤ ζ j) ∧
        (∀ k : MultiIdx dims, lam k ∈ Set.Icc (0 : ℝ) 1) ∧
        IsMarginalConstraints ξ lam ∧
        P.coordOfWeights ξ ∈ P.X ∧ IsBinaryVec y ∧
        ∀ i : Fin m,
          multilinearEval (fun k ↦ P.constrFunc i (P.grid.vertex k)) lam +
            ∑ l : Fin p, P.constrBin i l * y l ≤ P.rhs i) :=
  by rfl

@[simp, grind =]
lemma extMilpFeasible_iff {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam : MultiIdx dims → ℝ}
    {ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y : Fin p → ℝ} :
    P.ExtMilpFeasible ξ lam ζ y ↔
      (∀ j : Fin n, ∑ i : Fin (dims j + 1), ξ j i = 1) ∧
        IsSOS2Selector ζ ∧
        (∀ j : Fin n, ξ j ≤ ζ j) ∧
        (∀ k : MultiIdx dims, lam k ∈ Set.Icc (0 : ℝ) 1) ∧
        IsMarginalConstraints ξ lam ∧
        P.coordOfWeights ξ ∈ P.X ∧ IsBinaryVec y ∧
        ∀ i : Fin m,
          multilinearEval (fun k ↦ P.constrFunc i (P.grid.vertex k)) lam +
            ∑ l : Fin p, P.constrBin i l * y l ≤ P.rhs i :=
  by rfl

/-- Set of original-space feasible $(\bm{x}, \bm{y})$ pairs inside $\mathrm{conv}(\mathcal{B}) =
\mathrm{box}(G)$. -/
def origBoxFeasibleSet : Set ((Fin n → ℝ) × (Fin p → ℝ)) :=
  {q | q.1 ∈ P.grid.box ∧ P.OrigFeasible q.1 q.2}

/-- Definitional equality for `origBoxFeasibleSet`. -/
lemma origBoxFeasibleSet_def :
    P.origBoxFeasibleSet = {q | q.1 ∈ P.grid.box ∧ P.OrigFeasible q.1 q.2} :=
  by rfl

@[simp, grind =]
lemma mem_origBoxFeasibleSet_iff {q : (Fin n → ℝ) × (Fin p → ℝ)} :
    q ∈ P.origBoxFeasibleSet ↔ q.1 ∈ P.grid.box ∧ P.OrigFeasible q.1 q.2 :=
  by rfl

/-- Set $P$ of `MINLP`-feasible $(\bm{\xi}, \bm{y})$ pairs. -/
def minlpFeasibleSet : Set ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ)) :=
  {q | P.MinlpFeasible q.1 q.2}

/-- Definitional equality for `minlpFeasibleSet`. -/
lemma minlpFeasibleSet_def :
    P.minlpFeasibleSet = {q | P.MinlpFeasible q.1 q.2} :=
  by rfl

@[simp, grind =]
lemma mem_minlpFeasibleSet_iff {q : (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ)} :
    q ∈ P.minlpFeasibleSet ↔ P.MinlpFeasible q.1 q.2 :=
  by rfl

/-- Set $\overline{P}$ of `MILP`-feasible $(\bm{\xi}, \bm{\lambda}, \bm{y})$ triples. -/
def milpFeasibleSet :
    Set ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (MultiIdx dims → ℝ) × (Fin p → ℝ)) :=
  {q | P.MilpFeasible q.1 q.2.1 q.2.2}

/-- Definitional equality for `milpFeasibleSet`. -/
lemma milpFeasibleSet_def :
    P.milpFeasibleSet = {q | P.MilpFeasible q.1 q.2.1 q.2.2} :=
  by rfl

@[simp, grind =]
lemma mem_milpFeasibleSet_iff
    {q : (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (MultiIdx dims → ℝ) × (Fin p → ℝ)} :
    q ∈ P.milpFeasibleSet ↔ P.MilpFeasible q.1 q.2.1 q.2.2 :=
  by rfl

/-- Set of extended-space `MILP`-feasible quadruples
$(\bm{\xi}, \bm{\lambda}, \bm{\zeta}, \bm{y})$. -/
def extMilpFeasibleSet :
    Set ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (MultiIdx dims → ℝ) ×
      (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ)) :=
  {q | P.ExtMilpFeasible q.1 q.2.1 q.2.2.1 q.2.2.2}

/-- Definitional equality for `extMilpFeasibleSet`. -/
lemma extMilpFeasibleSet_def :
    P.extMilpFeasibleSet = {q | P.ExtMilpFeasible q.1 q.2.1 q.2.2.1 q.2.2.2} :=
  by rfl

@[simp, grind =]
lemma mem_extMilpFeasibleSet_iff
    {q : (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (MultiIdx dims → ℝ) ×
      (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ)} :
    q ∈ P.extMilpFeasibleSet ↔ P.ExtMilpFeasible q.1 q.2.1 q.2.2.1 q.2.2.2 :=
  by rfl

/-- Extended-real optimal value of the original-space problem restricted to `P.grid.box`. -/
noncomputable def erealOrigBoxOpt : EReal :=
  erealInf P.origBoxFeasibleSet fun q ↦ P.origObj q.1 q.2

/-- Definitional equality for `erealOrigBoxOpt`. -/
lemma erealOrigBoxOpt_def :
    P.erealOrigBoxOpt = erealInf P.origBoxFeasibleSet fun q ↦ P.origObj q.1 q.2 :=
  by rfl

/-- Extended-real optimal value $C$ of the `MINLP` problem ($\mathcal{P}$). -/
noncomputable def erealMinlpOpt : EReal :=
  erealInf P.minlpFeasibleSet fun q ↦ P.interpObj (prodWeights q.1) q.2

/-- Definitional equality for `erealMinlpOpt`. -/
lemma erealMinlpOpt_def :
    P.erealMinlpOpt = erealInf P.minlpFeasibleSet fun q ↦ P.interpObj (prodWeights q.1) q.2 :=
  by rfl

/-- Extended-real optimal value $\overline{C}$ of the `MILP` relaxation
($\overline{\mathcal{P}}$). -/
noncomputable def erealMilpOpt : EReal :=
  erealInf P.milpFeasibleSet fun q ↦ P.interpObj q.2.1 q.2.2

/-- Definitional equality for `erealMilpOpt`. -/
lemma erealMilpOpt_def :
    P.erealMilpOpt = erealInf P.milpFeasibleSet fun q ↦ P.interpObj q.2.1 q.2.2 :=
  by rfl

/-- Extended-real optimal value of the binary-selector extended `MILP` relaxation. -/
noncomputable def erealExtMilpOpt : EReal :=
  erealInf P.extMilpFeasibleSet fun q ↦ P.interpObj q.2.1 q.2.2.2

/-- Definitional equality for `erealExtMilpOpt`. -/
lemma erealExtMilpOpt_def :
    P.erealExtMilpOpt = erealInf P.extMilpFeasibleSet fun q ↦ P.interpObj q.2.1 q.2.2.2 :=
  by rfl

/-- Fixed `NLP` subproblem $P(\overline{\bm{\zeta}}, \overline{\bm{y}}) =
\{(\bm{\xi}, \bm{y}) \in P : \bm{y} = \overline{\bm{y}},\,
\bm{\xi}^j \le \overline{\bm{\zeta}}^j\}$. -/
def fixedMinlpSet (ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y₀ : Fin p → ℝ) :
    Set ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ)) :=
  {q | P.MinlpFeasible q.1 q.2 ∧ q.2 = y₀ ∧ ∀ j : Fin n, q.1 j ≤ ζ₀ j}

/-- Definitional equality for `fixedMinlpSet`. -/
lemma fixedMinlpSet_def (ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y₀ : Fin p → ℝ) :
    P.fixedMinlpSet ζ₀ y₀ =
      {q | P.MinlpFeasible q.1 q.2 ∧ q.2 = y₀ ∧ ∀ j : Fin n, q.1 j ≤ ζ₀ j} :=
  by rfl

@[simp, grind =]
lemma mem_fixedMinlpSet_iff {ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y₀ : Fin p → ℝ}
    {q : (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ)} :
    q ∈ P.fixedMinlpSet ζ₀ y₀ ↔
      P.MinlpFeasible q.1 q.2 ∧ q.2 = y₀ ∧ ∀ j : Fin n, q.1 j ≤ ζ₀ j :=
  by rfl

/-- Fixed `MILP` subproblem $\overline{P}(\overline{\bm{\zeta}}, \overline{\bm{y}})$. -/
def fixedMilpSet (ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y₀ : Fin p → ℝ) :
    Set ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (MultiIdx dims → ℝ) × (Fin p → ℝ)) :=
  {q | P.MilpFeasible q.1 q.2.1 q.2.2 ∧ q.2.2 = y₀ ∧ ∀ j : Fin n, q.1 j ≤ ζ₀ j}

/-- Definitional equality for `fixedMilpSet`. -/
lemma fixedMilpSet_def (ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y₀ : Fin p → ℝ) :
    P.fixedMilpSet ζ₀ y₀ =
      {q | P.MilpFeasible q.1 q.2.1 q.2.2 ∧ q.2.2 = y₀ ∧ ∀ j : Fin n, q.1 j ≤ ζ₀ j} :=
  by rfl

@[simp, grind =]
lemma mem_fixedMilpSet_iff {ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y₀ : Fin p → ℝ}
    {q : (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (MultiIdx dims → ℝ) × (Fin p → ℝ)} :
    q ∈ P.fixedMilpSet ζ₀ y₀ ↔
      P.MilpFeasible q.1 q.2.1 q.2.2 ∧ q.2.2 = y₀ ∧ ∀ j : Fin n, q.1 j ≤ ζ₀ j :=
  by rfl

/-- Fixed extended `MILP` slice clamping
$(\bm{\zeta}, \bm{y}) = (\overline{\bm{\zeta}}, \overline{\bm{y}})$. -/
def fixedExtMilpSet (ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y₀ : Fin p → ℝ) :
    Set ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (MultiIdx dims → ℝ) ×
      (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ)) :=
  {q | P.ExtMilpFeasible q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ q.2.2.1 = ζ₀ ∧ q.2.2.2 = y₀}

/-- Definitional equality for `fixedExtMilpSet`. -/
lemma fixedExtMilpSet_def (ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y₀ : Fin p → ℝ) :
    P.fixedExtMilpSet ζ₀ y₀ =
      {q | P.ExtMilpFeasible q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ q.2.2.1 = ζ₀ ∧ q.2.2.2 = y₀} :=
  by rfl

@[simp, grind =]
lemma mem_fixedExtMilpSet_iff {ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y₀ : Fin p → ℝ}
    {q : (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (MultiIdx dims → ℝ) ×
      (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ)} :
    q ∈ P.fixedExtMilpSet ζ₀ y₀ ↔
      P.ExtMilpFeasible q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ q.2.2.1 = ζ₀ ∧ q.2.2.2 = y₀ :=
  by rfl

/-- Extended `MILP` feasible set filtered by a list of no-good cuts
`1 ≤ noGoodCutExpr c.1 c.2 ζ y`. -/
def excludedExtMilpSet
    (cuts : List ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))) :
    Set ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (MultiIdx dims → ℝ) ×
      (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ)) :=
  {q ∈ P.extMilpFeasibleSet | ∀ c ∈ cuts, 1 ≤ noGoodCutExpr c.1 c.2 q.2.2.1 q.2.2.2}

/-- Definitional equality for `excludedExtMilpSet`. -/
lemma excludedExtMilpSet_def
    (cuts : List ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))) :
    P.excludedExtMilpSet cuts =
      {q ∈ P.extMilpFeasibleSet | ∀ c ∈ cuts, 1 ≤ noGoodCutExpr c.1 c.2 q.2.2.1 q.2.2.2} :=
  by rfl

@[simp, grind =]
lemma mem_excludedExtMilpSet_iff
    {cuts : List ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))}
    {q : (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (MultiIdx dims → ℝ) ×
      (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ)} :
    q ∈ P.excludedExtMilpSet cuts ↔
      q ∈ P.extMilpFeasibleSet ∧ ∀ c ∈ cuts, 1 ≤ noGoodCutExpr c.1 c.2 q.2.2.1 q.2.2.2 :=
  by rfl

/-- `MILP` feasible set filtered by directly excluding a list of `fixedMilpSet` subproblems. -/
def excludedMilpSet
    (cuts : List ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))) :
    Set ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (MultiIdx dims → ℝ) × (Fin p → ℝ)) :=
  {q ∈ P.milpFeasibleSet | ∀ c ∈ cuts, q ∉ P.fixedMilpSet c.1 c.2}

/-- Definitional equality for `excludedMilpSet`. -/
lemma excludedMilpSet_def
    (cuts : List ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))) :
    P.excludedMilpSet cuts =
      {q ∈ P.milpFeasibleSet | ∀ c ∈ cuts, q ∉ P.fixedMilpSet c.1 c.2} :=
  by rfl

@[simp, grind =]
lemma mem_excludedMilpSet_iff
    {cuts : List ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))}
    {q : (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (MultiIdx dims → ℝ) × (Fin p → ℝ)} :
    q ∈ P.excludedMilpSet cuts ↔
      q ∈ P.milpFeasibleSet ∧ ∀ c ∈ cuts, q ∉ P.fixedMilpSet c.1 c.2 :=
  by rfl

/-- Extended-real objective value associated with an optional $(\bm{\xi}, \bm{y})$ incumbent
(`⊤` when `none`). -/
noncomputable def incumbentVal
    (inc : Option ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))) : EReal :=
  Option.elim inc ⊤ fun q ↦ (P.interpObj (prodWeights q.1) q.2 : EReal)

/-- Definitional equality for `incumbentVal`. -/
lemma incumbentVal_def
    (inc : Option ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))) :
    P.incumbentVal inc = Option.elim inc ⊤ fun q ↦ (P.interpObj (prodWeights q.1) q.2 : EReal) :=
  by rfl

@[simp, grind =]
lemma incumbentVal_none : P.incumbentVal none = ⊤ := by rfl

@[simp, grind =]
lemma incumbentVal_some (q : (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ)) :
    P.incumbentVal (some q) = (P.interpObj (prodWeights q.1) q.2 : EReal) := by rfl

/-- Extended-real cost associated with an `RfeOutcome`. -/
noncomputable def outcomeVal : RfeOutcome n dims p → EReal
  | .infeasible => ⊤
  | .unbounded => ⊥
  | .optimal ξ y => (P.interpObj (prodWeights ξ) y : EReal)

@[simp, grind =]
lemma outcomeVal_infeasible : P.outcomeVal .infeasible = ⊤ := by rfl

@[simp, grind =]
lemma outcomeVal_unbounded : P.outcomeVal .unbounded = ⊥ := by rfl

@[simp, grind =]
lemma outcomeVal_optimal (ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y : Fin p → ℝ) :
    P.outcomeVal (.optimal ξ y) = (P.interpObj (prodWeights ξ) y : EReal) := by rfl

end ProgramDefs

/-! ### 2. Foundational coordinate, nonnegativity, and boundedness lemmas -/

section BasicProps

variable {n m p : ℕ} {dims : Fin n → ℕ} {P : MultilinearMINLP n dims m p}

/-- Under `MinlpFeasible P ξ y`, each `ξ j` gives `IsGridWeights` for `P.coordOfWeights ξ j`. -/
theorem MinlpFeasible.isGridWeights {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y : Fin p → ℝ}
    (h : P.MinlpFeasible ξ y) (j : Fin n) :
    IsGridWeights (P.grid.axis j) (P.coordOfWeights ξ j) (ξ j) := by
  rw [minlpFeasible_iff] at h
  rw [isGridWeights_iff, coordOfWeights_apply]
  exact ⟨(h.1 j).1, (h.1 j).2.1, rfl, (h.1 j).2.2⟩

/-- For any `MinlpFeasible` pair `(ξ, y)`, the continuous coordinate `P.coordOfWeights ξ` lies in
`P.grid.box` ($\mathrm{conv}(\mathcal{B})$). -/
theorem MinlpFeasible.coordOfWeights_mem_box {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ}
    {y : Fin p → ℝ} (h : P.MinlpFeasible ξ y) :
    P.coordOfWeights ξ ∈ P.grid.box :=
  RectGrid.mem_box_iff.mpr fun j ↦ (h.isGridWeights j).mem_Icc

/-- Objective agreement between `interpObj` and `origObj` under `MinlpFeasible`. -/
theorem MinlpFeasible.interpObj_eq_origObj {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ}
    {y : Fin p → ℝ} (h : P.MinlpFeasible ξ y) :
    P.interpObj (prodWeights ξ) y = P.origObj (P.coordOfWeights ξ) y := by
  have hgrid (j : Fin n) : (P.grid.axis j).gridWeights (P.coordOfWeights ξ j) = ξ j :=
    gridWeights_eq_of_isGridWeights (h.isGridWeights j)
  simp only [interpObj_apply, origObj_apply, multilinearInterp_def, hgrid]

/-- Nonnegativity of `ξ` is automatically implied by `MilpFeasible`. -/
theorem MilpFeasible.xi_nonneg {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ}
    {lam : MultiIdx dims → ℝ} {y : Fin p → ℝ} (h : P.MilpFeasible ξ lam y)
    (j : Fin n) (i : Fin (dims j + 1)) :
    0 ≤ ξ j i := by
  rw [milpFeasible_iff] at h
  exact h.2.2.1.nonneg_xi_of_nonneg_lam (fun k ↦ (h.2.1 k).1) j i

/-- Under `MilpFeasible`, every axis weight vector `ξ j` lies in `[0, 1]^(dims j + 1)`. -/
theorem MilpFeasible.isUnitIntervalVec_xi {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ}
    {lam : MultiIdx dims → ℝ} {y : Fin p → ℝ} (h : P.MilpFeasible ξ lam y) (j : Fin n) :
    IsUnitIntervalVec (ξ j) := by
  rw [milpFeasible_iff] at h
  exact h.2.2.1.isUnitIntervalVec_xi (fun k ↦ (h.2.1 k).1) (fun j' ↦ (h.1 j').1) j

/-- Under `MilpFeasible`, `P.coordOfWeights ξ ∈ P.grid.box`. -/
theorem MilpFeasible.coordOfWeights_mem_box {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ}
    {lam : MultiIdx dims → ℝ} {y : Fin p → ℝ} (h : P.MilpFeasible ξ lam y) :
    P.coordOfWeights ξ ∈ P.grid.box := by
  rw [RectGrid.mem_box_iff]
  intro j
  have hxi := h.xi_nonneg j
  rw [milpFeasible_iff] at h
  exact IsGridWeights.mem_Icc
    (isGridWeights_iff.mpr ⟨hxi, (h.1 j).1, (P.coordOfWeights_apply ξ j).symm, (h.1 j).2⟩)

/-- `P.incumbentVal inc` is never `⊥` ($-\infty$). -/
theorem incumbentVal_ne_bot (P : MultilinearMINLP n dims m p)
    (inc : Option ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))) :
    P.incumbentVal inc ≠ ⊥ := by
  cases inc with
  | none => simp [P.incumbentVal_none]
  | some q => simp [P.incumbentVal_some]

private lemma neg_bound_le_interpObj (P : MultilinearMINLP n dims m p)
    {lam : MultiIdx dims → ℝ} {y : Fin p → ℝ}
    (hlam : ∀ k : MultiIdx dims, lam k ∈ Set.Icc (0 : ℝ) 1) (hy : IsBinaryVec y) :
    -(∑ k : MultiIdx dims, |P.objFunc (P.grid.vertex k)| + ∑ l : Fin p, |P.objBin l|) ≤
      P.interpObj lam y := by
  have h1 : -∑ k : MultiIdx dims, |P.objFunc (P.grid.vertex k)| ≤
      ∑ k : MultiIdx dims, lam k * P.objFunc (P.grid.vertex k) := by
    calc
      -∑ k : MultiIdx dims, |P.objFunc (P.grid.vertex k)|
          = ∑ k : MultiIdx dims, -|P.objFunc (P.grid.vertex k)| := by
        rw [Finset.sum_neg_distrib]
      _ ≤ ∑ k : MultiIdx dims, lam k * P.objFunc (P.grid.vertex k) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hk0 : 0 ≤ lam k := (hlam k).1
        have hk1 : lam k ≤ 1 := (hlam k).2
        have hmul : lam k * (-|P.objFunc (P.grid.vertex k)|) ≤
            lam k * P.objFunc (P.grid.vertex k) :=
          mul_le_mul_of_nonneg_left (neg_abs_le _) hk0
        have hle : -|P.objFunc (P.grid.vertex k)| ≤
            lam k * (-|P.objFunc (P.grid.vertex k)|) := by
          nlinarith [abs_nonneg (P.objFunc (P.grid.vertex k))]
        exact le_trans hle hmul
  have h2 : -∑ l : Fin p, |P.objBin l| ≤ ∑ l : Fin p, P.objBin l * y l := by
    calc
      -∑ l : Fin p, |P.objBin l| = ∑ l : Fin p, -|P.objBin l| := by
        rw [Finset.sum_neg_distrib]
      _ ≤ ∑ l : Fin p, P.objBin l * y l := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        have hy0 : 0 ≤ y l := (hy l).nonneg
        have hy1 : y l ≤ 1 := (hy l).le_one
        have hmul : (-|P.objBin l|) * y l ≤ P.objBin l * y l :=
          mul_le_mul_of_nonneg_right (neg_abs_le _) hy0
        have hle : -|P.objBin l| ≤ (-|P.objBin l|) * y l := by
          nlinarith [abs_nonneg (P.objBin l)]
        exact le_trans hle hmul
  have hinterp : P.interpObj lam y =
      ∑ k : MultiIdx dims, lam k * P.objFunc (P.grid.vertex k) +
        ∑ l : Fin p, P.objBin l * y l := by
    rw [interpObj_apply, multilinearEval_apply]
  linarith

/-- Any `MINLP` feasible objective image is bounded below in `ℝ`, so `P.erealMinlpOpt ≠ ⊥`. -/
theorem erealMinlpOpt_ne_bot (P : MultilinearMINLP n dims m p) : P.erealMinlpOpt ≠ ⊥ := by
  rw [erealMinlpOpt_def]
  have hbdd : BddBelow ((fun q : (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ) ↦
      P.interpObj (prodWeights q.1) q.2) '' P.minlpFeasibleSet) := by
    refine ⟨-(∑ k : MultiIdx dims, |P.objFunc (P.grid.vertex k)| + ∑ l : Fin p, |P.objBin l|), ?_⟩
    rintro _ ⟨⟨ξ, y⟩, hminlp, rfl⟩
    rw [mem_minlpFeasibleSet_iff] at hminlp
    have hunit (j : Fin n) : IsUnitIntervalVec (ξ j) := (hminlp.isGridWeights j).isUnitIntervalVec
    rw [minlpFeasible_iff] at hminlp
    have hpw1 (k : MultiIdx dims) : prodWeights ξ k ≤ 1 := by
      rw [prodWeights_apply]
      exact Finset.prod_le_one₀ (fun j _ ↦ (hunit j (k j)).1) fun j _ ↦ (hunit j (k j)).2
    refine P.neg_bound_le_interpObj
      (fun k ↦ ⟨prodWeights_nonneg (fun j i ↦ (hminlp.1 j).1 i) k, hpw1 k⟩)
      hminlp.2.2.1
  exact fun hbot ↦ (erealInf_eq_bot_iff.mp hbot) hbdd

/-- Any `MILP` feasible objective image is bounded below in `ℝ`, so `P.erealMilpOpt ≠ ⊥`. -/
theorem erealMilpOpt_ne_bot (P : MultilinearMINLP n dims m p) : P.erealMilpOpt ≠ ⊥ := by
  rw [erealMilpOpt_def]
  have hbdd : BddBelow ((fun q : (∀ j : Fin n, Fin (dims j + 1) → ℝ) ×
      (MultiIdx dims → ℝ) × (Fin p → ℝ) ↦
      P.interpObj q.2.1 q.2.2) '' P.milpFeasibleSet) := by
    refine ⟨-(∑ k : MultiIdx dims, |P.objFunc (P.grid.vertex k)| + ∑ l : Fin p, |P.objBin l|), ?_⟩
    rintro _ ⟨⟨ξ, lam, y⟩, hmilp, rfl⟩
    rw [mem_milpFeasibleSet_iff, milpFeasible_iff] at hmilp
    exact P.neg_bound_le_interpObj hmilp.2.1 hmilp.2.2.2.2.1
  exact fun hbot ↦ (erealInf_eq_bot_iff.mp hbot) hbdd

end BasicProps

end MultilinearMINLP

attribute [nolint defsWithUnderscore]
  MultilinearMINLP.grid MultilinearMINLP.X MultilinearMINLP.objFunc MultilinearMINLP.objBin
  MultilinearMINLP.constrFunc MultilinearMINLP.constrBin MultilinearMINLP.rhs noGoodCutExpr
  MultilinearMINLP.HasGridInDomain MultilinearMINLP.coordOfWeights MultilinearMINLP.origObj
  MultilinearMINLP.interpObj MultilinearMINLP.OrigFeasible MultilinearMINLP.MinlpFeasible
  MultilinearMINLP.MilpFeasible MultilinearMINLP.ExtMilpFeasible
  MultilinearMINLP.origBoxFeasibleSet MultilinearMINLP.minlpFeasibleSet
  MultilinearMINLP.milpFeasibleSet MultilinearMINLP.extMilpFeasibleSet
  MultilinearMINLP.erealOrigBoxOpt MultilinearMINLP.erealMinlpOpt MultilinearMINLP.erealMilpOpt
  MultilinearMINLP.erealExtMilpOpt MultilinearMINLP.fixedMinlpSet MultilinearMINLP.fixedMilpSet
  MultilinearMINLP.fixedExtMilpSet MultilinearMINLP.excludedExtMilpSet
  MultilinearMINLP.excludedMilpSet MultilinearMINLP.incumbentVal MultilinearMINLP.outcomeVal

end Papers.arxiv_2502_21249
