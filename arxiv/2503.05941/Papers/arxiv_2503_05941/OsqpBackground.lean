module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Avinash Kumar,
"Choosing Augmentation Parameters in OSQP- A New Approach based on Conjugate Directions",
arXiv:2503.05941 (v2), https://arxiv.org/abs/2503.05941v2.
Original paper copyright (c) 2025 Avinash Kumar, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Optimization.AugmentedLagrangian.SlackFormulation
public import PaperLib.Optimization.FirstOrder.ConjugateDirection.Basic
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram

import PaperLib.Optimization.FirstOrder.ConjugateDirection.Simultaneous
import Mathlib.Algebra.Order.Star.Real

/-!
# OSQP Splitting Formulation, Quasi-Definite KKT Elimination, and Conjugate Direction Background

Lean 4 formalization of the convex quadratic-programming formulation, alternating-direction method
of multipliers (OSQP) direct and indirect linear-system steps, and conjugate-direction /
conjugate-gradient background from Sections I and II of Avinash Kumar, *Choosing Augmentation
Parameters in OSQP- A New Approach based on Conjugate Directions*
(`v1.tex`, `arXiv:2503.05941v2`):

1. **Box-constrained QP and split ADMM reformulation**: constraint box `osqpBoxSet`, primal box
   feasibility `IsOsqpBoxFeasible`, equality-constraint handling via matching lower and upper
   bounds `l i = u i`, Euclidean box projection via `AugmentedLagrangian.clampBox`, split
   feasibility `IsOsqpSplitFeasible`, and exact global minimization equivalence between the
   original and split formulations (`isMinOn_osqpBox_iff_isMinOn_osqpSplit`).
2. **OSQP direct KKT system, diagonal augmentation matrix, and indirect Schur system**:
   primal-slack-dual iterate carrier `OsqpState`, direct `2 × 2` block quasi-definite KKT matrices
   `osqpKKTMatrix` and `osqpScalarKKTMatrix`, reduced Schur-complement matrix `osqpReducedMatrix`
   and right-hand side `osqpReducedRhs`, positive definiteness and nonsingularity under
   `P.PosSemidef`, `0 < σ`, and `0 < ρ`, exact Schur-complement equivalence
   `osqpKKTMatrix_mulVec_iff_reduced`, unconditional unique solvability
   `existsUnique_osqpKKT_solution`, relaxation / projection / dual update `osqpRelaxProjectDual`,
   and exact iterate agreement `osqpDirectStep_eq_osqpIndirectStep` between the direct and indirect
   OSQP steps.
3. **Conjugate direction and conjugate gradient background**: unique solvability of symmetric
   positive-definite linear systems (`existsUnique_posDef_mulVec_eq`,
   `posDef_mulVec_eq_iff_eq_inv_mulVec`), finite-step convergence of the conjugate direction method
   in at most `n` steps (`conjugateDirection_converges_at_most_n_steps`), Hestenes–Stiefel
   conjugate gradient residual identity, direction conjugacy, and `n`-step convergence
   (`conjugateGradient_residual_conjugate_and_converges`), and concrete `Fin 2` positive and
   hypothesis-sharpness witnesses (`osqpBackground_fin2_witness`,
   `not_posDef_osqpReducedMatrix_zero_sigma_fin2`).

## Main declarations

- **Box-constrained and split ADMM quadratic programs**:
  `qpObj_eq_half_quad_add_lin`, `osqpBoxSet`,
  `osqpBoxSet_def`, `mem_osqpBoxSet_iff`,
  `mem_osqpBoxSet_iff_forall`, `convex_osqpBoxSet`,
  `nonempty_osqpBoxSet_iff`, `clampBox_mem_osqpBoxSet`,
  `isMinOn_osqpBoxSet_iff_eq_clampBox`, `IsOsqpBoxFeasible`,
  `isOsqpBoxFeasible_def`, `isOsqpBoxFeasible_iff`,
  `isOsqpBoxFeasible_iff_forall`, `isOsqpBoxFeasible_eq_of_bound_eq`,
  `isOsqpBoxFeasible_const_iff`, `IsOsqpSplitFeasible`,
  `isOsqpSplitFeasible_def`, `isOsqpSplitFeasible_iff`,
  `isOsqpSplitFeasible_self_iff`,
  `isOsqpBoxFeasible_iff_exists_isOsqpSplitFeasible`,
  `isMinOn_osqpBox_iff_isMinOn_osqpSplit`.
- **Direct KKT system, indirect Schur system, and OSQP step equivalence**:
  `OsqpState`, `osqpKKTMatrix`, `osqpKKTMatrix_def`,
  `osqpScalarKKTMatrix`, `osqpScalarKKTMatrix_def`,
  `osqpKKTMatrix_const`, `osqpKKTMatrix_mulVec_sumElim`,
  `isSymm_osqpKKTMatrix_iff`, `osqpKKTRhs`,
  `osqpKKTRhs_def`, `osqpKKTRhs_inl`, `osqpKKTRhs_inr`,
  `osqpKKTRhs_const`, `osqpReducedMatrix`,
  `osqpReducedMatrix_def`, `osqpReducedMatrix_const`,
  `isSymm_osqpReducedMatrix`, `osqpReducedRhs`,
  `osqpReducedRhs_def`, `diagonal_const_mulVec_osqpState_z`,
  `osqpReducedRhs_const`, `posDef_osqpAugMatrix_iff`,
  `posDef_osqpReducedMatrix`, `isUnit_osqpReducedMatrix`,
  `osqpKKTMatrix_mulVec_sumElim_iff`, `osqpKKTMatrix_mulVec_iff_reduced`,
  `existsUnique_osqpKKT_solution`, `isUnit_osqpKKTMatrix`,
  `isUnit_osqpScalarKKTMatrix`, `existsUnique_osqpScalarKKT_solution`,
  `osqpRelaxProjectDual`, `osqpRelaxProjectDual_def`,
  `osqpRelaxProjectDual_x`, `osqpRelaxProjectDual_z`,
  `osqpRelaxProjectDual_y`, `osqpRelaxProjectDual_z_mem_osqpBoxSet`,
  `osqpDirectStep`, `osqpDirectStep_def`,
  `osqpDirectStep_z_mem_osqpBoxSet`, `osqpIndirectStep`,
  `osqpIndirectStep_def`, `osqpIndirectStep_z_mem_osqpBoxSet`,
  `osqpDirectStep_eq_osqpIndirectStep`.
- **Conjugate direction and conjugate gradient background and `Fin 2` witnesses**:
  `existsUnique_posDef_mulVec_eq`, `posDef_mulVec_eq_iff_eq_inv_mulVec`,
  `conjugateDirection_converges_at_most_n_steps`,
  `cdIterate_osqpReducedMatrix_fin`,
  `conjugateGradient_residual_conjugate_and_converges`,
  `osqpBackground_fin2_witness`,
  `not_posDef_osqpReducedMatrix_zero_sigma_fin2`.

## Source correspondence

Anchored to `v1.tex` (`arXiv:2503.05941v2`, Sections I–II):

- `\label{COP}` (Equation (1), box-constrained convex QP):
  `Optimization.qpObj` (`qpObj_eq_half_quad_add_lin`),
  `osqpBoxSet`, `IsOsqpBoxFeasible`,
  `isOsqpBoxFeasible_eq_of_bound_eq`, `isOsqpBoxFeasible_const_iff`.
- `\label{COP2}` (Equation (2), split ADMM reformulation):
  `IsOsqpSplitFeasible`,
  `isOsqpBoxFeasible_iff_exists_isOsqpSplitFeasible`,
  `isMinOn_osqpBox_iff_isMinOn_osqpSplit`.
- `\label{alg1}` and `\label{eq_dir}` (Algorithm 1 and Equation (3), direct OSQP iteration and
  quasi-definite KKT system): `OsqpState`, `osqpKKTMatrix`,
  `osqpScalarKKTMatrix`, `osqpKKTMatrix_const`,
  `osqpKKTRhs`, `isMinOn_osqpBoxSet_iff_eq_clampBox`,
  `isUnit_osqpKKTMatrix`, `isUnit_osqpScalarKKTMatrix`,
  `existsUnique_osqpKKT_solution`, `osqpRelaxProjectDual`,
  `osqpDirectStep`.
- `\label{eq_inv}` (Equation (4), diagonal augmentation matrix $\varrho$ and indirect
  Schur-complement system): `osqpReducedMatrix`, `osqpReducedRhs`,
  `diagonal_const_mulVec_osqpState_z`, `osqpReducedRhs_const`,
  `posDef_osqpAugMatrix_iff`, `posDef_osqpReducedMatrix`,
  `isUnit_osqpReducedMatrix`, `osqpKKTMatrix_mulVec_iff_reduced`,
  `osqpIndirectStep`, `osqpDirectStep_eq_osqpIndirectStep`.
- `\label{def_1}` (Definition 1, conjugate directions): `Matrix.IsConjugateDirections`.
- `\label{eq_lin}` (Equation (5), positive-definite linear system $\bar{A}\bar{\mathbf{x}} =
  \bar{\mathbf{b}}$): `existsUnique_posDef_mulVec_eq`,
  `posDef_mulVec_eq_iff_eq_inv_mulVec`.
- `\label{alg2}` and `\label{thm_cd}` (Algorithm 2 and Theorem 1, conjugate direction method and
  at-most-$n$-step convergence): `Optimization.cdStepSize`, `Optimization.cdStep`,
  `Optimization.cdIterate`, `conjugateDirection_converges_at_most_n_steps`,
  `cdIterate_osqpReducedMatrix_fin`.
- `\label{alg3}` (Algorithm 3, Hestenes–Stiefel conjugate gradient method):
  `Optimization.CgState`, `Optimization.cgInit`, `Optimization.cgStep`, `Optimization.cgIter`,
  `conjugateGradient_residual_conjugate_and_converges`.

## Formalization Notes

See `README.md#formalization-notes` for minor notation interchanges between scalar $\rho$ and
diagonal $\varrho$, and between relaxation symbols $\alpha$ and $\gamma$.
-/

@[expose] public section

namespace Papers.arxiv_2503_05941

open Optimization PaperLib.Optimization Matrix PaperLib.Matrix Set

/-- Compatibility alias for `PaperLib.Matrix.IsConjugateDirections`. -/
abbrev _root_.Matrix.IsConjugateDirections {ι κ : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (p : κ → ι → ℝ) : Prop :=
  PaperLib.Matrix.IsConjugateDirections A p

/-! ### 1. Box-Constrained QP and Split ADMM Formulation -/

section BoxAndSplitQP

/-- Commutativity bridge expressing `Optimization.qpObj P q x` in the quadratic-then-linear order
$\frac{1}{2} x^\top P x + q^\top x$. -/
theorem qpObj_eq_half_quad_add_lin {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (q x : ι → ℝ) :
    qpObj P q x = (1 / 2 : ℝ) * (x ⬝ᵥ (P *ᵥ x)) + q ⬝ᵥ x := by
  rw [qpObj_def, add_comm]

/-- Coordinatewise box constraint set $\mathbb{C} = \{z \in \mathbb{R}^\kappa \mid l \le z \le u\}$
used in OSQP. -/
def osqpBoxSet {κ : Type*} (l u : κ → ℝ) : Set (κ → ℝ) := Set.Icc l u
/-- Definitional expansion of `osqpBoxSet`. -/
theorem osqpBoxSet_def {κ : Type*} (l u : κ → ℝ) : osqpBoxSet l u = Set.Icc l u := rfl
/-- Membership equivalence `z ∈ osqpBoxSet l u ↔ l ≤ z ∧ z ≤ u`. -/
@[simp, grind =] theorem mem_osqpBoxSet_iff {κ : Type*} {l u z : κ → ℝ} :
    z ∈ osqpBoxSet l u ↔ l ≤ z ∧ z ≤ u := Set.mem_Icc

/-- Coordinatewise membership characterization of `osqpBoxSet`. -/
theorem mem_osqpBoxSet_iff_forall {κ : Type*} {l u z : κ → ℝ} :
    z ∈ osqpBoxSet l u ↔ ∀ i, l i ≤ z i ∧ z i ≤ u i := by
  rw [mem_osqpBoxSet_iff, Pi.le_def, Pi.le_def, ← forall_and]

/-- The OSQP constraint box `osqpBoxSet l u` is convex over `ℝ`. -/
theorem convex_osqpBoxSet {κ : Type*} (l u : κ → ℝ) : Convex ℝ (osqpBoxSet l u) := convex_Icc l u

/-- The OSQP constraint box `osqpBoxSet l u` is nonempty if and only if `l ≤ u`. -/
theorem nonempty_osqpBoxSet_iff {κ : Type*} {l u : κ → ℝ} :
    (osqpBoxSet l u).Nonempty ↔ l ≤ u := nonempty_Icc

/-- Whenever `l ≤ u`, coordinatewise box clamping `AugmentedLagrangian.clampBox l u v` projects
into `osqpBoxSet l u`. -/
theorem clampBox_mem_osqpBoxSet {κ : Type*} {l u : κ → ℝ} (hlu : l ≤ u) (v : κ → ℝ) :
    AugmentedLagrangian.clampBox l u v ∈ osqpBoxSet l u :=
  AugmentedLagrangian.clampBox_mem_Icc hlu v

/-- Euclidean projection characterization onto `osqpBoxSet l u`: when `l ≤ u`, a vector `p` lies in
`osqpBoxSet l u` and minimizes squared Euclidean distance `q ↦ (q - v) ⬝ᵥ (q - v)` over
`osqpBoxSet l u` if and only if `p = AugmentedLagrangian.clampBox l u v`. -/
theorem isMinOn_osqpBoxSet_iff_eq_clampBox {κ : Type*} [Fintype κ] {l u : κ → ℝ} (hlu : l ≤ u)
    (v p : κ → ℝ) :
    (p ∈ osqpBoxSet l u ∧ IsMinOn (fun q ↦ (q - v) ⬝ᵥ (q - v)) (osqpBoxSet l u) p) ↔
      p = AugmentedLagrangian.clampBox l u v :=
  AugmentedLagrangian.isMinOn_dotProduct_sub_sq_iff hlu v p

/-- Primal feasibility predicate $l \le A x \le u$ (`A *ᵥ x ∈ osqpBoxSet l u`) for a two-sided
box-constrained quadratic program. -/
def IsOsqpBoxFeasible {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℝ) (l u : κ → ℝ) (x : ι → ℝ) :
    Prop := A *ᵥ x ∈ osqpBoxSet l u
/-- Definitional expansion of `IsOsqpBoxFeasible`. -/
theorem isOsqpBoxFeasible_def {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℝ) (l u : κ → ℝ)
    (x : ι → ℝ) : IsOsqpBoxFeasible A l u x = (A *ᵥ x ∈ osqpBoxSet l u) := rfl
/-- Unfolding equivalence `IsOsqpBoxFeasible A l u x ↔ l ≤ A *ᵥ x ∧ A *ᵥ x ≤ u`. -/
@[simp, grind =] theorem isOsqpBoxFeasible_iff {ι κ : Type*} [Fintype ι] {A : Matrix κ ι ℝ}
    {l u : κ → ℝ} {x : ι → ℝ} : IsOsqpBoxFeasible A l u x ↔ l ≤ A *ᵥ x ∧ A *ᵥ x ≤ u :=
  mem_osqpBoxSet_iff

/-- Coordinatewise characterization of `IsOsqpBoxFeasible`. -/
theorem isOsqpBoxFeasible_iff_forall {ι κ : Type*} [Fintype ι] {A : Matrix κ ι ℝ} {l u : κ → ℝ}
    {x : ι → ℝ} : IsOsqpBoxFeasible A l u x ↔ ∀ i, l i ≤ (A *ᵥ x) i ∧ (A *ᵥ x) i ≤ u i :=
  mem_osqpBoxSet_iff_forall

/-- Equality-constraint handling in `IsOsqpBoxFeasible`: whenever `l i = u i`, box feasibility
forces the exact linear equality `(A *ᵥ x) i = l i`. -/
theorem isOsqpBoxFeasible_eq_of_bound_eq {ι κ : Type*} [Fintype ι] {A : Matrix κ ι ℝ}
    {l u : κ → ℝ} {x : ι → ℝ} (hx : IsOsqpBoxFeasible A l u x) {i : κ} (hlu : l i = u i) :
    (A *ᵥ x) i = l i :=
  le_antisymm ((hx.2 i).trans_eq hlu.symm) (hx.1 i)

/-- When the lower and upper bound vectors coincide (`l = b`, `u = b`), box feasibility is
equivalent to the linear equality system `A *ᵥ x = b`. -/
theorem isOsqpBoxFeasible_const_iff {ι κ : Type*} [Fintype ι] {A : Matrix κ ι ℝ} {b : κ → ℝ}
    {x : ι → ℝ} : IsOsqpBoxFeasible A b b x ↔ A *ᵥ x = b := by
  rw [isOsqpBoxFeasible_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Split ADMM feasibility predicate $A x = z \wedge z \in \mathbb{C}$ introducing the auxiliary
decision variable `z : κ → ℝ`. -/
def IsOsqpSplitFeasible {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℝ) (l u : κ → ℝ)
    (x : ι → ℝ) (z : κ → ℝ) : Prop := A *ᵥ x = z ∧ z ∈ osqpBoxSet l u
/-- Definitional expansion of `IsOsqpSplitFeasible`. -/
theorem isOsqpSplitFeasible_def {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℝ) (l u : κ → ℝ)
    (x : ι → ℝ) (z : κ → ℝ) :
    IsOsqpSplitFeasible A l u x z = (A *ᵥ x = z ∧ z ∈ osqpBoxSet l u) := rfl
/-- Unfolding equivalence `IsOsqpSplitFeasible A l u x z ↔ A *ᵥ x = z ∧ z ∈ osqpBoxSet l u`. -/
@[simp, grind =] theorem isOsqpSplitFeasible_iff {ι κ : Type*} [Fintype ι] {A : Matrix κ ι ℝ}
    {l u : κ → ℝ} {x : ι → ℝ} {z : κ → ℝ} :
    IsOsqpSplitFeasible A l u x z ↔ A *ᵥ x = z ∧ z ∈ osqpBoxSet l u := Iff.rfl

/-- Evaluating `IsOsqpSplitFeasible` at `z = A *ᵥ x` recovers `IsOsqpBoxFeasible`. -/
theorem isOsqpSplitFeasible_self_iff {ι κ : Type*} [Fintype ι] {A : Matrix κ ι ℝ} {l u : κ → ℝ}
    {x : ι → ℝ} : IsOsqpSplitFeasible A l u x (A *ᵥ x) ↔ IsOsqpBoxFeasible A l u x := by
  rw [isOsqpSplitFeasible_def, isOsqpBoxFeasible_def, and_iff_right rfl]

/-- Primal feasibility equivalence between the box-constrained QP and the split ADMM QP: `x` is
box-feasible if and only if `(x, z)` is split-feasible for some auxiliary vector `z`. -/
theorem isOsqpBoxFeasible_iff_exists_isOsqpSplitFeasible {ι κ : Type*} [Fintype ι]
    {A : Matrix κ ι ℝ} {l u : κ → ℝ} {x : ι → ℝ} :
    IsOsqpBoxFeasible A l u x ↔ ∃ z, IsOsqpSplitFeasible A l u x z :=
  ⟨fun hx ↦ ⟨A *ᵥ x, rfl, hx⟩, fun ⟨_, hxz, hz⟩ ↦ by rw [isOsqpBoxFeasible_def, hxz]; exact hz⟩

/-- Global minimization equivalence between the box-constrained QP and the split ADMM QP: `x`
minimizes `qpObj P q` over `{x | IsOsqpBoxFeasible A l u x}` if and only if `(x, A *ᵥ x)` minimizes
`(x', z') ↦ qpObj P q x'` over `{p | IsOsqpSplitFeasible A l u p.1 p.2}`. -/
theorem isMinOn_osqpBox_iff_isMinOn_osqpSplit {ι κ : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κ ι ℝ) (l u : κ → ℝ) (x : ι → ℝ) :
    IsMinOn (qpObj P q) {x' | IsOsqpBoxFeasible A l u x'} x ↔
      IsMinOn (fun p : (ι → ℝ) × (κ → ℝ) ↦ qpObj P q p.1)
        {p | IsOsqpSplitFeasible A l u p.1 p.2} (x, A *ᵥ x) := by
  constructor
  · rintro hmin ⟨x', z'⟩ ⟨hx'z', hz'⟩
    refine hmin ?_; change IsOsqpBoxFeasible A l u x'; rw [isOsqpBoxFeasible_def, hx'z']; exact hz'
  · intro hmin x' hx'
    exact hmin (a := (x', A *ᵥ x')) ⟨rfl, hx'⟩

end BoxAndSplitQP

/-! ### 2. OSQP Direct KKT System, Augmentation Matrix, and Indirect Schur System -/

/-- Primal-slack-dual iterate `(x, z, y)` of the OSQP alternating-direction method of multipliers
on `(ι → ℝ) × (κ → ℝ) × (κ → ℝ)`. -/
@[ext]
structure OsqpState (ι κ : Type*) where
  /-- Primal decision iterate `x : ι → ℝ`. -/
  x : ι → ℝ
  /-- Auxiliary splitting iterate `z : κ → ℝ` associated with `A x = z`. -/
  z : κ → ℝ
  /-- Dual Lagrange multiplier iterate `y : κ → ℝ` associated with `A x = z`. -/
  y : κ → ℝ

section KKTAndSchur

/-- Direct `2 × 2` block quasi-definite KKT matrix of OSQP with diagonal augmentation weights
`ρ : κ → ℝ`, formed by `(P + σ • 1)` in block `(1, 1)`, `Aᵀ` and `A` off the diagonal, and
`-Matrix.diagonal (fun i ↦ (ρ i)⁻¹)` in block `(2, 2)`. -/
noncomputable def osqpKKTMatrix {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (P : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (σ : ℝ) (ρ : κ → ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks (P + σ • 1) Aᵀ A (-(Matrix.diagonal fun i ↦ (ρ i)⁻¹))
/-- Definitional expansion of `osqpKKTMatrix`. -/
theorem osqpKKTMatrix_def {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (P : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (σ : ℝ) (ρ : κ → ℝ) :
    osqpKKTMatrix P A σ ρ =
      Matrix.fromBlocks (P + σ • 1) Aᵀ A (-(Matrix.diagonal fun i ↦ (ρ i)⁻¹)) := rfl

/-- Direct `2 × 2` block quasi-definite KKT matrix of OSQP with scalar augmentation parameter
`ρ : ℝ`, having `-(ρ⁻¹ • 1)` in block `(2, 2)`. -/
noncomputable def osqpScalarKKTMatrix {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (P : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (σ ρ : ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks (P + σ • 1) Aᵀ A (-(ρ⁻¹ • 1))
/-- Definitional expansion of `osqpScalarKKTMatrix`. -/
theorem osqpScalarKKTMatrix_def {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (P : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (σ ρ : ℝ) :
    osqpScalarKKTMatrix P A σ ρ = Matrix.fromBlocks (P + σ • 1) Aᵀ A (-(ρ⁻¹ • 1)) := rfl

private lemma diagonal_const_eq_smul_one {κ : Type*} [DecidableEq κ] (c : ℝ) :
    Matrix.diagonal (fun _ : κ ↦ c) = c • (1 : Matrix κ κ ℝ) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Constant-weight specialization: `osqpKKTMatrix` with constant diagonal vector `fun _ ↦ ρ`
coincides with `osqpScalarKKTMatrix`. -/
@[simp] theorem osqpKKTMatrix_const {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (P : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (σ ρ : ℝ) :
    osqpKKTMatrix P A σ (fun _ ↦ ρ) = osqpScalarKKTMatrix P A σ ρ := by
  rw [osqpKKTMatrix_def, osqpScalarKKTMatrix_def, diagonal_const_eq_smul_one]

/-- Block matrix-vector product expansion for `osqpKKTMatrix` applied to `Sum.elim u v`. -/
theorem osqpKKTMatrix_mulVec_sumElim {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (P : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (σ : ℝ) (ρ : κ → ℝ)
    (u : ι → ℝ) (v : κ → ℝ) :
    osqpKKTMatrix P A σ ρ *ᵥ Sum.elim u v =
      Sum.elim ((P + σ • 1) *ᵥ u + Aᵀ *ᵥ v) (A *ᵥ u - fun i ↦ (ρ i)⁻¹ * v i) := by
  rw [osqpKKTMatrix_def, Matrix.fromBlocks_mulVec]
  have hinl : Sum.elim u v ∘ Sum.inl = u := rfl
  have hinr : Sum.elim u v ∘ Sum.inr = v := rfl
  have hdiag : (-(Matrix.diagonal fun i ↦ (ρ i)⁻¹)) *ᵥ v = -(fun i ↦ (ρ i)⁻¹ * v i) := by
    ext i; simp [Matrix.mulVec_diagonal]
  rw [hinl, hinr, hdiag, sub_eq_add_neg]

/-- The `2 × 2` OSQP KKT matrix `osqpKKTMatrix P A σ ρ` is symmetric if and only if `P` is
symmetric. -/
theorem isSymm_osqpKKTMatrix_iff {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {P : Matrix ι ι ℝ} (A : Matrix κ ι ℝ) (σ : ℝ) (ρ : κ → ℝ) :
    (osqpKKTMatrix P A σ ρ).IsSymm ↔ P.IsSymm := by
  rw [osqpKKTMatrix_def, Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_transpose, Matrix.transpose_neg,
    Matrix.diagonal_transpose]
  refine ⟨fun h ↦ add_right_cancel (b := σ • 1) ?_, fun hP ↦ by rw [hP.eq]⟩
  ext i j; exact congr_fun (congr_fun h (Sum.inl i)) (Sum.inl j)

/-- Right-hand side vector `Sum.elim (σ • s.x - q) (s.z - fun i ↦ (ρ i)⁻¹ * s.y i)` of the direct
OSQP KKT linear system. -/
noncomputable def osqpKKTRhs {ι κ : Type*} (q : ι → ℝ) (σ : ℝ) (ρ : κ → ℝ)
    (s : OsqpState ι κ) : ι ⊕ κ → ℝ :=
  Sum.elim (σ • s.x - q) (s.z - fun i ↦ (ρ i)⁻¹ * s.y i)
/-- Definitional expansion of `osqpKKTRhs`. -/
theorem osqpKKTRhs_def {ι κ : Type*} (q : ι → ℝ) (σ : ℝ) (ρ : κ → ℝ) (s : OsqpState ι κ) :
    osqpKKTRhs q σ ρ s = Sum.elim (σ • s.x - q) (s.z - fun i ↦ (ρ i)⁻¹ * s.y i) := rfl
/-- Evaluation of `osqpKKTRhs` on a primal block index `Sum.inl i`. -/
@[simp, grind =] theorem osqpKKTRhs_inl {ι κ : Type*} (q : ι → ℝ) (σ : ℝ) (ρ : κ → ℝ)
    (s : OsqpState ι κ) (i : ι) : osqpKKTRhs q σ ρ s (Sum.inl i) = σ * s.x i - q i := rfl
/-- Evaluation of `osqpKKTRhs` on a dual-slack block index `Sum.inr j`. -/
@[simp, grind =] theorem osqpKKTRhs_inr {ι κ : Type*} (q : ι → ℝ) (σ : ℝ) (ρ : κ → ℝ)
    (s : OsqpState ι κ) (j : κ) : osqpKKTRhs q σ ρ s (Sum.inr j) = s.z j - (ρ j)⁻¹ * s.y j := rfl
/-- Constant-weight specialization of `osqpKKTRhs`. -/
theorem osqpKKTRhs_const {ι κ : Type*} (q : ι → ℝ) (σ ρ : ℝ) (s : OsqpState ι κ) :
    osqpKKTRhs q σ (fun _ ↦ ρ) s = Sum.elim (σ • s.x - q) (s.z - ρ⁻¹ • s.y) := rfl

/-- Reduced Schur-complement coefficient matrix `P + σ • 1 + Aᵀ * Matrix.diagonal ρ * A` of the
indirect OSQP method. -/
noncomputable def osqpReducedMatrix {ι κ : Type*} [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (σ : ℝ) (ρ : κ → ℝ) : Matrix ι ι ℝ :=
  P + σ • 1 + Aᵀ * Matrix.diagonal ρ * A
/-- Definitional expansion of `osqpReducedMatrix`. -/
theorem osqpReducedMatrix_def {ι κ : Type*} [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (σ : ℝ) (ρ : κ → ℝ) :
    osqpReducedMatrix P A σ ρ = P + σ • 1 + Aᵀ * Matrix.diagonal ρ * A := rfl

/-- Constant-weight specialization of `osqpReducedMatrix`: when `ρ` is constant,
`osqpReducedMatrix P A σ (fun _ ↦ ρ) = P + σ • 1 + ρ • (Aᵀ * A)`. -/
theorem osqpReducedMatrix_const {ι κ : Type*} [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : Matrix ι ι ℝ) (A : Matrix κ ι ℝ) (σ ρ : ℝ) :
    osqpReducedMatrix P A σ (fun _ ↦ ρ) = P + σ • 1 + ρ • (Aᵀ * A) := by
  rw [osqpReducedMatrix_def, diagonal_const_eq_smul_one, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul]

/-- Whenever `P` is symmetric, `osqpReducedMatrix P A σ ρ` is symmetric. -/
theorem isSymm_osqpReducedMatrix {ι κ : Type*} [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {P : Matrix ι ι ℝ} (hP : P.IsSymm) (A : Matrix κ ι ℝ) (σ : ℝ) (ρ : κ → ℝ) :
    (osqpReducedMatrix P A σ ρ).IsSymm := by
  rw [osqpReducedMatrix_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add, hP.eq,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Reduced Schur-complement right-hand side vector
`σ • s.x - q + Aᵀ *ᵥ (Matrix.diagonal ρ *ᵥ s.z - s.y)` of the indirect OSQP linear system. -/
noncomputable def osqpReducedRhs {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (q : ι → ℝ) (A : Matrix κ ι ℝ) (σ : ℝ) (ρ : κ → ℝ) (s : OsqpState ι κ) : ι → ℝ :=
  σ • s.x - q + Aᵀ *ᵥ (Matrix.diagonal ρ *ᵥ s.z - s.y)
/-- Definitional expansion of `osqpReducedRhs`. -/
theorem osqpReducedRhs_def {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (q : ι → ℝ) (A : Matrix κ ι ℝ) (σ : ℝ) (ρ : κ → ℝ) (s : OsqpState ι κ) :
    osqpReducedRhs q A σ ρ s = σ • s.x - q + Aᵀ *ᵥ (Matrix.diagonal ρ *ᵥ s.z - s.y) := rfl

/-- For a constant scalar augmentation parameter `ρ`, the diagonal augmentation matrix
`Matrix.diagonal (fun _ ↦ ρ)` acts on `s.z` by scalar multiplication `ρ • s.z`. -/
theorem diagonal_const_mulVec_osqpState_z {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : ℝ) (s : OsqpState ι κ) : Matrix.diagonal (fun _ : κ ↦ ρ) *ᵥ s.z = ρ • s.z := by
  ext i; simp [Matrix.mulVec_diagonal]

/-- Constant-weight specialization of `osqpReducedRhs`: when `ϱ = ρ I`, the reduced
right-hand side simplifies to `σ • s.x - q + Aᵀ *ᵥ (ρ • s.z - s.y)`. -/
theorem osqpReducedRhs_const {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (q : ι → ℝ) (A : Matrix κ ι ℝ) (σ ρ : ℝ) (s : OsqpState ι κ) :
    osqpReducedRhs q A σ (fun _ ↦ ρ) s = σ • s.x - q + Aᵀ *ᵥ (ρ • s.z - s.y) := by
  rw [osqpReducedRhs_def, diagonal_const_mulVec_osqpState_z]

/-- The diagonal OSQP augmentation matrix `Matrix.diagonal ρ` is positive definite if and only if
every diagonal entry `ρ i` is strictly positive. -/
theorem posDef_osqpAugMatrix_iff {κ : Type*} [DecidableEq κ] {ρ : κ → ℝ} :
    (Matrix.diagonal ρ).PosDef ↔ ∀ i, 0 < ρ i := Matrix.posDef_diagonal_iff

/-- Positive definiteness of the indirect OSQP Schur-complement matrix: whenever `P` is positive
semidefinite, `σ > 0`, and `ρ i ≥ 0` for all `i`, `osqpReducedMatrix P A σ ρ` is positive
definite. -/
theorem posDef_osqpReducedMatrix {ι κ : Type*} [Finite ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    {A : Matrix κ ι ℝ} {σ : ℝ} (hσ : 0 < σ) {ρ : κ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) :
    (osqpReducedMatrix P A σ ρ).PosDef := by
  rw [osqpReducedMatrix_def]
  exact posDef_add_smul_one_add_transpose_mul_diagonal_mul hP hσ A hρ

/-- Nonsingularity (`IsUnit`) of `osqpReducedMatrix P A σ ρ` under `P.PosSemidef`, `σ > 0`, and
nonnegative weights `ρ i ≥ 0`. -/
theorem isUnit_osqpReducedMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    {A : Matrix κ ι ℝ} {σ : ℝ} (hσ : 0 < σ) {ρ : κ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) :
    IsUnit (osqpReducedMatrix P A σ ρ) :=
  (posDef_osqpReducedMatrix hP hσ hρ).isUnit

private lemma sumElim_eq_iff {ι κ α : Type*} {u r₁ : ι → α} {v r₂ : κ → α} :
    Sum.elim u v = Sum.elim r₁ r₂ ↔ u = r₁ ∧ v = r₂ :=
  ⟨fun h ↦ ⟨funext fun i ↦ congr_fun h (Sum.inl i), funext fun j ↦ congr_fun h (Sum.inr j)⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩

/-- General Schur-complement block elimination for `osqpKKTMatrix`: when `ρ i > 0` for all `i`,
`osqpKKTMatrix P A σ ρ *ᵥ Sum.elim u v = Sum.elim r₁ r₂` holds if and only if `u` solves the
reduced system `osqpReducedMatrix P A σ ρ *ᵥ u = r₁ + Aᵀ *ᵥ (Matrix.diagonal ρ *ᵥ r₂)` and
`v = Matrix.diagonal ρ *ᵥ (A *ᵥ u - r₂)`. -/
theorem osqpKKTMatrix_mulVec_sumElim_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {P : Matrix ι ι ℝ} {A : Matrix κ ι ℝ} {σ : ℝ} {ρ : κ → ℝ}
    (hρ : ∀ i, 0 < ρ i) {u r₁ : ι → ℝ} {v r₂ : κ → ℝ} :
    osqpKKTMatrix P A σ ρ *ᵥ Sum.elim u v = Sum.elim r₁ r₂ ↔
      osqpReducedMatrix P A σ ρ *ᵥ u = r₁ + Aᵀ *ᵥ (Matrix.diagonal ρ *ᵥ r₂) ∧
        v = Matrix.diagonal ρ *ᵥ (A *ᵥ u - r₂) := by
  rw [osqpKKTMatrix_mulVec_sumElim, sumElim_eq_iff]
  have hv_iff : (A *ᵥ u - fun i ↦ (ρ i)⁻¹ * v i) = r₂ ↔
      v = Matrix.diagonal ρ *ᵥ (A *ᵥ u - r₂) := by
    constructor
    · intro h2; ext i; have hi := congr_fun h2 i; have hρi : ρ i ≠ 0 := (hρ i).ne'
      simp only [Pi.sub_apply, Matrix.mulVec_diagonal] at hi ⊢
      have hmul : (ρ i)⁻¹ * v i = (A *ᵥ u) i - r₂ i := by linarith
      calc v i = ρ i * ((ρ i)⁻¹ * v i) := by field_simp [hρi]
        _ = ρ i * ((A *ᵥ u) i - r₂ i) := by rw [hmul]
    · intro hv; ext i; have hi := congr_fun hv i; have hρi : ρ i ≠ 0 := (hρ i).ne'
      simp only [Pi.sub_apply, Matrix.mulVec_diagonal] at hi ⊢; rw [hi]; field_simp [hρi]; ring
  rw [hv_iff]
  refine and_congr_left fun hv ↦ ?_
  rw [hv, osqpReducedMatrix_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  constructor
  · intro h1; ext i; have hi := congr_fun h1 i
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith
  · intro h1; ext i; have hi := congr_fun h1 i
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith

/-- Exact Schur-complement equivalence between the direct `2 × 2` OSQP KKT system (together with
the auxiliary update `z̃ = z^k + ϱ⁻¹ (ν - y^k)`) and the indirect reduced system
`(P + σ I + Aᵀ ϱ A) x̃ = σ x^k - q + Aᵀ (ϱ z^k - y^k)` with `z̃ = A x̃` and
`ν = ϱ (A x̃ - z^k) + y^k`, valid whenever `ρ i > 0` for all `i`. -/
theorem osqpKKTMatrix_mulVec_iff_reduced {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {P : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix κ ι ℝ}
    {σ : ℝ} {ρ : κ → ℝ} (hρ : ∀ i, 0 < ρ i) {s : OsqpState ι κ}
    {xTilde : ι → ℝ} {zTilde ν : κ → ℝ} :
    (osqpKKTMatrix P A σ ρ *ᵥ Sum.elim xTilde ν = osqpKKTRhs q σ ρ s ∧
        zTilde = s.z + fun i ↦ (ρ i)⁻¹ * (ν i - s.y i)) ↔
      (osqpReducedMatrix P A σ ρ *ᵥ xTilde = osqpReducedRhs q A σ ρ s ∧
        zTilde = A *ᵥ xTilde ∧
        ν = Matrix.diagonal ρ *ᵥ (A *ᵥ xTilde - s.z) + s.y) := by
  rw [osqpKKTRhs_def, osqpKKTMatrix_mulVec_sumElim_iff hρ]
  have hrhs_diag :
      Matrix.diagonal ρ *ᵥ (s.z - fun i ↦ (ρ i)⁻¹ * s.y i) = Matrix.diagonal ρ *ᵥ s.z - s.y := by
    ext i; have hρi : ρ i ≠ 0 := (hρ i).ne'
    simp only [Pi.sub_apply, Matrix.mulVec_diagonal]; field_simp [hρi]
  have hν_eq : Matrix.diagonal ρ *ᵥ (A *ᵥ xTilde - (s.z - fun i ↦ (ρ i)⁻¹ * s.y i)) =
      Matrix.diagonal ρ *ᵥ (A *ᵥ xTilde - s.z) + s.y := by
    ext i; have hρi : ρ i ≠ 0 := (hρ i).ne'
    simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec_diagonal]; field_simp [hρi]; ring
  rw [hrhs_diag, ← osqpReducedRhs_def, hν_eq]
  have hz_from_ν : ν = Matrix.diagonal ρ *ᵥ (A *ᵥ xTilde - s.z) + s.y →
      s.z + (fun i ↦ (ρ i)⁻¹ * (ν i - s.y i)) = A *ᵥ xTilde := by
    intro hν; ext i; have hi := congr_fun hν i; have hρi : ρ i ≠ 0 := (hρ i).ne'
    simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVec_diagonal] at hi ⊢
    rw [hi]; field_simp [hρi]; ring
  exact ⟨fun ⟨⟨hred, hν⟩, hz⟩ ↦ ⟨hred, hz.trans (hz_from_ν hν), hν⟩,
    fun ⟨hred, hz, hν⟩ ↦ ⟨⟨hred, hν⟩, hz.trans (hz_from_ν hν).symm⟩⟩

private lemma mulVec_inv_mulVec_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) (b : n → ℝ) : M *ᵥ (M⁻¹ *ᵥ b) = b := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

private lemma mulVec_eq_iff_eq_inv_mulVec_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsUnit M) (x b : n → ℝ) : M *ᵥ x = b ↔ x = M⁻¹ *ᵥ b := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ mulVec_inv_mulVec_eq hM b⟩
  rw [← hx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Unconditional unique solvability of the quasi-definite OSQP KKT system: whenever `P` is
positive semidefinite, `σ > 0`, and `ρ i > 0` for all `i`, `osqpKKTMatrix P A σ ρ *ᵥ w = rhs`
admits a unique solution `w : ι ⊕ κ → ℝ` for every right-hand side `rhs`. -/
theorem existsUnique_osqpKKT_solution {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    {A : Matrix κ ι ℝ} {σ : ℝ} (hσ : 0 < σ) {ρ : κ → ℝ} (hρ : ∀ i, 0 < ρ i)
    (rhs : ι ⊕ κ → ℝ) : ∃! w : ι ⊕ κ → ℝ, osqpKKTMatrix P A σ ρ *ᵥ w = rhs := by
  have hR_unit : IsUnit (osqpReducedMatrix P A σ ρ) :=
    isUnit_osqpReducedMatrix hP hσ (fun i ↦ (hρ i).le)
  let r₁ : ι → ℝ := rhs ∘ Sum.inl
  let r₂ : κ → ℝ := rhs ∘ Sum.inr
  let u₀ : ι → ℝ := (osqpReducedMatrix P A σ ρ)⁻¹ *ᵥ (r₁ + Aᵀ *ᵥ (Matrix.diagonal ρ *ᵥ r₂))
  let v₀ : κ → ℝ := Matrix.diagonal ρ *ᵥ (A *ᵥ u₀ - r₂)
  refine ⟨Sum.elim u₀ v₀, ?_, ?_⟩
  · dsimp only
    rw [show rhs = Sum.elim r₁ r₂ from (Sum.elim_comp_inl_inr rhs).symm,
      osqpKKTMatrix_mulVec_sumElim_iff hρ]
    exact ⟨mulVec_inv_mulVec_eq hR_unit _, rfl⟩
  · intro w hw
    have hw_elim : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := (Sum.elim_comp_inl_inr w).symm
    rw [hw_elim, show rhs = Sum.elim r₁ r₂ from (Sum.elim_comp_inl_inr rhs).symm,
      osqpKKTMatrix_mulVec_sumElim_iff hρ,
      mulVec_eq_iff_eq_inv_mulVec_of_isUnit hR_unit] at hw
    obtain ⟨hu, hv⟩ := hw
    have hu_eq : w ∘ Sum.inl = u₀ := hu
    have hv_eq : w ∘ Sum.inr = v₀ := by rw [hv, hu_eq]
    rw [hw_elim, hu_eq, hv_eq]

/-- Nonsingularity (`IsUnit`) of the quasi-definite `2 × 2` block matrix `osqpKKTMatrix P A σ ρ`
whenever `P` is positive semidefinite, `σ > 0`, and `ρ i > 0` for all `i`. -/
theorem isUnit_osqpKKTMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    {A : Matrix κ ι ℝ} {σ : ℝ} (hσ : 0 < σ) {ρ : κ → ℝ} (hρ : ∀ i, 0 < ρ i) :
    IsUnit (osqpKKTMatrix P A σ ρ) := by
  set K := osqpKKTMatrix P A σ ρ
  let col : (ι ⊕ κ) → (ι ⊕ κ) → ℝ := fun j ↦
    (existsUnique_osqpKKT_solution hP (A := A) hσ hρ (Pi.single j 1)).choose
  have hcol : ∀ j, K *ᵥ col j = Pi.single j 1 := fun j ↦
    (existsUnique_osqpKKT_solution hP (A := A) hσ hρ (Pi.single j 1)).choose_spec.1
  let M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := fun i j ↦ col j i
  have hKM : K * M = 1 := by
    ext i j; change (K *ᵥ col j) i = (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) i j
    rw [hcol j, Matrix.one_apply, Pi.single_apply, eq_comm]
  exact ⟨⟨K, M, hKM, mul_eq_one_comm.mp hKM⟩, rfl⟩

/-- Nonsingularity (`IsUnit`) of the scalar-parameter OSQP KKT matrix `osqpScalarKKTMatrix P A σ ρ`
whenever `P` is positive semidefinite, `σ > 0`, and `ρ > 0`. -/
theorem isUnit_osqpScalarKKTMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    {A : Matrix κ ι ℝ} {σ : ℝ} (hσ : 0 < σ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsUnit (osqpScalarKKTMatrix P A σ ρ) := by
  rw [← osqpKKTMatrix_const]; exact isUnit_osqpKKTMatrix hP hσ (fun _ ↦ hρ)

/-- Unconditional unique solvability of `osqpScalarKKTMatrix P A σ ρ *ᵥ w = rhs` whenever `P` is
positive semidefinite, `σ > 0`, and `ρ > 0`. -/
theorem existsUnique_osqpScalarKKT_solution {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    {A : Matrix κ ι ℝ} {σ : ℝ} (hσ : 0 < σ) {ρ : ℝ} (hρ : 0 < ρ)
    (rhs : ι ⊕ κ → ℝ) : ∃! w : ι ⊕ κ → ℝ, osqpScalarKKTMatrix P A σ ρ *ᵥ w = rhs := by
  simpa only [osqpKKTMatrix_const] using existsUnique_osqpKKT_solution hP hσ (fun _ : κ ↦ hρ) rhs

/-- Over-relaxation, Euclidean box projection, and dual multiplier update of OSQP from current
state `s : OsqpState ι κ` and auxiliary pair `(xTilde, zTilde)`:
- `x^{k+1} = γ • xTilde + (1 - γ) • s.x`,
- `z^{k+1} = clampBox l u (γ • zTilde + (1 - γ) • s.z + fun i ↦ (ρ i)⁻¹ * s.y i)`,
- `y^{k+1} = s.y + fun i ↦ ρ i * (γ * zTilde i + (1 - γ) * s.z i - z^{k+1}_i)`. -/
noncomputable def osqpRelaxProjectDual {ι κ : Type*} (l u : κ → ℝ) (γ : ℝ) (ρ : κ → ℝ)
    (s : OsqpState ι κ) (xTilde : ι → ℝ) (zTilde : κ → ℝ) : OsqpState ι κ :=
  let zNext := AugmentedLagrangian.clampBox l u
    (γ • zTilde + (1 - γ) • s.z + fun i ↦ (ρ i)⁻¹ * s.y i)
  { x := γ • xTilde + (1 - γ) • s.x
    z := zNext
    y := s.y + fun i ↦ ρ i * (γ * zTilde i + (1 - γ) * s.z i - zNext i) }
/-- Definitional expansion of `osqpRelaxProjectDual`. -/
theorem osqpRelaxProjectDual_def {ι κ : Type*} (l u : κ → ℝ) (γ : ℝ) (ρ : κ → ℝ)
    (s : OsqpState ι κ) (xTilde : ι → ℝ) (zTilde : κ → ℝ) :
    osqpRelaxProjectDual l u γ ρ s xTilde zTilde =
      let zNext := AugmentedLagrangian.clampBox l u
        (γ • zTilde + (1 - γ) • s.z + fun i ↦ (ρ i)⁻¹ * s.y i)
      { x := γ • xTilde + (1 - γ) • s.x
        z := zNext
        y := s.y + fun i ↦ ρ i * (γ * zTilde i + (1 - γ) * s.z i - zNext i) } := rfl
/-- Primal `x`-field projection of `osqpRelaxProjectDual`. -/
@[simp, grind =] theorem osqpRelaxProjectDual_x {ι κ : Type*} (l u : κ → ℝ) (γ : ℝ) (ρ : κ → ℝ)
    (s : OsqpState ι κ) (xTilde : ι → ℝ) (zTilde : κ → ℝ) :
    (osqpRelaxProjectDual l u γ ρ s xTilde zTilde).x = γ • xTilde + (1 - γ) • s.x := rfl
/-- Auxiliary `z`-field projection of `osqpRelaxProjectDual`. -/
@[simp, grind =] theorem osqpRelaxProjectDual_z {ι κ : Type*} (l u : κ → ℝ) (γ : ℝ) (ρ : κ → ℝ)
    (s : OsqpState ι κ) (xTilde : ι → ℝ) (zTilde : κ → ℝ) :
    (osqpRelaxProjectDual l u γ ρ s xTilde zTilde).z =
      AugmentedLagrangian.clampBox l u
        (γ • zTilde + (1 - γ) • s.z + fun i ↦ (ρ i)⁻¹ * s.y i) := rfl
/-- Dual `y`-field projection of `osqpRelaxProjectDual`. -/
@[simp, grind =] theorem osqpRelaxProjectDual_y {ι κ : Type*} (l u : κ → ℝ) (γ : ℝ) (ρ : κ → ℝ)
    (s : OsqpState ι κ) (xTilde : ι → ℝ) (zTilde : κ → ℝ) :
    (osqpRelaxProjectDual l u γ ρ s xTilde zTilde).y =
      s.y + fun i ↦ ρ i * (γ * zTilde i + (1 - γ) * s.z i -
        AugmentedLagrangian.clampBox l u
          (γ • zTilde + (1 - γ) • s.z + fun j ↦ (ρ j)⁻¹ * s.y j) i) := rfl

/-- Whenever `l ≤ u`, the updated slack iterate `(osqpRelaxProjectDual l u γ ρ s xTilde zTilde).z`
lies in `osqpBoxSet l u`. -/
theorem osqpRelaxProjectDual_z_mem_osqpBoxSet {ι κ : Type*} {l u : κ → ℝ} (hlu : l ≤ u)
    (γ : ℝ) (ρ : κ → ℝ) (s : OsqpState ι κ) (xTilde : ι → ℝ) (zTilde : κ → ℝ) :
    (osqpRelaxProjectDual l u γ ρ s xTilde zTilde).z ∈ osqpBoxSet l u :=
  clampBox_mem_osqpBoxSet hlu _

/-- Single iteration of the direct OSQP algorithm solving the `2 × 2` scalar-augmentation KKT
system via `(osqpScalarKKTMatrix P A σ ρ)⁻¹ *ᵥ osqpKKTRhs q σ (fun _ ↦ ρ) s`, recovering
`z̃ = z^k + ρ⁻¹ (ν - y^k)`, and applying `osqpRelaxProjectDual`. -/
noncomputable def osqpDirectStep {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (P : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κ ι ℝ)
    (l u : κ → ℝ) (σ γ ρ : ℝ) (s : OsqpState ι κ) : OsqpState ι κ :=
  let sol := (osqpScalarKKTMatrix P A σ ρ)⁻¹ *ᵥ osqpKKTRhs q σ (fun _ ↦ ρ) s
  let xTilde := sol ∘ Sum.inl
  let ν := sol ∘ Sum.inr
  let zTilde := s.z + fun i ↦ ρ⁻¹ * (ν i - s.y i)
  osqpRelaxProjectDual l u γ (fun _ ↦ ρ) s xTilde zTilde
/-- Definitional expansion of `osqpDirectStep`. -/
theorem osqpDirectStep_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (P : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κ ι ℝ)
    (l u : κ → ℝ) (σ γ ρ : ℝ) (s : OsqpState ι κ) :
    osqpDirectStep P q A l u σ γ ρ s =
      let sol := (osqpScalarKKTMatrix P A σ ρ)⁻¹ *ᵥ osqpKKTRhs q σ (fun _ ↦ ρ) s
      let xTilde := sol ∘ Sum.inl
      let ν := sol ∘ Sum.inr
      let zTilde := s.z + fun i ↦ ρ⁻¹ * (ν i - s.y i)
      osqpRelaxProjectDual l u γ (fun _ ↦ ρ) s xTilde zTilde := rfl

/-- Whenever `l ≤ u`, the updated slack iterate `(osqpDirectStep P q A l u σ γ ρ s).z` lies in
`osqpBoxSet l u`. -/
theorem osqpDirectStep_z_mem_osqpBoxSet {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (P : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κ ι ℝ)
    {l u : κ → ℝ} (hlu : l ≤ u) (σ γ ρ : ℝ) (s : OsqpState ι κ) :
    (osqpDirectStep P q A l u σ γ ρ s).z ∈ osqpBoxSet l u :=
  osqpRelaxProjectDual_z_mem_osqpBoxSet hlu _ _ _ _ _

/-- Single iteration of the indirect OSQP algorithm with diagonal augmentation weights `ρ : κ → ℝ`,
solving `(osqpReducedMatrix P A σ ρ)⁻¹ *ᵥ osqpReducedRhs q A σ ρ s`, setting `z̃ = A *ᵥ x̃`, and
applying `osqpRelaxProjectDual`. -/
noncomputable def osqpIndirectStep {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (P : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κ ι ℝ)
    (l u : κ → ℝ) (σ γ : ℝ) (ρ : κ → ℝ) (s : OsqpState ι κ) : OsqpState ι κ :=
  let xTilde := (osqpReducedMatrix P A σ ρ)⁻¹ *ᵥ osqpReducedRhs q A σ ρ s
  osqpRelaxProjectDual l u γ ρ s xTilde (A *ᵥ xTilde)
/-- Definitional expansion of `osqpIndirectStep`. -/
theorem osqpIndirectStep_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (P : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κ ι ℝ)
    (l u : κ → ℝ) (σ γ : ℝ) (ρ : κ → ℝ) (s : OsqpState ι κ) :
    osqpIndirectStep P q A l u σ γ ρ s =
      let xTilde := (osqpReducedMatrix P A σ ρ)⁻¹ *ᵥ osqpReducedRhs q A σ ρ s
      osqpRelaxProjectDual l u γ ρ s xTilde (A *ᵥ xTilde) := rfl

/-- Whenever `l ≤ u`, the updated slack iterate `(osqpIndirectStep P q A l u σ γ ρ s).z` lies in
`osqpBoxSet l u`. -/
theorem osqpIndirectStep_z_mem_osqpBoxSet {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (P : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix κ ι ℝ)
    {l u : κ → ℝ} (hlu : l ≤ u) (σ γ : ℝ) (ρ : κ → ℝ) (s : OsqpState ι κ) :
    (osqpIndirectStep P q A l u σ γ ρ s).z ∈ osqpBoxSet l u :=
  osqpRelaxProjectDual_z_mem_osqpBoxSet hlu _ _ _ _ _

/-- Exact equivalence of the direct and indirect OSQP iterations: whenever `P` is positive
semidefinite, `σ > 0`, and `ρ > 0`, `osqpDirectStep P q A l u σ γ ρ s` produces the exact same
next `OsqpState` as `osqpIndirectStep P q A l u σ γ (fun _ ↦ ρ) s`. -/
theorem osqpDirectStep_eq_osqpIndirectStep {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (q : ι → ℝ) (A : Matrix κ ι ℝ) (l u : κ → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (γ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (s : OsqpState ι κ) :
    osqpDirectStep P q A l u σ γ ρ s = osqpIndirectStep P q A l u σ γ (fun _ ↦ ρ) s := by
  let ρVec : κ → ℝ := fun _ ↦ ρ
  have hρVec : ∀ i, 0 < ρVec i := fun _ ↦ hρ
  have hK_unit : IsUnit (osqpScalarKKTMatrix P A σ ρ) := isUnit_osqpScalarKKTMatrix hP hσ hρ
  have hR_unit : IsUnit (osqpReducedMatrix P A σ ρVec) :=
    isUnit_osqpReducedMatrix hP hσ (fun _ ↦ hρ.le)
  let sol := (osqpScalarKKTMatrix P A σ ρ)⁻¹ *ᵥ osqpKKTRhs q σ ρVec s
  let xTilde₁ := sol ∘ Sum.inl
  let ν₁ := sol ∘ Sum.inr
  let zTilde₁ := s.z + fun i ↦ ρ⁻¹ * (ν₁ i - s.y i)
  have hK_sol : osqpKKTMatrix P A σ ρVec *ᵥ Sum.elim xTilde₁ ν₁ = osqpKKTRhs q σ ρVec s := by
    rw [show Sum.elim xTilde₁ ν₁ = sol from Sum.elim_comp_inl_inr sol,
      show osqpKKTMatrix P A σ ρVec = osqpScalarKKTMatrix P A σ ρ from osqpKKTMatrix_const P A σ ρ]
    exact mulVec_inv_mulVec_eq hK_unit _
  obtain ⟨hred, hz₁, -⟩ := (osqpKKTMatrix_mulVec_iff_reduced hρVec).mp ⟨hK_sol, rfl⟩
  have hz₁' : zTilde₁ = A *ᵥ xTilde₁ := hz₁
  have hx₁ : xTilde₁ = (osqpReducedMatrix P A σ ρVec)⁻¹ *ᵥ osqpReducedRhs q A σ ρVec s :=
    (mulVec_eq_iff_eq_inv_mulVec_of_isUnit hR_unit xTilde₁ _).mp hred
  rw [osqpDirectStep_def, osqpIndirectStep_def]
  change osqpRelaxProjectDual l u γ ρVec s xTilde₁ zTilde₁ =
    osqpRelaxProjectDual l u γ ρVec s
      ((osqpReducedMatrix P A σ ρVec)⁻¹ *ᵥ osqpReducedRhs q A σ ρVec s)
      (A *ᵥ ((osqpReducedMatrix P A σ ρVec)⁻¹ *ᵥ osqpReducedRhs q A σ ρVec s))
  rw [hz₁', hx₁]

end KKTAndSchur

/-! ### 3. Conjugate Direction and Conjugate Gradient Background -/

section ConjugateDirectionBackground

/-- Every linear system `Abar *ᵥ x = bbar` with positive-definite coefficient matrix `Abar` admits
a unique solution `x : ι → ℝ`. -/
theorem existsUnique_posDef_mulVec_eq {ι : Type*} [Fintype ι] {Abar : Matrix ι ι ℝ}
    (hA : Abar.PosDef) (bbar : ι → ℝ) : ∃! x : ι → ℝ, Abar *ᵥ x = bbar := by
  classical
  refine ⟨Abar⁻¹ *ᵥ bbar, mulVec_inv_mulVec_eq hA.isUnit bbar, fun x hx ↦ ?_⟩
  exact (mulVec_eq_iff_eq_inv_mulVec_of_isUnit hA.isUnit x bbar).mp hx

/-- Closed-form inverse characterization of the unique solution to `Abar *ᵥ x = bbar` under
`Abar.PosDef`: `Abar *ᵥ x = bbar` holds if and only if `x = Abar⁻¹ *ᵥ bbar`. -/
theorem posDef_mulVec_eq_iff_eq_inv_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Abar : Matrix ι ι ℝ} (hA : Abar.PosDef) (x bbar : ι → ℝ) :
    Abar *ᵥ x = bbar ↔ x = Abar⁻¹ *ᵥ bbar :=
  mulVec_eq_iff_eq_inv_mulVec_of_isUnit hA.isUnit x bbar

/-- Finite-step convergence of the Conjugate Direction Method in at most `n` steps: for any
positive-definite matrix `Abar : Matrix (Fin n) (Fin n) ℝ`, right-hand side `bbar : Fin n → ℝ`,
`Abar`-conjugate direction family `p : Fin n → Fin n → ℝ`, and initial vector `x₀ : Fin n → ℝ`,
the iterate sequence `cdIterate Abar bbar p x₀` reaches the exact solution `Abar⁻¹ *ᵥ bbar` by step
`n` and remains absorbed at `Abar⁻¹ *ᵥ bbar` from some step `k ≤ n` onward. -/
theorem conjugateDirection_converges_at_most_n_steps {n : ℕ}
    {Abar : Matrix (Fin n) (Fin n) ℝ} (hA : Abar.PosDef) (bbar : Fin n → ℝ)
    {p : Fin n → Fin n → ℝ} (hp : Abar.IsConjugateDirections p) (x₀ : Fin n → ℝ) :
    cdIterate Abar bbar p x₀ n = Abar⁻¹ *ᵥ bbar ∧
      Abar *ᵥ cdIterate Abar bbar p x₀ n = bbar ∧
      ∃ k ≤ n, ∀ j ≥ k, cdIterate Abar bbar p x₀ j = Abar⁻¹ *ᵥ bbar := by
  have hinv : cdIterate Abar bbar p x₀ n = Abar⁻¹ *ᵥ bbar :=
    cdIterate_fin_eq_inv_mulVec hA bbar hp x₀
  have hsol : Abar *ᵥ cdIterate Abar bbar p x₀ n = bbar := mulVec_cdIterate_fin hA bbar hp x₀
  exact ⟨hinv, hsol, n, le_rfl, fun _ hj ↦ (cdIterate_eq_of_mulVec_eq hsol hj).trans hinv⟩

/-- Specialization of `conjugateDirection_converges_at_most_n_steps` to the indirect OSQP reduced
system `osqpReducedMatrix P A σ ρ *ᵥ x̃ = osqpReducedRhs q A σ ρ s` on `Fin n → ℝ`: along any
`(osqpReducedMatrix P A σ ρ)`-conjugate family `d`, `cdIterate` computes the exact indirect primal
auxiliary vector `(osqpReducedMatrix P A σ ρ)⁻¹ *ᵥ osqpReducedRhs q A σ ρ s` in `n` steps. -/
theorem cdIterate_osqpReducedMatrix_fin {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    {σ : ℝ} (hσ : 0 < σ) {ρ : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (s : OsqpState (Fin n) (Fin m))
    {d : Fin n → Fin n → ℝ} (hd : (osqpReducedMatrix P A σ ρ).IsConjugateDirections d)
    (x₀ : Fin n → ℝ) :
    cdIterate (osqpReducedMatrix P A σ ρ) (osqpReducedRhs q A σ ρ s) d x₀ n =
      (osqpReducedMatrix P A σ ρ)⁻¹ *ᵥ osqpReducedRhs q A σ ρ s :=
  (conjugateDirection_converges_at_most_n_steps
    (posDef_osqpReducedMatrix hP hσ hρ) (osqpReducedRhs q A σ ρ s) hd x₀).1

/-- Summary properties of the Hestenes–Stiefel Conjugate Gradient Method on `Fin n → ℝ` under
`Abar.PosDef`:
1. at every step `k`, `(cgIter Abar bbar x₀ k).r` equals the linear residual
   `Abar *ᵥ (cgIter Abar bbar x₀ k).x - bbar`;
2. while all residuals up to `m` are nonzero, the search directions
   `fun k : Fin m ↦ (cgIter Abar bbar x₀ k.1).p` form an `Abar`-conjugate family;
3. by step `n`, the residual vanishes and `(cgIter Abar bbar x₀ n).x = Abar⁻¹ *ᵥ bbar`. -/
theorem conjugateGradient_residual_conjugate_and_converges {n : ℕ}
    {Abar : Matrix (Fin n) (Fin n) ℝ} (hA : Abar.PosDef) (bbar x₀ : Fin n → ℝ) :
    (∀ k, (cgIter Abar bbar x₀ k).r = Abar *ᵥ (cgIter Abar bbar x₀ k).x - bbar) ∧
      (∀ m, (∀ k < m, (cgIter Abar bbar x₀ k).r ≠ 0) →
        Abar.IsConjugateDirections (fun k : Fin m ↦ (cgIter Abar bbar x₀ k.1).p)) ∧
      (cgIter Abar bbar x₀ n).r = 0 ∧
      (cgIter Abar bbar x₀ n).x = Abar⁻¹ *ᵥ bbar :=
  ⟨cgIter_r_eq_residual Abar bbar x₀, fun _ hr ↦ isConjugateDirections_cgIter_p hA hr,
    cgIter_fin_r_eq_zero hA bbar x₀, cgIter_fin_x_eq_inv_mulVec hA bbar x₀⟩

end ConjugateDirectionBackground

/-! ### 4. Concrete Two-Dimensional Instantiation and Sharpness Checks (`Fin 2`) -/

section Fin2Witnesses

/-- Concrete two-dimensional (`Fin 2`) non-degenerate OSQP benchmark with singular positive
semidefinite Hessian `P = Matrix.of ![![1, 1], ![1, 1]]` (`P.PosSemidef ∧ ¬ P.PosDef`), `A = 1`,
`q = ![-8, -1]`, box `[0, 2]²`, parameters `σ = 1`, `γ = 1 ∈ (0, 2)`, `ρ = 1`, and initial state
`s₀ = ⟨![1, 0], ![0, 1], ![1, 2]⟩`, verifying:
- `osqpDirectStep` and `osqpIndirectStep` both evaluate to the exact state
  `⟨![3, -1], ![2, 1], ![2, 0]⟩` (actively clamping coordinate `0` while keeping coordinate `1`
  strictly interior), and
- both `cdIterate` along `d = ![![1, 0], ![1, -3]]` and `cgIter` solve the reduced Schur system for
  `x̃ = ![3, -1]` in two steps. -/
theorem osqpBackground_fin2_witness :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
    let q : Fin 2 → ℝ := ![-8, -1]
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let l : Fin 2 → ℝ := ![0, 0]
    let u : Fin 2 → ℝ := ![2, 2]
    let s₀ : OsqpState (Fin 2) (Fin 2) := ⟨![1, 0], ![0, 1], ![1, 2]⟩
    let s₁ : OsqpState (Fin 2) (Fin 2) := ⟨![3, -1], ![2, 1], ![2, 0]⟩
    let R := osqpReducedMatrix P A 1 (fun _ ↦ 1)
    let rhs := osqpReducedRhs q A 1 (fun _ ↦ 1) s₀
    let d : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![1, -3]]
    P.PosSemidef ∧ ¬ P.PosDef ∧ R.PosDef ∧ R.IsConjugateDirections d ∧
      osqpDirectStep P q A l u 1 1 1 s₀ = s₁ ∧
      osqpIndirectStep P q A l u 1 1 (fun _ ↦ 1) s₀ = s₁ ∧
      s₁.z ∈ osqpBoxSet l u ∧
      cdIterate R rhs d 0 2 = ![3, -1] ∧
      (cgIter R rhs 0 2).x = ![3, -1] := by
  intro P q A l u s₀ s₁ R rhs d
  have hP : P.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [P]) fun x ↦ ?_
    have hquad : star x ⬝ᵥ (P *ᵥ x) = (x 0 + x 1) ^ 2 := by
      simp only [P, star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hquad]; exact sq_nonneg _
  have hnot_pd : ¬ P.PosDef := by
    intro hpd
    have hne : ![(1 : ℝ), -1] ≠ 0 := fun h0 ↦ by have h := congr_fun h0 0; norm_num at h
    have hpos := hpd.dotProduct_mulVec_pos hne
    have hzero : star ![(1 : ℝ), -1] ⬝ᵥ (P *ᵥ ![(1 : ℝ), -1]) = 0 := by
      norm_num [P, dotProduct, mulVec, Fin.sum_univ_two]
    linarith
  have hR_pd : R.PosDef := posDef_osqpReducedMatrix hP zero_lt_one (fun _ ↦ zero_le_one)
  have hR_eq : R = Matrix.of ![![(3 : ℝ), 1], ![1, 3]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, osqpReducedMatrix_def, P, A] <;> norm_num
  have hrhs_eq : rhs = ![(8 : ℝ), 0] := by
    ext i; fin_cases i
    · simp [rhs, osqpReducedRhs_def, q, A, s₀]
    · simp [rhs, osqpReducedRhs_def, q, A, s₀]; norm_num
  have hd : R.IsConjugateDirections d := by
    rw [Matrix.IsConjugateDirections, PaperLib.Matrix.isConjugateDirections_iff]
    refine ⟨fun k ↦ by fin_cases k <;> (intro h0; have h := congr_fun h0 0; norm_num [d] at h), ?_⟩
    intro i j hij; rw [hR_eq]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | norm_num [d, dotProduct, mulVec, Fin.sum_univ_two]
  have hxTilde : R⁻¹ *ᵥ rhs = ![(3 : ℝ), -1] := by
    refine ((posDef_mulVec_eq_iff_eq_inv_mulVec hR_pd ![(3 : ℝ), -1] rhs).mp ?_).symm
    rw [hR_eq, hrhs_eq]; ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  have hind : osqpIndirectStep P q A l u 1 1 (fun _ ↦ 1) s₀ = s₁ := by
    rw [osqpIndirectStep_def]
    change osqpRelaxProjectDual l u 1 (fun _ ↦ 1) s₀ (R⁻¹ *ᵥ rhs) (A *ᵥ (R⁻¹ *ᵥ rhs)) = s₁
    rw [hxTilde]
    ext i <;> fin_cases i <;>
      simp only [osqpRelaxProjectDual_x, osqpRelaxProjectDual_z, osqpRelaxProjectDual_y,
        AugmentedLagrangian.clampBox_def, A, l, u, s₀, s₁, one_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] <;>
      norm_num
  have hdir : osqpDirectStep P q A l u 1 1 1 s₀ = s₁ := by
    rw [osqpDirectStep_eq_osqpIndirectStep hP q A l u zero_lt_one 1 zero_lt_one s₀, hind]
  have hz_mem : s₁.z ∈ osqpBoxSet l u := by
    rw [← hind]
    exact osqpIndirectStep_z_mem_osqpBoxSet P q A (fun i ↦ by fin_cases i <;> norm_num [l, u])
      1 1 (fun _ ↦ 1) s₀
  have hcd : cdIterate R rhs d 0 2 = ![(3 : ℝ), -1] := by
    rw [(conjugateDirection_converges_at_most_n_steps hR_pd rhs hd 0).1, hxTilde]
  have hcg : (cgIter R rhs 0 2).x = ![(3 : ℝ), -1] := by
    rw [(conjugateGradient_residual_conjugate_and_converges hR_pd rhs 0).2.2.2, hxTilde]
  exact ⟨hP, hnot_pd, hR_pd, hd, hdir, hind, hz_mem, hcd, hcg⟩

/-- Hypothesis-sharpness witness on `Fin 2`: when `σ = 0` (violating `0 < σ`), a positive
semidefinite Hessian `P = 0` and constraint matrix `A = 0` with `ρ = 1` yield
`osqpReducedMatrix P A 0 (fun _ ↦ 1) = 0`, which fails `Matrix.PosDef` and `IsUnit`. -/
theorem not_posDef_osqpReducedMatrix_zero_sigma_fin2 :
    ¬ (osqpReducedMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ) 0
        (fun _ ↦ 1)).PosDef ∧
      ¬ IsUnit (osqpReducedMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ) 0
        (fun _ ↦ 1)) := by
  have hzero : osqpReducedMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ) 0
      (fun _ ↦ 1) = 0 := by simp [osqpReducedMatrix_def]
  rw [hzero]
  refine ⟨fun hpd ↦ ?_, not_isUnit_zero⟩
  have hne : ![(1 : ℝ), 0] ≠ 0 := fun h0 ↦ by have h := congr_fun h0 0; norm_num at h
  have hpos := hpd.dotProduct_mulVec_pos hne
  simp at hpos

end Fin2Witnesses

end Papers.arxiv_2503_05941
