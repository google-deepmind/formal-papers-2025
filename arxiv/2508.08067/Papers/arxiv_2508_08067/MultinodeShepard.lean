module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Dell'Accio, Filomena Di Tommaso,
   Ilde Ferrara, "The univariate multinode Shepard method for the Caputo fractional derivatives:
   from Approximation to the solution of Bagley-Torvik equation", arXiv:2508.08067,
   https://arxiv.org/abs/2508.08067v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2508_08067.MultinodeBasis

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Univariate Multinode Shepard Operator, Cardinal Basis, and Three-Node Benchmarks

This module builds on `Papers.arxiv_2508_08067.MultinodeBasis` to formalize the univariate
multinode Shepard interpolation operator, its cardinal-basis form, polynomial reproduction,
smoothness and $m$-th order derivatives, and explicit 3-node benchmark coverings and sharpness /
errata witnesses under standard Lean axioms:

1. **Lagrange basis and multinode Shepard operator (`MultinodeCovering.localLagrangePoly`,
   `MultinodeCovering.stencilLagrange`, `MultinodeCovering.localInterpPoly`,
   `MultinodeCovering.multinodeShepardOp`, `MultinodeCovering.cardinalBasis`,
   `MultinodeCovering.multinodeShepardVec`)**: local stencil Lagrange basis polynomials and
   interpolants, double-sum and active-stencil rearrangements, nodal Kronecker and interpolation
   properties, exact reproduction of polynomials of degree $< p$, $C^m$ and $C^\infty$ smoothness,
   and $m$-th order derivative formulas.
2. **Benchmark coverings and errata witnesses (`threeNodeCovering`, `unitThreeNodeCovering`)**:
   explicit overlapping 3-node coverings witnessing non-vanishing at shared stencil nodes $j \in
   F_k$ and disproving the literal upper summation limit $n - 1$ in the general $r$-th derivative
   recursion when $n \ne r$.

## Main declarations

* `Papers.arxiv_2508_08067.MultinodeCovering.localLagrangePoly`,
  `Papers.arxiv_2508_08067.MultinodeCovering.stencilLagrange`,
  `Papers.arxiv_2508_08067.MultinodeCovering.localInterpPoly`.
* `Papers.arxiv_2508_08067.MultinodeCovering.multinodeShepardOp`,
  `Papers.arxiv_2508_08067.MultinodeCovering.cardinalBasis`,
  `Papers.arxiv_2508_08067.MultinodeCovering.multinodeShepardVec`.
* `Papers.arxiv_2508_08067.MultinodeCovering.multinodeShepardOp_eval_poly` and
  `Papers.arxiv_2508_08067.MultinodeCovering.iteratedDeriv_multinodeShepardOp_of_lt`: exact
  polynomial reproduction of degree $< p$ and cardinal-basis $m$-th derivative expansion.
* `Papers.arxiv_2508_08067.threeNodeCovering`,
  `Papers.arxiv_2508_08067.unitThreeNodeCovering`,
  `Papers.arxiv_2508_08067.threeNodeCovering_multinodeBasis_four_zero_node_one`,
  `Papers.arxiv_2508_08067.deriv_threeNodeCovering_multinodeBasis_four_zero_node_one`,
  `Papers.arxiv_2508_08067.threeNodeCovering_iteratedDeriv_literal_range_counterexample`,
  `Papers.arxiv_2508_08067.threeNodeCovering_iteratedDeriv_two_literal_range_counterexample`, and
  `Papers.arxiv_2508_08067.threeNodeCovering_literal_lagrange_counterexample`.

## Source correspondence

`paper.tex`, Section 2.3:
* Local Lagrange basis and multinode Shepard operator,
  Kronecker delta, active-stencil form, and
  $m$-th derivative formula: `MultinodeCovering.localLagrangePoly`,
  `MultinodeCovering.eval_localLagrangePoly`, `MultinodeCovering.stencilLagrange`,
  `MultinodeCovering.localInterpPoly`, `MultinodeCovering.multinodeShepardOp`,
  `MultinodeCovering.cardinalBasis`, `MultinodeCovering.multinodeShepardVec`,
  `MultinodeCovering.eval_localLagrangePoly_stencil`,
  `MultinodeCovering.stencilLagrange_node_of_mem`,
  `MultinodeCovering.multinodeShepardOp_eq_sum_localLagrange`,
  `MultinodeCovering.multinodeShepardOp_eq_sum_activeStencils`,
  `MultinodeCovering.multinodeShepardOp_node`, `MultinodeCovering.multinodeShepardOp_eval_poly`,
  `MultinodeCovering.iteratedDeriv_multinodeShepardOp_of_lt`,
  `MultinodeCovering.iteratedDeriv_multinodeShepardOp_even`.

## Formalization Notes

* Section 2.1 (properties (i) and (iii)): `threeNodeCovering_multinodeBasis_four_zero_node_one`
  and `deriv_threeNodeCovering_multinodeBasis_four_zero_node_one` show $B_{4, 0}(1) = 1/2 \ne 0$
  and $B'_{4, 0}(1) = -2 \ne 0$ at the shared node $x_1 = 1 \in F_0 \cap F_1$.
* Section 2.2 (general $r$-th derivative display):
  `threeNodeCovering_iteratedDeriv_literal_range_counterexample`,
  `threeNodeCovering_polyClearedFactor_literal_range_counterexample`, and
  `threeNodeCovering_iteratedDeriv_two_literal_range_counterexample` prove at $n = 3, \mu = 4,
  x = 1/2$ for both $r = 1$ and $r = 2$ (where $n - 1 = 2 = r$, so all derivative orders $r - i$
  are non-negative) that the literal $n - 1$ formula gives $0$ whereas $B'_{4, 0}(1/2) =
  -216/1681$ and $B''_{4, 0}(1/2) = -80352/68921$.
* Section 2.3 ($l_{k, i}$ product display): writes $\prod_{j=1, j \neq k_i}^p (x - x_j)/(x_{k_i} -
  x_j)$ instead of indexing over stencil nodes $x_{k_j}$ ($j \ne i$); see
  `MultinodeCovering.eval_localLagrangePoly` and
  `threeNodeCovering_literal_lagrange_counterexample`.
-/

public section

open Filter Set Function Polynomial
open scoped Topology ContDiff

namespace Papers.arxiv_2508_08067

private lemma contDiff_eval_poly {m : ℕ∞ω} (P : ℝ[X]) :
    ContDiff ℝ m (fun x : ℝ ↦ P.eval x) := by
  rw [show (fun x : ℝ ↦ P.eval x) = fun x ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i
    from funext fun x ↦ P.eval_eq_sum_range x]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)

namespace MultinodeCovering

section ShepardOperator

variable {n s p : ℕ} (C : MultinodeCovering n s p)

/-- Local fundamental Lagrange basis polynomial $l_{k, r} \in \mathbb{R}[X]$ on stencil `k`. -/
@[expose] noncomputable def localLagrangePoly (k : Fin s) (r : Fin p) : ℝ[X] :=
  Lagrange.basis Finset.univ (C.stencilNodes k) r

theorem localLagrangePoly_def (k : Fin s) (r : Fin p) :
    C.localLagrangePoly k r = Lagrange.basis Finset.univ (C.stencilNodes k) r := rfl

/-- Explicit stencil-indexed product formula for `MultinodeCovering.localLagrangePoly`:
$l_{k, r}(x) = \prod_{r' \ne r} (x - x_{k_{r'}})/(x_{k_r} - x_{k_{r'}})$. -/
theorem eval_localLagrangePoly (k : Fin s) (r : Fin p) (x : ℝ) :
    (C.localLagrangePoly k r).eval x =
      ∏ r' ∈ Finset.univ.erase r,
        (x - C.nodes (C.stencil k r')) /
          (C.nodes (C.stencil k r) - C.nodes (C.stencil k r')) := by
  rw [localLagrangePoly_def, Lagrange.basis, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun r' _ ↦ by
    simp [Lagrange.basisDivisor, stencilNodes_def, div_eq_inv_mul]

/-- Kronecker delta property of `MultinodeCovering.localLagrangePoly` on stencil `k`. -/
@[simp, grind =]
theorem eval_localLagrangePoly_stencil (k : Fin s) (r r' : Fin p) :
    (C.localLagrangePoly k r).eval (C.nodes (C.stencil k r')) = if r = r' then 1 else 0 := by
  rw [localLagrangePoly_def, ← stencilNodes_def]
  split_ifs with hrr'
  · subst hrr'
    exact Lagrange.eval_basis_self (C.injective_stencilNodes k).injOn (Finset.mem_univ r)
  · exact Lagrange.eval_basis_of_ne hrr' (Finset.mem_univ r')

/-- Each local Lagrange basis polynomial on stencil `k` has degree `p - 1`. -/
@[simp, grind =]
theorem natDegree_localLagrangePoly (k : Fin s) (r : Fin p) :
    (C.localLagrangePoly k r).natDegree = p - 1 := by
  rw [localLagrangePoly_def,
    Lagrange.natDegree_basis (C.injective_stencilNodes k).injOn (Finset.mem_univ r),
    Finset.card_fin]

/-- Fundamental Lagrange basis polynomial $l_{k, i} \in \mathbb{R}[X]$ for node `i` on $F_k$. -/
@[expose] noncomputable def stencilLagrangePoly (k : Fin s) (i : Fin n) : ℝ[X] :=
  Lagrange.basis (C.stencilSet k) C.nodes i

/-- Evaluation $l_{k, i}(x)$ of the fundamental Lagrange polynomial for node `i` on $F_k$. -/
@[expose] noncomputable def stencilLagrange (k : Fin s) (i : Fin n) (x : ℝ) : ℝ :=
  (C.stencilLagrangePoly k i).eval x

theorem stencilLagrange_def (k : Fin s) (i : Fin n) (x : ℝ) :
    C.stencilLagrange k i x = (C.stencilLagrangePoly k i).eval x := rfl

/-- Agreement between global-node-indexed and local-index Lagrange basis polynomials on $F_k$. -/
theorem stencilLagrangePoly_stencil (k : Fin s) (r : Fin p) :
    C.stencilLagrangePoly k (C.stencil k r) = C.localLagrangePoly k r := by
  rw [stencilLagrangePoly, localLagrangePoly_def, Lagrange.basis, Lagrange.basis,
    stencilSet_def, ← Finset.image_erase (C.injective_stencil k),
    Finset.prod_image fun _ _ _ _ h ↦ C.injective_stencil k h]
  rfl

@[simp, grind =]
theorem stencilLagrange_stencil (k : Fin s) (r : Fin p) (x : ℝ) :
    C.stencilLagrange k (C.stencil k r) x = (C.localLagrangePoly k r).eval x := by
  rw [stencilLagrange_def, C.stencilLagrangePoly_stencil]

/-- Kronecker delta property of `MultinodeCovering.stencilLagrange` for $i, j \in F_k$. -/
theorem stencilLagrange_node_of_mem {k : Fin s} {i j : Fin n}
    (hi : i ∈ C.stencilSet k) (hj : j ∈ C.stencilSet k) :
    C.stencilLagrange k i (C.nodes j) = if i = j then 1 else 0 := by
  rw [stencilLagrange_def, stencilLagrangePoly]
  split_ifs with hij
  · subst hij; exact Lagrange.eval_basis_self C.injective_nodes.injOn hi
  · exact Lagrange.eval_basis_of_ne hij hj

/-- Smoothness ($C^\infty$) of `MultinodeCovering.stencilLagrange` as a polynomial function. -/
theorem contDiff_stencilLagrange {m : ℕ∞ω} (k : Fin s) (i : Fin n) :
    ContDiff ℝ m (C.stencilLagrange k i) :=
  contDiff_eval_poly (C.stencilLagrangePoly k i)

/-- Local Lagrange interpolation polynomial $P_k[f] \in \mathbb{R}[X]$ on stencil `k`. -/
@[expose] noncomputable def localInterpPoly (f : ℝ → ℝ) (k : Fin s) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (C.stencilNodes k) (fun r : Fin p ↦ f (C.stencilNodes k r))

theorem localInterpPoly_def (f : ℝ → ℝ) (k : Fin s) :
    C.localInterpPoly f k =
      Lagrange.interpolate Finset.univ (C.stencilNodes k)
        (fun r : Fin p ↦ f (C.stencilNodes k r)) := rfl

/-- Evaluation of `MultinodeCovering.localInterpPoly` in the local Lagrange basis. -/
theorem eval_localInterpPoly (f : ℝ → ℝ) (k : Fin s) (x : ℝ) :
    (C.localInterpPoly f k).eval x =
      ∑ r : Fin p, (C.localLagrangePoly k r).eval x * f (C.nodes (C.stencil k r)) := by
  rw [localInterpPoly_def, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C, localLagrangePoly_def, stencilNodes_def, mul_comm]

@[simp, grind =]
theorem eval_localInterpPoly_stencil (f : ℝ → ℝ) (k : Fin s) (r : Fin p) :
    (C.localInterpPoly f k).eval (C.nodes (C.stencil k r)) = f (C.nodes (C.stencil k r)) := by
  rw [localInterpPoly_def, ← stencilNodes_def]
  exact Lagrange.eval_interpolate_at_node _ (C.injective_stencilNodes k).injOn (Finset.mem_univ r)

/-- Nodal exactness of `MultinodeCovering.localInterpPoly` at any global node $i \in F_k$. -/
theorem eval_localInterpPoly_node_of_mem (f : ℝ → ℝ) {k : Fin s} {i : Fin n}
    (hi : i ∈ C.stencilSet k) :
    (C.localInterpPoly f k).eval (C.nodes i) = f (C.nodes i) := by
  obtain ⟨r, rfl⟩ := C.mem_stencilSet_iff.mp hi
  exact C.eval_localInterpPoly_stencil f k r

/-- Exact reproduction of any polynomial $P \in \mathbb{R}[X]$ with $\deg(P) < p$ by $P_k[P]$. -/
theorem localInterpPoly_eval_poly {P : ℝ[X]} (hP : P.degree < p) (k : Fin s) :
    C.localInterpPoly (fun x ↦ P.eval x) k = P := by
  rw [localInterpPoly_def]
  exact (Lagrange.eq_interpolate (C.injective_stencilNodes k).injOn (by simpa using hP)).symm

/-- Univariate multinode Shepard interpolation operator
$\mathcal{M}_\mu[f](x) = \sum_{k=1}^s B_{\mu, k}(x) P_k[f](x)$. -/
@[expose] noncomputable def multinodeShepardOp (μ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin s, C.multinodeBasis μ k x * (C.localInterpPoly f k).eval x

theorem multinodeShepardOp_def (μ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    C.multinodeShepardOp μ f x =
      ∑ k : Fin s, C.multinodeBasis μ k x * (C.localInterpPoly f k).eval x := rfl

/-- Cardinal basis function
$g_i(x) = \sum_{j \in \mathcal{K}_i} B_{\mu, j}(x) l_{j, i}(x)$ associated with global node `i`. -/
@[expose] noncomputable def cardinalBasis (μ : ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  ∑ j ∈ C.activeStencils i, C.multinodeBasis μ j x * C.stencilLagrange j i x

theorem cardinalBasis_def (μ : ℝ) (i : Fin n) (x : ℝ) :
    C.cardinalBasis μ i x =
      ∑ j ∈ C.activeStencils i, C.multinodeBasis μ j x * C.stencilLagrange j i x := rfl

/-- Nodal-vector form of the multinode Shepard operator: $\sum_{i=1}^n g_i(x) y_i$. -/
@[expose] noncomputable def multinodeShepardVec (μ : ℝ) (y : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin n, C.cardinalBasis μ i x * y i

theorem multinodeShepardVec_def (μ : ℝ) (y : Fin n → ℝ) (x : ℝ) :
    C.multinodeShepardVec μ y x = ∑ i : Fin n, C.cardinalBasis μ i x * y i := rfl

/-- Double-sum expansion of `MultinodeCovering.multinodeShepardOp` in local Lagrange basis form. -/
theorem multinodeShepardOp_eq_sum_localLagrange (μ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    C.multinodeShepardOp μ f x =
      ∑ k : Fin s, ∑ r : Fin p,
        C.multinodeBasis μ k x * (C.localLagrangePoly k r).eval x *
          f (C.nodes (C.stencil k r)) := by
  rw [multinodeShepardOp_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [C.eval_localInterpPoly f k x, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Rearranged active-stencil expansion
$\mathcal{M}_\mu[f](x) = \sum_{i=1}^n \sum_{j \in \mathcal{K}_i} B_{\mu, j}(x) l_{j, i}(x)
f(x_i)$. -/
theorem multinodeShepardOp_eq_sum_activeStencils (μ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    C.multinodeShepardOp μ f x =
      ∑ i : Fin n, ∑ j ∈ C.activeStencils i,
        C.multinodeBasis μ j x * C.stencilLagrange j i x * f (C.nodes i) := by
  rw [C.multinodeShepardOp_eq_sum_localLagrange]
  have hinner : ∀ k : Fin s,
      ∑ r : Fin p, C.multinodeBasis μ k x * (C.localLagrangePoly k r).eval x *
          f (C.nodes (C.stencil k r)) =
        ∑ i : Fin n, if i ∈ C.stencilSet k then
          C.multinodeBasis μ k x * C.stencilLagrange k i x * f (C.nodes i) else 0 := by
    intro k
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, stencilSet_def,
      Finset.sum_image fun _ _ _ _ h ↦ C.injective_stencil k h]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [C.stencilLagrange_stencil]
  simp_rw [hinner]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter, ← activeStencils_def]

/-- Cardinal-basis expansion $\mathcal{M}_\mu[f](x) = \sum_{i=1}^n g_i(x) f(x_i)$. -/
theorem multinodeShepardOp_eq_sum_cardinalBasis (μ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    C.multinodeShepardOp μ f x = ∑ i : Fin n, C.cardinalBasis μ i x * f (C.nodes i) := by
  rw [C.multinodeShepardOp_eq_sum_activeStencils]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [cardinalBasis_def, Finset.sum_mul]

/-- Equivalence between `multinodeShepardOp` and `multinodeShepardVec` on sampled nodal values. -/
theorem multinodeShepardOp_eq_multinodeShepardVec (μ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    C.multinodeShepardOp μ f x = C.multinodeShepardVec μ (fun i ↦ f (C.nodes i)) x :=
  C.multinodeShepardOp_eq_sum_cardinalBasis μ f x

/-- Congruence of `multinodeShepardOp` with `multinodeShepardVec` when `f` agrees with `y` on
$X$. -/
theorem multinodeShepardOp_congr_nodes (μ : ℝ) {f : ℝ → ℝ} {y : Fin n → ℝ}
    (hf : ∀ i : Fin n, f (C.nodes i) = y i) (x : ℝ) :
    C.multinodeShepardOp μ f x = C.multinodeShepardVec μ y x := by
  rw [C.multinodeShepardOp_eq_multinodeShepardVec]; congr 1; exact funext hf

/-- Nodal Kronecker delta property of `MultinodeCovering.cardinalBasis` for $\mu > 0$. -/
@[simp, grind =]
theorem cardinalBasis_node {μ : ℝ} (hμ : 0 < μ) (i j : Fin n) :
    C.cardinalBasis μ i (C.nodes j) = if i = j then 1 else 0 := by
  rw [cardinalBasis_def]
  split_ifs with hij
  · subst hij
    have heq : ∀ k ∈ C.activeStencils i,
        C.multinodeBasis μ k (C.nodes i) * C.stencilLagrange k i (C.nodes i) =
          C.multinodeBasis μ k (C.nodes i) := fun k hk ↦ by
      have hik : i ∈ C.stencilSet k := C.mem_activeStencils_iff.mp hk
      simp [C.stencilLagrange_node_of_mem hik hik]
    rw [Finset.sum_congr rfl heq]
    exact C.sum_activeStencils_multinodeBasis_node hμ i
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hik : i ∈ C.stencilSet k := C.mem_activeStencils_iff.mp hk
    by_cases hjk : j ∈ C.stencilSet k
    · simp [C.stencilLagrange_node_of_mem hik hjk, hij]
    · rw [C.multinodeBasis_node_of_not_mem hjk, zero_mul]

/-- Nodal interpolation property of `MultinodeCovering.multinodeShepardVec` for $\mu > 0$. -/
@[simp, grind =]
theorem multinodeShepardVec_node {μ : ℝ} (hμ : 0 < μ) (y : Fin n → ℝ) (j : Fin n) :
    C.multinodeShepardVec μ y (C.nodes j) = y j := by
  rw [multinodeShepardVec_def]; simp_rw [C.cardinalBasis_node hμ _ j]; simp

/-- Nodal interpolation property $\mathcal{M}_\mu[f](x_j) = f(x_j)$ for $\mu > 0$. -/
@[simp, grind =]
theorem multinodeShepardOp_node {μ : ℝ} (hμ : 0 < μ) (f : ℝ → ℝ) (j : Fin n) :
    C.multinodeShepardOp μ f (C.nodes j) = f (C.nodes j) := by
  rw [C.multinodeShepardOp_eq_multinodeShepardVec, C.multinodeShepardVec_node hμ]

/-- Idempotence of `multinodeShepardOp` on `multinodeShepardVec` for $\mu > 0$. -/
theorem multinodeShepardOp_multinodeShepardVec {μ : ℝ} (hμ : 0 < μ) (y : Fin n → ℝ) (x : ℝ) :
    C.multinodeShepardOp μ (C.multinodeShepardVec μ y) x = C.multinodeShepardVec μ y x :=
  C.multinodeShepardOp_congr_nodes μ (fun j ↦ C.multinodeShepardVec_node hμ y j) x

/-- Exact polynomial reproduction: for `1 ≤ n`, `0 < μ`, and $\deg(P) < p$,
$\mathcal{M}_\mu[P](x) = P(x)$. -/
theorem multinodeShepardOp_eval_poly (hn : 1 ≤ n) {μ : ℝ} (hμ : 0 < μ) {P : ℝ[X]}
    (hP : P.degree < p) (x : ℝ) :
    C.multinodeShepardOp μ (fun y ↦ P.eval y) x = P.eval x := by
  rw [multinodeShepardOp_def]
  simp_rw [C.localInterpPoly_eval_poly hP, ← Finset.sum_mul,
    C.sum_multinodeBasis_eq_one hn hμ x, one_mul]

/-- Function-level polynomial reproduction for `MultinodeCovering.multinodeShepardOp`. -/
theorem multinodeShepardOp_eval_poly_eq (hn : 1 ≤ n) {μ : ℝ} (hμ : 0 < μ) {P : ℝ[X]}
    (hP : P.degree < p) :
    C.multinodeShepardOp μ (fun y ↦ P.eval y) = fun y ↦ P.eval y :=
  funext (C.multinodeShepardOp_eval_poly hn hμ hP)

/-- Polynomial reproduction for `P.natDegree ≤ p - 1` (`1 ≤ n`, `0 < μ`). -/
theorem multinodeShepardOp_eval_poly_of_natDegree_le (hn : 1 ≤ n) {μ : ℝ} (hμ : 0 < μ)
    {P : ℝ[X]} (hP : P.natDegree ≤ p - 1) (x : ℝ) :
    C.multinodeShepardOp μ (fun y ↦ P.eval y) x = P.eval x := by
  have hp1 : 1 ≤ p := C.one_le_stencilSize_of_pos hn
  have hdeg : P.degree < p := by
    rcases eq_or_ne P 0 with rfl | hP0
    · simp
    · rw [Polynomial.degree_eq_natDegree hP0, Nat.cast_lt]; omega
  exact C.multinodeShepardOp_eval_poly hn hμ hdeg x

/-- Exact polynomial reproduction in nodal-vector form for $\deg(P) < p$. -/
theorem multinodeShepardVec_eval_poly (hn : 1 ≤ n) {μ : ℝ} (hμ : 0 < μ) {P : ℝ[X]}
    (hP : P.degree < p) (x : ℝ) :
    C.multinodeShepardVec μ (fun i ↦ P.eval (C.nodes i)) x = P.eval x := by
  rw [← C.multinodeShepardOp_eq_multinodeShepardVec μ (fun y ↦ P.eval y) x]
  exact C.multinodeShepardOp_eval_poly hn hμ hP x

/-- Function-level polynomial reproduction for `MultinodeCovering.multinodeShepardVec`. -/
theorem multinodeShepardVec_eval_poly_eq (hn : 1 ≤ n) {μ : ℝ} (hμ : 0 < μ) {P : ℝ[X]}
    (hP : P.degree < p) :
    C.multinodeShepardVec μ (fun i ↦ P.eval (C.nodes i)) = fun y ↦ P.eval y :=
  funext (C.multinodeShepardVec_eval_poly hn hμ hP)

/-- Exact polynomial reproduction in cardinal-basis form for $\deg(P) < p$. -/
theorem sum_cardinalBasis_mul_eval_poly (hn : 1 ≤ n) {μ : ℝ} (hμ : 0 < μ) {P : ℝ[X]}
    (hP : P.degree < p) (x : ℝ) :
    ∑ i : Fin n, C.cardinalBasis μ i x * P.eval (C.nodes i) = P.eval x :=
  C.multinodeShepardVec_eval_poly hn hμ hP x

/-- Exact polynomial reproduction in cardinal-basis form for `P.natDegree ≤ p - 1`. -/
theorem sum_cardinalBasis_mul_eval_poly_of_natDegree_le (hn : 1 ≤ n) {μ : ℝ} (hμ : 0 < μ)
    {P : ℝ[X]} (hP : P.natDegree ≤ p - 1) (x : ℝ) :
    ∑ i : Fin n, C.cardinalBasis μ i x * P.eval (C.nodes i) = P.eval x := by
  rw [← multinodeShepardVec_def,
    ← C.multinodeShepardOp_eq_multinodeShepardVec μ (fun y ↦ P.eval y) x]
  exact C.multinodeShepardOp_eval_poly_of_natDegree_le hn hμ hP x

/-- Partition of unity for cardinal basis functions: $\sum_{i=1}^n g_i(x) = 1$. -/
theorem sum_cardinalBasis_eq_one (hn : 1 ≤ n) {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    ∑ i : Fin n, C.cardinalBasis μ i x = 1 := by
  simpa using C.sum_cardinalBasis_mul_eval_poly_of_natDegree_le hn hμ (P := 1) (by simp) x

/-- Smoothness ($C^m$) of each cardinal basis function $g_i$ whenever `(m : ℝ) < μ`. -/
theorem contDiff_cardinalBasis_of_lt {μ : ℝ} {m : ℕ} (hm : (m : ℝ) < μ) (i : Fin n) :
    ContDiff ℝ m (C.cardinalBasis μ i) :=
  ContDiff.sum fun j _ ↦ (C.contDiff_multinodeBasis_of_lt hm j).mul (C.contDiff_stencilLagrange j i)

/-- Smoothness ($C^\infty$) of each cardinal basis function $g_i$ for even $\mu = 2q \ge 2$. -/
theorem contDiff_cardinalBasis_even {q : ℕ} (hq : 1 ≤ q) (i : Fin n) :
    ContDiff ℝ ∞ (C.cardinalBasis ((2 * q : ℕ) : ℝ) i) :=
  ContDiff.sum fun j _ ↦ (C.contDiff_multinodeBasis_even hq j).mul (C.contDiff_stencilLagrange j i)

/-- Smoothness ($C^m$) of `MultinodeCovering.multinodeShepardVec` whenever `(m : ℝ) < μ`. -/
theorem contDiff_multinodeShepardVec_of_lt {μ : ℝ} {m : ℕ} (hm : (m : ℝ) < μ) (y : Fin n → ℝ) :
    ContDiff ℝ m (C.multinodeShepardVec μ y) :=
  ContDiff.sum fun i _ ↦ (C.contDiff_cardinalBasis_of_lt hm i).mul contDiff_const

/-- Smoothness ($C^\infty$) of `MultinodeCovering.multinodeShepardVec` for even $\mu = 2q \ge 2$. -/
theorem contDiff_multinodeShepardVec_even {q : ℕ} (hq : 1 ≤ q) (y : Fin n → ℝ) :
    ContDiff ℝ ∞ (C.multinodeShepardVec ((2 * q : ℕ) : ℝ) y) :=
  ContDiff.sum fun i _ ↦ (C.contDiff_cardinalBasis_even hq i).mul contDiff_const

/-- Smoothness ($C^m$) of `MultinodeCovering.multinodeShepardOp` whenever `(m : ℝ) < μ`. -/
theorem contDiff_multinodeShepardOp_of_lt {μ : ℝ} {m : ℕ} (hm : (m : ℝ) < μ) (f : ℝ → ℝ) :
    ContDiff ℝ m (C.multinodeShepardOp μ f) := by
  rw [show C.multinodeShepardOp μ f = C.multinodeShepardVec μ (fun i ↦ f (C.nodes i)) from
    funext (C.multinodeShepardOp_eq_multinodeShepardVec μ f)]
  exact C.contDiff_multinodeShepardVec_of_lt hm _

/-- Smoothness ($C^\infty$) of `MultinodeCovering.multinodeShepardOp` for even $\mu = 2q \ge 2$. -/
theorem contDiff_multinodeShepardOp_even {q : ℕ} (hq : 1 ≤ q) (f : ℝ → ℝ) :
    ContDiff ℝ ∞ (C.multinodeShepardOp ((2 * q : ℕ) : ℝ) f) := by
  rw [show C.multinodeShepardOp ((2 * q : ℕ) : ℝ) f =
      C.multinodeShepardVec ((2 * q : ℕ) : ℝ) (fun i ↦ f (C.nodes i)) from
    funext (C.multinodeShepardOp_eq_multinodeShepardVec _ f)]
  exact C.contDiff_multinodeShepardVec_even hq _

/-- Active-stencil $m$-th derivative expansion
$g_i^{(m)}(x) = \sum_{j \in \mathcal{K}_i} (B_{\mu, j}(x) l_{j, i}(x))^{(m)}$ for `(m : ℝ) < μ`. -/
theorem iteratedDeriv_cardinalBasis_of_lt {μ : ℝ} {m : ℕ} (hm : (m : ℝ) < μ) (i : Fin n)
    (x : ℝ) :
    iteratedDeriv m (C.cardinalBasis μ i) x =
      ∑ j ∈ C.activeStencils i,
        iteratedDeriv m (fun y ↦ C.multinodeBasis μ j y * C.stencilLagrange j i y) x :=
  iteratedDeriv_fun_sum fun j _ ↦
    ((C.contDiff_multinodeBasis_of_lt hm j).mul (C.contDiff_stencilLagrange j i)).contDiffAt

/-- Active-stencil $m$-th derivative expansion of $g_i$ for even $\mu = 2q \ge 2$. -/
theorem iteratedDeriv_cardinalBasis_even {q : ℕ} (hq : 1 ≤ q) (m : ℕ) (i : Fin n) (x : ℝ) :
    iteratedDeriv m (C.cardinalBasis ((2 * q : ℕ) : ℝ) i) x =
      ∑ j ∈ C.activeStencils i,
        iteratedDeriv m
          (fun y ↦ C.multinodeBasis ((2 * q : ℕ) : ℝ) j y * C.stencilLagrange j i y) x :=
  iteratedDeriv_fun_sum fun j _ ↦
    (((C.contDiff_multinodeBasis_even hq j).mul
      (C.contDiff_stencilLagrange j i)).contDiffAt.of_le (by simp))

/-- Cardinal-basis $m$-th derivative representation for `multinodeShepardVec` when `(m : ℝ) < μ`. -/
theorem iteratedDeriv_multinodeShepardVec_of_lt {μ : ℝ} {m : ℕ} (hm : (m : ℝ) < μ)
    (y : Fin n → ℝ) (x : ℝ) :
    iteratedDeriv m (C.multinodeShepardVec μ y) x =
      ∑ i : Fin n, iteratedDeriv m (C.cardinalBasis μ i) x * y i := by
  rw [show C.multinodeShepardVec μ y = fun z ↦ ∑ i : Fin n, C.cardinalBasis μ i z * y i from rfl,
    iteratedDeriv_fun_sum fun i _ ↦
      ((C.contDiff_cardinalBasis_of_lt hm i).mul contDiff_const).contDiffAt]
  exact Finset.sum_congr rfl fun i _ ↦ iteratedDeriv_mul_const_field _ _

/-- Cardinal-basis $m$-th derivative representation for `multinodeShepardVec` when
$\mu = 2q \ge 2$. -/
theorem iteratedDeriv_multinodeShepardVec_even {q : ℕ} (hq : 1 ≤ q) (m : ℕ) (y : Fin n → ℝ)
    (x : ℝ) :
    iteratedDeriv m (C.multinodeShepardVec ((2 * q : ℕ) : ℝ) y) x =
      ∑ i : Fin n, iteratedDeriv m (C.cardinalBasis ((2 * q : ℕ) : ℝ) i) x * y i := by
  rw [show C.multinodeShepardVec ((2 * q : ℕ) : ℝ) y =
      fun z ↦ ∑ i : Fin n, C.cardinalBasis ((2 * q : ℕ) : ℝ) i z * y i from rfl,
    iteratedDeriv_fun_sum fun i _ ↦
      (((C.contDiff_cardinalBasis_even hq i).mul contDiff_const).contDiffAt.of_le (by simp))]
  exact Finset.sum_congr rfl fun i _ ↦ iteratedDeriv_mul_const_field _ _

/-- Cardinal-basis $m$-th derivative representation
$\mathcal{M}_\mu^{(m)}[f](x) = \sum_{i=1}^n g_i^{(m)}(x) f(x_i)$ when `(m : ℝ) < μ`. -/
theorem iteratedDeriv_multinodeShepardOp_of_lt {μ : ℝ} {m : ℕ} (hm : (m : ℝ) < μ)
    (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv m (C.multinodeShepardOp μ f) x =
      ∑ i : Fin n, iteratedDeriv m (C.cardinalBasis μ i) x * f (C.nodes i) := by
  rw [show C.multinodeShepardOp μ f = C.multinodeShepardVec μ (fun i ↦ f (C.nodes i)) from
    funext (C.multinodeShepardOp_eq_multinodeShepardVec μ f)]
  exact C.iteratedDeriv_multinodeShepardVec_of_lt hm _ x

/-- Cardinal-basis $m$-th derivative representation for `multinodeShepardOp` when
$\mu = 2q \ge 2$, valid for all $m \in \mathbb{N}$. -/
theorem iteratedDeriv_multinodeShepardOp_even {q : ℕ} (hq : 1 ≤ q) (m : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv m (C.multinodeShepardOp ((2 * q : ℕ) : ℝ) f) x =
      ∑ i : Fin n, iteratedDeriv m (C.cardinalBasis ((2 * q : ℕ) : ℝ) i) x * f (C.nodes i) := by
  rw [show C.multinodeShepardOp ((2 * q : ℕ) : ℝ) f =
      C.multinodeShepardVec ((2 * q : ℕ) : ℝ) (fun i ↦ f (C.nodes i)) from
    funext (C.multinodeShepardOp_eq_multinodeShepardVec _ f)]
  exact C.iteratedDeriv_multinodeShepardVec_even hq m _ x

/-- Exact $m$-th derivative reproduction of polynomials $P \in \mathbb{R}[X]$ of degree $< p$
by the cardinal basis when `1 ≤ n` and `(m : ℝ) < μ`. -/
theorem sum_iteratedDeriv_cardinalBasis_mul_eval_poly (hn : 1 ≤ n) {μ : ℝ} {m : ℕ}
    (hm : (m : ℝ) < μ) {P : ℝ[X]} (hP : P.degree < p) (x : ℝ) :
    ∑ i : Fin n, iteratedDeriv m (C.cardinalBasis μ i) x * P.eval (C.nodes i) =
      iteratedDeriv m (fun y ↦ P.eval y) x := by
  have hμ : 0 < μ := lt_of_le_of_lt (Nat.cast_nonneg m) hm
  rw [← C.iteratedDeriv_multinodeShepardOp_of_lt hm (fun y ↦ P.eval y) x,
    C.multinodeShepardOp_eval_poly_eq hn hμ hP]

end ShepardOperator

end MultinodeCovering

/-! ### 2. Concrete Three-Node Benchmark Coverings and Sharpness / Errata Witnesses -/

/-- Canonical overlapping 3-node covering on $\{0, 1, 2\}$ with two 2-node stencils
$F_0 = \{0, 1\}$ and $F_1 = \{1, 2\}$. -/
@[expose] def threeNodeCovering : MultinodeCovering 3 2 2 where
  nodes i := (i.1 : ℝ)
  strictMono_nodes := by intro i j hij; exact Nat.cast_lt.mpr hij
  stencil k r := ⟨k.1 + r.1, by omega⟩
  strictMono_stencil := by intro k r₁ r₂ hr; exact Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hr k.1)
  covered := by
    intro i; fin_cases i
    · exact ⟨0, 0, rfl⟩
    · exact ⟨0, 1, rfl⟩
    · exact ⟨1, 1, rfl⟩

/-- Overlapping 3-node covering on $[0, 1]$ with nodes $\{0, 1/2, 1\}$ and two 2-node stencils
$F_0 = \{0, 1/2\}$ and $F_1 = \{1/2, 1\}$. -/
@[expose] noncomputable def unitThreeNodeCovering : MultinodeCovering 3 2 2 where
  nodes i := (i.1 : ℝ) / 2
  strictMono_nodes := by
    intro i j hij; have hlt : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij; linarith
  stencil k r := ⟨k.1 + r.1, by omega⟩
  strictMono_stencil := by intro k r₁ r₂ hr; exact Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hr k.1)
  covered := by
    intro i; fin_cases i
    · exact ⟨0, 0, rfl⟩
    · exact ⟨0, 1, rfl⟩
    · exact ⟨1, 1, rfl⟩

@[simp, grind =]
theorem threeNodeCovering_nodes (i : Fin 3) : threeNodeCovering.nodes i = (i.1 : ℝ) := rfl

@[simp, grind =]
theorem threeNodeCovering_stencil (k r : Fin 2) :
    threeNodeCovering.stencil k r = ⟨k.1 + r.1, by omega⟩ := rfl

@[simp, grind =]
theorem unitThreeNodeCovering_nodes (i : Fin 3) :
    unitThreeNodeCovering.nodes i = (i.1 : ℝ) / 2 := rfl

@[simp, grind =]
theorem unitThreeNodeCovering_stencil (k r : Fin 2) :
    unitThreeNodeCovering.stencil k r = ⟨k.1 + r.1, by omega⟩ := rfl

private lemma threeNodeCovering_sdiff_zero :
    Finset.univ \ threeNodeCovering.stencilSet 0 = ({2} : Finset (Fin 3)) := by
  ext j
  rw [Finset.mem_sdiff, MultinodeCovering.mem_stencilSet_iff, Fin.exists_fin_two,
    threeNodeCovering_stencil, threeNodeCovering_stencil]
  fin_cases j <;> decide

private lemma threeNodeCovering_sdiff_one :
    Finset.univ \ threeNodeCovering.stencilSet 1 = ({0} : Finset (Fin 3)) := by
  ext j
  rw [Finset.mem_sdiff, MultinodeCovering.mem_stencilSet_iff, Fin.exists_fin_two,
    threeNodeCovering_stencil, threeNodeCovering_stencil]
  fin_cases j <;> decide

/-- Closed-form rational formula $B_{4, 0}(x) = (x - 2)^4 / ((x - 2)^4 + x^4)$ on
`threeNodeCovering`. -/
theorem threeNodeCovering_multinodeBasis_four_zero (x : ℝ) :
    threeNodeCovering.multinodeBasis 4 0 x = (x - 2) ^ 4 / ((x - 2) ^ 4 + x ^ 4) := by
  have h4 : (4 : ℝ) = ((2 * 2 : ℕ) : ℝ) := by norm_num
  rw [h4, threeNodeCovering.multinodeBasis_even_eq_polyClearedFactor_div (by omega) 0 x,
    Fin.sum_univ_two, MultinodeCovering.polyClearedFactor_def,
    MultinodeCovering.polyClearedFactor_def, threeNodeCovering_sdiff_zero,
    threeNodeCovering_sdiff_one]
  simp [threeNodeCovering_nodes]

private lemma hasDerivAt_pow_four (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y ^ 4) (4 * x ^ 3) x := by
  have h2 : HasDerivAt (fun y : ℝ ↦ y * y) (1 * x + x * 1) x :=
    (((hasDerivAt_id x).mul (hasDerivAt_id x)).congr_of_eventuallyEq
      (EventuallyEq.of_eq (funext fun _ ↦ rfl))).congr_deriv (by simp only [id_eq])
  have h4 := h2.mul h2
  refine (h4.congr_of_eventuallyEq (EventuallyEq.of_eq
    (funext fun y ↦ by simp [Pi.mul_apply]; ring))).congr_deriv ?_
  ring

private lemma hasDerivAt_threeNodeCovering_basis_four_zero (x : ℝ) :
    HasDerivAt (threeNodeCovering.multinodeBasis 4 0)
      ((4 * (x - 2) ^ 3 * ((x - 2) ^ 4 + x ^ 4) -
        (x - 2) ^ 4 * (4 * (x - 2) ^ 3 + 4 * x ^ 3)) / ((x - 2) ^ 4 + x ^ 4) ^ 2) x := by
  have hden : (x - 2) ^ 4 + x ^ 4 ≠ 0 := by
    intro h
    have hx0 : x ^ 2 = 0 := by nlinarith [sq_nonneg ((x - 2) ^ 2), sq_nonneg (x ^ 2)]
    have hxm : (x - 2) ^ 2 = 0 := by nlinarith [sq_nonneg ((x - 2) ^ 2), sq_nonneg (x ^ 2)]
    nlinarith
  have hn : HasDerivAt (fun y : ℝ ↦ (y - 2) ^ 4) (4 * (x - 2) ^ 3) x := by
    have hsub : HasDerivAt (fun y : ℝ ↦ y - 2) 1 x :=
      (((hasDerivAt_id x).sub (hasDerivAt_const x (2 : ℝ))).congr_of_eventuallyEq
        (EventuallyEq.of_eq (funext fun _ ↦ rfl))).congr_deriv (by ring)
    have hc := (hasDerivAt_pow_four (x - 2)).comp x hsub
    exact (hc.congr_of_eventuallyEq (EventuallyEq.of_eq (funext fun _ ↦ rfl))).congr_deriv
      (by ring)
  have hx4 : HasDerivAt (fun y : ℝ ↦ y ^ 4) (4 * x ^ 3) x := hasDerivAt_pow_four x
  have hd : HasDerivAt (fun y : ℝ ↦ (y - 2) ^ 4 / ((y - 2) ^ 4 + y ^ 4))
      ((4 * (x - 2) ^ 3 * ((x - 2) ^ 4 + x ^ 4) -
        (x - 2) ^ 4 * (4 * (x - 2) ^ 3 + 4 * x ^ 3)) / ((x - 2) ^ 4 + x ^ 4) ^ 2) x :=
    hn.div (hn.add hx4) hden
  exact hd.congr_of_eventuallyEq
    (EventuallyEq.of_eq (funext threeNodeCovering_multinodeBasis_four_zero))

/-- At the shared interior node $x_1 = 1 \in F_0 \cap F_1$ of `threeNodeCovering`,
$B_{4, 0}(x_1) = 1/2 \ne 0$, confirming that $j \notin F_k$ is essential in nodal vanishing. -/
theorem threeNodeCovering_multinodeBasis_four_zero_node_one :
    (1 : Fin 3) ∈ threeNodeCovering.stencilSet 0 ∧
      threeNodeCovering.multinodeBasis 4 0 (threeNodeCovering.nodes 1) = 1 / 2 ∧
      threeNodeCovering.multinodeBasis 4 0 (threeNodeCovering.nodes 1) ≠ 0 := by
  refine ⟨threeNodeCovering.mem_stencilSet_iff.mpr ⟨1, rfl⟩, ?_, ?_⟩ <;>
  · rw [threeNodeCovering_nodes, threeNodeCovering_multinodeBasis_four_zero]; norm_num

/-- At the shared interior node $x_1 = 1 \in F_0 \cap F_1$ of `threeNodeCovering` with $\mu = 4 >
1$, $B'_{4, 0}(x_1) = -2 \ne 0$, confirming that $j \notin F_k$ is essential for nodal derivative
vanishing $B_{\mu, k}^{(m)}(x_j) = 0$. -/
theorem deriv_threeNodeCovering_multinodeBasis_four_zero_node_one :
    (1 : Fin 3) ∈ threeNodeCovering.stencilSet 0 ∧
      deriv (threeNodeCovering.multinodeBasis 4 0) (threeNodeCovering.nodes 1) = -2 ∧
      iteratedDeriv 1 (threeNodeCovering.multinodeBasis 4 0) (threeNodeCovering.nodes 1) ≠ 0 := by
  have hn1 : threeNodeCovering.nodes 1 = 1 := by simp [threeNodeCovering_nodes]
  have hd : deriv (threeNodeCovering.multinodeBasis 4 0) (threeNodeCovering.nodes 1) = -2 := by
    rw [hn1, (hasDerivAt_threeNodeCovering_basis_four_zero 1).deriv]; norm_num
  refine ⟨threeNodeCovering.mem_stencilSet_iff.mpr ⟨1, rfl⟩, hd, ?_⟩
  rw [iteratedDeriv_one, hd]; norm_num

/-- Off-node derivative evaluation $B'_{4, 0}(1/2) = -216 / 1681$ on `threeNodeCovering`. -/
theorem deriv_threeNodeCovering_multinodeBasis_four_zero_half :
    deriv (threeNodeCovering.multinodeBasis 4 0) (1 / 2) = -216 / 1681 := by
  rw [(hasDerivAt_threeNodeCovering_basis_four_zero (1 / 2)).deriv]; norm_num

private lemma range_three_leibniz_one_eq_zero {B : ℝ → ℝ} {F : Fin 2 → ℝ → ℝ} {x : ℝ}
    (hpos : ∑ l : Fin 2, F l x ≠ 0)
    (hrep : iteratedDeriv 1 B x =
      iteratedDeriv 1 (F 0) x / (∑ l : Fin 2, F l x) -
        ∑ i ∈ Finset.range 1, ((1 : ℕ).choose i : ℝ) *
          (((∑ l : Fin 2, iteratedDeriv (1 - i) (F l) x) / (∑ l : Fin 2, F l x)) *
            iteratedDeriv i B x)) :
    iteratedDeriv 1 (F 0) x / (∑ l : Fin 2, F l x) -
      ∑ i ∈ Finset.range 3, ((1 : ℕ).choose i : ℝ) *
        (((∑ l : Fin 2, iteratedDeriv (1 - i) (F l) x) / (∑ l : Fin 2, F l x)) *
          iteratedDeriv i B x) = 0 := by
  rw [show Finset.range 3 = insert 2 (insert 1 (Finset.range 1)) by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide)]
  have hc2 : ((1 : ℕ).choose 2 : ℝ) = 0 := by norm_num
  have hc1 : ((1 : ℕ).choose 1 : ℝ) = 1 := by norm_num
  rw [hc2, zero_mul, zero_add, hc1, one_mul, Nat.sub_self]
  simp only [iteratedDeriv_zero]; rw [div_self hpos, one_mul]; linarith [hrep]

/-- Counterexample to the upper summation limit $n - 1$ (`Finset.range 3`) in the general $r$-th
derivative Leibniz recursion: on `threeNodeCovering` ($n = 3$, $s = 2$, $p = 2$) with $q = 2$
($\mu = 4$), $r = 1$, $k = 0$, and off-node point $x = 1/2 \in [0, 2] \setminus X$, for every
reference node $j \in \mathrm{Fin}\, 3$, the $n - 1$ upper limit evaluates to $0$ whereas
$B'_{4, 0}(1/2) = -216 / 1681 \ne 0$. -/
theorem threeNodeCovering_iteratedDeriv_literal_range_counterexample (j : Fin 3) :
    (∀ m : Fin 3, (1 / 2 : ℝ) ≠ threeNodeCovering.nodes m) ∧
      iteratedDeriv 1 (threeNodeCovering.multinodeBasis ((2 * 2 : ℕ) : ℝ) 0) (1 / 2) ≠
        iteratedDeriv 1 (threeNodeCovering.clearedFactor 2 j 0) (1 / 2) /
            (∑ l : Fin 2, threeNodeCovering.clearedFactor 2 j l (1 / 2)) -
          ∑ i ∈ Finset.range 3, ((1 : ℕ).choose i : ℝ) *
            (((∑ l : Fin 2,
                iteratedDeriv (1 - i) (threeNodeCovering.clearedFactor 2 j l) (1 / 2)) /
              (∑ l : Fin 2, threeNodeCovering.clearedFactor 2 j l (1 / 2))) *
              iteratedDeriv i
                (threeNodeCovering.multinodeBasis ((2 * 2 : ℕ) : ℝ) 0) (1 / 2)) := by
  have hnx : ∀ m : Fin 3, (1 / 2 : ℝ) ≠ threeNodeCovering.nodes m := by
    intro m; fin_cases m <;> norm_num [threeNodeCovering_nodes]
  refine ⟨hnx, ?_⟩
  rw [range_three_leibniz_one_eq_zero
    (threeNodeCovering.clearedFactor_sum_pos_of_ne_nodes (by omega) 2 j hnx).ne'
    (threeNodeCovering.iteratedDeriv_multinodeBasis_even_clearedFactor (by omega) 1 j 0 hnx),
    iteratedDeriv_one, show ((2 * 2 : ℕ) : ℝ) = 4 by norm_num,
    deriv_threeNodeCovering_multinodeBasis_four_zero_half]
  norm_num

/-- Polynomial-cleared companion counterexample to the upper summation limit $n - 1$ on
`threeNodeCovering` ($n = 3$, $q = 2$, $r = 1$, $k = 0$, $x = 1/2$). -/
theorem threeNodeCovering_polyClearedFactor_literal_range_counterexample :
    iteratedDeriv 1 (threeNodeCovering.multinodeBasis ((2 * 2 : ℕ) : ℝ) 0) (1 / 2) ≠
      iteratedDeriv 1 (threeNodeCovering.polyClearedFactor 2 0) (1 / 2) /
          (∑ l : Fin 2, threeNodeCovering.polyClearedFactor 2 l (1 / 2)) -
        ∑ i ∈ Finset.range 3, ((1 : ℕ).choose i : ℝ) *
          (((∑ l : Fin 2,
              iteratedDeriv (1 - i) (threeNodeCovering.polyClearedFactor 2 l) (1 / 2)) /
            (∑ l : Fin 2, threeNodeCovering.polyClearedFactor 2 l (1 / 2))) *
            iteratedDeriv i
              (threeNodeCovering.multinodeBasis ((2 * 2 : ℕ) : ℝ) 0) (1 / 2)) := by
  rw [range_three_leibniz_one_eq_zero
    (threeNodeCovering.polyClearedFactor_sum_pos (by omega) 2 (1 / 2)).ne'
    (threeNodeCovering.iteratedDeriv_multinodeBasis_even_polyClearedFactor (by omega) 1 0 (1 / 2)),
    iteratedDeriv_one, show ((2 * 2 : ℕ) : ℝ) = 4 by norm_num,
    deriv_threeNodeCovering_multinodeBasis_four_zero_half]
  norm_num

/-- Off-node second derivative evaluation $B''_{4, 0}(1/2) = -80352 / 68921$ on
`threeNodeCovering`, proved directly from `iteratedDeriv_two_multinodeBasis_of_ne_nodes`. -/
theorem iteratedDeriv_two_threeNodeCovering_multinodeBasis_four_zero_half :
    iteratedDeriv 2 (threeNodeCovering.multinodeBasis 4 0) (1 / 2) = -80352 / 68921 := by
  have hnx : ∀ m : Fin 3, (1 / 2 : ℝ) ≠ threeNodeCovering.nodes m := by
    intro m; fin_cases m <;> norm_num [threeNodeCovering_nodes]
  have hb0 : threeNodeCovering.multinodeBasis 4 0 (1 / 2) = 81 / 82 := by
    rw [threeNodeCovering_multinodeBasis_four_zero]; norm_num
  have hb1 : threeNodeCovering.multinodeBasis 4 1 (1 / 2) = 1 / 82 := by
    have hsum := threeNodeCovering.sum_multinodeBasis_eq_one (by omega) (by norm_num : (0 : ℝ) < 4)
      (1 / 2)
    rw [Fin.sum_univ_two, hb0] at hsum; linarith
  have hd0 := deriv_threeNodeCovering_multinodeBasis_four_zero_half
  have hd1 : deriv (threeNodeCovering.multinodeBasis 4 1) (1 / 2) = 216 / 1681 := by
    have hsum := threeNodeCovering.sum_iteratedDeriv_multinodeBasis_eq_zero (by omega)
      (le_refl 1) (by norm_num : ((1 : ℕ) : ℝ) < 4) (1 / 2)
    rw [Fin.sum_univ_two, iteratedDeriv_one, iteratedDeriv_one, hd0] at hsum; linarith
  rw [threeNodeCovering.iteratedDeriv_two_multinodeBasis_of_ne_nodes 4 0 hnx]
  simp only [Fin.sum_univ_two, threeNodeCovering_stencil, Fin.val_zero, Fin.val_one, zero_add,
    threeNodeCovering_nodes, hb0, hb1, hd0, hd1]
  norm_num

/-- Counterexample at $n = 3, r = 2$ (where $n - 1 = 2 = r$, so every index $i \in \{0, 1, 2\}$
satisfies $i \le r$ with non-negative derivative order $r - i \ge 0$) to the upper summation limit
$n - 1$ (`Finset.range 3`) in the general $r$-th derivative Leibniz recursion: at $q = 2$ ($\mu =
4$), $k = 0$, and $x = 1/2 \notin X$, the $n - 1$ formula evaluates to $0$ whereas
$B''_{4, 0}(1/2) = -80352 / 68921 \ne 0$. -/
theorem threeNodeCovering_iteratedDeriv_two_literal_range_counterexample (j : Fin 3) :
    (∀ m : Fin 3, (1 / 2 : ℝ) ≠ threeNodeCovering.nodes m) ∧
      iteratedDeriv 2 (threeNodeCovering.multinodeBasis ((2 * 2 : ℕ) : ℝ) 0) (1 / 2) ≠
        iteratedDeriv 2 (threeNodeCovering.clearedFactor 2 j 0) (1 / 2) /
            (∑ l : Fin 2, threeNodeCovering.clearedFactor 2 j l (1 / 2)) -
          ∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℝ) *
            (((∑ l : Fin 2,
                iteratedDeriv (2 - i) (threeNodeCovering.clearedFactor 2 j l) (1 / 2)) /
              (∑ l : Fin 2, threeNodeCovering.clearedFactor 2 j l (1 / 2))) *
              iteratedDeriv i
                (threeNodeCovering.multinodeBasis ((2 * 2 : ℕ) : ℝ) 0) (1 / 2)) := by
  have hnx : ∀ m : Fin 3, (1 / 2 : ℝ) ≠ threeNodeCovering.nodes m := by
    intro m; fin_cases m <;> norm_num [threeNodeCovering_nodes]
  refine ⟨hnx, ?_⟩
  have hpos := (threeNodeCovering.clearedFactor_sum_pos_of_ne_nodes (by omega) 2 j hnx).ne'
  have hrep := threeNodeCovering.iteratedDeriv_multinodeBasis_even_clearedFactor (q := 2)
    (by omega) 2 j 0 hnx
  have hrhs0 : iteratedDeriv 2 (threeNodeCovering.clearedFactor 2 j 0) (1 / 2) /
        (∑ l : Fin 2, threeNodeCovering.clearedFactor 2 j l (1 / 2)) -
      ∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℝ) *
        (((∑ l : Fin 2,
            iteratedDeriv (2 - i) (threeNodeCovering.clearedFactor 2 j l) (1 / 2)) /
          (∑ l : Fin 2, threeNodeCovering.clearedFactor 2 j l (1 / 2))) *
          iteratedDeriv i
            (threeNodeCovering.multinodeBasis ((2 * 2 : ℕ) : ℝ) 0) (1 / 2)) = 0 := by
    rw [show Finset.range 3 = insert 2 (Finset.range 2) by decide,
      Finset.sum_insert (by decide), show ((2 : ℕ).choose 2 : ℝ) = 1 by norm_num, one_mul,
      Nat.sub_self]
    simp only [iteratedDeriv_zero]
    rw [div_self hpos, one_mul]
    linarith [hrep]
  rw [hrhs0, show ((2 * 2 : ℕ) : ℝ) = 4 by norm_num,
    iteratedDeriv_two_threeNodeCovering_multinodeBasis_four_zero_half]
  norm_num

/-- Counterexample to the literal local Lagrange basis product index $\prod_{j=1, j \neq k_i}^p
(x - x_j)/(x_{k_i} - x_j)$ on `threeNodeCovering` ($n = 3, s = 2, p = 2$, second stencil $F_1 =
\{x_1, x_2\} = \{1, 2\}$, local index $r = 0$ with $k_0 = 1$): at the other stencil node $x_{k_1} =
x_2 = 2$, all denominators $x_{k_0} - x_j$ ($j < p, j \ne k_0$) are nonzero ($1 - 0 = 1 \ne 0$),
yet the literal product evaluates to $2 \ne 0$, violating the Kronecker delta property
`(threeNodeCovering.localLagrangePoly 1 0).eval 2 = 0`. -/
theorem threeNodeCovering_literal_lagrange_counterexample :
    (∀ j ∈ (Finset.univ : Finset (Fin 2)).filter
        (fun j ↦ j.1 ≠ (threeNodeCovering.stencil 1 0).1),
      threeNodeCovering.nodes (threeNodeCovering.stencil 1 0) -
        threeNodeCovering.nodes ⟨j.1, by omega⟩ ≠ 0) ∧
    (threeNodeCovering.localLagrangePoly 1 0).eval
        (threeNodeCovering.nodes (threeNodeCovering.stencil 1 1)) = 0 ∧
    (∏ j ∈ (Finset.univ : Finset (Fin 2)).filter
          (fun j ↦ j.1 ≠ (threeNodeCovering.stencil 1 0).1),
        (threeNodeCovering.nodes (threeNodeCovering.stencil 1 1) -
            threeNodeCovering.nodes ⟨j.1, by omega⟩) /
          (threeNodeCovering.nodes (threeNodeCovering.stencil 1 0) -
            threeNodeCovering.nodes ⟨j.1, by omega⟩)) = 2 := by
  have hfilt : (Finset.univ : Finset (Fin 2)).filter
      (fun j ↦ j.1 ≠ (threeNodeCovering.stencil 1 0).1) = {0} := by
    ext j; fin_cases j <;> decide
  have heval : (threeNodeCovering.localLagrangePoly 1 0).eval
      (threeNodeCovering.nodes (threeNodeCovering.stencil 1 1)) = 0 := by
    simpa using threeNodeCovering.eval_localLagrangePoly_stencil 1 0 1
  rw [hfilt]
  refine ⟨fun j hj ↦ ?_, heval, ?_⟩
  · rw [Finset.mem_singleton.mp hj]; norm_num [threeNodeCovering_stencil, threeNodeCovering_nodes]
  · rw [Finset.prod_singleton]; norm_num [threeNodeCovering_stencil, threeNodeCovering_nodes]

end Papers.arxiv_2508_08067
