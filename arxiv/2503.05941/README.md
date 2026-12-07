# Choosing Augmentation Parameters in OSQP — Lean 4 Formalization (`arXiv:2503.05941v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor notational and typographical discrepancies observed in the compiled
LaTeX source `v1.tex` (`arXiv:2503.05941v2`) and explains how each
is handled in the Lean 4 formalization.

### 1. Dummy Summation Index Collision and Off-Diagonal Index Typo in Eqs. `(6)` and `(7)`

- **Source location**: `v1.tex`, Section III, Proposition `1`
  (`\label{prop1}`, line 305) and Section III-A (line 333).
- **Note**: In both displayed equations, the outer sum runs over $l = 1, \dots, m$, while
  the inner off-diagonal double sum is written as
  $$\sum_{m,j=1;\, i \neq j}^{n} a_{lm} a_{lj} \alpha_m^p \alpha_j^q,$$
  reusing the row dimension $m$ as a dummy summation index and writing the index-inequality guard as
  $i \neq j$ rather than $m \neq j$ (or $k \neq j$).
- **Formalization**: In `Papers/arxiv_2503_05941/AugmentationSelection.lean`, `augCoordQuad` uses
  distinct bound indices `k : Fin n` and `j ∈ Finset.univ.erase k` (`j ≠ k`), and
  `augCoordQuad_eq_dotProduct` proves the exact identity
  `augCoordQuad A ρ u v = u ⬝ᵥ ((Aᵀ * Matrix.diagonal ρ * A) *ᵥ v)`.

### 2. Scalar vs. Diagonal Augmentation Symbol and Relaxation Parameter Notation

- **Source location**: `v1.tex`, Section II-A (`\label{alg1}`, line 170, line 224) and Section III-B (Online Computation box, lines 387 and 391).
- **Note**:
  - Equation `(4)` (`\label{eq_inv}`, line 224) and Online Computation step 3 (line 391) write the
    diagonal augmentation matrix $\varrho = \mathrm{diag}(\rho_1, \dots, \rho_m)$ on the left-hand
    side $(P + \sigma I + A^\top \varrho A)\tilde{\mathbf{x}}^{k+1}$ while writing $\rho \mathbf{z}^k$
    on the right-hand side.
  - The over-relaxation parameter in $(0, 2)$ is denoted $\alpha$ in the prose at lines 170 and 387
    and $\gamma$ in Algorithm `1` (line 176), line 221, and Section IV (line 446).
- **Formalization**: Both direct and indirect OSQP operators (`osqpKKTMatrix`, `osqpReducedMatrix`,
  `osqpReducedRhs`, `osqpRelaxProjectDual`, `osqpIndirectStep`) are parameterized uniformly by a
  diagonal weight vector `ρ : κ → ℝ` (with `Matrix.diagonal ρ`) and relaxation parameter `γ : ℝ`.

### 3. Four-Decimal Rounding in the Section IV Printed Offline Vectors

- **Source location**: `v1.tex`, Section IV (lines 423–444).
- **Note**: The vectors $d_1, d_2, d_3, d_4$ and diagonal matrix
  $\varrho_{\mathrm{off}} = \mathrm{diag}(0.1000, 0.1087, 0.1757, 0.1631)$ are printed rounded to
  four decimal places, so the bilinear products in Eq. `(7)` vanish up to rounding precision rather
  than identically to $0$ in exact rational arithmetic.
- **Formalization**: `Papers/arxiv_2503_05941/NumericalBenchmark.lean` formalizes both:
  `kumarBenchPrintedDirs_approx_decoupled` certifies exact rational off-diagonal bounds
  ($< 10^{-3}$ for `primalCoordQuad` and $< 3 \times 10^{-4}$ for `augCoordQuad`) for the printed
  four-decimal vectors `kumarBenchPrintedDirs`, while `kumarBench_offline_and_cg_comparison`
  establishes the existence of an exact unrounded decoupled conjugate basis for the Section IV
  problem data.

## Source & Attribution

- **Title**: *Choosing Augmentation Parameters in OSQP- A New Approach based on Conjugate Directions*
- **Author(s)**: Avinash Kumar
- **Copyright**: Copyright © 2025 Avinash Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.05941 (`arXiv:2503.05941v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Formalization Summary

This project formalizes the mathematical formulations, algorithms, conjugacy invariance theorems,
adaptive augmentation rules, and numerical benchmark properties of `arXiv:2503.05941v2` in Lean 4
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical content**:
  1. **Convex QP & Split ADMM Formulation (Section II-A, Eqs. `(1)`–`(4)`, Algorithm `1`)**:
     Equivalence between the box-constrained quadratic program
     $\min \frac{1}{2} x^\top P x + q^\top x$ subject to $l \le A x \le u$ and its
     split ADMM form $A x = z,\; z \in [l, u]$, Euclidean box projection,
     unconditional nonsingularity and unique solvability of the $2 \times 2$ quasi-definite KKT
     system, positive definiteness of the indirect Schur-complement matrix
     $P + \sigma I + A^\top \mathrm{diag}(\rho) A$, and exact iterate agreement
     between the direct and indirect OSQP steps.
  2. **Conjugate Direction & Hestenes–Stiefel CG Methods (Section II-B, Definition `1`, Eq. `(5)`,
     Algorithms `2`–`3`, Theorem `1`)**:
     Linear independence and basis spanning of $A$-conjugate direction families,
     expanding-subspace residual orthogonality and exact termination in at most $n$ steps for both
     the Conjugate Direction method and the Hestenes–Stiefel
     Conjugate Gradient recurrence.
  3. **Conjugate-Direction Augmentation Selection & Scalability-Invariance (Section III,
     Proposition `1`, Eqs. `(6)`–`(9)`, Offline & Online Computation)**:
     Standard-basis expansion of off-diagonal conjugacy, the
     decoupled offline system, scalar rescaling invariance $\varrho \mapsto a
     \varrho$, unconditional solvability of the offline phase for any $P \succeq 0$, $\sigma > 0$,
     and $\varrho_{\mathrm{off}} \succ 0$ via simultaneous congruence diagonalization,
     Stellato–Boyd diagonal initialization, positivity and positive
     definiteness preservation under residual-ratio adaptive updates,
     all-iteration conjugacy invariance and exact step equivalence of the online cached-CD OSQP
     algorithm with $N_c$ freezing, and global QP optimality at zero-residual KKT fixed points.
  4. **Four-Dimensional Numerical Benchmark (Section IV, Table `I`)**:
     Positive definiteness of the $4 \times 4$ benchmark Hessian ($\det P = 6$), active-bound
     unique global minimizer $x^* = (-1/13, -1, 5/13, -6/13)^\top$ with multiplier
     $y^* = (0, -3/13, 0, 0)^\top$, quantitative four-decimal rounding bounds on the printed
     search directions $d_1, \dots, d_4$, initial adaptive scaling ratios at $x_0 = (1, 2, 3, 4)^\top$,
     and exact all-iteration trajectory equivalence between the cached-CD OSQP solver and the
     Hestenes–Stiefel CG-based OSQP solver.
- **Scope boundary**: Empirical hardware wall-clock timing measurements ($T_{\mathrm{tot}}$,
  $T_{\mathrm{inv}}$ in Table `I` from MATLAB R2024a) and external EPS plot figures (`f1.eps`,
  `f2.eps`, omitted from the arXiv source bundle) are outside formal proof scope; all mathematical
  identities, trajectories, and termination criteria underlying Section IV are formalized.

## Module Structure & Main Declarations

All paper-specific declarations are isolated in `namespace Papers.arxiv_2503_05941` and re-exported
by `Papers/arxiv_2503_05941.lean`:

- **`Papers/arxiv_2503_05941/OsqpBackground.lean`** (Sections I–II):
  - `osqpBoxSet`, `IsOsqpBoxFeasible`, `IsOsqpSplitFeasible`,
    `isMinOn_osqpBox_iff_isMinOn_osqpSplit`
  - `OsqpState`, `osqpKKTMatrix`, `osqpReducedMatrix`, `posDef_osqpReducedMatrix`,
    `osqpKKTMatrix_mulVec_iff_reduced`, `existsUnique_osqpKKT_solution`, `osqpDirectStep`,
    `osqpIndirectStep`, `osqpDirectStep_eq_osqpIndirectStep`
  - `conjugateDirection_converges_at_most_n_steps`, `cdIterate_osqpReducedMatrix_fin`,
    `conjugateGradient_residual_conjugate_and_converges`
- **`Papers/arxiv_2503_05941/AugmentationSelection.lean`** (Sections III–IV):
  - `stdBasisVec`, `coordVec`, `transposeCol`, `primalCoordQuad`, `augCoordQuad`,
    `conjugateDirections_osqpReducedMatrix_eq1`, `isConjugateDirections_osqpReducedMatrix_iff_eq1`
  - `IsDecoupledConjugate`, `isSimultaneousConjugate_iff_isDecoupledConjugate`,
    `IsDecoupledConjugate.smul_rho`, `IsDecoupledConjugate.isConjugateDirections_smul`,
    `exists_offline_decoupledConjugate`
  - `osqpPrimalResidual`, `osqpDualResidual`, `boydInitRho`, `osqpAugUpdateScale`,
    `osqpUpdateRho`, `osqpAugUpdateScale_pos`, `posDef_diagonal_osqpUpdateRho`
  - `OsqpOnlineState`, `osqpOnlineStep`, `osqpOnlineIter`,
    `osqpOnlineIter_invariance_and_exact_step`, `osqpOnlineIter_rho_eq_of_le`,
    `isMinOn_and_fixedPoint_of_zero_residuals`
- **`Papers/arxiv_2503_05941/NumericalBenchmark.lean`** (Section IV):
  - `kumarBenchP`, `kumarBenchA`, `kumarBenchQ`, `kumarBenchL`, `kumarBenchU`,
    `posDef_kumarBenchP`, `det_kumarBenchP`, `kumarBench_bounds_and_params`
  - `kumarBenchUnconstrainedMin_stationary_and_infeasible`, `kumarBenchOptX`, `kumarBenchOptY`,
    `kumarBench_unique_global_opt_and_fixedPoint`
  - `kumarBenchPrintedDirs`, `kumarBenchPrintedDirs_approx_decoupled`,
    `kumarBenchInitX0_residuals_and_update`, `osqpCgOnlineIter`,
    `osqpOnlineIter_eq_osqpCgOnlineIter`, `kumarBench_offline_and_cg_comparison`,
    `kumarBench_boydInit_cg_trajectory`

Reusable conjugate-direction, Hestenes–Stiefel conjugate-gradient, and simultaneous congruence
diagonalization infrastructure is provided in `PaperLib.Optimization.ConjugateDirection.Basic`
and `PaperLib.Optimization.ConjugateDirection.Simultaneous`.

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2503_05941'
```
