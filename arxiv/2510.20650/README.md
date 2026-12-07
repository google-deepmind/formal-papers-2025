# Extreme Strong Branching for QCQPs (`arXiv:2510.20650v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), of the mathematical definitions, spatial branching algorithms, convex relaxation
properties, bound-tightening guarantees, and illustrative trajectory analysis of *Extreme Strong
Branching for QCQPs* (`arXiv:2510.20650v1`) by Santanu S. Dey, Dahye Han, and Yang Wang.

## Formalization Notes

All notes below pertain to `arXiv:2510.20650v1` (*Extreme Strong Branching for QCQPs*, Santanu S.
Dey, Dahye Han, and Yang Wang, submitted October 23, 2025).

### 1. Right-Child Subproblem Inequality Direction in Section 2.1

- **Source location**: `arXiv:2510.20650v1`, Section 2.1 (`\label{section:binary_search}`,
  `main_arxiv.tex` line 122).
- **Compiled statement**:
  > *"The same binary search procedure is then applied symmetrically to the right child node
  > corresponding to solving a relaxed subproblem of the form
  > $obj_R(\alpha) = \min \{c^\top x \mid x \in R_k(x_i \leq \alpha)\}$. We note that
  > $obj_R(\alpha)$ is now a monotonically non-decreasing function in $\alpha$."*
- **Note**: The set inside the display is written $R_k(x_i \leq \alpha)$ instead of the
  right-child relaxation $R_k(x_i \geq \alpha)$ introduced on line 109 and used in Section 2.2
  (line 177), Algorithm 1 (line 145), and Algorithm 3 (line 229). Because $R_k(x_i \leq \alpha)$
  expands as $\alpha$ increases, $\min \{c^\top x \mid x \in R_k(x_i \leq \alpha)\}$ is
  monotonically non-increasing rather than monotonically non-decreasing in $\alpha$.
- **Lean counterexamples & amended statements**:
  - `Papers.arxiv_2510_20650.not_monotoneOn_objL_unitInterval` (`Relaxation.lean`) proves on the
    nonempty compact convex unit interval $R_k = [0, 1]$ with linear objective $c(x) = -x_0$ that
    every left-half-space subproblem $\alpha \in [0, 1]$ is nonempty and feasible, yet
    $\alpha \mapsto \min \{c^\top x \mid x \in R_k \cap \{x_0 \le \alpha\}\}$ fails to be
    monotonically non-decreasing on $[0, 1]$ (taking value $-1/4$ at $\alpha = 1/4$ and $-3/4$ at
    $\alpha = 3/4$).
  - `Papers.arxiv_2510_20650.not_monotoneOn_fig1_left_mccormick` (`Examples.lean`) proves the
    same failure on rebuilt McCormick LP relaxations of the concrete QCQP `fig1QCQP` over $[0, 1]$.
  - `Papers.arxiv_2510_20650.monotone_objR`, `Papers.arxiv_2510_20650.monotone_objR_inter`
    (`Relaxation.lean`), `Papers.arxiv_2510_20650.monotone_mccormickRightVal` (`QCQP.lean`), and
    `Papers.arxiv_2510_20650.monotone_fig1_right_mccormick` (`Examples.lean`) establish monotone
    non-decrease for the intended right-child relaxation $R_k(x_i \geq \alpha)$.

### 2. Transposed Bound Arguments in Algorithm 1 Calls to `binary_search`

- **Source location**: `arXiv:2510.20650v1`, Algorithm 1 (`\label{algo:extreme_branch}`,
  `main_arxiv.tex` lines 143 and 145), in conjunction with the `binary_search` subroutine
  (`main_arxiv.tex` lines 184–190).
- **Compiled pseudocode**:
  - Algorithm 1 line 143 invokes
    `binary_search(i, \leq, lb_L, ub_L, \overline{ub}_i, B_L, O_L)`.
  - Algorithm 1 line 145 invokes
    `binary_search(i, \geq, ub_R, lb_R, \overline{lb}_i, B_R, O_R)`.
  - Inside `binary_search(i, \diamond, p_1, p_2, \overline{b}_i, B, O)` (lines 188–190), when
    `obj > obj_{ub}`, line 190 updates the fifth parameter via `\overline{b}_i := \alpha`.
- **Note**: As explained in Section 2.1 (line 120), Remark 1 (`\label{remark:bound_tighten}`,
  lines 168–177), and Figure 1 (line 312), pruning the left child ($x_i \leq \alpha$) implies
  $x_i \geq \alpha$ and therefore tightens the *lower* bound $\overline{lb}_i$, whereas pruning the
  right child ($x_i \geq \alpha$) implies $x_i \leq \alpha$ and therefore tightens the *upper* bound
  $\overline{ub}_i$. Passing $\overline{ub}_i$ on line 143 and $\overline{lb}_i$ on line 145
  transposes the two bound targets: left-branch pruning overwrites $\overline{ub}_i$ with a valid
  lower bound and right-branch pruning overwrites $\overline{lb}_i$ with a valid upper bound, which
  can invert the variable bounds ($\overline{lb}_i > \overline{ub}_i$) and cut off the global
  optimal solution.
- **Lean counterexample & amended statements**:
  - `Papers.arxiv_2510_20650.extremeStrongBranchingLiteral` (`Algorithm.lean`) models the literal
    argument order from lines 143 and 145, and
    `Papers.arxiv_2510_20650.fig1_literal_bounds_inverted_and_cuts_off_minimizer` (`Examples.lean`)
    proves on the nonempty compact QCQP `fig1QCQP` (with feasible incumbent upper bound
    `fig1ObjUb = -21/8` and unique global minimizer `fig1Opt = (7/16, -49/16)`) that the literal
    wiring produces inverted bounds `lbTight 0 = 5/8 > 1/4 = ubTight 0`, an empty variable box
    `boxSet outLit.lbTight outLit.ubTight = ∅`, and excludes `fig1Opt`.
  - `Papers.arxiv_2510_20650.extremeStrongBranching` (`Algorithm.lean`) and
    `Papers.arxiv_2510_20650.QCQP.extremeStrongBranching` (`BranchAndBound.lean`) pass
    $\overline{lb}_i$ to the left search and $\overline{ub}_i$ to the right search; soundness and
    global-minimizer preservation are proved in `extremeStrongBranching_bounds_sound`,
    `QCQP.extremeStrongBranching_bounds_sound`,
    `QCQP.extremeStrongBranching_preserves_global_minimizer`, and
    `fig1_extremeStrongBranching_complete`.

## Source & Attribution

- **Title**: *Extreme Strong Branching for QCQPs*
- **Author(s)**: Santanu S. Dey, Dahye Han, Yang Wang
- **Copyright**: Copyright © 2025 Santanu S. Dey, Dahye Han, Yang Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.20650 (`arXiv:2510.20650v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable mathematical definition, remark, algorithmic specification, relaxation model, and
illustrative geometric construction in `arXiv:2510.20650v1` is formalized in Lean with standard Lean
axioms (no external axioms or unproven hypotheses):

- **Section 2 — Extreme Strong Branching Algorithm**:
  - Extended-real subproblem minimization `minVal`, Euclidean linear objectives `linearObj`, valid
    relaxation dual bounds (`relaxation_dual_bound`), and the exact epigraph lifting (`epigraphLift`,
    `minVal_epigraphLift_eq`) extending the linear-objective presentation to general nonconvex
    objectives.
  - Spatial branching half-spaces (`leftHalfspace`, `rightHalfspace`), child objective functions
    `objL` and `objR`, monotonicity (`antitone_objL`, `monotone_objR`), and the contrast between
    naive half-space splitting of a fixed relaxation (`min_objL_objR_inter_eq_parent`) and
    re-convexified child relaxations.
  - Feasibility- and optimality-based variable bound reduction (`remark_bound_tighten_left`,
    `remark_bound_tighten_right`, and global-minimizer specializations).
  - Directional binary search with simultaneous bound tightening (`binarySearchStep`,
    `binarySearchIter`), geometric interval contraction (`binarySearchIter_sub_eq`), dictionary
    cache faithfulness (`binarySearchIter_cache_sound`), cached product-score evaluation
    (`cachedOrSolve`, `evalCandidateScore`, `branchingScoreReal`, `branchingScore`), candidate
    non-emptiness on unpruned nodes (`candidatePoints_nonempty_of_feasible`), and node-level
    bound-tightening soundness and score maximality (`extremeStrongBranching_bounds_sound`,
    `extremeStrongBranching_score_maximal`, `extremeStrongBranching_unpruned_complete`).
  - Exact McCormick convex-relaxation realization (`fig1QCQP`) of the four-iteration binary-search
    trajectory, pruned regions `[0, 1/4]` and `[5/8, 1]`, candidate sets, opposite-side cache
    misses, and winning branching decision depicted in Figure 1.
- **Section 3 — QCQP Formulation, McCormick Relaxations & Spatial Branch-and-Bound**:
  - General quadratically constrained quadratic programs (`QCQP`) over `Fin n → ℝ`, compact box
    domains (`boxSet`), global minimizer attainment (`exists_global_minimizer_of_feasible`), and
    bipartite bilinear programs (`QCQP.IsBipartiteBilinear`).
  - Lifted McCormick linear programming relaxations (`InMcCormickEnvelope`,
    `QCQP.mccormickLiftedSet`, `QCQP.mccormickMinVal`), convexity and unconditional compactness of
    the lifted polyhedron, LP minimizer attainment, valid dual bounds
    (`mccormickMinVal_le_minObjVal`), exactness at variable bounds and singleton boxes, the
    quarter-width envelope error bound (`abs_sub_mul_le_quarter_width`), and box-inclusion
    monotonicity (`inMcCormickEnvelope_mono`, `mccormickMinVal_anti_box`).
  - Unconditional Extreme Strong Branching on `QCQP n m` (`QCQP.extremeStrongBranching`) preserving
    all incumbent-competitive feasible solutions and global minimizers while maximizing the
    McCormick product branching score across all `n` variables, paired with best-bound spatial
    branch-and-bound pool semantics (`BnBNode`, `poolDualBound`, `bestBoundIdx`,
    `exists_bestBoundNode`, `branchPoolAt`, `poolDualBound_le_branchPoolAt`,
    `esbBestBoundStep_sound`).
- **Section 4 & Appendix A — Performance Metrics vs. Empirical Solver Benchmarks**:
  - Formalization of the relative and percentage remaining optimality gap metrics
    (`remainingOptimalityGap`, `remainingOptimalityGapPct`) and their non-increase under best-bound
    branch-and-bound (`remainingOptimalityGap_branchPoolAt_le`), alongside concrete indefinite
    two-variable bipartite bilinear QCQP benchmarks (`bilinearExampleQCQP`, `bbpWitnessQCQP`).
  - Empirical wall-clock timings, node counts, and numerical solver comparisons in Section 4 and
    Appendix A (Tables 1–6, executed in Julia 1.11 using BARON, Ipopt, HiGHS, Gurobi, and Couenne on
    MINLPLib and finite-element model-updating test sets) are experimental measurements rather than
    mathematical theorems and are not formalized.

## Section-to-Module Mapping

| Paper Section (`arXiv:2510.20650v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 preamble & Sections 2.1–2.3 (relaxations, bound reduction, branching score) | `Papers/arxiv_2510_20650/Relaxation.lean` | `minVal`, `linearObj`, `epigraphLift`, `minVal_epigraphLift_eq`, `leftHalfspace`, `rightHalfspace`, `objL`, `objR`, `antitone_objL`, `monotone_objR`, `remark_bound_tighten_left`, `remark_bound_tighten_right`, `branchingScoreReal`, `branchingScore` |
| Sections 2.1–2.3, Algorithms 1–3 (`extreme_branch`, `binary_search`, `branch_score`) | `Papers/arxiv_2510_20650/Algorithm.lean` | `BinarySearchState`, `binarySearchStep`, `binarySearchIter`, `binarySearchIter_sub_eq`, `leftBinarySearch_bBar_le`, `le_rightBinarySearch_bBar`, `cachedOrSolve_eq_minVal`, `runVariableSearch`, `candidatePoints_nonempty_of_feasible`, `extremeStrongBranching`, `extremeStrongBranching_bounds_sound`, `extremeStrongBranching_score_maximal`, `extremeStrongBranching_unpruned_complete` |
| Section 3 (QCQPs & McCormick LP relaxations) & Section 4 (optimality gap metric) | `Papers/arxiv_2510_20650/QCQP.lean` | `QCQP`, `QCQP.IsBipartiteBilinear`, `InMcCormickEnvelope`, `abs_sub_mul_le_quarter_width`, `inMcCormickEnvelope_mono`, `QCQP.mccormickLiftedSet`, `mccormickMinVal_le_minObjVal`, `antitone_mccormickLeftVal`, `monotone_mccormickRightVal`, `remainingOptimalityGap` |
| Sections 2–3 integration (QCQP ESB & best-bound B&B pool) | `Papers/arxiv_2510_20650/BranchAndBound.lean` | `QCQP.variableSearch`, `QCQP.extremeStrongBranching`, `QCQP.extremeStrongBranching_bounds_sound`, `QCQP.extremeStrongBranching_preserves_global_minimizer`, `QCQP.extremeStrongBranching_unpruned_complete`, `BnBNode`, `poolDualBound`, `exists_bestBoundNode`, `branchPoolAt`, `poolDualBound_le_branchPoolAt`, `esbBestBoundStep_sound` |
| Section 2.3 Figure 1 illustrative example, discrepancy counterexamples & BBP witness | `Papers/arxiv_2510_20650/Examples.lean` | `min_objL_objR_inter_eq_parent`, `fig1QCQP`, `fig1_variable0_trajectory`, `fig1_opposite_side_cache_misses`, `fig1_extremeStrongBranching_complete`, `not_monotoneOn_fig1_left_mccormick`, `fig1_literal_bounds_inverted_and_cuts_off_minimizer`, `bbpWitnessQCQP`, `bbpWitnessQCQP_extremeStrongBranching_nonvacuous` |
| Top-level umbrella | `Papers/arxiv_2510_20650.lean` | Re-exports all modules under `namespace Papers.arxiv_2510_20650` |
