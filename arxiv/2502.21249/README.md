# A Relax-Fix-and-Exclude Algorithm for an MINLP Problem with Multilinear Interpolations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, polyhedral relaxations, subproblem fixing and
exclusion theory, algorithm convergence theorems, and offshore oil production optimization model from
`arXiv:2502.21249v2`.

## Formalization Notes

The notes below record four mathematical discrepancies encountered when formalizing the compiled
source `main.tex` (`arXiv:2502.21249v2`) in Lean 4, together with their compiling counterexamples on
genuine carriers satisfying all standing paper assumptions and the corresponding verified repairs.

---

### 1. Interior-Breakpoint Parameterization of the Binary Exclusion Cut (Eq. (25) and Algorithm 1, Lines 4 and 9)

- **Compiled source location (`arXiv:2502.21249v2`)**:
  - Section 3.3, Eq. (25) (`main.tex:956-958`):
    $$\sum_{j=1}^{n} \sum_{k\in \mathcal{I}_j} \bigl(1 - \lceil \overline{\xi}^j_k \rceil\bigr)\zeta^j_k + \sum_{l=1}^{p} \bigl\{\overline{y}_l(1 - y_l) + (1 - \overline{y}_l)y_l\bigr\} \ge 1.$$
  - Section 3.4, Algorithm 1, Line 4 (`main.tex:1317`),
    Line 9 (`main.tex:1324`), and Theorem 1 (`main.tex:1005-1007`).
- **Mathematical analysis**:
  In the extended `MILP` formulation incorporating binary `SOS2` selector variables
  $\bm{\zeta}^j \in \mathrm{SOS2}(\mathcal{I}_j) \cap \{0, 1\}^{|\mathcal{B}_j|}$ with
  $\bm{\xi}^j \le \bm{\zeta}^j$ (Eq. (19)), Line 9 of Algorithm 1 parameterizes
  the no-good cut (25) by the coordinatewise ceiling $\lceil\overline{\bm{\xi}}\rceil$
  of the continuous weight vector rather than by the active binary selector $\overline{\bm{\zeta}}$
  of the extended `MILP` solution (and Line 4 fixes $P(\lceil\overline{\bm{\xi}}\rceil, \overline{\bm{y}})$
  rather than $P(\overline{\bm{\zeta}}, \overline{\bm{y}})$).

  In dimensions $n \le 2$, no non-termination can arise: whenever $\overline{\bm{\lambda}}$ does
  not already factor as $\prod_j \overline{\xi}^j_{k_j}$ (so $\overline{C} < C$), both coordinate
  axes necessarily carry two positive weights in $\overline{\bm{\xi}}$, forcing
  $\lceil\overline{\bm{\xi}}\rceil = \overline{\bm{\zeta}}$
  (`Papers.arxiv_2502_21249.MultilinearMINLP.ceilVec_eq_selector_of_lt_erealMinlpOpt_of_le_two`).
  Consequently, both bounded trace convergence and full standalone Theorem 1 global optimality hold
  for literal ceiling parameterization when $n \le 2$
  (`Papers.arxiv_2502_21249.not_exists_infinite_isLiteralCeilCutStep_of_le_two`,
  `Papers.arxiv_2502_21249.literalCeilCutTrace_steps_le_maxRfeIters_of_le_two`,
  `Papers.arxiv_2502_21249.literalCeilCutResult_terminates_and_optimal_of_le_two`, and
  `Papers.arxiv_2502_21249.literalCeilCutResult_trichotomy_of_le_two`).

  In dimensions $n \ge 3$, however, an optimal `MILP` iterate can exhibit a positive relaxation gap
  across two fractional coordinates while sitting at a single interior breakpoint along a third
  coordinate ($\overline{\bm{\xi}}^2 = (0, 1, 0)$ on a three-breakpoint axis $\{0, 1, 2\}$, so
  $\lceil\overline{\bm{\xi}}^2\rceil = (0, 1, 0)$). The resulting ceiling-parameterized cut adds
  $\zeta^2_0 + \zeta^2_2 \ge 1$, which is satisfied by the adjacent binary `SOS2` selector
  $\overline{\bm{\zeta}}^2 = (1, 1, 0)$ (and by $(0, 1, 1)$) dominating $\overline{\bm{\xi}}^2$.
  Consequently, the same $(\overline{\bm{\xi}}, \overline{\bm{\lambda}})$ remains optimal for the
  restricted `MILP` with cost $\overline{C} < C$ at every subsequent iteration, regardless of how
  ties among global `MILP` or `NLP` optimizers are broken (even if each binary selector is further
  constrained to satisfy $\sum_k \zeta^j_k = 2$).
- **Compiling counterexample**:
  `Papers.arxiv_2502_21249.ceilLoopMINLP` in
  `Papers/arxiv_2502_21249/CutParameterization.lean` (`n = 3`, `dims = ![1, 1, 2]`, `m = 4`, `p = 0`
  on $X = [0, 1] \times [0, 1] \times [0, 2] = \mathrm{conv}(\mathcal{B})$ with
  $\mathcal{B} \subseteq X$, `IsClosed X`, nonempty feasible set, and optimal `MINLP` value $1$,
  while $\overline{C} = 0$):
  - `Papers.arxiv_2502_21249.errata_ceil_cut_infinite_loop_two_ones` and
    `Papers.arxiv_2502_21249.errata_ceil_cut_infinite_loop_exists`: construct an infinite valid
    literal execution trace starting from `(none, [])` (with $\sum_i \overline{\zeta}^j_i = 2$ on
    every axis at every step).
  - `Papers.arxiv_2502_21249.errata_ceil_cut_never_terminates`: proves that *no* finite sequence
    of literal ceiling-cut steps from `(none, [])` under *any* global `MILP` and `NLP` solvers can
    reach the termination condition $\overline{C} \ge C$.
- **Verified repair**:
  Parameterizing both the fixed `NLP` subproblem $P(\overline{\bm{\zeta}}, \overline{\bm{y}})$ and
  the binary no-good cut (25) by the extended `MILP` solution's binary `SOS2`
  selector $(\overline{\bm{\zeta}}, \overline{\bm{y}})$ guarantees
  $\mathrm{noGoodCutExpr}(\overline{\bm{\zeta}}, \overline{\bm{y}}, \overline{\bm{\zeta}}, \overline{\bm{y}}) = 0 < 1$
  at every step while preserving every unexplored `MINLP`-feasible point $(\bm{\xi}, \bm{y})$ via
  its binary ceiling lift $\bm{\zeta} = \lceil\bm{\xi}\rceil$
  (`Papers.arxiv_2502_21249.MultilinearMINLP.mem_excludedExtMilpSet_of_not_mem_fixedMinlpSet`).
  Finite termination and global optimality of the repaired algorithm in all dimensions are proved in
  `Papers.arxiv_2502_21249.rfeTrace_steps_le_maxRfeIters`,
  `Papers.arxiv_2502_21249.rfeResult_terminates_and_optimal`, and
  `Papers.arxiv_2502_21249.rfeResult_trichotomy` (`Papers/arxiv_2502_21249/Algorithm.lean`),
  alongside finite convergence of the direct ceiling-set exclusion variant using strict cut
  (24) (`Papers.arxiv_2502_21249.directExcludeTrace_steps_le_maxRfeIters`).

---

### 2. Complement Subproblem Implication in the Proof of Theorem 1 (`main.tex:1025`)

- **Compiled source location (`arXiv:2502.21249v2`)**:
  Section 3.4, proof of Theorem 1, Eq. (28) (`main.tex:1023-1026`):
  $$(\bm{\xi}, \bm{\lambda}, \bm{y}) \in \overline{P} \setminus \overline{P}(\lceil\overline{\bm{\xi}}\rceil, \overline{\bm{y}}) \implies \lceil\bm{\xi}\rceil \neq \lceil\overline{\bm{\xi}}\rceil.$$
- **Mathematical analysis**:
  When $p \ge 1$ binary decision variables $\bm{y} \in \{0, 1\}^p$ are present, membership in
  $\overline{P}(\lceil\overline{\bm{\xi}}\rceil, \overline{\bm{y}})$ requires both
  $\bm{y} = \overline{\bm{y}}$ and $\bm{\xi}^j \le \lceil\overline{\bm{\xi}}^j\rceil$ for all $j$.
  Two feasible points in $\overline{P}$ sharing the same continuous weight vector
  $\bm{\xi} = \overline{\bm{\xi}}$ while differing in their binary decisions
  ($\bm{y} \neq \overline{\bm{y}}$) belong to
  $\overline{P} \setminus \overline{P}(\lceil\overline{\bm{\xi}}\rceil, \overline{\bm{y}})$ while
  satisfying $\lceil\bm{\xi}\rceil = \lceil\overline{\bm{\xi}}\rceil$.
- **Compiling counterexample**:
  `Papers.arxiv_2502_21249.sameCeilDiffBinaryMINLP` and
  `Papers.arxiv_2502_21249.errata_eq18_same_ceil_diff_binary` in
  `Papers/arxiv_2502_21249/CutParameterization.lean` (`n = 1`, `dims = ![1]`, `m = 0`, `p = 1` on
  $X = [0, 1] = \mathrm{conv}(\mathcal{B})$ with $\mathcal{B} \subseteq X$ and `IsClosed X`).
- **Verified repair**:
  Replacing the right-hand side by the joint discrete inequality
  $(\lceil\bm{\xi}\rceil, \bm{y}) \neq (\lceil\overline{\bm{\xi}}\rceil, \overline{\bm{y}})$
  (equivalently $\lceil\bm{\xi}\rceil \neq \lceil\overline{\bm{\xi}}\rceil \lor \bm{y} \neq \overline{\bm{y}}$,
  which specializes to $\lceil\bm{\xi}\rceil \neq \lceil\overline{\bm{\xi}}\rceil$ when $p = 0$)
  holds unconditionally and suffices for the finite-subproblem counting argument in Theorem 1; see
  `Papers.arxiv_2502_21249.MultilinearMINLP.ceilVec_ne_or_y_ne_of_mem_diff_fixedMilpSet` and
  `Papers.arxiv_2502_21249.MultilinearMINLP.ceilVec_ne_of_mem_diff_fixedMilpSet_fin_zero`.

---

### 3. Problem-Level Fixed-Subproblem Convex Hull Equality and Nonempty Dimension (`main.tex:655-659, 838`)

- **Compiled source location (`arXiv:2502.21249v2`)**:
  Section 3.1 (`main.tex:655-659`): *"fixing the discrete variables always results in the convex
  hull of the MINLP problem"*, together with the implicit convention $n \ge 1$ (`main.tex:838`).
- **Mathematical analysis**:
  - At the single-cell level, `convexHull ℝ (multilinearCellGraph dims ζ₀) = marginalCellRelaxation dims ζ₀`
    (`Papers.arxiv_2502_21249.convexHull_multilinearCellGraph_eq_marginalCellRelaxation`) requires
    $0 < n$: when $n = 0$, the marginal sum constraints are vacuous, permitting $\lambda = 0$ in
    `marginalCellRelaxation` whereas every point of `multilinearCellGraph` satisfies $\lambda = 1$
    (`Papers.arxiv_2502_21249.convexHull_multilinearCellGraph_ne_marginalCellRelaxation_zero`).
  - At the problem level, equality between the convex hull of the lifted fixed `MINLP` slice
    `fixedMinlpSet ζ₀ y₀` and the fixed `MILP` slice `fixedMilpSet ζ₀ y₀` holds when $0 < n$,
    `Convex ℝ P.X`, `P.HasGridInDomain`, and $m = 0$ (`Papers.arxiv_2502_21249.MultilinearMINLP.convexHull_fixedMinlpSet_eq_fixedMilpSet`),
    because each cell slice maps linearly to the marginal relaxation on $X$. However, when even a
    single general nonlinear-interpolated inequality constraint is present ($m \ge 1$), linear
    constraints in $\bm{\lambda}$ on the marginal relaxation can remain strictly looser than the
    convex hull of the `MINLP`-feasible points within the fixed cell, even when $X$ is a grid
    box containing all breakpoints.
- **Compiling counterexamples** (`Papers/arxiv_2502_21249/Relaxation.lean`):
  - `Papers.arxiv_2502_21249.convexHull_multilinearCellGraph_ne_marginalCellRelaxation_zero`:
    sharpness of $0 < n$.
  - `Papers.arxiv_2502_21249.oneConstrGapMINLP_convexHull_fixedMinlpSet_ne_fixedMilpSet`:
    minimal $m = 1$ counterexample (`n = 2`, `p = 0`, `X = fig1Grid.box`, `HasGridInDomain`).
  - `Papers.arxiv_2502_21249.fig1GapMINLP_convexHull_fixedMinlpSet_ne_fixedMilpSet`:
    $m = 4$ counterexample on the Figure 1 geometry (`X = fig1Grid.box`, `HasGridInDomain`).
- **Verified statement**:
  `convexHull_multilinearCellGraph_eq_marginalCellRelaxation` carries the explicit nonempty
  dimension guard `0 < n`, and `MultilinearMINLP.convexHull_fixedMinlpSet_eq_fixedMilpSet` adds
  `0 < n` and `m = 0` (`Papers/arxiv_2502_21249/Relaxation.lean`).

---

### 4. Multilinear Interpolation Exactness on Off-Diagonal vs. Diagonal Quadratic Terms (`main.tex:863`)

- **Compiled source location (`arXiv:2502.21249v2`)**:
  Section 3.1 (`main.tex:863`), stating exactness of multilinear interpolation on quadratic forms
  where square terms $x_j^2$ are absent.
- **Mathematical analysis**:
  Multilinear interpolation on a rectangular grid is coordinatewise affine and therefore exact on
  separable affine functions and off-diagonal bilinear forms ($j_1 \neq j_2$), whereas diagonal
  quadratic terms $x_j^2$ are strictly convex and strictly overestimated in the interior of every
  non-degenerate grid interval.
- **Compiling counterexample**:
  `Papers.arxiv_2502_21249.multilinearInterp_diagSq_ne` (`Papers/arxiv_2502_21249/Relaxation.lean`)
  proves that on `[1, 2]^2` (`fig1Grid`), the multilinear interpolant of $z \mapsto z_0^2$ at
  $(3/2, 3/2)$ equals $5/2 \ne (3/2)^2$.
- **Verified statement**:
  `Papers.arxiv_2502_21249.multilinearInterp_offDiagBilinear` explicitly zeros diagonal terms
  (`if j₁ = j₂ then 0 else ...`) via `PaperLib`'s `multilinearInterp_of_offDiagQuad`.

## Source & Attribution

- **Title**: *A relax-fix-and-exclude algorithm for an MINLP problem with multilinear interpolations*
- **Author(s)**: Bruno Machado Pacheco, Pedro Marcolin Antunes, Eduardo Camponogara, Laio Oriel Seman, Vinícius Ramos Rosa, Bruno Ferreira Vieira, Cesar Longhi
- **Copyright**: Copyright © 2025 Bruno Machado Pacheco, Pedro Marcolin Antunes, Eduardo Camponogara, Laio Oriel Seman, Vinícius Ramos Rosa, Bruno Ferreira Vieira, Cesar Longhi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.21249 (`arXiv:2502.21249v2`); DOI: https://doi.org/10.1007/s10898-026-01603-y
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2502.21249v2`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All theorems in this directory are proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture
hypotheses:

- **Sections 2–3 (Formulation, Relaxation, Fixing, Excluding, and RFE Convergence)**:
  Formalizes the baseline mixed-integer problem (1), the extended-space `MINLP`
  formulation ($\mathcal{P}$), the marginal `MILP` relaxation ($\overline{\mathcal{P}}$),
  Proposition 1, $2^n$ support sparsity, cell
  convex-hull tightness, piecewise McCormick envelope equivalence, Figures 1–3, binary `SOS2`
  reformulation (19), fixed `NLP` subproblems (20),
  exact finite subproblem covers (26), strict and binary-selector
  exclusion cuts (24) and (25), and Algorithm 1 / Theorem 1.
  - *Global subproblem attainment*: Algorithm 1 assumes global `MILP` and `NLP` subproblem solvers
    (`main.tex:1308`). We prove Theorem 1 in three complementary forms: (i) solver-independent trace
    convergence over arbitrary global subproblem minimizers (`rfeTrace_steps_le_maxRfeIters`,
    `rfeTerminal_optimal_isMinOn`), (ii) solver-existence Theorem 1 **without** `IsClosed P.X`
    under explicit global `MILP` and fixed-`NLP` minimizer existence hypotheses
    (`exists_rfeTerminal_of_attainment`), and (iii) standalone Weierstrass execution (`rfeResult`)
    under the topological closedness condition `IsClosed P.X` on $X \subseteq \mathbb{R}^n$
    (noting that boundedness of $\bm{\lambda} \in [0, 1]^{|\mathcal{I}|}$ and $\bm{y} \in \{0, 1\}^p$
    already guarantees `erealMinlpOpt ≠ ⊥` and `erealMilpOpt ≠ ⊥`, while
    `not_exists_validRfeStep_open_interval` proves `IsClosed P.X` is mathematically necessary for
    standalone execution without external attainment hypotheses).
  - *Cut parameterization repair*: As documented in `## Formalization Notes` and proved in
    `CutParameterization.lean`, literal ceiling parameterization $(1 - \lceil\overline{\xi}^j_k\rceil)$
    in Eq. (25) terminates with full Theorem 1 global optimality for all $n \le 2$
    (`not_exists_infinite_isLiteralCeilCutStep_of_le_two`,
    `literalCeilCutTrace_steps_le_maxRfeIters_of_le_two`,
    `literalCeilCutResult_terminates_and_optimal_of_le_two`) but can cycle at interior breakpoints
    for $n \ge 3$ (`ceilLoopMINLP`, `errata_ceil_cut_never_terminates`). Parameterizing fixing and
    exclusion by the extended `MILP` solution's binary selector $(\overline{\bm{\zeta}}, \overline{\bm{y}})$
    restores finite convergence to a global optimum in all dimensions (`rfeResult_terminates_and_optimal`).
- **Section 4 (Offshore Oil Production Optimization)**:
  Formalizes the subsea well-manifold-platform production network (Figure 4) and full system of
  equations and inequalities of the offshore oil production model (Section 4),
  ratio-to-bilinear equivalence on positive flows, Footnote 3 inactive-well zero-flow closure,
  manifold activation equivalence, exact embedding into `MultilinearMINLP` (`X = G.box`,
  automatically closed and containing all grid vertices), and end-to-end RFE global oil-production
  maximization instantiated on a concrete two-well, one-manifold platform.
- **Section 5 (Computational Experiments — Out of Theorem Scope)**:
  Section 5 reports empirical runtime and optimality-gap comparisons of a Julia/JuMP implementation
  against Gurobi, SCIP, and BARON on randomly sampled benchmark instances (Tables 1–4 and
  Figures 5–6) and contains no mathematical theorems.

## Module Structure

### Reusable Optimization Infrastructure (`PaperLib/Optimization/IntegerProgramming/`)
- `PaperLib/Optimization/IntegerProgramming/SOS2Grid.lean`: `SOS2` vectors (`IsSOS2`), binary
  ceiling `ceilVec`, finite binary `SOS2` selector families (`IsSOS2Selector`), and existence,
  uniqueness, continuity, convex hull, and cell localization of barycentric weights on non-uniform
  1D `BreakpointGrid`s.
- `PaperLib/Optimization/IntegerProgramming/MultilinearGrid.lean`: `RectGrid`, `MultiIdx`,
  `prodWeights`, `multilinearEval`, `multilinearInterp`, recursive axis-by-axis `recInterp`
  equivalence, vertex convex-hull identity, exactness on separable affine products and off-diagonal
  quadratic forms, and continuity.
- `PaperLib/Optimization/IntegerProgramming/MultilinearEnvelope.lean`: `IsProdFactorization`,
  `IsMarginalConstraints`, $2^n$ support sparsity, Rikun–Keha polyhedral convex hull of multilinear
  extreme points on binary selector faces, bivariate McCormick envelope equivalence, and extended-real
  infimum (`erealInf`) lemmas.

### Paper Formalization (`Papers/arxiv_2502_21249/`, `namespace Papers.arxiv_2502_21249`)
- `Papers/arxiv_2502_21249/Defs.lean`: `MultilinearMINLP`, `OrigFeasible`, `MinlpFeasible`,
  `MilpFeasible`, `ExtMilpFeasible`, `fixedMinlpSet`, `fixedMilpSet`, `excludedExtMilpSet`,
  `excludedMilpSet`, `noGoodCutExpr`, `RfeOutcome`, and lower-boundedness of optimal values.
- `Papers/arxiv_2502_21249/Relaxation.lean`: Section 2 baseline-to-extended `MINLP` equivalence,
  Section 3.1 Proposition 1, $2^n$ sparsity, cell convex-hull tightness, piecewise McCormick
  equivalence, Figures 1 & 2 surfaces, triangulations, strict gap witness, and sharpness
  counterexamples (`0 < n`, `m = 0`, and diagonal quadratic non-exactness).
- `Papers/arxiv_2502_21249/FixExclude.lean`: Sections 3.2–3.3 binary `SOS2` equivalence,
  hyperrectangle cell localization, ceiling rounding, exact finite covers, strict and binary
  exclusion cut characterizations, and compactness / Weierstrass attainment under `IsClosed P.X`.
- `Papers/arxiv_2502_21249/Algorithm.lean`: Section 3.4 RFE state machine, universal trace finite
  convergence, solver-existence Theorem 1 (`exists_rfeTerminal_of_attainment`), standalone
  `IsClosed P.X` global optimality (and necessity witness `not_exists_validRfeStep_open_interval`),
  direct ceiling-set exclusion convergence, and end-to-end RFE optimization of the Section 4 oil
  production model.
- `Papers/arxiv_2502_21249/CutParameterization.lean`: compiling genuine-carrier counterexamples and
  sharp dimension-dependent analysis for `## Formalization Notes` (`ceilLoopMINLP`,
  `sameCeilDiffBinaryMINLP`, and full Theorem 1 finite convergence and optimality of literal
  ceiling cuts for $n \le 2$).
- `Papers/arxiv_2502_21249/OilProduction.lean`: Section 4 offshore oil production optimization
  network, physical structural properties, exact `MultilinearMINLP`
  embedding, and non-degenerate multi-component platform witness.
