# Numerical Solution of Locally Loaded Volterra Integral Equations (`arXiv:2503.21452`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, collocation discretization, convergence analysis,
and benchmark problems in *"Numerical solution of locally loaded Volterra integral equations"* by
Vladislav Byankin, Aleksandr Tynda, Denis Sidorov, and Aliona Dreglea (`arXiv:2503.21452`).

## Formalization Notes

The notes below record three statement discrepancies encountered while formalizing `arXiv:2503.21452`
(`template.tex`), together with the corresponding Lean
counterexamples and amended theorems.

### 1. Sign Convention Between Eq. (2) and the Resolvent Series Eq. (3)

- **Source location**: `template.tex` (`arXiv:2503.21452`),
  Section 2, lines 115–146 and 151–166 (Eqs. (2)–(4), Theorem 2.1, Corollary 2.1, and Theorem 2.3).
- **Note**: Section 1 introduces the locally loaded Volterra integral equation, Eq. (1),
  in the form
  $$a_0(t) x(t) + \sum_{j=1}^{m-1} a_j(t) x(t_j) = \lambda \int_{t_0}^t K(t, s) x(s)\,ds + f(t),$$
  equivalently $(Vx)(t) = a_0(t) x(t) + \sum_{j=1}^{m-1} a_j(t) x(t_j) - \lambda \int_{t_0}^t K(t, s) x(s)\,ds = f(t)$.
  At the start of Section 2, Eq. (2) writes $+ \lambda \int_{t_0}^t K(t, s) x(s)\,ds = f(t)$
  on the left-hand side while Eq. (3) defines the Neumann resolvent kernel with
  un-alternated powers $R(t, s, \lambda) = \sum_{n=1}^\infty \lambda^n K_n(t, s)$ (written up to
  $\lambda^n K_n(t, s)$ in display Eq. (3) after line 119 states that it is a uniformly
  convergent infinite series). The positive-sign series $\sum_{n=1}^\infty \lambda^n K_n(t, s)$ is
  the Volterra resolvent of $(I - \lambda \mathcal{K})$, which reduces Eq. (1);
  for Eq. (2) with $+ \lambda \mathcal{K}$, the corresponding resolvent is
  $R(t, s, -\lambda) = \sum_{n=1}^\infty (-\lambda)^n K_n(t, s)$.
- **Lean counterexample**: `Papers.arxiv_2503_21452.erratum_plusLVIE_positive_resolvent_counterexample`
  (`Papers/arxiv_2503_21452/ExistenceUniqueness.lean`) constructs a continuous instance on
  $[0, 1]$ with interior load points $0 < 1/3 < 1/2 < 1$, $a_0 \equiv 1$, $K \equiv 1$,
  $\lambda = 1$, $a_1 \equiv 0$, $a_2 \equiv -e^{1/2}$, and $f \equiv 1$ for which the matrix
  $A(\lambda)$ built from the positive-sign resolvent satisfies $\det A(1) = 1 - e \neq 0$, yet the
  $+ \lambda$ Eq. (2) admits no continuous solution in $C([0, 1], \mathbb{R})$.
- **Amended statements**: Both sign conventions are formalized cleanly via `IsLVIESolution`
  (Eq. (1), reduced by `resolventTransform ... lam` in
  `isLVIESolution_one_iff_resolventTransform`, `existsUnique_isLVIESolution_one_of_det_ne_zero`,
  `exists_pos_forall_existsUnique_isLVIESolution_one`, and
  `exists_isLVIESolution_one_parametric_family`) and `IsPlusLVIESolution` (Eq. (2), reduced by
  `resolventTransform ... (-lam)` in `isPlusLVIESolution_one_iff_resolventTransform_neg`,
  `existsUnique_isPlusLVIESolution_one_of_det_ne_zero`,
  `exists_pos_forall_existsUnique_isPlusLVIESolution_one`, and
  `exists_isPlusLVIESolution_one_parametric_family`). In addition, `det_loadMatrix_snoc_zero`,
  `rank_loadMatrix_snoc_zero`, and `nullity_loadMatrix_snoc_zero` establish that augmenting $m - 1$
  interior load nodes by a zero-weight endpoint node at $t_m = T$ preserves the determinant,
  solvability, and nullspace dimension.

### 2. Load-Node Subscripts and Row-Dependent Quadrature Weights in Eqs. (8)–(11)

- **Source location**: `template.tex` (`arXiv:2503.21452`),
  Section 3, lines 190–233 (Eqs. (8)–(10), the unnumbered auxiliary formulas on lines 210–217, and
  Eq. (11)).
- **Note**: In Eqs. (8)–(10), the discrete load sum is written
  with nodal subscript $x_{v_i}$ rather than $x_{\nu_j}$ (where $\tau_{\nu_j} = t_j$), and line 216
  factors $\sum_{j=1}^{m-1} a_{ji} x_{v_i} = (a_{1i} + \dots + a_{(m-1)i}) x_{v_i} = H_i x_{v_i}$.
  When $m \ge 3$ (two or more distinct interior load points $t_1 < t_2$, as in both model problems
  of Section 4), distinct load points correspond to distinct grid indices $\nu_1 \neq \nu_2$ and
  cannot be represented by a single unknown $x_{v_i}$ per row. Similarly, in Eq. (10) the
  kernel factor is $K(\tau_i, (\tau_{p-1} + \tau_p)/2)$, which depends on both the collocation row
  $i$ and the panel $p$, whereas line 211 writes $K(\tau_p, (\tau_{p-1} + \tau_p)/2)$ without the
  row index $i$ (and line 230 shifts $(-J_{i, i-1} - J_{i, i}) x_{i-1}$ to
  $(-J_{i-2} - J_{i-1}) x_{i-1}$).
- **Lean counterexamples**:
  - `Papers.arxiv_2503_21452.erratum_single_load_index_counterexample`
    (`Papers/arxiv_2503_21452/Errata.lean`) exhibits a smooth, uniquely solvable instance on
    $[0, 1]$ with $m = 3$, $t_1 = 3/10$, $t_2 = 1/2$, $a_0 \equiv 1$, $K \equiv 1$, $\lambda = 1/4$,
    and exact solution $x(t) = \cos t$ for which any vector satisfying row $0$ of the single-index
    factored equation deviates from $\cos t$ in $C([0, 1], \mathbb{R})$ by at least
    $(2\cos(3/10) - \cos(1/2) - 1)/2 > 0$ for every $h > 0$ and every node choice $v_0$.
  - `Papers.arxiv_2503_21452.erratum_row_independent_quadWeight_counterexample`
    (`Papers/arxiv_2503_21452/Errata.lean`) exhibits a smooth, uniquely solvable instance on
    $[0, 1]$ with $m = 2$, $K(t, s) = t$, $\lambda = 1$, and exact solution $x(t) = 1$ for which
    replacing $K(\tau_i, (\tau_{p-1} + \tau_p)/2)$ by $K(\tau_p, (\tau_{p-1} + \tau_p)/2)$ yields a
    uniquely solvable $(N_h + 1) \times (N_h + 1)$ collocation system for every $0 < h \le 1/4$
    whose solution deviates from $x$ by at least $1/16$ in $C([0, 1], \mathbb{R})$, ruling out
    $\mathcal{O}(h^2)$ convergence.
- **Amended statements**: `collocationMatrix`, `collocationMatrix_mulVec_apply`, and
  `collocationMatrix_mulVec_row_expanded` (`Papers/arxiv_2503_21452/CollocationMesh.lean`) retain
  the load-specific node indices `interiorLoadIdx tGrid h j` and the row-dependent midpoint weights
  `quadWeight tGrid h K lam i p` (matching the numerical convergence tables in Section 4, while
  `collocationMatrix_mulVec_single_load` records the single-load $m = 2$ specialization).

### 3. Data Smoothness Hypothesis for the $\mathcal{O}(h^2) = \mathcal{O}(N^{-2})$ Error Bound Eq. (12)

- **Source location**: `template.tex` (`arXiv:2503.21452`),
  Section 3, lines 235–238 (Eq. (12)).
- **Note**: Eq. (12) states the quadratic uniform error bound
  $\varepsilon_h = \|X_N - x\|_{C([t_0, T])} = \mathcal{O}(N^{-2}) = \mathcal{O}(h^2)$ without
  adding smoothness hypotheses beyond Section 1–2's standing continuity assumption
  $a_j, f \in C([t_0, T])$ (and nonvanishing $a_0$ / nonsingular continuous load system). Under
  continuity alone, piecewise-linear nodal interpolation and composite midpoint quadrature converge
  uniformly as $h \to 0^+$, but need not achieve rate $\mathcal{O}(h^2)$.
- **Lean counterexample**: `Papers.arxiv_2503_21452.erratum_sqrt_not_order_h_sq`
  (`Papers/arxiv_2503_21452/Errata.lean`) constructs a continuous, uniquely solvable instance on
  $[0, 1]$ ($m = 3$, $t_1 = 3/10$, $t_2 = 1/2$, $a_0 \equiv 1$, $a_1 = a_2 \equiv 1/4$,
  $K \equiv 1$, $\lambda = 1/4$, $\det A(1/4) \neq 0$, and continuous forcing $f \in C([0, 1])$)
  with exact solution $x(t) = \sqrt{t}$ and nonsingular `collocationMatrix` for small $h > 0$,
  proving that $\|X_N - x\|_{C([0, 1])} \ge \sqrt{\tau_1}/8$ for every $h > 0$ and every nodal
  vector, so `collocationApprox` (and even best piecewise-linear approximation) violates both
  $\mathcal{O}(h^2)$ and $\mathcal{O}(N_h^{-2})$ convergence.
- **Amended statements**:
  - Under continuity (`ContinuousOn`) of $a_0, a_j, K, f$ with $a_0(t) \neq 0$ and
    $\det A(\lambda) \neq 0$, `exists_pos_collocation_solvable_and_tendsto`
    (`Papers/arxiv_2503_21452/CollocationConvergence.lean`) proves unique discrete solvability for
    sufficiently small $h > 0$ and uniform convergence $\|X_N - x\|_{C([t_0, T])} \to 0$ as
    $h \to 0^+$.
  - When $a_0, a_j, f \in C^2([t_0, T])$ and $K \in C^2([t_0, T]^2)$ with $a_0(t) \neq 0$ and
    $\det A(\lambda) \neq 0$, `contDiffOn_two_iccExtend_of_isLVIESolution`
    (`Papers/arxiv_2503_21452/Regularity.lean`) proves that the continuous solution $x$
    automatically belongs to $C^2([t_0, T])$, and `exists_pos_collocationApprox_error_le_sq`
    (`Papers/arxiv_2503_21452/CollocationConvergence.lean`) proves both
    $\|X_N - x\|_{C([t_0, T])} \le C_1 h^2$ and $\|X_N - x\|_{C([t_0, T])} \le C_2 / N_h^2$.

## Source & Attribution

- **Title**: *Numerical solution of locally loaded Volterra integral equations*
- **Author(s)**: Vladislav Byankin, Aleksandr Tynda, Denis Sidorov, Aliona Dreglea
- **Copyright**: Copyright © 2025 Vladislav Byankin, Aleksandr Tynda, Denis Sidorov, Aliona Dreglea (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.21452 (`arXiv:2503.21452v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, and theorems are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero
unproved conjectures:

- **Sections 1–2 (Operator formulation, Volterra resolvent, existence, uniqueness, and Fredholm
  theory)**: Formalized in full on the Banach space $C([t_0, T], \mathbb{R})$, including the
  continuous linear locally loaded Volterra operator, iterated Volterra kernels, uniform
  convergence and joint continuity of the parametric resolvent series, reduction to the
  finite-dimensional load system $A(\lambda) c = d_\lambda$, unique solvability when
  $\det A(\lambda) \neq 0$, small-$|\lambda|$ perturbation solvability when $\det A(0) \neq 0$, and
  the rank-nullity and transpose-orthogonality characterization of singular $(k - r)$-parameter
  solution families.
- **Section 3 (Load-aligned piecewise-linear midpoint collocation method and convergence)**:
  Formalized in full, including the composite mesh aligned with all interior load points $t_j$, the
  continuous piecewise-linear nodal interpolant $X_N \in C([t_0, T], \mathbb{R})$, the composite
  midpoint collocation linear system, discrete exponentially weighted Bielecki stability,
  discrete-to-continuous load matrix convergence, unconditional $C^0$ unique discrete solvability
  and uniform convergence, automatic $C^2([t_0, T])$ regularity of continuous solutions for $C^2$
  input data, and the uniform error bounds $\|X_N - x\|_{C([t_0, T])} \le C_1 h^2$ and
  $\|X_N - x\|_{C([t_0, T])} \le C_2 / N_h^2$.
- **Section 4 (Model Problems 1 and 2)**: Both analytical benchmark problems on $[0, 1]$
  ($x(t) = \cos t$ at $\lambda = 1/4$ and $x(t) = e^t$ at $\lambda = 1/6$) are formalized with
  exact integral verification, quantitative proofs that $\det A(\lambda) \neq 0$, global uniqueness
  in $C([0, 1], \mathbb{R})$, and instantiation of the $\mathcal{O}(h^2) = \mathcal{O}(N_h^{-2})$
  collocation convergence guarantee. Empirical floating-point error tables (Tables 1–4) and plots
  in Section 4 illustrate this proved quadratic convergence rate numerically and are not
  re-executed as floating-point transcripts in Lean.

## Section-to-Module Mapping

| Paper section (`template.tex`) | Lean module | Main contents |
|:--- |:--- |:--- |
| Section 1 (Eq. (1), operator $V$) & Section 2 (Eqs. (2)–(4)) | `Papers.arxiv_2503_21452.Resolvent` | `loadedVolterraCLM`, `IsLVIESolution`, `IsPlusLVIESolution`, `iteratedKernel`, `resolventKernel`, uniform convergence, causal bounds, `resolventTransform`, and load-coupled reduction |
| Section 2 (Eq. (5), Theorems 2.1–2.3, Corollary 2.1) | `Papers.arxiv_2503_21452.ExistenceUniqueness` | `loadMatrix`, `normalizedLoadMatrix`, `existsUnique_isLVIESolution_one_of_det_ne_zero`, `existsUnique_isLVIESolution_of_det_ne_zero`, `exists_pos_forall_existsUnique_isLVIESolution_one`, `finrank_ker_loadMatrix_eq`, `exists_loadSLAE_iff_forall_transpose_ker_dotProduct_eq_zero`, `exists_isLVIESolution_one_parametric_family`, singular witness, and Section 2 sign-convention counterexample |
| Section 3 ($C^2$ solution regularity) | `Papers.arxiv_2503_21452.Regularity` | Parametric variable-limit Volterra differentiation and automatic $C^2([t_0, T])$ bootstrap `contDiffOn_two_iccExtend_of_isLVIESolution` |
| Section 3 (Eqs. (6)–(11)) | `Papers.arxiv_2503_21452.CollocationMesh` | Load-aligned mesh `meshNode`, exact load-node indices `interiorLoadIdx`, hat-basis interpolant `piecewiseLinearApprox`, $C^2$ interpolation bound, `quadWeight`, `collocationMatrix`, and row-expanded SLAE identities |
| Section 3 (Eq. (12)) | `Papers.arxiv_2503_21452.CollocationConvergence` | `discreteVolterraMatrix`, discrete Bielecki stability, `discreteLoadMatrix` convergence to `normalizedLoadMatrix`, `exists_pos_collocation_solvable_and_tendsto`, and `exists_pos_collocationApprox_error_le_sq` |
| Section 3 formalization notes | `Papers.arxiv_2503_21452.Errata` | Counterexamples `erratum_single_load_index_counterexample`, `erratum_row_independent_quadWeight_counterexample`, and `erratum_sqrt_not_order_h_sq` |
| Section 4 (Model Problems 1 & 2) | `Papers.arxiv_2503_21452.ModelProblems` | Exact data, FTC solution verification, quantitative $\det A(\lambda) > 0$ bounds, global uniqueness in $C([0, 1], \mathbb{R})$, and $\mathcal{O}(h^2) = \mathcal{O}(N_h^{-2})$ collocation convergence for both model problems |
