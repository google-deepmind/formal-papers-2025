# Existence of Normalized Solutions to Nonlinear Schrödinger Equations on Lattice Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Zhentao He, Chao Ji, and Yifan Tao**, *"Existence of normalized solutions
to nonlinear Schrödinger equations on lattice graphs"*, `arXiv:2507.01591v1` (2025).

## Formalization Notes

The notes below record two minor statement discrepancies identified while formalizing
Zhentao He, Chao Ji, and Yifan Tao, *"Existence of normalized solutions to nonlinear Schrödinger
equations on lattice graphs"*, `arXiv:2507.01591v1`
(`Normalized_solutions_to_nonlinear_Schrodinger_equations_on_lattice_graphs.tex`). Neither affects
the validity of the main variational conclusions once stated in amended form.

### 1. Vanishing-at-Infinity Hypothesis in Proposition 2.4

- **Source location (`arXiv:2507.01591v1`)**: Section 2, Proposition 2.4 (`\label{prop4.15}`,
  lines 378–380, citing H. Hajaiej, F. Han, and B. Hua, `arXiv:2209.01003`, Proposition 4.15).
- **Compiled statement**: *"Suppose that $u_n \in \mathcal{S}(\mathbb{Z}^N)$ and $u_n \to u$
  pointwise, then $u \in \mathcal{S}(\mathbb{Z}^N)$."*
- **Observation**: Immediately preceding Definition 2.3 (`\label{defss}`, lines 370–376), the
  space of Schwarz-symmetric functions is defined by
  $\mathcal{S}(\mathbb{Z}^N) := \{u \in C_0^+(\mathbb{Z}^N) : R_{\mathbb{Z}^N} u = u\}$, where
  $C_0^+(\mathbb{Z}^N)$ consists of nonnegative functions $u : \mathbb{Z}^N \to \mathbb{R}_+$ whose
  strict superlevel sets $\{x \in \mathbb{Z}^N : |u(x)| > t\}$ are finite for all $t > 0$. Without
  requiring $u \in C_0(\mathbb{Z}^N)$, expanding cube indicator functions
  $u_n = \mathbf{1}_{[-n, n]^N} \in \mathcal{S}(\mathbb{Z}^N)$ converge pointwise on $\mathbb{Z}^N$
  to the constant function $u \equiv 1$, which does not vanish at infinity for any $N \ge 2$ and
  therefore does not belong to $\mathcal{S}(\mathbb{Z}^N)$.
- **Formal counterexample**: `Papers.arxiv_2507_01591.exists_schwarzSymmetricSet_tendsto_not_mem` in
  `Papers/arxiv_2507_01591/Preliminaries.lean` (under the paper's standing assumption $N \ge 2$).
- **Formalized statement**: `Papers.arxiv_2507_01591.mem_schwarzSymmetricSet_of_tendsto` and
  `Papers.arxiv_2507_01591.mem_schwarzSymmetricSet_of_tendsto_of_memℓp` in
  `Papers/arxiv_2507_01591/Preliminaries.lean`, adding $u \in C_0(\mathbb{Z}^N)$ (automatically
  satisfied in Section 3, line 661, since the limit minimizer satisfies
  $u \in H^1(\mathbb{Z}^N) \subset \ell^2(\mathbb{Z}^N) \subset C_0(\mathbb{Z}^N)$).

### 2. Orientation of Monotonicity on $(-\infty, 0)$ in `(f₂)` and `(f₆)`

- **Source location (`arXiv:2507.01591v1`)**: Section 1, hypotheses `(f₂)` (line 301) and `(f₆)`
  (line 305), example discussion (lines 311–318), and Section 3, proof of Lemma 3.5(iii)
  (`\label{lemem}`, line 719).
- **Compiled text**: Line 301 states `(f₂)` as *"$\frac{F(t)}{t^2}$ is non-decreasing on
  $(-\infty, 0) \cup (0, +\infty)$"* and line 305 states `(f₆)` as *"$\frac{F(t)}{t^2}$ is strictly
  increasing on $(-\infty, 0) \cup (0, +\infty)$"*, followed on lines 311–318 by the statement that
  $f(t) = |t|^{s-2}t$ ($s > 2$) and related odd nonlinearities satisfy `(f₁)`–`(f₄)`. In addition,
  line 719 applies `(f₆)` to conclude $F(\alpha u(x)) > \alpha^2 F(u(x))$ for
  $\alpha = \sqrt{m^*/m} > 1$ and $u \in S_m \setminus \{0\}$ without assuming $u \ge 0$.
- **Observation**: For $f(t) = |t|^{s-2}t$ ($s > 2$), the primitive $F(t) = \frac{1}{s}|t|^s$ is
  even, so $t \mapsto F(t)/t^2 = \frac{1}{s}|t|^{s-2}$ is strictly *decreasing* on $(-\infty, 0)$
  and strictly increasing on $(0, +\infty)$ (i.e., strictly increasing in $|t|$ along rays from the
  origin; for instance, $F(-2)/(-2)^2 = 2^{s-2}/s > 1/s = F(-1)/(-1)^2$). Likewise, if $t \mapsto
  F(t)/t^2$ is strictly increasing on $(-\infty, 0)$, then at any negative input $u(0) = -\sqrt{m}$
  with $\alpha = \sqrt{m^*/m} > 1$ one has $\alpha u(0) < u(0) < 0$ and hence
  $F(\alpha u(0)) < \alpha^2 F(u(0))$, reversing the pointwise inequality on line 719.
- **Formal counterexamples**: `Papers.arxiv_2507_01591.not_isUnionNonDecreasing_powerNonlinearity`,
  `Papers.arxiv_2507_01591.not_isUnionStrictlyIncreasing_powerNonlinearity`, and
  `Papers.arxiv_2507_01591.potential_smul_lt_of_isUnionStrictlyIncreasing_neg_single` in
  `Papers/arxiv_2507_01591/Examples.lean`.
- **Amended and companion statements**: We formalize both the radial ray-monotonicity conditions
  (`Papers.arxiv_2507_01591.IsRayNonDecreasing` and `Papers.arxiv_2507_01591.IsRayStrictlyIncreasing`, requiring $t \mapsto
  F(t)/t^2$ to be non-increasing on $(-\infty, 0)$ and non-decreasing on $(0, +\infty)$, satisfied
  by all odd benchmark families on lines 312–318) and the literal union conditions
  (`Papers.arxiv_2507_01591.IsUnionNonDecreasing` and `Papers.arxiv_2507_01591.IsUnionStrictlyIncreasing`, satisfied by even
  nonlinearities $f(t) = |t|^{s-1}$ for $s > 2$), and prove Theorem 1.1 and its corollary under
  both formulations (`Papers.arxiv_2507_01591.minEnergy_threshold_dichotomy_of_ray` and
  `Papers.arxiv_2507_01591.minEnergy_threshold_dichotomy_of_union` in `Papers/arxiv_2507_01591/MainTheorems.lean`,
  using a positive-part reduction in the literal `(f₆)` case).

## Source & Attribution

- **Title**: Existence of normalized solutions to nonlinear Schrödinger equations on lattice graphs
- **Authors**: Zhentao He, Chao Ji, Yifan Tao
- **Copyright**: Copyright © 2025 Zhentao He, Chao Ji, Yifan Tao (retained under the Creative
  Commons license below)
- **Source**: https://arxiv.org/abs/2507.01591 (`arXiv:2507.01591v1`, submitted 2025-07-02)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the original work is provided
  "as-is" and "as-available" without representations or warranties of any kind (see
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2507_01591.lean` and
  `Papers/arxiv_2507_01591/*.lean`), together with `README.md`, constitute an
  AI-generated formalization adapted from `arXiv:2507.01591v1`, translating the mathematical
  definitions, statements, and proofs into machine-checked Lean 4 code. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all sections, definitions, propositions, lemmas, corollaries, and main
theorems of `arXiv:2507.01591v1` unconditionally in **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero
omitted sections:

- **Integer lattice Sobolev spaces and discrete Schwarz rearrangement**: The lattice graph
  $\mathbb{Z}^N$ (`SimpleGraph.integerLatticeGraph N` on `Fin N → ℤ`), the discrete gradient form
  $\Gamma(u, v)$, Dirichlet energy, negative discrete Laplacian $-\Delta u$, strong maximum
  principle, Hilbert space $H^1(\mathbb{Z}^N)$ (`LatticeSobolev.LatticeH1 N`) with its true $H^1$ inner
  product and continuous linear equivalence to $\ell^2(\mathbb{Z}^N)$, iterated coordinate discrete
  Schwarz rearrangement $R_{\mathbb{Z}^N}$ (`LatticeSobolev.discreteSchwarzRearr`), Cavalieri sum
  invariance, Rellich–Kondrachov compact embedding $\mathcal{S}^p(\mathbb{Z}^N) \hookrightarrow
  \ell^q(\mathbb{Z}^N)$ ($1 \le p < q < \infty$), multi-dimensional discrete Pólya–Szegő
  inequality $\|\nabla u^*\|_2 \le \|\nabla u\|_2$, and whole-lattice discrete Sobolev ($N \ge 3$)
  and mass-critical Gagliardo–Nirenberg ($N \ge 2$) inequalities are proved from first principles in
  `PaperLib/Analysis/LatticeSobolev/`.
- **Variational structure and Euler–Lagrange bridge**: For continuous $f : \mathbb{R} \to \mathbb{R}$
  satisfying $\lim_{t \to 0} f(t)/t = 0$, the energy functional
  $I(u) = \frac{1}{2}\int_{\mathbb{Z}^N} |\nabla u|^2\,\mathrm{d}\mu - \int_{\mathbb{Z}^N} F(u)\,\mathrm{d}\mu$
  is proved to be $C^1$ Fréchet differentiable on $H^1(\mathbb{Z}^N)$
  (`Papers.arxiv_2507_01591.contDiff_energyFunctional`), and every global minimizer of $I$ on the mass sphere
  $S_m = \{u \in H^1(\mathbb{Z}^N) : \|u\|_{\ell^2}^2 = m\}$ ($m > 0$) solves the stationary
  nonlinear Schrödinger equation $-\Delta u = f(u) + \lambda u$ pointwise on $\mathbb{Z}^N$
  (`Papers.arxiv_2507_01591.exists_lagrangeMultiplier_of_isMinOn`) and is strictly positive everywhere when
  nonnegative (`Papers.arxiv_2507_01591.pos_of_nonneg_of_isMinOn_massSphere`).
- **Excitation threshold dichotomy and $L^2$-subcritical global minimizers**:
  - **Theorem 1.1 & Corollary 1.2** (`Papers.arxiv_2507_01591.minEnergy_threshold_dichotomy_of_ray`,
    `Papers.arxiv_2507_01591.minEnergy_threshold_dichotomy_of_union`,
    `Papers.arxiv_2507_01591.exists_threshold_lt_sq_and_pos_schwarzSymmetric_minimizer_of_ray`): lower boundedness
    $E_m > -\infty$, subadditivity $E_{a+b} \le E_a + E_b$, monotonicity and continuity of
    $m \mapsto E_m$, unique excitation threshold $m^* \in [0, +\infty]$ separating $E_m = 0$
    ($0 < m \le m^*$) from $E_m < 0$ ($m > m^*$), achievement of $E_m$ for $m > m^*$ by a strictly
    positive Schwarz-symmetric solution of $(P_m)$, finiteness $m^* < \zeta^2$ under `(f₄)`,
    positivity $m^* > 0$ under `(f₅)` in dimensions $N \ge 2$, and non-achievement of $E_m$ for
    $0 < m < m^*$ under `(f₆)`.
  - **Weinstein's threshold identity** (`Papers.arxiv_2507_01591.excitationThreshold_powerNonlinearity`): exact
    characterization $m^* = \bigl(\frac{p}{2} J^{p, N}\bigr)^{2/(p-2)}$ for $f(t) = |t|^{p-2}t$
    ($p > 2$), with $J^{p, N} > 0$ for $p \ge 2 + 4/N$ ($N \ge 2$).
  - **Theorem 1.3** (`Papers.arxiv_2507_01591.subcritical_minEnergy_strictAntiOn_and_minimizer`): in the
    $L^2$-subcritical regime `(f₁)` + `(f₇)`, $-\infty < E_m < 0$ for all $m > 0$, strict
    monotonicity and continuity of $m \mapsto E_m$, and achievement of $E_m$ by a strictly positive
    Schwarz-symmetric solution of $(P_m)$ for all $m > 0$ under `(f₃)` without assuming `(f₂)`.
  - **Intended-domain instantiations**: concrete verification on pure-power, additive and competing
    `±` subcritical combined-power (specifically demonstrating failure of `(f₂)` alongside Theorem
    1.3 global minimizer existence via `Papers.arxiv_2507_01591.competingPowerNonlinearity_subcritical_minimizer`),
    logarithmic combined-power (`Papers.arxiv_2507_01591.logPowerNonlinearity`), exponential, and even-power
    nonlinearities across $L^2$-subcritical, $L^2$-critical, and $L^2$-supercritical regimes
    (`Papers/arxiv_2507_01591/Examples.lean` and `Papers/arxiv_2507_01591/MainTheorems.lean`).

Two minor statement discrepancies in `arXiv:2507.01591v1` (the vanishing-at-infinity hypothesis on
the pointwise limit in Proposition 2.4 and the orientation of monotonicity of $F(t)/t^2$ on
$(-\infty, 0)$ in `(f₂)`/`(f₆)`) are documented with formal counterexamples and amended statements
in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2507.01591v1`) | Source Labels / Items | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Introduction & setup) | `\label{eqpm}`, `(f₁)`–`(f₇)`, criticality regimes, $J^{p,N}$ | `Papers/arxiv_2507_01591/Defs.lean` | `Papers.arxiv_2507_01591.potential`, `Papers.arxiv_2507_01591.energyFunctional`, `Papers.arxiv_2507_01591.massSphere`, `Papers.arxiv_2507_01591.minEnergy`, `Papers.arxiv_2507_01591.IsNormalizedSolution`, `Papers.arxiv_2507_01591.IsZeroTangent`, `Papers.arxiv_2507_01591.IsRayNonDecreasing`, `Papers.arxiv_2507_01591.IsRayStrictlyIncreasing`, `Papers.arxiv_2507_01591.IsPotentialAbsMajorized`, `Papers.arxiv_2507_01591.HasSupercriticalPoint`, `Papers.arxiv_2507_01591.HasBoundedCriticalRatioAtZero`, `Papers.arxiv_2507_01591.HasInfiniteCriticalRatioAtZero`, `Papers.arxiv_2507_01591.weinsteinQuotient` |
| Section 1 ($C^1$ variational structure) | $I \in C^1(H^1(\mathbb{Z}^N), \mathbb{R})$, Euler–Lagrange & positivity | `Papers/arxiv_2507_01591/EulerLagrange.lean` | `Papers.arxiv_2507_01591.hasFDerivAt_energyFunctional`, `Papers.arxiv_2507_01591.contDiff_energyFunctional`, `Papers.arxiv_2507_01591.exists_lagrangeMultiplier_of_isMinOn`, `Papers.arxiv_2507_01591.pos_of_nonneg_of_isMinOn_massSphere` |
| Section 1 (Benchmark nonlinearities) | Power, `±` combined-power, logarithmic combined-power, and exponential examples | `Papers/arxiv_2507_01591/Examples.lean` | `Papers.arxiv_2507_01591.powerNonlinearity`, `Papers.arxiv_2507_01591.logPowerNonlinearity`, `Papers.arxiv_2507_01591.expNonlinearity`, `Papers.arxiv_2507_01591.evenPowerNonlinearity`, `Papers.arxiv_2507_01591.competingPowerNonlinearity_subcritical`, `Papers.arxiv_2507_01591.not_isRayNonDecreasing_competingPowerNonlinearity`, `Papers.arxiv_2507_01591.not_isUnionNonDecreasing_powerNonlinearity` |
| Section 2 | Propositions 2.1–2.2, Definition 2.3, Propositions 2.4–2.7 (`\label{prointer}`–`\label{thm5.15}`) | `Papers/arxiv_2507_01591/Preliminaries.lean` | `Papers.arxiv_2507_01591.lattice_lp_norm_le_of_le`, `Papers.arxiv_2507_01591.latticeH1_equiv_lp2_bounds`, `Papers.arxiv_2507_01591.schwarzSymmetricSet`, `Papers.arxiv_2507_01591.mem_schwarzSymmetricSet_of_tendsto`, `Papers.arxiv_2507_01591.exists_subseq_convergent_in_lp_of_schwarzSymmetricLpSet`, `Papers.arxiv_2507_01591.tsum_nnreal_comp_eq_discreteSchwarzRearr`, `Papers.arxiv_2507_01591.gradL2Norm_discreteSchwarzRearr_le` |
| Section 3 (`\label{secproof}`, part 1) | Lemmas 3.1–3.3 | `Papers/arxiv_2507_01591/EnergyCurve.lean` | `Papers.arxiv_2507_01591.bddBelow_and_minEnergy_le_zero`, `Papers.arxiv_2507_01591.minEnergy_add_le`, `Papers.arxiv_2507_01591.antitoneOn_minEnergy`, `Papers.arxiv_2507_01591.continuousOn_minEnergy`, `Papers.arxiv_2507_01591.excitationThreshold`, `Papers.arxiv_2507_01591.existsUnique_excitationThreshold` |
| Section 3 (`\label{secproof}`, part 2) | Lemma 3.4, `\label{eqgnc}` | `Papers/arxiv_2507_01591/MinimizerExistence.lean` | `Papers.arxiv_2507_01591.exists_schwarzSymmetric_submass_cluster`, `Papers.arxiv_2507_01591.exists_pos_schwarzSymmetric_minimizer_of_ray`, `Papers.arxiv_2507_01591.exists_pos_schwarzSymmetric_minimizer_of_strictAntiOn`, `Papers.arxiv_2507_01591.exists_pos_mass_minEnergy_nonneg_of_boundedCriticalRatio`, `Papers.arxiv_2507_01591.minEnergy_lt_zero_of_infiniteCriticalRatio` |
| Sections 1 & 3 (Main theorems) | Lemma 3.5, Theorem 1.1, Corollary 1.2, Theorem 1.3 | `Papers/arxiv_2507_01591/MainTheorems.lean` | `Papers.arxiv_2507_01591.minEnergy_threshold_dichotomy_of_ray`, `Papers.arxiv_2507_01591.minEnergy_threshold_dichotomy_of_union`, `Papers.arxiv_2507_01591.exists_threshold_lt_sq_and_pos_schwarzSymmetric_minimizer_of_ray`, `Papers.arxiv_2507_01591.subcritical_minEnergy_strictAntiOn_and_minimizer`, `Papers.arxiv_2507_01591.excitationThreshold_powerNonlinearity`, `Papers.arxiv_2507_01591.powerNonlinearity_critical_supercritical_dichotomy`, `Papers.arxiv_2507_01591.powerNonlinearity_subcritical_minimizer`, `Papers.arxiv_2507_01591.competingPowerNonlinearity_subcritical_minimizer`, `Papers.arxiv_2507_01591.combinedLogPowerNonlinearity_minimizer` |
