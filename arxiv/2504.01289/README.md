# Derivative Estimation by RKHS Regularization for Learning Dynamics from Time-Series Data

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorems, and proofs in Hailong Guo and
Haibo Li, *"Derivative estimation by RKHS regularization for learning dynamics from time-series
data"* (`arXiv:2504.01289v1`).

## Formalization Notes

The notes below record a mathematical statement discrepancy identified while formalizing
Hailong Guo and Haibo Li, *"Derivative estimation by RKHS regularization for learning dynamics
from time-series data"*, `arXiv:2504.01289v1` (`rkhs4dd.tex`),
together with its Lean 4 counterexample and amended theorems in
`Papers/arxiv_2504_01289/Kernels.lean`.

---

### 1. Integrated Gram Matrix Positivity for General Continuous Strictly Positive Definite Kernels

- **Source location**: Section 4.1, Theorem 4.2 (`\label{thm:spd}`,
  `rkhs4dd.tex`, lines 390–432) in `arXiv:2504.01289v1`.
- **Source statement and proof step**: For $X = [0, T]$ and a separable reproducing kernel
  $K(t, t') = k(t, t') I_d$ with $k : X \times X \to \mathbb{R}$ continuous and strictly positive
  definite, Theorem 4.2 states that the integrated block Gram matrix
  $\mathbf{G} = G_1 \otimes I_d \in \mathbb{R}^{nd \times nd}$ with
  $(G_1)_{ij} = \int_0^{t_i} \int_0^{t_j} k(s, t)\,\mathrm{d}s\,\mathrm{d}t$ is symmetric positive
  definite (assuming tacitly that the observation times satisfy $0 < t_1 < \dots < t_n \le T$ and
  $d \ge 1$). In the proof (`rkhs4dd.tex`, line 415), the Mean Value Theorem for Integrals is
  applied to the function-valued integral $\int_{t_{j-1}}^{t_j} k(s, \cdot)\,\mathrm{d}s$ to write
  $\int_{t_{j-1}}^{t_j} k(s, \cdot)\,\mathrm{d}s = (t_j - t_{j-1}) k(\xi_j, \cdot)$ for a single
  point $\xi_j \in (t_{j-1}, t_j)$. For a function of two variables, however, the mean-value point
  $\xi_j(u)$ depends on the second argument $u \in [0, T]$, so $\int_{t_{j-1}}^{t_j} k(s, \cdot)\,\mathrm{d}s$
  need not coincide with a scalar multiple of a single kernel section $k(\xi_j, \cdot)$.
- **Counterexample under all standing assumptions (`Papers/arxiv_2504_01289/Kernels.lean`)**:
  On $X = [0, 1]$ ($T = 1 > 0$) with $d = 1$, $n = 1$, and distinct strictly positive sample time
  $t_1 = 1 \in (0, 1]$, define $\eta(t) = \int_0^1 e^{s t}\,\mathrm{d}s$ (`RKHS.etaExp`),
  $c = \int_0^1 \eta(t)\,\mathrm{d}t > 0$ (`RKHS.normSqEtaExp`, `RKHS.normSqEtaExp_pos`), and the
  mean-zero projected exponential kernel (`RKHS.meanZeroExpKernel`)
  $$k(s, t) = e^{s t} - \frac{\eta(s)\,\eta(t)}{c}, \qquad s, t \in [0, 1].$$
  In `Papers/arxiv_2504_01289/Kernels.lean`, we prove:
  1. `RKHS.continuous_meanZeroExpKernel`: $k$ is jointly continuous on $[0, 1] \times [0, 1]$;
  2. `RKHS.isStrictlyPosDef_meanZeroExpKernel`: $k$ is symmetric and strictly positive definite on
     $[0, 1]$ (via power-series feature embedding into $\ell^2(\mathbb{N})$ and polynomial/Vandermonde
     independence against Lebesgue integration on $[0, 1]$);
  3. `RKHS.scalarIntegralGram_meanZeroExpKernel_eq_zero` and
     `RKHS.not_posDef_meanZeroExpKernel_gram`: at $t = (1)$, $\int_0^1 k(s, u)\,\mathrm{d}s = 0$
     for all $u \in [0, 1]$, so $G_1 = (0)$ and $\mathbf{G} = G_1 \otimes I_1$ is not positive
     definite.
- **Amended theorems (`Papers/arxiv_2504_01289/Kernels.lean`)**:
  1. *Necessary and sufficient characterization*
     (`RKHS.posDef_scalarIntegralGram_iff_linearIndependent`,
     `RKHS.posDef_scalarIntegralGram_kronecker_one_iff`): for any $T \ge 0$, $d \ge 1$, and any
     continuous positive-semidefinite kernel $k : [0, T] \times [0, T] \to \mathbb{R}$, the
     integrated Gram matrices $G_1$ and $\mathbf{G} = G_1 \otimes I_d$ are positive definite if and
     only if the integrated kernel sections $u \mapsto \int_0^{t_i} k(s, u)\,\mathrm{d}s$
     ($i = 1, \dots, n$) are linearly independent over $\mathbb{R}$.
  2. *Stationary Bochner open-support criterion and concrete kernels*
     (`RKHS.posDef_scalarRealIntegralGram_of_fourierAtom_open_pos`,
     `RKHS.posDef_scalarRealIntegralGram_kronecker_one_of_fourierAtom_open_pos`): whenever
     $k(s, u) = \mathrm{Re} \int_{\mathbb{R}} e^{-2\pi i (s - u)\omega}\,\mathrm{d}\mu(\omega)$ is
     the Fourier transform of a finite Borel measure $\mu$ charging every nonempty open subset of
     some nonempty open set $U \subseteq \mathbb{R}$, any injective family of strictly positive
     nodes $t_1, \dots, t_n > 0$ yields positive-definite matrices $G_1$ and
     $\mathbf{G} = G_1 \otimes I_d$ ($d \ge 1$). In particular, Theorem 4.2 holds unconditionally
     for both concrete kernel families used in Section 4.1: the Gaussian kernel
     (`RKHS.posDef_scalarRealIntegralGram_rbfGaussianKernel1D`,
     `RKHS.posDef_scalarRealIntegralGram_kronecker_one_rbfGaussianKernel1D`) and the Matérn kernel
     (`RKHS.posDef_scalarRealIntegralGram_maternScalarKernel1D`,
     `RKHS.posDef_scalarRealIntegralGram_kronecker_one_maternScalarKernel1D`).
  3. *Regularized solvability without strict positivity*: even when $G_1$ is merely positive
     semidefinite, $G_1 + \lambda I_n$ remains strictly positive definite for every $\lambda > 0$,
     and every minimizer of the finite-dimensional objective synthesizes the same unique RKHS
     derivative estimator (`RKHS.existsUnique_derivEstObjective_and_eq_of_finiteDimRegLoss` in
     `Papers/arxiv_2504_01289/IntegralRepresenter.lean`).

## Source & Attribution

- **Title**: *Derivative estimation by RKHS regularization for learning dynamics from time-series data*
- **Author(s)**: Hailong Guo, Haibo Li
- **Copyright**: Copyright © 2025 Hailong Guo, Haibo Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.01289 (`arXiv:2504.01289v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

- **Axioms**: Every declaration across all modules in `Papers.arxiv_2504_01289` is proved
  under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
  zero custom axioms.
- **Mathematical scope**: Covers all theoretical results in Sections 1–5 of `arXiv:2504.01289v1`,
  together with the global ODE trajectory existence and uniqueness property underlying trajectory
  prediction in Sections 5–6. A statement discrepancy in Section 4.1 (`Theorem 4.2`) is documented with a compiling counterexample and sharp amended theorems in
  `## Formalization Notes`. Empirical numerical benchmark tables and simulation plots in Section 6
  (forced nonlinear pendulum, Lotka–Volterra, SIR, Lorenz63, Lorenz96) are not formalized as
  numerical tables.

## Module Map

- [`Papers/arxiv_2504_01289.lean`](Papers/arxiv_2504_01289/): top-level umbrella module exporting all
  formalized components.
- [`Preliminaries.lean`](Papers/arxiv_2504_01289/Preliminaries.lean): column-stacking vectorization (`Matrix.vecCols`),
  Kronecker–Frobenius identities, autonomous ODE trajectories (`RKHS.IsAutonomousTrajectory`),
  SINDy dictionary/least-squares identities, matrix-valued reproducing kernels
  (`RKHS.IsMatrixReproducingKernel`), Moore–Aronszajn existence and isometric uniqueness, and the
  finite-sample vRKHS representer theorem.
- [`IntegralRepresenter.lean`](Papers/arxiv_2504_01289/IntegralRepresenter.lean): interval-integral evaluation operators
  (`RKHS.integralEvalCLM`), the functional reproducing identity (`Lemma 3.1`), the integral-form
  representer theorem (`Theorem 3.2`), and the finite-dimensional block Gram reduction with
  rank-deficient uniqueness (`Corollary 3.3`).
- [`Kernels.lean`](Papers/arxiv_2504_01289/Kernels.lean): separable scalar-times-identity vRKHS decomposition
  (`Proposition 4.1`), integrated Gram matrix positivity (`Theorem 4.2` counterexample
  `RKHS.meanZeroExpKernel` and sharp repaired characterizations), Gaussian RBF kernel positivity
  and exact `erf`/`erfAntideriv` closed-form double integrals, and Matérn kernel positivity and
  half-integer polynomial-exponential representation.
- [`SimultaneousFitting.lean`](Papers/arxiv_2504_01289/SimultaneousFitting.lean): separable closed-form derivative and
  trajectory matrix estimators (`Eqs. (4.5)–(4.7)`), spectral eigendecomposition reduction,
  Frobenius residual and trace regularization identities, and the L-curve signed curvature formula
  (`Section 4.2`).
- [`DynamicsRecovery.lean`](Papers/arxiv_2504_01289/DynamicsRecovery.lean): state-space vRKHS dynamics recovery
  (`Section 5`, `Eqs. (5.1)–(5.5)`), separable Kronecker coefficient formulas, Lipschitz and
  boundedness estimates for Gaussian recovered vector fields, and global existence and uniqueness
  of autonomous ODE trajectories.
- `## Formalization Notes`: detailed analysis of the Section 4.1 (`Theorem 4.2`) statement
  discrepancy, counterexample, and amended conditions.
