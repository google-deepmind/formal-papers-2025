# Data-Driven Self-Supervised Learning for the Discovery of Solution Singularity for Partial Differential Equations (`arXiv:2506.23344v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the probabilistic singularity-detection framework, self-supervised kernel density and $k$-nearest-neighbor filtering pretext tasks, planar polynomial and polar Fourier basis representations, and analytical PDE singularity benchmarks from Difeng Cai and Paulina Sepúlveda (`arXiv:2506.23344v1`).

## Formalization Notes

The notes below record three minor mathematical discrepancies identified while formalizing
Difeng Cai and Paulina Sepúlveda, *Data-Driven Self-Supervised Learning for the Discovery of
Solution Singularity for Partial Differential Equations* (`arXiv:2506.23344v1`,
`draft.tex`), together with the counterexamples and sharp
formulations proved in Lean 4 under standard Lean axioms.

### 1. Redundant $\sin(0\cdot\theta)$ Basis Functions in the Polar Fourier Ansatz (Section 5.4, Eq. `(16)`)

- **Source location**: `draft.tex`, Section 5.4 (`\eqref{eq:fpolar}`, lines 1102–1106).
- **Note**: Equation `(16)` writes the polar Fourier detection function as
  $$f(r, \theta) = \sum_{j=0}^{J} \sum_{m=0}^{M} \bigl(a_{j,m}\,r^j\cos(m\theta) + b_{j,m}\,r^j\sin(m\theta)\bigr)$$
  with coefficient vector $\mathbf{c} = \{a_{0,0}, b_{0,0}, \dots, a_{J,M}, b_{J,M}\} \in \mathbb{R}^{2(J+1)(M+1)}$ constrained to $\norm{\mathbf{c}} = 1$. Because $\sin(0\cdot\theta) = 0$ for all $\theta \in \mathbb{R}$, the basis functions $r^j\sin(0\cdot\theta)$ ($0 \le j \le J$) vanish identically on $\mathbb{R}^2$. Consequently, setting $b_{0,0} = 1$ and all remaining entries to $0$ yields a unit-norm vector $\mathbf{c}_0 \in S^{2(J+1)(M+1)-1}$ with $f_{\mathbf{c}_0}(x) = 0$ identically on $\mathbb{R}^2$, achieving zero training loss on every dataset while predicting the entire domain closure $\overline{\Omega}$ as singular. Furthermore, for $j = 0$ and $m \ge 1$, the functions $\cos(m\theta)$ and $\sin(m\theta)$ are discontinuous at the origin $r = 0$ and do not appear in the tabular evaluations (Tables 5 and 6 use $6 = 1 + 1\cdot(2\cdot 2 + 1)$ basis functions for $J = 1, M = 2$ and $11 = 1 + 2\cdot(2\cdot 2 + 1)$ basis functions for $J = 2, M = 2$).
- **Lean counterexample and sharp formulation** (`Papers/arxiv_2506_23344/PolarFourier.lean`):
  - `Papers.arxiv_2506_23344.exists_unitSphere_literalPolarFourier_identically_zero` constructs $\mathbf{c}_0 \in \mathrm{Metric.sphere}\;0\;1$ for every $J, M \in \mathbb{N}$ such that `detectionFun (literalPolarFourierBasis J M) c₀ x = 0` for all $x \in \mathbb{R}^2$, `singularitySet Ω (detectionFun (literalPolarFourierBasis J M) c₀) = closure Ω`, and `type1Loss (literalPolarFourierBasis J M) σ X c₀ = 0`.
  - `Papers.arxiv_2506_23344.reducedPolarFourierBasis` omits the redundant $m = 0$ sine modes and $j = 0, m \ge 1$ angular modes, yielding dimension `reducedPolarFourierDim J M = 1 + J * (2 * M + 1)`. By `Papers.arxiv_2506_23344.reducedPolarFourier_ne_zero_of_mem_unitSphere`, for every $J, M \in \mathbb{N}$, $\varepsilon > 0$, and $\mathbf{c} \in \mathrm{Metric.sphere}\;0\;1$, `detectionFun (reducedPolarFourierBasis J M) c` is guaranteed to be nonzero on `Metric.ball 0 ε`.

### 2. Polar Angle Locus of the `X`-Shaped Singularity (Section 5.4, Lines 1122–1128)

- **Source location**: `draft.tex`, Section 5.4 (lines 1122–1128, Eq. `(17)`).
- **Note**: For the `X`-shaped singularity $\mathcal{S} = \{(x, y) \in (-1, 1)^2 : x^2 - y^2 = 0\}$, Section 5.4 writes in polar coordinates
  $$\mathcal{S} = \{(r, \theta) : \theta = \pm \tfrac{\pi}{4}\}, \qquad F_*(r, \theta) = r\cos(2\theta).$$
  Under the standard polar parameterization $(x, y) = (r\cos\theta, r\sin\theta)$ with $r \ge 0$ and $\theta \in (-\pi, \pi]$, the condition $\theta \in \{-\frac{\pi}{4}, \frac{\pi}{4}\}$ implies $x = r\cos\theta \ge 0$, covering only the right half of the `X` and omitting the two rays $\theta = \pm \frac{3\pi}{4}$ in the open left half-plane $x < 0$ where $F_*(r, \theta) = r\cos(2\theta)$ also vanishes.
- **Lean counterexample and sharp formulation** (`Papers/arxiv_2506_23344/PolarFourier.lean`):
  - `Papers.arxiv_2506_23344.polarXShape_counterexample_three_pi_div_four` exhibits $(r, \theta) = (\frac{1}{2}, \frac{3\pi}{4})$ with $r > 0$ and $\theta \in (-\pi, \pi]$ such that `polarToCartesian r θ` belongs to `unitSquareOpen` and the `X`-shaped singularity set with $x_0 < 0$ and `polarXShapeFun r θ = 0`, while $\theta \ne \pm \frac{\pi}{4}$ and every pair $(r', \theta')$ with $r' \ge 0$ and $\theta' \in \{-\frac{\pi}{4}, \frac{\pi}{4}\}$ satisfies $x'_0 \ge 0$.
  - `Papers.arxiv_2506_23344.polarXShapeFun_eq_zero_iff_Ioc` establishes the exact root characterization on $\theta \in (-\pi, \pi]$: $r\cos(2\theta) = 0 \iff r = 0 \lor \theta \in \{-\frac{3\pi}{4}, -\frac{\pi}{4}, \frac{\pi}{4}, \frac{3\pi}{4}\}$.
  - `Papers.arxiv_2506_23344.polarXShapeFun_cartesian_iff` establishes the Cartesian equivalence $r\cos(2\theta) = 0 \iff |r\cos\theta| = |r\sin\theta|$ for all $(r, \theta) \in \mathbb{R}^2$ and shows that allowing signed radial coordinates $r \in \mathbb{R}$ with $\theta \in \{-\frac{\pi}{4}, \frac{\pi}{4}\}$ sweeps out the full locus $\{(x, y) \in \mathbb{R}^2 : |x| = |y|\}$.

### 3. Lower Summation Index in the Type II Batch Union of Algorithm 4 (Section 4.3, Line 603 vs. Line 191 and Line 577)

- **Source location**: `draft.tex`, Section 2 (line 191), Section 4.3 (line 577), and Algorithm 4 (, line 603).
- **Note**: Section 2 (line 191) defines the aggregate vertex set from Type II batches $X^{(0)}, \dots, X^{(R)}$ as $X = \bigcup_{i=0}^R X^{(i)}$, and Section 4.3 (line 577) states that Algorithm 4 merges all Type II batches into a single set containing all points. In the pseudocode of Algorithm 4 (, line 603), the union is written $X = \bigcup_{i=1}^R X^{(i)}$, starting at $i = 1$ rather than $i = 0$ (which omits the initial coarse mesh $X^{(0)}$ and yields $X = \emptyset$ when $R = 0$).
- **Lean formalization** (`Papers/arxiv_2506_23344/ProbabilisticMLE.lean` and `Papers/arxiv_2506_23344/SelfSupervisedFiltering.lean`):
  - Both the full union `mergeBatches` ($\bigcup_{i=0}^R X^{(i)}$) and the tail union `mergeTailBatches` ($\bigcup_{i=1}^R X^{(i)}$) are formalized, together with their induced Algorithm 4 candidate sets `sslType2AllMinimizers` and `sslType2TailMinimizers`.
  - `Papers.arxiv_2506_23344.sslType2_mergeBatches_eq_mergeTailBatches_of_subset` proves that the two candidate sets coincide whenever $X^{(0)} \subseteq \bigcup_{i=1}^R X^{(i)}$ (as holds in hierarchical mesh refinement where vertices are nested).

## Source & Attribution

- **Title**: *Data-Driven Self-Supervised Learning for the Discovery of Solution Singularity for Partial Differential Equations*
- **Author(s)**: Difeng Cai, Paulina Sepúlveda
- **Copyright**: Copyright © 2025 Difeng Cai, Paulina Sepúlveda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.23344 (`arXiv:2506.23344v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes all mathematical definitions, theorems, algorithms, planar PDE test solutions, exact normalized singularity representations, and section discrepancies/repairs in `arXiv:2506.23344v1`:
  - **Section 2 (`Problem setup`)**: Singularity sets $\mathcal{S} = \{x \in \overline{\Omega} : F_*(x) = 0\}$, closedness and compactness criteria, nonzero-scalar and positive-power root invariance (Remark 2.1), Type I and Type II adaptive mesh data structures, and the linear basis ansatz $f(x) = \sum_{i=1}^k c_i \phi_i(x)$.
  - **Section 3 (`Baseline singularity detection via a probabilistic formulation`)**: Conditional Gaussian observation densities $y \mid x, \mathbf{c} \sim \mathcal{N}(f(x), \sigma^2)$, pseudo-labeled likelihoods and quadratic losses $L_1, L_2$, Theorem 3.1 (equivalence of unit-sphere maximum likelihood estimation and quadratic loss minimization), Algorithm 1, Gram-matrix symmetric positive semidefiniteness and minimum-eigenvalue characterizations, global optimizer existence, and exact noiseless singularity recovery up to sign.
  - **Section 4 (`Data-driven self-supervised singularity detection`)**: Exponential Type II batch variance schedules and label-corruption suppression (Section 4.1 and Eq. `(13)`), multivariate Gaussian kernel density estimation with Silverman's bandwidth rule (Algorithm 2), metric $k$-nearest-neighbor squared-distance cluster energy filtering (Algorithm 3), self-included vs. self-excluded $k$NN equivalence, Algorithm 4 self-supervised outlier-rejection exact recovery, and non-robust adaptive mesh clustering behavior (Remark 4.1).
  - **Section 5 (`Numerical experiments`)**: Bivariate triangular polynomial basis indexing bijection and degree-2 expansion, exact PDE solutions and unit-norm coefficient vectors for the interior circle, `L`-shaped boundary layer, `X`-shaped jump, and concentric semicircles (Tables 1–4), plus polar-to-Cartesian coordinate calculus, polar Fourier basis analysis, Section 5.4 root-locus counterexamples and repairs, and normalized polar coefficient vectors (Tables 5–6).
- **Empirical finite-element simulation boundary**: External finite-element adaptive mesh trajectories generated by Netgen/NGSolve and numerical SLSQP solver iterates reported in plots and Tables 1–6 are represented via their exact analytical PDE solutions, normalized rational/radical coefficient vectors, and verified decimal accuracy bounds rather than executing an external finite-element mesh generator or numerical optimizer.

## Module Map

- [`Papers/arxiv_2506_23344.lean`](Papers/arxiv_2506_23344/): Public umbrella module importing the four paper modules below inside `namespace Papers.arxiv_2506_23344`.
- [`Papers/arxiv_2506_23344/ProbabilisticMLE.lean`](Papers/arxiv_2506_23344/ProbabilisticMLE.lean): Sections 2–3 singularity sets, batch unions, linear ansatz, conditional Gaussian likelihoods, Theorem 3.1 MLE/loss equivalence, Gram-matrix spectral characterizations, and noiseless singularity recovery.
- [`Papers/arxiv_2506_23344/SelfSupervisedFiltering.lean`](Papers/arxiv_2506_23344/SelfSupervisedFiltering.lean): Section 4 and Eq. `(13)` Type II variance schedules, Gaussian KDE and $k$NN pretext filtering with Silverman's rule, Algorithm 4 outlier-rejection exact recovery, and Remark 4.1 non-robust adaptive mesh counterexample.
- [`Papers/arxiv_2506_23344/PlanarBases.lean`](Papers/arxiv_2506_23344/PlanarBases.lean): Bivariate polynomial basis bijection, open rectangular domains and closures, and exact analytical benchmarks for the circle, `L`-shaped boundary layer, `X`-shaped jump, and concentric semicircles.
- [`Papers/arxiv_2506_23344/PolarFourier.lean`](Papers/arxiv_2506_23344/PolarFourier.lean): Polar coordinate transformations, literal vs. reduced polar Fourier bases, polar `X`-shape root-locus analysis, and normalized polar coefficient vectors.
- `## Formalization Notes`: Formalized statement discrepancies and repairs for `arXiv:2506.23344v1`.

### Reusable Library Extensions

- [`PaperLib/Statistics/Nonparametric/DensityFiltering.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/Nonparametric/DensityFiltering.lean): Multivariate probability density kernels, standard isotropic Gaussian kernel on `EuclideanSpace ℝ (Fin d)`, Parzen–Rosenblatt KDE unit-mass preservation and equivariance, Silverman's bandwidth rule, relative-mode KDE filtering, and metric-space $k$-nearest-neighbor cluster energy and similarity-equivariant filtering.
