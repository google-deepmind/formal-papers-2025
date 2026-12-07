# A Dictionary of Closed-Form Kernel Mean Embeddings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of François-Xavier Briol, Alexandra Gessner, Toni Karvonen, and Maren Mahsereci, *A Dictionary of Closed-Form Kernel Mean Embeddings* (`arXiv:2504.18830v1`, April 2025).

## Scope

This formalization covers every mathematical definition, kernel-measure closed-form identity, compositional construction rule, and Stein kernel identity in Sections 1–4 of `arXiv:2504.18830v1` (Section 5 introduces the authors' companion Python library `kernel_embedding_dictionary` and contains no mathematical theorems). All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Four formula discrepancies in `arXiv:2504.18830v1` (Section 3.3 Equation `(34)`, Section 3.6 Equation `(48)`, Section 4.1 Equation `(57)`, and Section 4.1 Equations `(59)`–`(60)`) are documented with formal counterexamples and repaired statements in [Formalization Notes](#formalization-notes), together with the explicit Fubini/Tonelli absolute-summability hypotheses for infinite power series kernels (Equations `(41)`–`(44)`) and minor subscript typos.

## Source & Attribution

- **Title**: *A Dictionary of Closed-Form Kernel Mean Embeddings*
- **Author(s)**: François-Xavier Briol, Alexandra Gessner, Toni Karvonen, Maren Mahsereci
- **Copyright**: Copyright © 2025 François-Xavier Briol, Alexandra Gessner, Toni Karvonen, Maren Mahsereci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.18830 (`arXiv:2504.18830v1`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- [`Papers/arxiv_2504_18830/Defs.lean`](Papers/arxiv_2504_18830/Defs.lean): Core definitions of the kernel mean embedding $K_P(x) = \int_\Omega K(x, y)\,\mathrm{d}P(y)$ (`kernelMeanEmbedding`) and double integral $K_{PQ} = \int_\Omega \int_\Omega K(x, y)\,\mathrm{d}P(y)\,\mathrm{d}Q(x)$ (`kernelDoubleIntegral`), uniform hyperrectangle measure (`uniformBoxMeasure`), RKHS inner-product bridges, and Section 2 Bayesian quadrature, worst-case integration error (WCE), and maximum mean discrepancy (MMD) identities (Equations `(1)`–`(8)`).
- [`Papers/arxiv_2504_18830/GaussianKernel.lean`](Papers/arxiv_2504_18830/GaussianKernel.lean): Section 3.1 multivariate Gaussian kernel (`gaussianKernel`, `gaussianKernelCoord`) and closed-form mean embeddings and double integrals against uniform hyperrectangle measures and multivariate Gaussian measures, including diagonal and isotropic specializations (Equations `(10)`–`(15)`).
- [`Papers/arxiv_2504_18830/MaternUniformKernel.lean`](Papers/arxiv_2504_18830/MaternUniformKernel.lean): Section 3.2 general Matérn kernel (`maternKernel`), half-integer specialization $K^{n+1/2}$ (`maternHalfIntKernel`), explicit formulas for $\nu \in \{1/2, 3/2, 5/2, 7/2\}$, and closed-form 1D uniform mean embeddings and double integrals (Equations `(16)`–`(28)`).
- [`Papers/arxiv_2504_18830/MaternGaussianKernel.lean`](Papers/arxiv_2504_18830/MaternGaussianKernel.lean): Section 3.2 univariate Gaussian mean embeddings for Matérn kernels of smoothness orders $1/2$, $3/2$, and $5/2$ (Equations `(29)`–`(31)`).
- [`Papers/arxiv_2504_18830/WendlandKernel.lean`](Papers/arxiv_2504_18830/WendlandKernel.lean): Section 3.3 even-order Wendland kernels $K^0, K^2, K^4$, 1D uniform $K_P^0$ and repaired $K_{PP}^0$ (with counterexample for Equation `(34)`), and centered 1D Gaussian mean embeddings $K_P^0$ and $K_P^2$ (Equations `(32)`–`(36)`).
- [`Papers/arxiv_2504_18830/FBMAndPowerSeriesKernel.lean`](Papers/arxiv_2504_18830/FBMAndPowerSeriesKernel.lean): Sections 3.4 and 3.5 fractional Brownian motion kernels $K^H$ (including $K^{1/2}(x, y) = \min\{x, y\}$) on uniform intervals $[a, b] \subset (0, \infty)$ and multivariate power series kernels (including the linear kernel) on uniform hyperrectangles and centered diagonal Gaussian measures (Equations `(37)`–`(44)`).
- [`Papers/arxiv_2504_18830/SphereKernel.lean`](Papers/arxiv_2504_18830/SphereKernel.lean): Section 3.6 stationary Sobolev kernels on $\mathbb{S}^2$ (Sobolev-$3/2$ kernel $2 - \|x - y\|_2$ and smooth exponential kernel, including counterexample and squared-distance repair for Equation `(48)`) and periodic Sobolev kernels of order $2r$ on $[0, 1]$ and $\mathbb{S}^1$ with general cosine-series and Bernoulli-shift extensions (Equations `(45)`–`(51)`).
- [`Papers/arxiv_2504_18830/CompositionalEmbeddings.lean`](Papers/arxiv_2504_18830/CompositionalEmbeddings.lean): Section 4.1 compositional rules for product kernels/measures, sum kernels/mixture distributions (with counterexample and repair for the double-integral index typo in Equation `(57)`), change of measure (importance sampling), pushforward change of variable (with counterexample and repair for the direction reversal in Equations `(59)`–`(60)`), and matrix-valued kernels (Equations `(52)`–`(60)`).
- [`Papers/arxiv_2504_18830/SteinKernel.lean`](Papers/arxiv_2504_18830/SteinKernel.lean): Section 4.2 Langevin Stein reproducing kernels $\tilde{K}$ and shifted variants $\tilde{K}^C$, vanishing and constant mean embeddings ($\tilde{K}_P = \tilde{K}_{PP} = 0$, $\tilde{K}^C_P = \tilde{K}^C_{PP} = C$), unnormalized score invariance, and a concrete 1D Gaussian instantiation (Equations `(61)`–`(62)`).

## Formalization Notes

This document records mathematical discrepancies and explicit regularity hypotheses identified in *A Dictionary of Closed-Form Kernel Mean Embeddings* (`arXiv:2504.18830v1`, `main.tex`) during formalization in Lean 4, together with formal counterexamples, repaired statements, and witnesses.

### 1. Section 3.3, Equation `(34)` (`eq:Kpp_wendland0_uniform`, `main.tex:421-429`): Third-Branch Inequality for $K_{PP}^0$

- **Compiled source statement**: For the degree-0 Wendland kernel $K^0(x, y) = (1 - |x - y|/\ell)_+$ and the uniform measure $P = \mathrm{Unif}[a, b]$ with $r = b - a > 0$ and $\ell > 0$, Equation `(34)` prints
  $$K_{PP}^0 = \begin{cases} \frac{5}{12} & \text{if } r = 2\ell, \\ \frac{1}{3r^2}\ell(3r - \ell) & \text{if } \ell < r \text{ and } r \neq 2\ell, \\ 1 - \frac{1}{3\ell}r & \text{if } r > \ell, \\ \frac{1}{3r^2}\ell(9r - 2\ell) + \frac{1}{3\ell}r - 2 & \text{otherwise.} \end{cases}$$
- **Discrepancy**: Integrating Equation `(33)` (`eq:Kp_wendland0_uniform`, `main.tex:411-419`) over $[a, b]$ yields
  $$K_{PP}^0 = \begin{cases} \frac{\ell(3r - \ell)}{3r^2} & \text{if } \ell < r, \\ 1 - \frac{r}{3\ell} & \text{if } r \le \ell. \end{cases}$$
  Notice that $\frac{\ell(3r - \ell)}{3r^2}\big|_{r = 2\ell} = \frac{5}{12}$. In Equation `(34)`, the third branch prints the condition $r > \ell$ instead of $r \le \ell$, making the third branch unreachable (already covered by the first two branches) and causing all $r \le \ell$ inputs to fall through to the extraneous fourth branch.
- **Counterexample (`WendlandKernel.lean`)**: `Papers.arxiv_2504_18830.wendland0Kernel_double_uniform_paper_counterexample` proves that at $a = 0$, $b = 1/2$, and $\ell = 1$ ($r = 1/2 \le \ell$), the true double integral equals $5/6$, whereas the literal printed piecewise formula evaluates to $3/2$.
- **Repaired statement (`WendlandKernel.lean`)**: `Papers.arxiv_2504_18830.wendland0Kernel_double_uniform` proves the repaired formula with $r \le \ell$ in the third branch.

### 2. Section 3.6, Equation `(48)` (`kp_kpp_sobolevinfty_sphere`, `main.tex:530-536`): Smooth Exponential Kernel on $\mathbb{S}^2$

- **Compiled source statement**: For $K(x, y) = 48 \exp(-12 \|x - y\|_2)$ on the unit sphere $\mathbb{S}^2 \subset \mathbb{R}^3$ equipped with the uniform spherical probability measure $P$, Equation `(48)` states $K_P(x) = K_{PP} = 1 - \exp(-48)$.
- **Discrepancy**: Using the archimedean projection of the uniform measure on $\mathbb{S}^2$ onto $\langle x, y \rangle \in [-1, 1]$ (where $\|x - y\|_2 = \sqrt{2(1 - \langle x, y \rangle)} \in [0, 2]$), integrating $48 \exp(-12 \|x - y\|_2)$ gives
  $$K_P(x) = K_{PP} = \frac{1}{2} \int_{-1}^{1} 48 \exp\bigl(-12\sqrt{2(1 - z)}\bigr)\,\mathrm{d}z = 24 \int_0^2 u e^{-12u}\,\mathrm{d}u = \frac{1 - 25 e^{-24}}{6}.$$
  The value $1 - e^{-48}$ instead corresponds to the squared chordal distance kernel $K_{\mathrm{sq}}(x, y) = 48 \exp(-12 \|x - y\|_2^2)$, since $\frac{1}{2} \int_{-1}^1 48 \exp(-24(1 - z))\,\mathrm{d}z = 1 - e^{-48}$.
- **Counterexample (`SphereKernel.lean`)**: `Papers.arxiv_2504_18830.sobolevInftySphereKernel_paper_counterexample` proves $(1 - 25 e^{-24})/6 \neq 1 - e^{-48}$.
- **Repaired statements (`SphereKernel.lean`)**: `Papers.arxiv_2504_18830.sobolevInftySphereKernel_mean` and `sobolevInftySphereKernel_double` prove $K_P(x) = K_{PP} = (1 - 25 e^{-24})/6$ for $48 \exp(-12 \|x - y\|_2)$, while `sobolevInftySphereSqKernel_mean` and `sobolevInftySphereSqKernel_double` prove $K_P(x) = K_{PP} = 1 - e^{-48}$ for $48 \exp(-12 \|x - y\|_2^2)$.

### 3. Section 4.1, Equation `(57)`, Mixture and Sum Kernel Double Integral (`main.tex:592`): Summation and Measure Indices

- **Compiled source statement**: For a mixture measure $p(x) = \sum_j w_j p_j(x)$ and sum kernel $K(x, y) = \sum_{j'} \gamma_{j'} K^{j'}(x, y)$, Equation `(57)` (`main.tex:592`) prints
  $$K_{PP} = \sum_{j, j'} w_j w_{j'} \gamma_{j''} K^{j''}_{P_j P_j}.$$
- **Discrepancy**: Expanding $\iint K(x, y)\,p(y)\,p(x)\,\mathrm{d}y\,\mathrm{d}x$ sums over all three indices $(j, j', j'')$ and pairs $P_j$ with $P_{j'}$ rather than $P_j$ with itself:
  $$K_{PP} = \sum_{j, j', j''} w_j w_{j'} \gamma_{j''} K^{j''}_{P_j P_{j'}}.$$
- **Counterexample (`CompositionalEmbeddings.lean`)**: `Papers.arxiv_2504_18830.mixtureSumKernel_double_paper_counterexample` proves that for $P = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ and $K(x, y) = xy$, the true double integral equals $1/4$, whereas the diagonal-only sum $\sum_{j, j', j''} w_j w_{j'} \gamma_{j''} K^{j''}_{P_j P_j}$ evaluates to $1/2$.
- **Repaired statement (`CompositionalEmbeddings.lean`)**: `Papers.arxiv_2504_18830.mixtureSumKernel_double` proves the triple-indexed formula with $K^{j''}_{P_j P_{j'}}$.

### 4. Section 4.1, Equations `(59)`–`(60)`, Change of Variable (`main.tex:607-616`): Direction of $\varphi$ in $K^\varphi$ vs $P = \varphi_\# Q$

- **Compiled source statement**: Given a distribution $Q$ on $\Omega_Q$, an invertible map $\varphi : \Omega_Q \to \Omega$, and the pushforward $P = \varphi_\# Q$, Equations `(59)`–`(60)` (`main.tex:608-616`) define $K^\varphi(x, y) = K(\varphi(x), \varphi(y))$ and write
  $$K^\varphi_P(x) = \int_\Omega K(\varphi(x), \varphi(y))\,\mathrm{d}P(y) = \int_{\Omega_Q} K(\varphi(x), y)\,\mathrm{d}Q(y) = K_Q(\varphi(x)).$$
- **Discrepancy**: When $P = \varphi_\# Q$ with $\varphi : \Omega_Q \to \Omega$, the change-of-variables formula gives $\int_\Omega g(y)\,\mathrm{d}(\varphi_\# Q)(y) = \int_{\Omega_Q} g(\varphi(u))\,\mathrm{d}Q(u)$, so integrating $K(\varphi(x), \varphi(y))$ against $P = \varphi_\# Q$ composes $\varphi$ twice ($\int_{\Omega_Q} K(\varphi(x), \varphi(\varphi(u)))\,\mathrm{d}Q(u)$), whereas invariance holds when either (a) $K^{\varphi^{-1}}(x, y) = K(\varphi^{-1}(x), \varphi^{-1}(y))$ is integrated against $P = \varphi_\# Q$, yielding $K^{\varphi^{-1}}_P(x) = K_Q(\varphi^{-1}(x))$ and $K^{\varphi^{-1}}_{PP} = K_{QQ}$, or (b) $K^\varphi(x, y) = K(\varphi(x), \varphi(y))$ is integrated against $P$ where $Q = \varphi_\# P$, yielding $K^\varphi_P(x) = K_Q(\varphi(x))$.
- **Counterexample (`CompositionalEmbeddings.lean`)**: `Papers.arxiv_2504_18830.pushforward_kernelMeanEmbedding_paper_counterexample` proves that for $Q = \mathrm{Unif}[0, 1]$, $\varphi(t) = 2t$, $P = \varphi_\# Q$, and $K(x, y) = xy$, we have $K^\varphi_P(1) = 4 \neq 1 = K_Q(\varphi(1))$.
- **Repaired statements (`CompositionalEmbeddings.lean`)**: `Papers.arxiv_2504_18830.pushforward_kernelMeanEmbedding_pullback`, `pushforward_kernelDoubleIntegral_pullback`, and `pushforward_kernelMeanEmbedding_forward` formalize both valid directions.

### 5. Section 3.5, Equations `(41)`–`(44)` (`eq:Kp_powerseries_uniform`–`eq:Kpp_powerseries_gaussian`, `main.tex:501-513`): Fubini/Tonelli Summability Guards for Power Series Kernels

- **Compiled source statement**: `main.tex:500-514` integrates the infinite multi-index power series $K(x, y) = \sum_{\alpha \in \mathbb{N}_0^d} c_\alpha x^\alpha y^\alpha$ term-by-term against uniform hyperrectangle measures and centered diagonal Gaussian measures without stating explicit convergence assumptions.
- **Formalization note**: To justify exchanging the infinite sum and Bochner integral via Fubini/Tonelli (`MeasureTheory.integral_tsum_of_summable_integral_norm`) without totalization artifacts, `powerSeriesKernel_mean_uniform`, `powerSeriesKernel_double_uniform`, `powerSeriesKernel_mean_gaussian_diag`, and `powerSeriesKernel_double_gaussian_diag` (`FBMAndPowerSeriesKernel.lean`) make the corresponding absolute-summability hypotheses `hsum` explicit. `Papers.arxiv_2504_18830.powerSeriesKernel_infinite_witness` verifies that all four `hsum` conditions hold simultaneously for a nontrivial infinite power series.

### 6. Minor Typographical Index Corrections (`main.tex:172`, `main.tex:265`)

- **Empirical measure weights (`main.tex:172`, `Defs.lean`)**: The empirical measure is printed as $Q_n \coloneqq \sum_{i=1}^n w_n \delta_{x_i}$ (subscript typo $w_n$ for $w_i$); `Papers.arxiv_2504_18830.mmdSq_empirical_measure_eq_wceSq` uses the indexed weights `w j`.
- **Gaussian kernel uniform double integral (`main.tex:265`, Equation `(12)`, `GaussianKernel.lean`)**: The printed formula writes $\mathrm{erf}(r_i / (\ell \sqrt{2}))$ without the coordinate subscript $i$ on $\ell$; `Papers.arxiv_2504_18830.gaussianKernel_double_uniform` uses the coordinate length-scale $\ell_i$.
