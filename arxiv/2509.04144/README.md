# The Exact Distribution of the Conditional Likelihood-Ratio Test in Instrumental Variables Regression

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Malte Londschien, *"The exact distribution of the conditional likelihood-ratio test in instrumental variables regression"* (`arXiv:2509.04144v2`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

- Every mathematical definition, lemma, theorem, and corollary in the compiled LaTeX source (`main.tex`, `arXiv:2509.04144v2`) is formalized and proved with zero `sorry` placeholders and zero custom axioms, relying solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Five typographical/algebraic slips in the source LaTeX are documented with compiling Lean counterexamples and adjusted formulations in `## Formalization Notes`.
- Numerical critical-value and simulation plots (`clr.pdf`, `figure_clr_size.pdf`, `figure_clr_power.pdf` in Section 4) are numerical illustrations rather than mathematical theorems and are outside theorem scope.

## Module Map

- [`Papers/arxiv-2509.04144.lean`](Papers/arxiv_2509_04144/): top-level export module re-exporting all eight submodules below.
- [`Papers/arxiv-2509.04144/Arrowhead.lean`](Papers/arxiv_2509_04144/Arrowhead.lean): arrowhead matrix determinant identity (Lemma 1), characteristic polynomial $p_{\lambda, q}(\mu)$, secular rational function $g(\mu)$, smallest root $\mu_{\min}(\lambda, q)$, closed form for $m = 1$ (Corollary 1), Kleibergen equal-eigenvalue lower bound (Corollary 2), eigenvalue interlacing, strong-identification limit as $\lambda_{\min} \to \infty$, and compiling counterexamples for the four algebraic formalization notes in `main.tex:172, 258, 280, 404`.
- [`Papers/arxiv-2509.04144/IVAlgebra.lean`](Papers/arxiv_2509_04144/IVAlgebra.lean): projection and annihilator matrices, Anderson–Rubin and LIML test statistics, conditional likelihood-ratio statistic (Equation (1), Equation (2)), whitened concentration matrix, and orthonormal spectral reduction.
- [`Papers/arxiv-2509.04144/MainTheorems.lean`](Papers/arxiv_2509_04144/MainTheorems.lean): conditional limiting distribution `clrLimitLaw` and Markov kernel `clrLimitKernel` (Theorem 1), Moreira (2003) specialization for $m = 1$ (Corollary 1), Kleibergen (2007) strict stochastic dominance (Corollary 2), and weak convergence to $\chi^2(m)$ as $\lambda_{\min} \to \infty$.
- [`Papers/arxiv-2509.04144/WeakIVModel.lean`](Papers/arxiv_2509_04144/WeakIVModel.lean): weak-instrument linear IV regression model (Model 1), standing asymptotic assumptions (Assumption 1), and infinite-product probability space lemmas.
- [`Papers/arxiv-2509.04144/NuisanceConsistency.lean`](Papers/arxiv_2509_04144/NuisanceConsistency.lean): consistency in probability of the variance estimator $\hat{\sigma}^2$, standard deviation estimator $\hat{\sigma}$, first-stage projection vector $\hat{\gamma}$, and residualized reduced-form covariance estimator $\hat{\tilde{\Omega}}_{V_X}$.
- [`Papers/arxiv-2509.04144/AsymptoticJointGaussian.lean`](Papers/arxiv_2509_04144/AsymptoticJointGaussian.lean): joint asymptotic normality of the whitened structural error vector and nuisance-adjusted whitened regressor matrix.
- [`Papers/arxiv-2509.04144/ExactConditionalLimit.lean`](Papers/arxiv_2509_04144/ExactConditionalLimit.lean): Cochran's chi-squared decomposition, joint convergence $(\hat{\lambda}, \mathrm{LR}(\beta_0)) \to_d \Lambda \otimes_m \mathrm{clrLimitKernel}$ and regular conditional distribution (Theorem 1), Moreira specialization (Corollary 1), Kleibergen upper bound (Corollary 2), Section 4 rotational invariance in terms of $k$, $m$, and the eigenvalues of $\tilde{\mu} = \tilde{\Omega}_{V_X}^{-1} \Pi_0^T Q \Pi_0$, and the Cochran scaling counterexample (`main.tex:201`).
- [`Papers/arxiv-2509.04144/GaussianWitness.lean`](Papers/arxiv_2509_04144/GaussianWitness.lean): concrete Gaussian linear IV witness for arbitrary dimensions $0 < m \leq k$ (with explicit instances $(k, m) = (2, 1)$ and $(3, 2)$) proving joint non-vacuity of `WeakIVModel` and `WeakIVAssumption`.
- `## Formalization Notes`: detailed log of the five verified formalization notes in `arXiv:2509.04144v2` with counterexample declarations and amended statements.

## Formalization Notes

The notes below record typographical and mathematical slips found in the compiled LaTeX source (`main.tex`, `arXiv:2509.04144v2`) of Malte Londschien, *"The exact distribution of the conditional likelihood-ratio test in instrumental variables regression"*, together with compiling Lean 4 counterexamples under all standing assumptions and the amended statements proved in this formalization.

1. **Proof of Theorem 1 (`main.tex:172`): repeated index in product factor**
   - **Printed text**: In the determinant expansion of $\mu \cdot \mathrm{Id}_{m+1} - \Sigma$, the trailing product is printed as
     $$\prod_{j \geq 1,\, j \neq i} (\mu - \lambda_i)$$
     repeating $\lambda_i$ inside the product over $j \neq i$ (note that the theorem statement itself at `main.tex:95` prints $\prod_{j \geq 1,\, j \neq i} (\mu - \lambda_j)$ correctly).
   - **Counterexample**: [`erratum_172_product_index_counterexample`](Papers/arxiv_2509_04144/Arrowhead.lean) proves that for $m = 2$, $\lambda = (1, 2)$, $q = (1, 1, 1)$, and $\mu = 0$, the characteristic polynomial evaluates to $p_{\lambda, q}(0) = -2$, whereas the printed formula evaluates to $-1$.
   - **Formalization**: Replace $(\mu - \lambda_i)$ by $(\mu - \lambda_j)$ in the inner product (`arrowheadCharPoly` in [`Arrowhead.lean`](Papers/arxiv_2509_04144/Arrowhead.lean) and `charpoly_sigmaFromWhiten` in [`IVAlgebra.lean`](Papers/arxiv_2509_04144/IVAlgebra.lean)).

2. **Proof of Theorem 1 (`main.tex:201`): scaling factor in Cochran's theorem**
   - **Printed text**: After establishing $\Psi_\varepsilon \sim \mathcal{N}(0, \sigma_\varepsilon^2 \mathrm{Id}_k)$ (via $\vecop(\Psi_\varepsilon, \Psi_{\tilde X}) \to_d \mathcal{N}((0, Q^{1/2}\Pi_0), \tilde\Omega \otimes \mathrm{Id}_k)$ at `main.tex:193`), the proof writes *"We apply Cochran's theorem with $\Psi_\varepsilon / \sigma_\varepsilon^2 \sim \mathcal{N}(0, \mathrm{Id}_k)$"*, dividing by $\sigma_\varepsilon^2$ instead of $\sigma_\varepsilon$. (Line `main.tex:202` immediately divides quadratic forms by $\sigma_\varepsilon^2$, matching the intended standardization $\Psi_\varepsilon / \sigma_\varepsilon$.)
   - **Counterexample**: [`erratum_201_cochran_scaling_counterexample`](Papers/arxiv_2509_04144/ExactConditionalLimit.lean) proves for every $k > 0$ and $\sigma_\varepsilon^2 = 2$ that pushing $\mathcal{N}(0, 2 \cdot \mathrm{Id}_k)$ forward by $z \mapsto 2^{-1} z$ produces covariance $\frac{1}{2}\mathrm{Id}_k \neq \mathrm{Id}_k$, whereas scaling by $(\sqrt{2})^{-1}$ yields $\mathcal{N}(0, \mathrm{Id}_k)$.
   - **Formalization**: Standardize by $\Psi_\varepsilon / \sigma_\varepsilon \sim \mathcal{N}(0, \mathrm{Id}_k)$ (`cochran_clrFunctional_map_gaussianEps` in [`ExactConditionalLimit.lean`](Papers/arxiv_2509_04144/ExactConditionalLimit.lean)).

3. **Proof of Corollary 2 (`main.tex:258`): reversed inequality sign**
   - **Printed text**: Immediately after proving $\mu_- \leq \mu_{\min}$ (with equality if and only if $\lambda_i = \lambda_1$ for all $i$ at `main.tex:254`), the display prints
     $$\mathrm{LR}(\beta_0) \overset{d}{\to} \sum_{i=0}^m q_i - \mu_{\min} \geq \sum_{i=0}^m q_i - \mu_-,$$
     reversing the inequality sign from $\leq$ to $\geq$ (the subsequent line `main.tex:260` uses the intended upper bound $\mathrm{LR}(\beta_0) \leq \Gamma(k - m, m, \lambda_1)$).
   - **Counterexample**: [`erratum_258_reversed_inequality_counterexample`](Papers/arxiv_2509_04144/Arrowhead.lean) proves for $m = 2$, $\lambda = (1, 4)$, and $q = (1, 1, 1)$ (satisfying $\lambda_i \geq 0$, $q_i > 0$, $\lambda_0 \leq \lambda_1$, and $\lambda_0 > 0$) that strict reversed inequality holds: $\sum_{i=0}^2 q_i - \mu_{\min} < \sum_{i=0}^2 q_i - \mu_-$.
   - **Formalization**: Reverse $\geq$ to $\leq$ (`moreiraRootMinus_le_muMin` in [`Arrowhead.lean`](Papers/arxiv_2509_04144/Arrowhead.lean) and `clrLimitLaw_isStochasticallyDominated_kleibergenUpperLaw` in [`MainTheorems.lean`](Papers/arxiv_2509_04144/MainTheorems.lean)).

4. **Section 3 (`main.tex:280`): sign in Newton's method starting value**
   - **Printed text**: The starting value for Newton's method on $g(\mu)$ over $[0, \lambda_1)$ is printed as
     $$\mu_0 = \frac{1}{2}\left(\sum_{i=0}^m q_i + \lambda_1 + \sqrt{\left(\sum_{i=0}^m q_i + \lambda_1\right)^2 - 4 q_0 \lambda_1}\right),$$
     describing it as *"the bound from Corollary 2"*. Using $+ \sqrt{\cdots}$ selects the larger root $\mu_+$ of $p_1$ rather than the smaller root $\mu_- \in [0, \mu_{\min}] \subset [0, \lambda_1)$.
   - **Counterexample**: [`erratum_280_newton_start_sign_counterexample`](Papers/arxiv_2509_04144/Arrowhead.lean) proves for $m = 2$, $\lambda = (1, 4)$, and $q = (1, 1, 1)$ that the printed $\mu_0 = \mu_+$ strictly exceeds both $\lambda_1$ and $\mu_{\min}$, so it lies outside the root-finding interval $[0, \lambda_1)$.
   - **Formalization**: Use $- \sqrt{\cdots}$ ($\mu_-$) as the starting value, satisfying $0 \leq \mu_- \leq \mu_{\min} \leq \lambda_1$ (`moreiraRootMinus_le_muMin` in [`Arrowhead.lean`](Papers/arxiv_2509_04144/Arrowhead.lean)).

5. **Appendix proof of Lemma 1 (`main.tex:404`, Equation (3)): omitted factor $d_0$**
   - **Printed text**: While Lemma 1 (`main.tex:386`) correctly states $\det(A) = \prod_{i=0}^l d_i - \sum_{i=1}^l \prod_{j \geq 1,\, j \neq i} d_j \cdot a_i^2$, the second equality in the proof display at `main.tex:404` omits $d_0$ from the leading product:
     $$\left(d_0 - \sum_{i=1}^l \frac{a_i^2}{d_i}\right) \cdot \prod_{i=1}^l d_i = \prod_{i=1}^l d_i - \sum_{i=1}^l \prod_{j \geq 1,\, j \neq i} d_j \cdot a_i^2.$$
   - **Counterexample**: [`erratum_404_det_arrowhead_missing_d0_counterexample`](Papers/arxiv_2509_04144/Arrowhead.lean) proves for $l = 1$, $d_0 = 2$, $d = (3)$, and $a = (0)$ that $\det(A) = 6$, whereas the printed right-hand side evaluates to $3$.
   - **Formalization**: Retain the factor $d_0$ in the leading product, giving $d_0 \prod_{i=1}^l d_i = \prod_{i=0}^l d_i$ (`det_arrowheadMatrix` in [`Arrowhead.lean`](Papers/arxiv_2509_04144/Arrowhead.lean)).

## Source & Attribution

- **Title**: The exact distribution of the conditional likelihood-ratio test in instrumental variables regression
- **Author / Creator**: Malte Londschien
- **Source & Version**: [`arXiv:2509.04144v2`](https://arxiv.org/abs/2509.04144) (`arXiv:2509.04144`, version `v1`, submitted 2025-09-07, updated 2025-09-09)
- **Copyright Notice**: Copyright © 2025 Malte Londschien
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work is provided as-is without warranties or representations of any kind, as set forth in Section 5 of the CC BY 4.0 license (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an AI-generated adapted work translating the definitions, theorem statements, and proofs of the source preprint into Lean 4.
- **No Endorsement**: No endorsement by the original author or arXiv is implied.
