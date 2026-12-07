# The Generalized Marshall–Olkin Lomax Distribution (`arXiv:2510.13605v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical distribution theory, series representations, quantile and
shape measures, moments and generating functions, maximum likelihood estimation, right-censored
regression model, nested likelihood-ratio hierarchy, Dunn–Smyth quantile residual distribution, and
censored inverse-transform simulation mechanism from Ferreira and Cordeiro (`arXiv:2510.13605v1`).

## Formalization Notes

The notes below record statement, typographical, and convergence-domain discrepancies identified in
the compiled LaTeX source `GMOL.tex` of Alexsandro A. Ferreira and
Gauss M. Cordeiro, *"The generalized Marshall-Olkin Lomax distribution with applications to AIDS
and COVID-19 data"*, `arXiv:2510.13605v1` (2025). Every item cites its exact location in
`arXiv:2510.13605v1`, exhibits a machine-checked counterexample in `namespace Papers.arxiv_2510_13605`
satisfying all standing assumptions of the paper, and points to the repaired Lean definitions and
theorems.

---

### 1. Missing Brackets Around the Three-Term Numerator in Equation (4)

- **Source location**: `arXiv:2510.13605v1`, Section 2, Equation (4) (`GMOL.tex:110–112`).
- **Note**: Equation (4) prints the numerator of $f(x)$ as
  $$\tau\beta^\tau(1-\alpha)(1-\lambda)\{1 - [\beta(\beta+x)^{-1}]^\tau\}^2 + 2\alpha(1-\lambda)\{1 - [\beta(\beta+x)^{-1}]^\tau\} + \alpha\lambda$$
  without brackets enclosing the three-term quadratic expression in $G(x) = 1 - [\beta(\beta+x)^{-1}]^\tau$,
  so $\tau\beta^\tau$ multiplies only the first term (whereas the IID log-likelihood in Equation (16)
  on `GMOL.tex:295–296` separates $n\log(\tau\beta^\tau)$ from the logarithm of
  the bracketed three-term sum).
- **Counterexample under standing assumptions**: In `Papers/arxiv-2510.13605/Model.lean`,
  `gmolPdfUnbracketed` encodes the literal unbracketed expression. At $(\alpha, \lambda, \tau, \beta, x) = (1, 1, 2, 1, 1)$
  (satisfying $\alpha \in (0, 1]$, $\lambda \in [0, 1]$, $\tau > 0$, $\beta > 0$, $x > 0$),
  `gmolPdf_unbracketed_ne_deriv` proves `gmolPdfUnbracketed 1 1 2 1 1 = 1 / 8`, whereas
  `deriv (gmolCdf 1 1 2 1) 1 = 1 / 4`, and `integral_gmolPdfUnbracketed_Ioi_eq_half` proves
  $\int_0^\infty f_{\mathrm{unbr}}(x)\,dx = 1/2 \ne 1$.
- **Formalized statement**: `gmolPdf` restores the bracketed factor $\tau\beta^\tau[\cdots]$, and
  `hasDerivAt_gmolCdf` and `integral_gmolPdf_eq_one` verify $F'(x) = f(x)$ on $(0, \infty)$ and
  $\int_{-\infty}^\infty f(x)\,dx = 1$ across all $\alpha \in (0, 1]$, $\lambda \in [0, 1]$,
  $\tau > 0$, $\beta > 0$.

---

### 2. Unbracketed Numerator and Uncancelled Baseline Survival Factor in the GMOL Hazard Rate Display

- **Source location**: `arXiv:2510.13605v1`, Section 2, unnumbered hazard rate display
  (`GMOL.tex:114–116`).
- **Note**: In $h(x) = f(x) / (1 - F(x))$, the survival function satisfies
  $$1 - F(x) = \frac{(1 - G(x))\bigl[\alpha + (1 - \lambda) G(x)\bigr]}{\alpha + (1 - \alpha) G(x)}, \qquad 1 - G(x) = \frac{\beta^\tau}{(\beta + x)^\tau}.$$
  Cancelling $1 - G(x)$ against $g(x) = \tau\beta^\tau / (\beta + x)^{\tau + 1}$ leaves
  $\tau / (\beta + x)$ multiplying the bracketed quadratic numerator. The printed display omits the
  numerator brackets around $\tau\beta^\tau$ and retains $(\beta + x)^{\tau + 1}$ in the
  denominator without dividing out $1 - G(x) = \beta^\tau / (\beta + x)^\tau$.
- **Counterexample under standing assumptions**: In `Papers/arxiv-2510.13605/Model.lean`,
  `gmolHrfPrinted` encodes the printed ratio. At $(\alpha, \lambda, \tau, \beta, x) = (1, 1, 2, 1, 1)$,
  `gmolHrf_printed_ne_hazard` proves `gmolHrfPrinted 1 1 2 1 1 = 1 / 8` (and `1 / 4` even if
  brackets are inserted around the numerator while retaining $\beta^\tau / (\beta + x)^{\tau + 1}$),
  whereas `ProbabilityTheory.hazardRate (gmolMeasure 1 1 2 1) 1 = 1`.
- **Formalized statement**: `gmolHrf` cancels the baseline survival factor, and
  `gmolHrf_eq_div_survival` and `hazardRate_gmolMeasure` establish
  `gmolHrf α lam τ β x = gmolPdf α lam τ β x / (1 - gmolCdf α lam τ β x) = ProbabilityTheory.hazardRate (gmolMeasure α lam τ β) x`
  for all $\alpha \in (0, 1]$, $\lambda \in [0, 1]$, $\tau > 0$, $\beta > 0$, and $x > 0$.

---

### 3. Parameter Interval for the Transmuted Lomax Submodel at $\alpha = 1$

- **Source location**: `arXiv:2510.13605v1`, Section 2, submodel paragraph
  (`GMOL.tex:117`).
- **Note**: The text states that for $|\lambda| \le 1$ and $\alpha = 1$, Equation (1)
  becomes the transmuted Lomax distribution of Ashour and Eltehiwy (2013).
  At $\alpha = 1$, Equation (1) gives $F(x) = \lambda G(x) + (1 - \lambda) G(x)^2 = (1 + \theta) G(x) - \theta G(x)^2$
  with $\theta = \lambda - 1$, whereas the classical transmuted-$G$ family restricts $|\theta| \le 1$,
  corresponding to $\lambda \in [0, 2]$ rather than $|\lambda| \le 1$. For $\lambda \in [-1, 0)$,
  $F'(0^+) = \lambda g(0^+) < 0$ and $F(x)$ takes negative values near $0$.
- **Counterexample**: In `Papers/arxiv-2510.13605/Model.lean`, `gmolCdf_one_neg_half_neg` proves
  that at $\alpha = 1$, $\lambda = -1/2$ (satisfying $|\lambda| \le 1$), $\tau = 1$, $\beta = 1$,
  and $x = 1/4$, `gmolCdf 1 (-1 / 2) 1 1 (1 / 4) = -1 / 25 < 0`, so `gmolCdf 1 (-1 / 2) 1 1` is not
  a cumulative distribution function.
- **Formalized statement**: `isCdf_gmolCdf_one_iff` proves that for every $\tau > 0$ and $\beta > 0$,
  `ProbabilityTheory.IsCdf (gmolCdf 1 lam τ β) ↔ lam ∈ Set.Icc 0 2`.

---

### 4. Convergence Domain of the Single-Series Expansion in Equations (7)–(9)

- **Source location**: `arXiv:2510.13605v1`, Section 3.1, Equations (6)–(9)
  (`GMOL.tex:148–168`).
- **Note**: Equation (6) (citing Chesneau et al., 2022, Theorem 1)
  expands $f(x) = g_0(x) + \sum_{i=0}^\infty \sum_{j=0}^{i+1} \omega_{i,j} g_j(x)$, where the outer
  sum over $i$ converges unconditionally for every $\alpha \in (0, 1]$, $\lambda \in \mathbb{R}$,
  and $G(x) \in [0, 1]$. Interchanging the summation order in Equations (7)–(9) to
  $f(x) = g_0(x) + \sum_{j=0}^\infty \rho_j g_j(x)$ with $\rho_j = \sum_{i=\delta_j}^\infty \omega_{i,j}$
  produces $\rho_0 = (\lambda - \alpha)/\alpha$ and
  $\rho_{j+1} = (-1)^{j+1}(\lambda - \alpha)(1 - \alpha)^j / \alpha^{j+2}$. For $\lambda \ne \alpha$
  and $g(x) \ne 0$, the general term $\rho_{j+1} g_{j+1}(x)$ has ratio magnitude
  $(1 - \alpha) G(x) / \alpha$, so the single series over $j$ converges if and only if
  $(1 - \alpha) G(x) < \alpha$ (which holds for all $x > 0$ in the Lomax baseline precisely when
  $\alpha \in [1/2, 1]$, and fails for $\alpha \in (0, 1/2)$ once $G(x) \ge \alpha / (1 - \alpha)$).
- **Counterexample under standing assumptions**: In `Papers/arxiv-2510.13605/LinearRepresentation.lean`,
  `not_summable_gmoRho_expGPdf_quarter` proves that at $(\alpha, \lambda, \tau, \beta, x) = (1/4, 1, 1, 1, 1)$
  (satisfying $\alpha \in (0, 1]$, $\lambda \in [0, 1]$, $\tau > 0$, $\beta > 0$, $x > 0$, with
  $G(1) = 1/2$ and $(1 - \alpha)G(1)/\alpha = 3/2 > 1$), the sequence
  `fun j ↦ gmoRho (1 / 4) 1 j * expGPdf (lomaxCdf 1 1) (lomaxPdf 1 1) j 1` is not summable
  (generalized by `not_summable_gmoRho_expGPdf_of_le`).
- **Formalized statement**: `hasSum_gmoOmega_expGPdf` and `gmolPdf_eq_lomaxPdf_add_tsum_gmoOmega`
  establish the double-series expansion unconditionally on $\alpha \in (0, 1]$; `hasSum_gmoRho_expGPdf`
  proves the single-series expansion under the sharp condition `(1 - α) * G x < α ∨ lam = α`, with
  uniform GMOL corollaries `gmolPdf_eq_lomaxPdf_add_tsum_gmoRho` and
  `gmolPdf_eq_lomaxPdf_add_tsum_binomial` for `(1 / 2 ≤ α ∧ α ≤ 1) ∨ lam = α`.

---

### 5. Divergence of the Infinite Series for $\varphi_k$ on $\alpha \in (0, 1/2]$ (Equation (10))

- **Source location**: `arXiv:2510.13605v1`, Section 3.1, Equation (10)
  and $\varphi_k$ display (`GMOL.tex:171–178`).
- **Note**: Interchanging $\sum_{j=0}^\infty \sum_{k=0}^j$ in Equation (9) to
  $\sum_{k=0}^\infty \sum_{j=k}^\infty$ defines the Lomax mixture weights as
  $$\varphi_k = \frac{(-1)^k}{k+1}\sum_{j=k}^\infty (j+1)\binom{j}{k}\rho_j.$$
  Because $\rho_{j+1} \propto (-(1-\alpha)/\alpha)^j$, this series for $\varphi_k$ converges if and
  only if $|(1-\alpha)/\alpha| < 1$ (i.e., $\alpha \in (1/2, 1]$) or $\lambda = \alpha$, and
  diverges for every $\alpha \in (0, 1/2]$, $\lambda \ne \alpha$, and $k \in \mathbb{N}$ (note that
  Table 1 Scenario 1 uses $\alpha = 0.2$, Scenario 2 uses $\alpha = 0.1$, and Section 5 uses
  $\alpha = 0.5$). Evaluating the rational survival expansion directly in powers of
  $1 - G(x) = [\beta(\beta+x)^{-1}]^\tau$ yields the closed-form analytic continuation
  $\varphi_0 = -(\lambda - \alpha)$ and $\varphi_{k+1} = \alpha(\lambda - \alpha)(1 - \alpha)^k$,
  for which the Lomax mixture converges across the full standing domain $\alpha \in (0, 1]$.
- **Counterexample under standing assumptions**: In `Papers/arxiv-2510.13605/LinearRepresentation.lean`,
  `not_summable_gmolPhiSeries_term_of_le_half` proves that for every $\alpha \in (0, 1/2]$,
  $\lambda \ne \alpha$, and $k \in \mathbb{N}$, the defining summand of `gmolPhiSeries α lam k` is
  not summable; `not_summable_gmolPhiSeries_half_one` specializes this to the standing-domain
  point $(\alpha, \lambda) = (1/2, 1)$ at $k = 0$.
- **Formalized statement**: `gmolPhi` defines the closed-form weights across all $\alpha \in (0, 1]$,
  with `hasSum_gmolPhi_lomaxPdf`, `gmolPdf_eq_lomaxPdf_add_tsum_gmolPhi`, and
  `integral_gmolMeasure_eq_add_tsum_gmolPhi` holding unconditionally on $\alpha \in (0, 1]$, while
  `gmolPhiSeries_eq_gmolPhi` and `gmolPdf_eq_lomaxPdf_add_tsum_gmolPhiSeries` prove exact agreement
  with the infinite-series definition whenever `1 / 2 < α ∨ lam = α`.

---

### 6. Second Confluent Hypergeometric Term in the Tricomi $\Psi$ Identity (`GMOL.tex:264`)

- **Source location**: `arXiv:2510.13605v1`, Section 3.3, unnumbered Tricomi $\Psi(a, \gamma; z)$
  display (`GMOL.tex:263–265`).
- **Note**: Citing Gradshteyn and Ryzhik (2007, 9.210.1, 9.210.2, 9.211.4), line 264 prints
  $$\Psi(a, \gamma; z) = \frac{\Gamma(1 - \gamma)}{\Gamma(1 + a - \gamma)}\,{}_1F_1(a, \gamma; z) + \frac{\Gamma(1 - \gamma)}{\Gamma(a)}\,{}_1F_1(1 + a - \gamma, 2 - \gamma; z),$$
  omitting the factor $z^{1 - \gamma}$ on the second term and writing $\Gamma(1 - \gamma)$ in place
  of $\Gamma(\gamma - 1)$ in the second numerator (valid for $\gamma \notin \mathbb{Z}$).
- **Counterexample under standing assumptions**: In `Papers/arxiv-2510.13605/Moments.lean`,
  `tricomiPsiPrinted` encodes the printed right-hand side. At $(a, \gamma, z) = (1, 1/2, 1)$
  (corresponding to the Lomax parameter triple $\tau = 1/2 > 0$, $\beta = 1 > 0$, $t = -1 < 0$ via
  $\gamma = 1 - \tau$ and $z = -\beta t$), `tricomiPsi_printed_gt_two` proves
  `2 < tricomiPsiPrinted 1 (1 / 2) 1` while `tricomiPsi 1 (1 / 2) 1 < 2`.
- **Formalized statement**: `tricomiPsi_one_sub_eq_kummerM` proves that for $\tau > 0$ with
  $\tau \notin \mathbb{N}$ and $z > 0$,
  $$\Psi(1, 1 - \tau; z) = \tau^{-1}\,{}_1F_1(1, 1 - \tau; z) + \Gamma(-\tau)\,z^\tau e^z$$
  (since ${}_1F_1(1 + \tau, 1 + \tau; z) = e^z$).

---

### 7. Missing Prefactor $\tau$ and Gamma-Power Coefficient in Equation (14)

- **Source location**: `arXiv:2510.13605v1`, Section 3.3, Equation (14)
  (`GMOL.tex:275`).
- **Note**: From $M_{\tau,\beta}(t) = \tau \int_0^\infty e^{t\beta y}(1+y)^{-(\tau+1)}\,dy$
  (`GMOL.tex:258`) and $\Psi(1, 1-\tau; -\beta t) = \int_0^\infty e^{\beta t y}(1+y)^{-(\tau+1)}\,dy$,
  one has $M_{\tau,\beta}(t) = \tau\,\Psi(1, 1-\tau; -\beta t)$ rather than
  $M_{\tau,\beta}(t) = \Psi(1, 1-\tau; -\beta t)$. Combining the omitted factor $\tau$ with the
  omitted factor $\Gamma(-\tau)(-\beta t)^\tau$ from line 264 produces the printed expression
  $\tau^{-1}\,{}_1F_1(1, 1-\tau; -\beta t) + e^{-\beta t}$ in place of
  ${}_1F_1(1, 1-\tau; -\beta t) + \tau\,\Gamma(-\tau)(-\beta t)^\tau e^{-\beta t}$ (for
  $\tau \notin \mathbb{N}$).
- **Counterexamples under standing assumptions**: In `Papers/arxiv-2510.13605/Moments.lean`, at
  $(\tau, \beta, t) = (1/2, 1, -1)$:
  1. `lomax_tricomi_printed_ne_mgf` proves $\Psi(1, 1 - 1/2; 1) = 2 M_{1/2,1}(-1) \ne M_{1/2,1}(-1)$;
  2. `lomax_kummer_printed_gt_one` proves `1 < lomaxMgfKummerPrinted (1 / 2) 1 (-1)` while
     `ProbabilityTheory.mgf id (lomaxMeasure (1 / 2) 1) (-1) < 1`.
- **Formalized statement**: `mgf_lomaxMeasure_eq_mul_tricomiPsi` proves
  $M_{\tau,\beta}(t) = \tau\,\Psi(1, 1-\tau; -\beta t)$ for all $\tau > 0$, $\beta > 0$, $t \le 0$,
  and `mgf_lomaxMeasure_eq_kummerM` proves the repaired Kummer representation for $\tau > 0$,
  $\tau \notin \mathbb{N}$, $\beta > 0$, and $t < 0$.

---

### 8. Inherited Kummer Terms and Ungrouped $+ e^{-\beta t}$ in the GMOL MGF Display (`GMOL.tex:280`)

- **Source location**: `arXiv:2510.13605v1`, Section 3.3, unnumbered GMOL Kummer MGF
  display (`GMOL.tex:279–281`).
- **Note**: Substituting Equation (14) into Equation (13), line 280
  prints
  $$M_X(t) = \frac{1}{\tau}\,{}_1F_1(1, 1-\tau; -\beta t) + e^{-\beta t} + \sum_{k=0}^\infty \varphi_k \frac{1}{\tau^*}\,{}_1F_1(1, 1-\tau^*; -\beta t) + e^{-\beta t},$$
  inheriting the discrepancy of Equation (14) and omitting parentheses around the $k$th Lomax MGF
  summand so $+ e^{-\beta t}$ appears outside $\sum_{k=0}^\infty \varphi_k (\cdots)$.
- **Counterexample under standing assumptions**: In `Papers/arxiv-2510.13605/Moments.lean`,
  `gmolMgfKummerPrinted` encodes the printed formula and `gmol_mgf_kummer_printed_gt_one` proves
  that at $(\alpha, \lambda, \tau, \beta, t) = (1, 1, 1/2, 1, -1)$,
  `1 < gmolMgfKummerPrinted 1 1 (1 / 2) 1 (-1)` whereas
  `ProbabilityTheory.mgf id (gmolMeasure 1 1 (1 / 2) 1) (-1) < 1`.
- **Formalized statement**: `mgf_gmolMeasure_eq_kummerM_tsum` (via `gmolPhi` across all
  $\alpha \in (0, 1]$) and `mgf_gmolMeasure_eq_kummerM_tsum_series` (via `gmolPhiSeries` on
  $1/2 < \alpha \lor \lambda = \alpha$) establish the repaired GMOL Kummer MGF expansion whenever
  $(k + 1)\tau \notin \mathbb{N}$ for all $k \in \mathbb{N}$ and $t < 0$.

---

### 9. Factor $\pi(\pi\tau)$ in Place of $\pi \csc(\pi\tau)$ in Equation (15)

- **Source location**: `arXiv:2510.13605v1`, Section 3.3, Equation (15)
  (`GMOL.tex:285–287`).
- **Note**: Citing Lemonte and Cordeiro (2013), Equation (15) writes
  $$M_{\tau,\beta}(t) = -\tau \exp(-\beta t)(-\beta t)^\tau \left[\frac{\pi(\pi\tau)}{\Gamma(\tau + 1)} + \Gamma(-\tau) - \Gamma(-\tau, -\beta t)\right], \qquad t < 0,$$
  printing $(\pi\tau)$ where Euler's reflection formula requires $\csc(\pi\tau) = 1/\sin(\pi\tau)$
  (for $\tau \notin \mathbb{N}$). With $\csc(\pi\tau)$ restored,
  $\frac{\pi}{\sin(\pi\tau)\,\Gamma(\tau+1)} + \Gamma(-\tau) = 0$, reducing the expression directly
  to $\tau \exp(-\beta t)(-\beta t)^\tau \Gamma(-\tau, -\beta t)$ (valid for all $\tau > 0$ without
  any non-integer restriction).
- **Counterexample under standing assumptions**: In `Papers/arxiv-2510.13605/Moments.lean`,
  `lomaxMgfReflectionPrinted` encodes Equation (15) as printed, and `lomax_reflection_printed_neg`
  proves that at $(\tau, \beta, t) = (1/2, 1, -1)$, `lomaxMgfReflectionPrinted (1 / 2) 1 (-1) < 0`
  while `0 < ProbabilityTheory.mgf id (lomaxMeasure (1 / 2) 1) (-1)`.
- **Formalized statement**: `mgf_lomaxMeasure_eq_reflection_upperIncompleteGamma` proves the repaired
  Euler-reflection form with $\sin(\pi\tau)$ in the denominator for $\tau > 0$, $\tau \notin \mathbb{N}$,
  $\beta > 0$, $t < 0$, while `mgf_lomaxMeasure_eq_upperIncompleteGamma` and
  `mgf_gmolMeasure_eq_upperIncompleteGamma_tsum` prove the simplified upper-incomplete-Gamma
  identities across all real $\tau > 0$, $\beta > 0$, and $t < 0$.

---

### 10. Unsummed Covariate Indices and Unindexed Observation Argument in Equation (17)

- **Source location**: `arXiv:2510.13605v1`, Section 4, Equation (17)
  (`GMOL.tex:310–314`; an analogous subscript omission writes $x$ in
  place of $x_i$ in the quantile residual display on `GMOL.tex:584`).
- **Note**: In the right-censored regression model with observation-specific parameters
  $\beta_i = \exp(v_i^\top \eta_1)$ and $\tau_i = \exp(v_i^\top \eta_2)$, the joint log-likelihood
  is $\sum_{i \in F} \log f(x_i; \alpha, \lambda, \tau_i, \beta_i) + \sum_{i \in C} \log S(x_i \mid v_i)$.
  Equation (17) writes $d \log(\tau_i \beta_i^{\tau_i})$ and
  $-(\tau_i + 1)\sum_{i \in F} \log(\beta_i + x_i)$ with the index $i$ outside $\sum_{i \in F}$
  (carrying over the homogeneous-parameter factorization from Equation (16)), and
  writes $x$ instead of $x_i$ inside the fourth term
  $-2\sum_{i \in F} \log[\alpha + (1-\alpha)\{1 - [\beta_i(\beta_i + x)^{-1}]^{\tau_i}\}]$.
- **Counterexamples under standing assumptions**: In `Papers/arxiv-2510.13605/Regression.lean`:
  1. `gmolRegLogLikelihood_heterogeneous_printed_ne` considers the two-observation uncensored
     regression sample $n = 2$, $r = 1$, $\alpha = 1$, $\lambda = 1$, $\eta_1 = [0]$,
     $\eta_2 = [\log 2]$, $v_0 = [0]$, $v_1 = [1]$, $x = [2, 2]$, $F = \{0, 1\}$, $C = \emptyset$
     (so $\beta_0 = \beta_1 = 1$, $\tau_0 = 1$, $\tau_1 = 2$), proving that the true joint
     log-density equals $\log(2/243)$ whereas evaluating the unsummed outer index at $i = 0$ or
     $i = 1$ yields $\log(1/81)$ or $\log(4/729)$;
  2. `gmolRegLogLikelihood_const_obs_fourth_term_ne` considers $\alpha = 1/2$, $\lambda = 1$,
     $\eta_1 = [0]$, $\eta_2 = [0]$, $v = [[0], [0]]$, $x = [1, 2]$, $F = \{0, 1\}$, $C = \emptyset$,
     proving that substituting either $x_0 = 1$ or $x_1 = 2$ for the unindexed $x$ in the fourth sum
     strictly disagrees with `gmolRegLogLikelihood (1 / 2) 1 η₁ η₂ v x F ∅`
     (`= ∑ i ∈ F, Real.log (gmolPdf (1 / 2) 1 (gmolRegTau (v i) η₂) (gmolRegBeta (v i) η₁) (x i))`).
- **Formalized statement**: `gmolRegLogLikelihood` places $\log(\tau_i \beta_i^{\tau_i})$ and
  $-(\tau_i + 1)\log(\beta_i + x_i)$ inside $\sum_{i \in F}$ and evaluates the fourth sum at $x_i$,
  with `gmolRegLogLikelihood_eq_sum_log` proving exact equality with the right-censored joint
  log-likelihood and `gmolRegLogLikelihood_of_const_cov` and
  `gmolRegLogLikelihood_univ_empty_const` recovering the factored IID formula when covariates are
  constant across $F$ (likewise, `gmolQuantileResidual` and `hasLaw_gmolRegQuantileResidual`
  evaluate each Dunn–Smyth quantile residual at its observation $x_i$).

## Source & Attribution

- **Title**: *The generalized Marshall-Olkin Lomax distribution with applications to AIDS and COVID-19 data*
- **Author(s)**: Alexsandro A. Ferreira, Gauss M. Cordeiro
- **Copyright**: Copyright © 2025 Alexsandro A. Ferreira, Gauss M. Cordeiro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.13605 (`arXiv:2510.13605v1`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2510.13605v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems in `Papers.arxiv_2510_13605` are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external pillar
assumptions, and zero open-conjecture hypotheses:

- **Formalized in full (Sections 2, 3, 4, 5 analytical mechanism, and 6.3 analytical diagnostics)**:
  the generalized Marshall–Olkin (GMO) distortion and generated family, baseline Lomax law bridged
  to `TauCeti`'s generalized Pareto distribution, GMOL cumulative distribution, probability density,
  hazard rate, Borel probability measure, special submodels (Marshall–Olkin Lomax, transmuted Lomax,
  M-Lomax, baseline Lomax), generalized binomial and exponentiated-$G$ double/single series, Lomax
  linear mixture representations and dominated-convergence expectation transfer, closed-form
  quantile function bridged to `Measure.quantile`, Bowley skewness and Moors kurtosis, raw and
  incomplete moments, Lorenz and Bonferroni inequality curves, moment generating function
  representations via Tricomi's $\Psi$, upper incomplete Gamma, Euler reflection, and Kummer
  ${}_1F_1$, IID maximum likelihood characterization, right-censored dual-link GMOL regression,
  nested GMOL / MOL / Lomax likelihood-ratio dominance, standard-normal law of Dunn–Smyth quantile
  residuals, and the three-step inverse-transform right-censored simulation data-generating model.
- **Outside formal theorem scope (empirical tables and numerical fits in Sections 5 and 6)**:
  finite Monte Carlo average-estimate/bias/MSE tables (Tables 1–2 in Section 5) and numerical `R`
  (`AdequacyModel` / `optim` / `GenSA`) fits on external AIDS and Brazilian COVID-19 datasets
  (Tables 3–8 and empirical histogram/CDF/residual plots in Section 6).
- **Statement discrepancies & repairs**: compiled-source typographical and convergence-domain
  discrepancies in `arXiv:2510.13605v1` are documented with standing-domain Lean counterexamples and
  sharp amended theorems in `## Formalization Notes`.

## Module Architecture & Section Mapping

All declarations live in `namespace Papers.arxiv_2510_13605` and are re-exported by
[`Papers/arxiv-2510.13605.lean`](Papers/arxiv_2510_13605/):

| Module | Paper section(s) (`GMOL.tex`) | Mathematical contents & main declarations |
|:--- |:--- |:--- |
| [`Model.lean`](Papers/arxiv_2510_13605/Model.lean) | Section 2 (lines 85–136) | GMO distortion `gmoDistortion` (`isDistortionFun_gmoDistortion`) and generated `gmoCdf` / `gmoPdf`; baseline `lomaxCdf`, `lomaxPdf`, `lomaxMeasure` bridged to `TauCeti.Probability.generalizedParetoMeasure`; `gmolCdf`, `gmolPdf`, `gmolHrf`, `gmolMeasure` with `hasDerivAt_gmolCdf`, `isProbabilityMeasure_gmolMeasure`, `cdf_gmolMeasure`, `hazardRate_gmolMeasure`; MOL, transmuted Lomax (`isCdf_gmolCdf_one_iff`), M-Lomax, and Lomax reductions; discrepancy counterexamples and `gmol_table1_scenario1_nonvacuity`. |
| [`LinearRepresentation.lean`](Papers/arxiv_2510_13605/LinearRepresentation.lean) | Section 3.1 (lines 140–179) | Generalized binomial expansion (`ringChoose_eq_inv_factorial_mul_prod`, `hasSum_one_sub_rpow`, `one_sub_rpow_eq_tsum`); exponentiated-$G$ density `expGPdf` and unconditional double series `hasSum_gmoOmega_expGPdf`; single-series coefficients `gmoDelta`, `gmoRho` and sharp convergence (`hasSum_gmoRho_expGPdf`, `not_summable_gmoRho_expGPdf_quarter`); closed-form mixture weights `gmolPhi` (unconditional on $\alpha \in (0, 1]$) and series weights `gmolPhiSeries` (sharp on $\alpha \in (1/2, 1]$ or $\lambda = \alpha$), expectation transfer `integral_gmolMeasure_eq_add_tsum_gmolPhi`, and `gmol_linear_representation_nonvacuity`. |
| [`Quantile.lean`](Papers/arxiv_2510_13605/Quantile.lean) | Section 3.2 (lines 180–204) & Section 5 (lines 358–365) | GMO inverse `gmoInv` with continuous $\lambda \to 1$ limit `tendsto_gmoInv_lam_one`; closed-form quantile `gmolQuantileFormula` bridged to `(gmolMeasure α lam τ β).quantile` (`quantile_gmolMeasure_eq_formula`, `map_gmolQuantileFormula_volume_Ioo`); `bowleySkewness` and `moorsKurtosis` bounds (`bowleySkewness_gmolMeasure_mem_Ioo`, `moorsKurtosis_gmolMeasure_pos`); censored regression simulation links `simScaleParam`, `simShapeParam`, `simEventIndicator`, `survivalFun_map_censoredTime_gmol`, `uncensoredSubdist_sim_eq_intervalIntegral`, and `gmol_quantile_simulation_nonvacuity`. |
| [`Moments.lean`](Papers/arxiv_2510_13605/Moments.lean) | Section 3.3 (lines 205–289) | Baseline Lomax and GMOL raw moments (`integral_rpow_lomaxMeasure`, `integral_rpow_gmolMeasure`, `integral_id_gmolMeasure`); `upperIncompleteBeta`, `lomaxIncompleteMoment`, `gmolIncompleteMoment`, `integral_Ioc_rpow_gmolMeasure`, and `gmolLorenzCurve` / `gmolBonferroniCurve` (`gmolLorenzCurve_pos`, `gmolLorenzCurve_lt_one`, `gmolBonferroniCurve_mul`); MGF mixture expansions (`mgf_gmolMeasure_eq_add_tsum`) and special-function representations via `tricomiPsi` (`Complex.kummerU`, `tricomiPsi_eq_integral`, `mgf_lomaxMeasure_eq_mul_tricomiPsi`), `Real.upperIncompleteGamma` (`mgf_lomaxMeasure_eq_upperIncompleteGamma`, `mgf_lomaxMeasure_eq_reflection_upperIncompleteGamma`), and `Real.kummerM` (`tricomiPsi_one_sub_eq_kummerM`, `mgf_lomaxMeasure_eq_kummerM`, `mgf_gmolMeasure_eq_kummerM_tsum`), plus counterexamples and `gmol_moments_nonvacuity`. |
| [`Regression.lean`](Papers/arxiv_2510_13605/Regression.lean) | Sections 3.4, 4, & 6.3 (lines 290–316, 568–615) | IID log-likelihood `gmolLogLikelihood`, uniform envelope `gmolPdf_le_four_div`, and MLE characterization `IsGmolMle` (`isGmolMle_iff_prod_pdf`); dual-link right-censored regression `gmolRegBeta`, `gmolRegTau`, `gmolRegSurvival`, `gmolFailureSet`, `gmolCensoredSet`, `survivalFun_censoredTime_gmolReg`, `gmolRegLogLikelihood` (`gmolRegLogLikelihood_eq_sum_log`); nested submodel LR statistics `molLrStat`, `lomaxLrStat` (`gmolReg_lr_hierarchy`); Dunn–Smyth quantile residuals `gmolQuantileResidual` with exact `gaussianReal 0 1` pushforward `map_gmolQuantileResidual_gmolMeasure` (`hasLaw_gmolRegQuantileResidual`), plus counterexamples and `gmol_regression_nonvacuity`. |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2510_13605'
lake exe axioms --module 'Papers.arxiv_2510_13605'
```
