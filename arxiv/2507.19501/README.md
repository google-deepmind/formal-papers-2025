# On the dual valued generalized hypergeometric function and its special cases

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Theorem 6.1 (Section 6.1): Unit-Circle Convergence Threshold for Non-Real Dual Arguments

- **Source location (`arXiv:2507.19501v1`)**:
  Section 6.1, Theorem 6.1 (`On_the_dual_valued_generalized_hypergeometric_functions.tex`, lines 438–462).
- **Statement in source**:
  For $p = q + 1$ and $|\widehat{x}| = 1$, Theorem 6.1 states that ${}_{q+1}F_q(\widehat{a}_1, \dots, \widehat{a}_{q+1}; \widehat{b}_1, \dots, \widehat{b}_q; \widehat{x})$ converges absolutely whenever $\Re(\widehat{b}_1 + \cdots + \widehat{b}_q - (\widehat{a}_1 + \cdots + \widehat{a}_{q+1})) > 0$.
- **Explanation of discrepancy**:
  For a dual argument $\widehat{x} = x_1 + \varepsilon x_2$ with $|x_1| = 1$, the $k$-th power expands as $\widehat{x}^k = x_1^k + \varepsilon k x_1^{k-1} x_2$. When $x_2 = 0$, the dual part vanishes and the classical threshold $\Re(\sum \widehat{b}_j - \sum \widehat{a}_i) > 0$ suffices. When $x_2 \ne 0$, the dual part of $\widehat{x}^k$ carries an extra factor of $k$, so the dual component of the $k$-th series term behaves as $O(k^{\Re(\sum \widehat{a}_i - \sum \widehat{b}_j)} \log k)$ rather than $O(k^{\Re(\sum \widehat{a}_i - \sum \widehat{b}_j) - 1})$. Thus absolute convergence requires $\Re(\sum \widehat{b}_j - \sum \widehat{a}_i) > 1$ when $x_2 \ne 0$.
- **Lean counterexample**:
  In `Papers/arxiv_2507_19501/GaussHypergeomTransform.lean` (`Papers.arxiv_2507_19501.erratum_unit_circle_threshold_counterexample`), taking $p = 2$, $q = 1$, $\widehat{a} = (1, 1)$, $\widehat{b} = (5/2)$, and $\widehat{x} = 1 + \varepsilon$ gives $\Re(\widehat{b}_1 - (\widehat{a}_1 + \widehat{a}_2)) = 1/2 > 0$ and $|\widehat{x}| = 1$, while the dual part of the $k$-th series term is $\frac{k \cdot k!}{(5/2)_k} \ge \frac{1}{2(k+2)}$, which is not summable.
- **Formalized statement**:
  `Papers.arxiv_2507_19501.dualHypergeom_absConv_unit_circle_of_snd_eq_zero` proves absolute convergence under $\Re(\sum \widehat{b}_j - \sum \widehat{a}_i) > 0$ when $\widehat{x}$ has zero dual part, and `Papers.arxiv_2507_19501.dualHypergeom_absConv_unit_circle` proves absolute convergence for arbitrary dual arguments on $|\widehat{x}| = 1$ under $\Re(\sum \widehat{b}_j - \sum \widehat{a}_i) > 1$.

### 2. Section 6.1, Contiguous Relation Coefficients $U_j$: Placement of $\widehat{b}_j^{-1}$

- **Source location (`arXiv:2507.19501v1`)**:
  Section 6.1, equations (6.17)–(6.19) (`On_the_dual_valued_generalized_hypergeometric_functions.tex`, lines 496–501).
- **Statement in source**:
  The coefficient $U_j$ is written as
  $$U_j = \prod_{s=1}^p \frac{\widehat{a}_s - \widehat{b}_j}{\widehat{b}_j} \prod_{s=1, s \ne j}^q \frac{1}{\widehat{b}_s - \widehat{b}_j}.$$
- **Explanation of discrepancy**:
  In Rainville's contiguous relations for ${}_pF_q$, the factor $1/\widehat{b}_j$ comes from shifting $(\widehat{b}_j)_k$ to $(\widehat{b}_j + 1)_k = \frac{\widehat{b}_j + k}{\widehat{b}_j}(\widehat{b}_j)_k$ and therefore appears once outside the $p$-fold numerator product, i.e., $U_j = \frac{1}{\widehat{b}_j} \left(\prod_{s=1}^p (\widehat{a}_s - \widehat{b}_j)\right) \prod_{s \ne j} \frac{1}{\widehat{b}_s - \widehat{b}_j}$. Placing $\widehat{b}_j$ inside the $p$-fold product introduces a spurious factor of $\widehat{b}_j^{1-p}$ whenever $p \ne 1$.
- **Lean counterexample**:
  In `Papers/arxiv_2507_19501/GaussHypergeomTransform.lean` (`Papers.arxiv_2507_19501.erratum_contig_U_power_counterexample`), for $p = 2$, $q = 1$, $\widehat{a} = (1, 1)$, and $\widehat{b} = (2)$, the source expression evaluates to $\prod_{s=1}^2 \frac{1 - 2}{2} = \frac{1}{4}$, whereas the true value is $\frac{1}{2} \prod_{s=1}^2 (1 - 2) = \frac{1}{2}$.
- **Formalized statement**:
  `Papers.arxiv_2507_19501.dualHypergeomContigU` defines $U_j$ with $\widehat{b}_j^{-1}$ outside the $p$-fold product, and `dualHypergeom_contig_U_of_lt`, `dualHypergeom_contig_U_of_eq`, and `dualHypergeom_contig_U_of_eq_succ` prove all three contiguous relations.

### 3. Theorem 6.2 (Section 6.1): Exponent in the $(0, \infty)$ Euler-Type Integral Representations

- **Source location (`arXiv:2507.19501v1`)**:
  Section 6.1, Theorem 6.2, equations (6.23)–(6.24) (`On_the_dual_valued_generalized_hypergeometric_functions.tex`, lines 525–528).
- **Statement in source**:
  For $\Re(\widehat{a}_1), \Re(\widehat{b}_1), \Re(\widehat{b}_1 - \widehat{a}_1) > 0$, equations (6.23)–(6.24) write $(1 + u)^{-\widehat{a}_1 - \widehat{b}_1}$ and $(1 + b u)^{-\widehat{a}_1 - \widehat{b}_1}$ in the integrands over $(0, \infty)$.
- **Explanation of discrepancy**:
  Under the change of variables $t = \frac{u}{1 + u}$ ($t \in (0, 1)$, $u \in (0, \infty)$) in equation (6.22),
  $$t^{\widehat{a}_1 - 1} (1 - t)^{\widehat{b}_1 - \widehat{a}_1 - 1}\,dt = \left(\frac{u}{1+u}\right)^{\widehat{a}_1 - 1} \left(\frac{1}{1+u}\right)^{\widehat{b}_1 - \widehat{a}_1 - 1} \frac{du}{(1+u)^2} = u^{\widehat{a}_1 - 1} (1 + u)^{-\widehat{b}_1}\,du,$$
  and similarly with $u$ replaced by $bu$ ($b > 0$). Thus the exponent of $(1 + u)$ and $(1 + bu)$ is $-\widehat{b}_1$ rather than $-\widehat{a}_1 - \widehat{b}_1$.
- **Lean counterexample**:
  In `Papers/arxiv_2507_19501/GaussHypergeomTransform.lean` (`Papers.arxiv_2507_19501.erratum_euler_Ioi_exponent_counterexample`), at $p = q = 1$ (i.e., ${}_1F_1(1; 2; 0)$, indexed as `p = q = 0` in `dualHypergeom_eq_integral_Ioi` via `Fin (p + 1)` and `Fin (q + 1)`), $\widehat{a}_1 = 1$, $\widehat{b}_1 = 2$, and $\widehat{x} = 0$, the integral with exponent $-\widehat{a}_1 - \widehat{b}_1 = -3$ evaluates to $\int_0^\infty (1 + u)^{-3}\,du = \frac{1}{2}$, whereas the true integral with exponent $-\widehat{b}_1 = -2$ equals $\int_0^\infty (1 + u)^{-2}\,du = 1 = \beta(1, 1)$.
- **Formalized statement**:
  `Papers.arxiv_2507_19501.dualHypergeom_eq_integral_Ioi` and `Papers.arxiv_2507_19501.dualHypergeom_eq_integral_Ioi_scaled` establish both $(0, \infty)$ Euler-type integral representations with exponent $-\widehat{b}_1$.

### 4. Section 7, Confluent Hypergeometric Function ${}_1F_1$: Exponents in the Third Integral Representation

- **Source location (`arXiv:2507.19501v1`)**:
  Section 7, third displayed integral identity for ${}_1F_1(\widehat{a}_1; \widehat{b}_1; \widehat{x})$ (`On_the_dual_valued_generalized_hypergeometric_functions.tex`, line 606).
- **Statement in source**:
  The third integral representation is written as
  $${}_1F_1(\widehat{a}_1; \widehat{b}_1; \widehat{x}) = \frac{\Gamma_d(\widehat{b}_1)}{\Gamma_d(\widehat{a}_1)\Gamma_d(\widehat{b}_1 - \widehat{a}_1)} e^{\widehat{x}} \int_0^1 v^{\widehat{a}_1 - 1} (1 - v)^{\widehat{b}_1 - \widehat{a}_1 - 1} e^{-v\widehat{x}}\,dv.$$
- **Explanation of discrepancy**:
  Substituting $u = 1 - v$ into the first integral representation $\int_0^1 u^{\widehat{a}_1 - 1}(1 - u)^{\widehat{b}_1 - \widehat{a}_1 - 1} e^{u\widehat{x}}\,du$ exchanges the two exponents:
  $$e^{\widehat{x}} \int_0^1 v^{\widehat{b}_1 - \widehat{a}_1 - 1} (1 - v)^{\widehat{a}_1 - 1} e^{-v\widehat{x}}\,dv.$$
  Writing $v^{\widehat{a}_1 - 1}(1 - v)^{\widehat{b}_1 - \widehat{a}_1 - 1}$ swaps $\widehat{a}_1$ and $\widehat{b}_1 - \widehat{a}_1$, yielding $e^{\widehat{x}} {}_1F_1(\widehat{a}_1; \widehat{b}_1; -\widehat{x}) = {}_1F_1(\widehat{b}_1 - \widehat{a}_1; \widehat{b}_1; \widehat{x})$ instead of ${}_1F_1(\widehat{a}_1; \widehat{b}_1; \widehat{x})$ whenever $2\widehat{a}_1 \ne \widehat{b}_1$ and $\widehat{x} \ne 0$.
- **Lean counterexample**:
  In `Papers/arxiv_2507_19501/GaussHypergeomTransform.lean` (`Papers.arxiv_2507_19501.erratum_confluent_third_integral_counterexample`), evaluating at $\widehat{a}_1 = 1$, $\widehat{b}_1 = 3$, and $\widehat{x} = 1$ gives $\frac{\Gamma(3)}{\Gamma(1)\Gamma(2)} e \int_0^1 (1 - v)e^{-v}\,dv = 2e \cdot e^{-1} = 2$ for the source expression, whereas the true value ${}_1F_1(1; 3; 1) = \frac{\Gamma(3)}{\Gamma(1)\Gamma(2)} e \int_0^1 v e^{-v}\,dv$ equals $2e(1 - 2e^{-1}) = 2e - 4 \ne 2$.
- **Formalized statement**:
  `Papers.arxiv_2507_19501.dualConfluent_eq_integral_Ioo_neg` proves the identity with the swapped exponents $v^{\widehat{b}_1 - \widehat{a}_1 - 1} (1 - v)^{\widehat{a}_1 - 1} e^{-v\widehat{x}}$.

### 5. Section 7, Gauss Hypergeometric Function ${}_2F_1$: Unit-Circle Convergence Threshold for Non-Real Dual Arguments

- **Source location (`arXiv:2507.19501v1`)**:
  Section 7 (`Special Cases`, `On_the_dual_valued_generalized_hypergeometric_functions.tex`, line 635).
- **Statement in source**:
  The text states that ${}_2F_1(\widehat{a}_1, \widehat{a}_2; \widehat{b}_1; \widehat{x})$ converges absolutely for $|\widehat{x}| = 1$ whenever $\Re(\widehat{b}_1) > \Re(\widehat{a}_1) + \Re(\widehat{a}_2)$.
- **Explanation of discrepancy**:
  As the $p = 2, q = 1$ specialization of Theorem 6.1 (Item 1 above), $\Re(\widehat{b}_1) > \Re(\widehat{a}_1) + \Re(\widehat{a}_2)$ guarantees absolute convergence when $\widehat{x}$ has zero dual part, whereas when $\widehat{x} = x_1 + \varepsilon x_2$ has $x_2 \ne 0$, the extra factor of $k$ in $\widehat{x}^k$ shifts the sharp convergence condition to $\Re(\widehat{b}_1) > \Re(\widehat{a}_1) + \Re(\widehat{a}_2) + 1$.
- **Lean counterexample**:
  In `Papers/arxiv_2507_19501/GaussHypergeomTransform.lean` (`Papers.arxiv_2507_19501.erratum_gauss_unit_circle_threshold_counterexample`), taking $\widehat{a}_1 = 1$, $\widehat{a}_2 = 1$, $\widehat{b}_1 = 5/2$, and $\widehat{x} = 1 + \varepsilon$ gives $\Re(\widehat{b}_1) = 5/2 > 2 = \Re(\widehat{a}_1) + \Re(\widehat{a}_2)$ and $|\widehat{x}| = 1$, yet the dual part of the series diverges.
- **Formalized statement**:
  `Papers.arxiv_2507_19501.dualGauss_absConv_unit_circle_of_snd_eq_zero` proves absolute convergence under $\Re(\widehat{b}_1) > \Re(\widehat{a}_1) + \Re(\widehat{a}_2)$ when $\widehat{x}$ has zero dual part, and `Papers.arxiv_2507_19501.dualGauss_absConv_unit_circle` proves absolute convergence for general dual arguments on $|\widehat{x}| = 1$ under $\Re(\widehat{b}_1) > \Re(\widehat{a}_1) + \Re(\widehat{a}_2) + 1$.

## Source & Attribution

- **Title**: *On the dual valued generalized hypergeometric function and its special cases*
- **Author(s)**: Ravi Dwivedi, Juan Carlos Cortés
- **Copyright**: Copyright © 2025 Ravi Dwivedi, Juan Carlos Cortés (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.19501 (`arXiv:2507.19501v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, formulas, propositions, lemmas, and theorems of Dwivedi and Cortés (`arXiv:2507.19501v1`, `On_the_dual_valued_generalized_hypergeometric_functions.tex`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (`Basic.lean`)**: Dual real numbers $\mathbb{D}\mathbb{R}$ represented by Mathlib's `DualNumber ℝ` ($\mathbb{R}[\varepsilon]$ with $\varepsilon^2 = 0$), addition, subtraction, multiplication, multiplicative inverse and quotient when $\Re(\widehat{y}) \ne 0$, the dual seminorm $|\widehat{x}| = |\Re(\widehat{x})|$ (`dualAbs`), dual exponential (`dualExp`), dual logarithm (`dualLog`), real-base and dual-base powers (`rpowDual`, `dualPowDual`, `dualPowReal`), and the first-order Taylor lift $f(\widehat{x}) = f(x_1) + \varepsilon x_2 f'(x_1)$ (`dualLift`).
- **Section 3 (`Calculus.lean`)**: The dual derivative $\frac{d}{d\widehat{x}} F(\widehat{x}) = \frac{\partial}{\partial x_1} F(x_1 + \varepsilon x_2)$ (`dualDeriv`), local dual differentiability (`IsDualDiffAt`), iterated dual derivatives (`iteratedDualDeriv`), the dual Euler differential operator $\widehat{\theta} = \widehat{x}\frac{d}{d\widehat{x}}$ (`dualThetaOp`), Example 3.1 ($\frac{d}{d\widehat{x}} \widehat{x}^k = k \widehat{x}^{k-1}$), eight elementary differentiation formulas ($e^{\widehat{x}}, \sin, \cos, \tan, \cot, \sec, \csc, \log$), Theorem 3.1 (linearity, product, quotient, and chain rules), and dual antiderivatives (`IsDualAntiderivOn`, including eight elementary integral formulas, linearity, and integration by parts).
- **Sections 4–5 (`GammaBeta.lean`)**: The dual-valued Gamma function $\Gamma_d(\widehat{a}) = \Gamma(a) + \varepsilon b \Gamma'(a)$ (`dualGamma`), its Euler integral representation $\int_0^\infty e^{-t} t^{\widehat{a}-1}\,dt$ for $\Re(\widehat{a}) > 0$, positive-integer evaluations $\Gamma_d(k + 1 + \varepsilon b) = k!(1 + \varepsilon b(-\gamma + \sum_{m=1}^k \frac{1}{m}))$ via `Real.eulerMascheroniConstant`, functional equations $\Gamma_d(\widehat{a} + 1) = \widehat{a}\Gamma_d(\widehat{a})$ and $\Gamma_d(\widehat{a} + k) = (\widehat{a})_k \Gamma_d(\widehat{a})$, dual shifted factorials $(\widehat{a})_k$ and all six factorial identities, Theorem 4.1 (Euler limit formula $\Gamma_d(\widehat{a}) = \lim_{k\to\infty} \frac{(k-1)! k^{\widehat{a}}}{(\widehat{a})_k}$), the dual-valued Beta function $\beta_d(\widehat{a}, \widehat{c})$ (`dualBeta`), its partial-derivative expansion and Euler integral representation $\int_0^1 t^{\widehat{a}-1}(1-t)^{\widehat{c}-1}\,dt$, and Theorem 5.1 (all three functional relations).
- **Section 6 (`GeneralizedHypergeom.lean`, `GeneralizedHypergeomODE.lean`, `GeneralizedHypergeomIntegral.lean`)**: The dual-valued generalized hypergeometric function ${}_pF_q(\widehat{a}_1, \dots, \widehat{a}_p; \widehat{b}_1, \dots, \widehat{b}_q; \widehat{x})$ (`dualHypergeom`), its three dual forms and classical specialization when dual parts vanish, regions of convergence ($p \le q$, $p = q + 1$ with $|\widehat{x}| < 1$ and $|\widehat{x}| > 1$, $p > q + 1$, and Theorem 6.1 on the unit circle $|\widehat{x}| = 1$ with the sharp dual convergence threshold $\Re(\sum \widehat{b}_j - \sum \widehat{a}_i) > 1$ when $\widehat{x} \notin \mathbb{R}$; see `## Formalization Notes`), differential formulas of order $1$ and $r$, the generalized dual hypergeometric differential equation, all seven contiguous function relations (`dualHypergeomContigU`, `dualHypergeomContigW`), and Theorem 6.2 (Euler-type integral representations on $(0, 1)$ and $(0, \infty)$).
- **Section 7 (`ConfluentHypergeom.lean`, `GaussHypergeom.lean`, `RealGaussSum.lean`, `GaussHypergeomIntegral.lean`, `GaussHypergeomTransform.lean`)**:
  - Elementary special cases of ${}_pF_q$: ${}_0F_0(-; -; \widehat{x}) = e^{\widehat{x}}$, the dual binomial theorem ${}_1F_0(\widehat{a}_1; -; \widehat{x}) = (1 - \widehat{x})^{-\widehat{a}_1}$, $\arcsin \widehat{x}$, $\arctan \widehat{x}$, $\log(1 + \widehat{x})$, $\log\frac{1+\widehat{x}}{1-\widehat{x}}$, and $(1 + \widehat{x})^n$.
  - Dual confluent hypergeometric function ${}_1F_1(\widehat{a}_1; \widehat{b}_1; \widehat{x})$ (`dualConfluent`): entire convergence, confluent dual differential equation, Kummer's first transformation, all six differential formulas, all three contiguous relations, all five integral representations, and Theorem 7.1 (all four dual antiderivative formulas).
  - Dual Gauss hypergeometric function ${}_2F_1(\widehat{a}_1, \widehat{a}_2; \widehat{b}_1; \widehat{x})$ (`dualGauss`): convergence on $|\widehat{x}| < 1$ and $|\widehat{x}| = 1$, both Euler-operator and second-order Gauss dual differential equations, all four differential formulas, all five contiguous relations, Euler integral representation, dual Gauss summation theorem at $\widehat{x} = 1$, and Theorem 7.2 (Pfaff and Euler transformation formulas), plus compiling counterexamples for all five statement discrepancies in `## Formalization Notes`.
- **Sections 1 and 8 (`Introduction` and `Conclusion`)**: Historical motivation, literature overview, and concluding outlook (narrative prose without formal theorem statements).

## Section-to-Module Mapping

| Paper Section | File | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (`Basic definitions and preliminaries`) | `Papers/arxiv_2507_19501/Basic.lean` | `dualDiv`, `dualAbs`, `dualExp`, `dualLog`, `rpowDual`, `dualPowDual`, `dualPowReal`, `dualLift` |
| Section 3 (`The calculus of dual valued functions`, Example 3.1, Theorem 3.1) | `Papers/arxiv_2507_19501/Calculus.lean` | `dualDeriv`, `IsDualDiffAt`, `iteratedDualDeriv`, `dualThetaOp`, `dualDeriv_pow`, `dualDeriv_linear_add`, `dualDeriv_mul`, `dualDeriv_div`, `dualDeriv_comp_dualLift`, `IsDualAntiderivOn` |
| Sections 4–5 (`Dual valued gamma function`, Theorem 4.1, `Dual valued beta function`, Theorem 5.1) | `Papers/arxiv_2507_19501/GammaBeta.lean` | `dualGamma`, `dualGamma_eq_integral`, `dualGamma_nat_add_one`, `dualGamma_add_one`, `dualGamma_add_nat`, `tendsto_dualGammaSeq_dualGamma`, `dualBeta`, `dualBeta_eq_partial_deriv`, `dualBeta_eq_integral`, `dualBeta_add_one_right`, `dualBeta_mul_dualBeta_assoc`, `dualBeta_mul_three` |
| Section 6 (`Dual valued generalized hypergeometric function`, Region 1) | `Papers/arxiv_2507_19501/GeneralizedHypergeom.lean` | `realHypergeom`, `dualHypergeomCoeff`, `dualHypergeom`, `IsDualHypergeomAbsConv`, `dualHypergeom_inl`, `dualHypergeom_realParams_eq_dualLift`, `dualHypergeom_absConv_of_le` |
| Section 6.1 (Convergence regions, Theorem 6.1, differential formulas, ODE) | `Papers/arxiv_2507_19501/GeneralizedHypergeomODE.lean` | `dualHypergeom_absConv_of_eq_succ_of_lt`, `dualHypergeom_not_summable_of_eq_succ_of_gt`, `dualHypergeom_not_summable_of_gt_succ`, `dualHypergeom_absConv_unit_circle`, `dualDeriv_dualHypergeom`, `iteratedDualDeriv_dualHypergeom`, `dualHypergeom_ode` |
| Section 6.1 (Contiguous relations & Theorem 6.2 Euler-type integrals) | `Papers/arxiv_2507_19501/GeneralizedHypergeomIntegral.lean` | `dualHypergeomContigU`, `dualHypergeomContigW`, `dualHypergeom_contig_up_up`, `dualHypergeom_contig_up_down`, `dualHypergeom_contig_U_of_lt`, `dualHypergeom_contig_U_of_eq`, `dualHypergeom_contig_U_of_eq_succ`, `dualHypergeom_contig_W_of_le`, `dualHypergeom_contig_W_of_eq_succ`, `dualHypergeom_eq_integral_Ioo`, `dualHypergeom_eq_integral_Ioi`, `dualHypergeom_eq_integral_Ioi_scaled` |
| Section 7 (Elementary special cases, `{}_1F_1`, Theorem 7.1) | `Papers/arxiv_2507_19501/ConfluentHypergeom.lean` | `dualHypergeom_zero_zero`, `dualHypergeom_one_zero`, `dualHypergeom_two_one_arcsin`, `dualHypergeom_two_one_arctan`, `dualHypergeom_two_one_log_one_add`, `dualHypergeom_two_one_log_ratio`, `dualHypergeom_two_one_neg_nat`, `dualConfluent`, `dualConfluent_ode`, `dualConfluent_kummer_transform`, `isDualAntiderivOn_dualConfluent`, `isDualAntiderivOn_rpow_b_mul_dualConfluent`, `isDualAntiderivOn_rpow_a_mul_dualConfluent`, `isDualAntiderivOn_exp_neg_mul_dualConfluent` |
| Section 7 (`{}_2F_1` convergence, ODEs, differential formulas, contiguous relations) | `Papers/arxiv_2507_19501/GaussHypergeom.lean` | `dualGauss`, `dualGauss_absConv_of_lt`, `dualGauss_absConv_unit_circle`, `dualGauss_theta_ode`, `dualGauss_ode`, `iteratedDualDeriv_dualGauss`, `dualGauss_contig_one`–`dualGauss_contig_five` |
| Section 7 (`{}_2F_1` real Gauss unit summation & analysis helpers) | `Papers/arxiv_2507_19501/RealGaussSum.lean` | `gauss_ratio_rpow_le`, `real_hasSum_gaussHypergeom_one`, `ascPochhammer_and_deriv_abs_le`, `summable_rpow_mul_pow_of_lt_one` |
| Section 7 (`{}_2F_1` Euler integral and Gauss unit summation) | `Papers/arxiv_2507_19501/GaussHypergeomIntegral.lean` | `dualGauss_eq_integral_Ioo`, `dualGauss_one`, `dualGauss_one_eq_integral` |
| Section 7 (Theorem 7.2 Pfaff/Euler transformations & formalization notes counterexamples) | `Papers/arxiv_2507_19501/GaussHypergeomTransform.lean` | `dualGauss_euler_transform`, `dualGauss_pfaff_transform`, `erratum_unit_circle_threshold_counterexample`, `erratum_contig_U_power_counterexample`, `erratum_euler_Ioi_exponent_counterexample`, `erratum_confluent_third_integral_counterexample`, `erratum_gauss_unit_circle_threshold_counterexample` |
