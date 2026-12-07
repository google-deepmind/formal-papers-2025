# Constructing Hall-Littlewood Functions via a Deformation of the Bernstein Operator

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of John Graf's paper *"Constructing Hall-Littlewood Functions via a Deformation of the Bernstein Operator"* (`arXiv:2511.01114v1`).

## Source & Attribution

- **Title**: *Constructing Hall-Littlewood Functions via a Deformation of the Bernstein Operator*
- **Author(s)**: John Graf
- **Copyright**: Copyright © 2025 John Graf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.01114 (`arXiv:2511.01114v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all definitions, constructions, specializations, orthogonality/Hopf-duality identities, vertex-operator and `t`-Bernstein creation identities, exponential power-sum formulas, alternative vertex-operator families, and Section 5 skew/Hall-polynomial stability results from `main.tex` (`arXiv:2511.01114v1`).
- **Repaired Statement Discrepancies**: Four minor discrepancies in `arXiv:2511.01114v1` are repaired and documented with compiled counterexamples under `## Formalization Notes` below and in [`Stability.lean`](Papers/arxiv_2511_01114/Stability.lean).

## Canonical Carriers & Design

- Symmetric functions over any commutative ring `R` and rational-function parameter ring `HlRatFunc := RatFunc ℚ` (`tVar := RatFunc.X`) use `TauCeti.SymmetricFunction R` (`DirectSum ℕ (stableSymmetricSubmodule R ·)`), with upstream Macdonald Hall-Littlewood functions `TauCeti.stableHallLittlewoodQ`, Schur functions `TauCeti.stableSchur`, monomial/forgotten functions `TauCeti.stableMsymm` / `TauCeti.stableForgotten`, Schur's `Q`-algebra maps `SchurQ.symMap`, Pfaffians `pfaffian`, and plethysm/Hopf operations `SymmetricFunction.plethysmAdd` / `plethysmSub` / `omega` / `antipodeAlgEquiv`.
- All declarations live inside `namespace Papers.arxiv_2511_01114`.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2511_01114.lean`](Papers/arxiv_2511_01114/) | Top-level module re-exporting all 10 submodules |
| [`Defs.lean`](Papers/arxiv_2511_01114/Defs.lean) | Raising operators, `qGen`, `bGen`, `qPart`, `bPart`, `hlQComp`, `hlBComp`, `hlQ`, `hlB`, `ω`-duality, `hlC` |
| [`RaisingBridge.lean`](Papers/arxiv_2511_01114/RaisingBridge.lean) | Equivalence `hlQ = stableHallLittlewoodQ`, partition bases (`hlQBasis`, `hlBBasis`, `qPartBasis`, `bPartBasis`), `qGenAlgEquiv`, `bGenAlgEquiv` |
| [`PropertiesPfaffian.lean`](Papers/arxiv_2511_01114/PropertiesPfaffian.lean) | Schur's `Q'`-functions via Pfaffians (`schurQPrimeComp`) and `t = -1` identities `Q_v(X; -1) = Q'_v(X) = B_v(X; -1)` |
| [`Properties.lean`](Papers/arxiv_2511_01114/Properties.lean) | Section 2.3 `schurComp`, Section 3 (`Prop. 3.1`, `Cor. 3.2`, `Prop. 3.3` monomial expansions, commuting square, `Example 3.4` `Q_{(1^2)} ≠ B_{(2)}`) |
| [`InnerProduct.lean`](Papers/arxiv_2511_01114/InnerProduct.lean) | Plethystic map `plethysticMap`, deformed inner product `deformedInner`, `deformedAdjoint`, `hlSkewQ`, `hlSkewB`, `plethysticAddZ`, `plethysticSubZ` |
| [`VertexOperatorsBasic.lean`](Papers/arxiv_2511_01114/VertexOperatorsBasic.lean) | Proposition 4.1 (`q_k^⊥, b_k^⊥` on `q_n, b_n`), Proposition 4.2 (`q_m[z], b_m[z]`), generating-series homomorphisms `α_{±z}^⊥, β_{±z}^⊥` |
| [`VertexOperators.lean`](Papers/arxiv_2511_01114/VertexOperators.lean) | Proposition 4.3 eigenvector/commutation relations, Theorem 4.4 `vertexOpQ_hlQComp` / `vertexOpB_hlBComp`, `t`-Bernstein operators `tBernsteinQ` / `tBernsteinB` |
| [`VertexOperatorsExp.lean`](Papers/arxiv_2511_01114/VertexOperatorsExp.lean) | `t = 0` column-append `bernsteinE_of_stableSchur`, Newton ODEs & `exp` power-sum formulas, dual Jing operator `jingDualVertexOp`, §4.2 `vertexOpBB` / `vertexOpAA` |
| [`Orthogonality.lean`](Papers/arxiv_2511_01114/Orthogonality.lean) | `(Q_λ, Q_μ)_t = c_λ(t) δ_{λ,μ}` & `(B_λ, B_μ)_t = c_λ(t) δ_{λ,μ}`, Hopf duality, `Q_λ[X+Y]`/`B_λ[X+Y]`, Lemma 5.2 skew separation |
| [`Stability.lean`](Papers/arxiv_2511_01114/Stability.lean) | Section 5 (`Lemmas 5.1–5.3`, `Theorem 5.4` skew stability, `Theorem 5.5` Hall polynomial stability) and 4 verified counterexamples |

## Source Correspondence

| Source Reference (`main.tex`, `arXiv:2511.01114v1`) | Key Lean Declarations (`Papers.arxiv_2511_01114.*`) |
| :--- | :--- |
| Section 2.1–2.4 (`q_n, b_n, Q_λ, B_λ, ω, c_λ`) | `qGen`, `bGen`, `hlQComp`, `hlBComp`, `hlQ`, `hlB`, `hlC`, `hlQ_eq_of_stableHallLittlewoodQ`, `deformedInner_hlQ`, `deformedInner_hlB` |
| Section 2.3–2.6 (`S_λ`, `Q'_λ = Pf M(λ)`, plethysm) | `schurComp`, `schurQPrimeComp`, `plethysticMap`, `hlSkewQ`, `hlSkewB`, `comul_hlQ`, `comul_hlB`, `antipodeAlgEquiv_hlQ` |
| Section 3.1, Proposition 3.1 & Corollary 3.2 | `hlQ_eval_zero`, `hlB_eval_zero`, `hlQ_eval_neg_one`, `hlB_eval_neg_one`, `hlQ_indiscrete_zero`..`hlQ_ones_zero` |
| Section 3.1, Proposition 3.3 | `qGen_eq_sum_stableMsymm`, `bGen_eq_sum_stableMsymm` |
| Section 3.2, Diagram & Example 3.4 | `hlQ_hlB_schur_comm_diagram`, `specialization_two_hlQ_ones_two`..`hlQ_conjugate_indiscrete_two_ne_hlB_indiscrete_two` |
| Section 4.1, Propositions 4.1–4.3 | `qGen_adjoint_qGen`..`bGen_adjoint_bGen`, `evalZAlgHom_qGen`, `evalZAlgHom_bGen`, `alphaAdjointZ_alphaSeries`..`betaAdjointNegZ_mul_betaSeries` |
| Section 4.1, Theorem 4.4 & `t`-Bernstein | `vertexOpQ_hlQComp`, `vertexOpB_hlBComp`, `tBernsteinQ_hlQComp`, `tBernsteinB_hlBComp`, `tBernsteinQ_iter_one`, `bernsteinE_of_stableSchur` |
| Section 4.1, Exponential & dual Jing formulas | `sigmaSeries_eq_exp`, `lambdaSeries_eq_exp`, `alphaSeries_eq_exp_psum`, `betaSeries_eq_exp_psum`, `vertexOpQ_eq_exp`, `vertexOpB_eq_exp`, `jingDualVertexOp_eq_laurentSeriesNegZ_vertexOpB` |
| Section 4.2, Other vertex operators | `altBComp`, `altQComp`, `altBernsteinBB_altBComp`, `altBernsteinAA_altQComp`, `vertexOpBB_altBComp`, `vertexOpAA_altQComp` |
| Section 5.1, Lemmas 5.1–5.3 | `lemma_5_1_alphaAdjointZ`, `lemma_5_1_betaAdjointNegZ`, `skew_partitionCons_sub_eq_qGen_mul`, `skewB_partitionCons_sub_eq_bGen_mul`, `laurent_div_one_sub` |
| Section 5.1, Theorem 5.4 | `skewPairingQ_mem_poly`, `skewPairingQ_stabilizes`, `skew_stability_Q`, `skew_stability_B` |
| Section 5.2, Theorem 5.5 (Hall polynomials) | `partitionEps_partitionCons`, `skewHLQCoeff`, `hallPolynomial`, `hallStabilityThreshold`, `hallPolynomial_stabilizes` |

## Formalization Notes

During formalization of John Graf's *"Constructing Hall-Littlewood Functions via a Deformation of the Bernstein Operator"* (`main.tex`, `arXiv:2511.01114v1`), four statement discrepancies were identified and repaired in Lean 4, each verified by an explicit counterexample theorem under standard Lean axioms in [`Stability.lean`](Papers/arxiv_2511_01114/Stability.lean):

1. **Skew Hall-Littlewood Inner Product Normalization (`main.tex` L297–298)**:
   - **Compiled source statement** (`arXiv:2511.01114v1`, Section 2.4, lines 295–300): defines $Q_{\lambda/\mu}$ and $B_{\lambda/\mu}$ via $(Q_{\lambda/\mu}, Q_\nu) = (Q_\lambda, c_\mu(t) Q_\mu Q_\nu)$ and $(B_{\lambda/\mu}, B_\nu) = (B_\lambda, c_\mu(t) B_\mu B_\nu)$.
   - **Discrepancy and repair**: Directly below (lines 306, 310, 315, 362) and in Macdonald (1995, Ch. III, (5.1)'), the adjoint definition $(F^\perp G, H) = (G, F H)$ and $Q_\mu^\perp Q_\lambda = c_\mu(t) Q_{\lambda/\mu}$ place $c_\mu(t)$ on the **left-hand side**: $c_\mu(t)(Q_{\lambda/\mu}, Q_\nu)_t = (Q_\lambda, Q_\mu Q_\nu)_t$ and $c_\mu(t)(B_{\lambda/\mu}, B_\nu)_t = (B_\lambda, B_\mu B_\nu)_t$.
   - **Formalized counterexample**: [`Papers.arxiv_2511_01114.erratum_skew_inner_c_factor`](Papers/arxiv_2511_01114/Stability.lean#L1246-L1280). For $\lambda = (1)$, $\mu = (1)$, $\nu = \emptyset$, the adjoint definition $c_{(1)}(t) Q_{(1)/(1)} = Q_{(1)}^\perp Q_{(1)}$ yields $(Q_{(1)/(1)}, Q_\emptyset)_t = 1$, whereas $(Q_{(1)}, c_{(1)}(t) Q_{(1)} Q_\emptyset)_t = (1 - t)^2 \neq 1$; with $c_{(1)}(t)$ on the left, $c_{(1)}(t)(Q_{(1)/(1)}, Q_\emptyset)_t = 1 - t = (Q_{(1)}, Q_{(1)} Q_\emptyset)_t$.

2. **Skew Expansion Coefficient $f_{\mu\nu}^\lambda(t)$ Normalization (`main.tex` L149 & L969)**:
   - **Compiled source statement** (`arXiv:2511.01114v1`, Section 1, line 149; Section 5.2, lines 969–972): writes $f_{\mu\nu}^\lambda(t) = (Q_{\lambda/\mu}, Q_\nu)$ alongside $Q_{\lambda/\mu} = \sum_\nu f_{\mu\nu}^\lambda(t) Q_\nu$ and $g_{\mu\nu}^\lambda(t) = t^{\varepsilon(\lambda)-\varepsilon(\mu)-\varepsilon(\nu)} f_{\mu\nu}^\lambda(t^{-1})$.
   - **Discrepancy and repair**: Because $(Q_\nu, Q_\nu)_t = c_\nu(t)$ (line 290), expanding $Q_{\lambda/\mu} = \sum_\nu f_{\mu\nu}^\lambda(t) Q_\nu$ requires dividing by $c_\nu(t)$: $f_{\mu\nu}^\lambda(t) = c_\nu(t)^{-1} (Q_{\lambda/\mu}, Q_\nu)_t = (c_\mu(t) c_\nu(t))^{-1} (Q_\lambda, Q_\mu Q_\nu)_t$, recovering the standard Hall-Littlewood structure coefficients and matching Macdonald's Hall-polynomial relation $g_{\mu\nu}^\lambda(t) = t^{\varepsilon(\lambda)-\varepsilon(\mu)-\varepsilon(\nu)} f_{\mu\nu}^\lambda(t^{-1})$ (Macdonald 1995, Ch. III, (3.6), (5.3), and p. 217).
   - **Formalized counterexample**: [`Papers.arxiv_2511_01114.erratum_skewHLQCoeff_missing_c_nu`](Papers/arxiv_2511_01114/Stability.lean#L1284-L1350). For $\lambda = (1^2)$, $\mu = (1)$, $\nu = (1)$, $(Q_{(1^2)/(1)}, Q_{(1)})_t = 1 - t^2$, whereas $Q_{(1^2)/(1)} = (1 + t) Q_{(1)}$, so the basis expansion coefficient is $f_{(1)(1)}^{(1^2)}(t) = 1 + t \neq 1 - t^2$.

3. **Upper Degree Bound in Theorem 5.4 when $r < 0$ (`main.tex` L905–914)**:
   - **Compiled source statement** (`arXiv:2511.01114v1`, Section 5.1, Theorem `\ref{thm: skew stability}`, lines 905–914): states unconditionally that the Laurent polynomial $L(z)$ in $\sum_{m,n\in\Z} (Q_{(m,\lambda)}, Q_\mu Q_{(n,\nu)}) z^m = L(z) + \frac{c(t)}{1-z}$ has degree (highest exponent of $z$) at most $\mu_1 + \nu_1 + r$, where $r = |\lambda| - |\mu| - |\nu|$.
   - **Discrepancy and repair**: When $r < 0$, $L(z)$ can have highest $z$-exponent strictly above $\mu_1 + \nu_1 + r$ (in line 939 of the proof, the split index is $n$ rather than the $z$-exponent $m = n - r$). The sharp unconditional bound on the upper $z$-exponent of $L(z)$ is $\mu_1 + \nu_1$ (`skew_stability_Q` in `Stability.lean`), and the paper's bound $\mu_1 + \nu_1 + r$ holds whenever $r \ge 0$ ($|\lambda| \ge |\mu| + |\nu|$).
   - **Formalized counterexample**: [`Papers.arxiv_2511_01114.erratum_thm_5_4_neg_r_deg_bound`](Papers/arxiv_2511_01114/Stability.lean#L1354-L1457). For $\lambda = \emptyset$, $\mu = \emptyset$, $\nu = (2)$ ($r = -2$, $\mu_1 + \nu_1 + r = 0$), $(Q_{(2)}, Q_{(0,2)})_t = t - t^2 \neq 0$ while $(Q_{(m)}, Q_{(m-2,2)})_t = 0$ for all $m \ge 3$, which forces $c(t) = 0$ and $\mathrm{coeff}_2(L) = t - t^2 \neq 0$, giving upper $z$-degree $\ge 2 > 0$.

4. **Partition Lower Bound in Theorem 5.5 (`main.tex` L982–985)**:
   - **Compiled source statement** (`arXiv:2511.01114v1`, Section 5.2, lines 982–985): states that $g_{\mu(n,\nu)}^{(m,\lambda)}(t)$ stabilizes for $m \ge \lambda_1$ with $n = m + |\lambda| - |\mu| - |\nu|$.
   - **Discrepancy and repair**: The hypothesis $m \ge \lambda_1$ alone ensures that $(m, \lambda)$ is a partition, but does not ensure that $(n, \nu)$ is a partition (which requires $n \ge \nu_1$, i.e., $m \ge \max(\lambda_1, \nu_1 - r)$ where $r = |\lambda| - |\mu| - |\nu|$), nor is the sequence always already constant right at $m = \max(\lambda_1, \nu_1 - r)$ (stabilization holds uniformly for $m \ge \max(\mu_1 + \nu_1 + 1, \lambda_1 + 1, \nu_1 - r + 1)$ as proved in `hallPolynomial_stabilizes`).
   - **Formalized counterexample**: [`Papers.arxiv_2511_01114.erratum_thm_5_5_partition_bound`](Papers/arxiv_2511_01114/Stability.lean#L1461-L1476). For $\lambda = (1)$, $\mu = \emptyset$, $\nu = (3)$, and $m = 2$, we have $m = 2 \ge \lambda_1 = 1$, yet $n = 2 + (1 - 0 - 3) = 0 < \nu_1 = 3$, so $(n, \nu) = (0, 3)$ is not a partition.

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2511_01114'
lake exe axioms --module 'Papers.arxiv_2511_01114'
```
