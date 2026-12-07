# Minimizing Risk Measures with Applications in Network Traffic Engineering (`arXiv:2511.23175v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, formulations, algorithms, and theorems from
Ashish Chandra and Mohit Tawarmalani, *Minimizing risk measures with applications in network traffic
engineering* (`arXiv:2511.23175v1`, `Manuscript.tex`).

## Formalization Notes

All items below refer strictly to the compiled text of Ashish Chandra and Mohit Tawarmalani,
*Minimizing risk measures with applications in network traffic engineering*, `arXiv:2511.23175v1`
(`Manuscript.tex`, lines 178–3454, and Figure 1 `E_0_1_T.PNG`).

1. **Piecewise sign formulas for $\mathbb{E}_{\alpha-1}$ and $\mathbb{E}_{\alpha-\gamma}$ (`Manuscript.tex`, Section 2, Equations `(2)`–`(3)`, lines 303–329, and Figure 1, line 341)**
   - **Note**: Letting $p' = \sup\{p \in [0, 1] : F^{-1}(p) \le 0\}$, Equations `(2)` and `(3)` (together with Figure 1) subtract $\int_{\alpha}^{p'} F^{-1}(p)\,dp$ when $\alpha < p'$ and negate $\int_{\alpha}^{\gamma} F^{-1}(p)\,dp$ when $\gamma < p'$. Because $F^{-1}(p) \le 0$ for $p \le p'$, negating this integral flips its sign from negative to positive instead of adding the signed quantile integral.
   - **Lean counterexamples** (`Papers/arxiv-2511.23175/QuantileExpectation.lean`):
     - `paperPiecewiseE_dirac_neg_one`: for $\mu = \delta_{-1}$, $\alpha = 0$, $\gamma = 1/2$, the verbatim formula `paperPiecewiseE` gives $+1$, whereas `rangeExpectation` is $-1$.
     - `valueAtRisk_lt_paperPiecewiseE_dirac_neg_one`: $\mathrm{VaR}_{1/2}(\delta_{-1}) = -1 < +1 = \text{paperPiecewiseE}(\delta_{-1}, 0, 1/2)$, violating $\mathbb{E}_{\alpha - \gamma} \le \mathrm{VaR}_{\gamma}$.
     - `paperPiecewiseE1_dirac_neg_one_ne_expectedShortfall`: `paperPiecewiseE1 (Measure.dirac (-1)) 0 = 1`, whereas `expectedShortfall (Measure.dirac (-1)) 0 = -1`.
   - **Formalized statement**: Replace the negated subtractions with addition of the signed quantile integral (`rangeExpectation` and `rangeExpectation_eq_signed_piecewise`).

2. **Zero-anchoring of the integrated quantile function (`Manuscript.tex`, Section 2.1, Definition 1 and line 473)**
   - **Note**: Line 473 asserts unconditionally that $\widetilde{p} = 0$ is a zero of $K(p) = \sup_{t \in \mathbb{R}} \{tp - J(t)\}$ (where $J(t) = \int_0^t F(x)\,dx$), writing $K(p') = \int_0^{p'} F^{-1}(s)\,ds$. In general (following Gushchin and Borzykh 2017), the zero is at $F(0)$ and $K(p') = \int_{F(0)}^{p'} F^{-1}(s)\,ds$. Whenever negative outcomes carry positive probability ($F(0) > 0$), $0$ is not a zero of $K$.
   - **Lean counterexample** (`Papers/arxiv-2511.23175/QuantileExpectation.lean`):
     - `iqfFenchel_dirac_neg_one_ne_paperIqf`: for $\mu = \delta_{-1}$, `iqfFenchel μ 0 = 1 ≠ 0` and `iqfFenchel μ (1/2) = 1/2 ≠ -1/2 = paperIqf μ (1/2)`.
   - **Formalized statement**: `iqfFenchel_eq_intervalIntegral` proves $K(p) = \int_{F(0)}^{p} \mu.\mathrm{quantile}(s)\,ds$ for all integrable $\mu$ and $p \in [0, 1]$, and `iqfFenchel_eq_paperIqf_of_nonneg` shows equality with $\int_0^p$ under the extra hypothesis $\mathbb{T} \ge 0$ a.s. The slope formula `(K(γ) - K(α)) / (γ - α)` (`slope_iqfFenchel_eq_rangeExpectation`) holds unchanged because the lower integration limit cancels.

3. **Strict inequalities in monotonicity across quantile intervals (`Manuscript.tex`, Section 2.2, Lemma 1, lines 1293–1295, and Corollary 1, lines 1392–1396)**
   - **Note**: Lemma 1 and Corollary 1 state strict inequalities $\mathbb{E}_{\alpha - \alpha_1}[\mathbb{T}(x)] < \mathbb{E}_{\alpha - \gamma}[\mathbb{T}(x)] < \mathbb{E}_{\alpha_1 - \gamma}[\mathbb{T}(x)]$ and $\mathbb{E}_{\alpha - 1}[\mathbb{T}(x)] < \mathbb{E}_{\alpha_1 - 1}[\mathbb{T}(x)]$. When $F^{-1}$ is constant across the relevant probability subinterval—which occurs routinely for discrete distributions even with strictly positive probabilities and non-constant outcomes—all three quantities coincide.
   - **Lean counterexamples** (`Papers/arxiv-2511.23175/DiscreteMonotonicity.lean`):
     - `not_strict_discRangeExp_mono_witness`: on `Fin 2` with $p = (1/2, 1/2)$ ($p > 0$), $T = ![0, 1]$ ($T_0 \ne T_1$), and $\alpha = 1/2 < \alpha_1 = 3/4 < \gamma = 1$, `discRangeExp p (1/2) (3/4) T = discRangeExp p (1/2) 1 T = discRangeExp p (3/4) 1 T = 1`.
     - `not_strict_discUpperExp_mono_witness`: `discUpperExp p (1/2) T = discUpperExp p (3/4) T = 1`.
   - **Formalized statement**: Replace `<` by non-strict `≤` (`discRangeExp_mono_partition`, `discUpperExp_mono`).

4. **Universal vs. existential weight ordering in minimax saddle points (`Manuscript.tex`, Section 2.2, Lemma 2, lines 1545–1549)**
   - **Note**: Lemma 2 asserts that *every* optimal solution pair $(w^* \in \mathcal{W}, w'^* \in \mathcal{W}')$ of $\max_{w \in \mathcal{W}} \min_{w' \in \mathcal{W}'} g(w, w')$ satisfies $w^*_i \ge w'^*_i$ for all $i$. When multiple scenarios tie at the quantile threshold, optimal dual weights need not satisfy $w^*_i \ge w'^*_i$ coordinatewise for arbitrary optimal pairs; instead, for any optimal $w'^* \in \mathcal{W}'$, there *exists* an optimal $w^* \in \mathcal{W}$ with $w^*_i \ge w'^*_i$ for all $i$.
   - **Lean counterexample** (`Papers/arxiv-2511.23175/DiscreteMonotonicity.lean`):
     - `exists_saddlePoint_weight_lt_witness`: on `Fin 3` with $p = (1/3, 1/3, 1/3)$, $T = ![1, 1, 0]$, $\alpha = 2/3 < \gamma = 5/6$, $w' = ![1/2, 0, 0] \in \mathcal{W}(p, \gamma)$, and $w = ![0, 1, 0] \in \mathcal{W}(p, \alpha)$, $(w', w)$ is a minimax saddle point (`IsSaddlePointOn`), yet $w_0 = 0 < 1/2 = w'_0$.
   - **Formalized statement**: `exists_optimal_weight_ge_of_optimal_weight'` and `exists_saddlePointOn_bilinearRangeKernel_weight_le` establish the existential statement used downstream in Proposition 5.

5. **Literal $w' = 0$ initialization in Algorithm 2 (`Manuscript.tex`, Section 3.3, Algorithm 2 and Proposition 7, lines 2637, 2642, 2664)**
   - **Note**: Algorithm 2 initializes $w' = 0$ and invokes $\textsc{Find-Xt}(0)$ in `(22)`, claiming via Proposition 3 that this computes $\min_{(x, T) \in \mathcal{X}_T} \mathrm{CVaR}_\alpha[T]$. However, $0 \notin \mathcal{W}'(p, \gamma)$ whenever $\gamma < 1$, and `(22)` divides by $\gamma - \alpha$ rather than $1 - \alpha$, so $\textsc{Find-Xt}(0)$ evaluates to $\frac{1 - \alpha}{\gamma - \alpha} \min \mathrm{CVaR}_\alpha[T]$. Consequently, the literal initial iterate can violate both $\nu^* \le \widetilde{\nu}$ and $\widetilde{\nu} \le \min \mathrm{CVaR}_\alpha$, violate monotonicity, and terminate prematurely at Round 0.
   - **Lean counterexamples** (`Papers/arxiv-2511.23175/OverestimationAM.lean`):
     - `erratum5_findXt_zero_neg_witness`: on `Fin 2` with $p = (1/2, 1/2)$, $\alpha = 0$, $\gamma = 1/2$, and singleton $\mathcal{X}_T$ at $T_0 = ![-10^{-6}, -0.5 \times 10^{-6}]$, $0 \notin \mathcal{W}'(p, 1/2)$, `findXtVal p 0 (1/2) XT 0 = -1.5e-6 < -1e-6 = nuStar = findWVal`, and $|\nu_1 - \nu_0| = 0.5 \times 10^{-6} \le 10^{-6}$.
     - `erratum5_findXt_zero_pos_witness`: on the same instance with $T_0 = ![0.25 \times 10^{-6}, 0.5 \times 10^{-6}]$, `min CVaR_0 = 0.375e-6 < 0.75e-6 = findXtVal p 0 (1/2) XT 0` while $|\nu_1 - \nu_0| = 0.5 \times 10^{-6} \le 10^{-6}$.
   - **Formalized statement**: `altMinRound`, `altMinVal`, `altMinOutput_bounds`, and `altMinVaROutput_bounds` initialize $(x^*_0, T^*_0)$ directly at a $\mathrm{CVaR}_\alpha$ minimizer (`chooseCvarOpt`, guaranteed by `exists_cvar_optimal`) and alternate `Find-W` and `Find-Xt` from there.

## Source & Attribution

- **Title**: *Minimizing risk measures with applications in network traffic engineering*
- **Author(s)**: Ashish Chandra, Mohit Tawarmalani
- **Copyright**: Copyright © 2025 Ashish Chandra, Mohit Tawarmalani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.23175 (`arXiv:2511.23175v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All mathematical definitions, optimization formulations, algorithms, and
  theoretical results in Sections 2–4 of `arXiv:2511.23175v1` (`Manuscript.tex`, lines 178–3454),
  built on canonical `TauCeti.Probability.Quantile`, `PaperLib.Probability.Decision`,
  `PaperLib.Optimization`, and `Mathlib` carriers (`Graph`, `Affine.Simplex`, `Matrix`,
  `MeasureTheory`).
- **Disclosed numerical scope and statement repairs**:
  - The empirical WAN numerical benchmarks in Section 4.1.2 (Tables 4–5 in `Manuscript.tex`,
    evaluating Gurobi 8.0 runs on 7 network topologies with Weibull-sampled link failures) are out
    of formal scope as external numerical solver experiments. In their place,
    `TrafficEngineering.lean` proves all theoretical under- and over-estimator inequalities (`U1`,
    `U2`, `O1`, `O2`, `O3`), `O3` monotonicity in $\delta'$, and a formally verified 3-node
    triangle network witness (`triNetwork_estimator_separation`) exhibiting strict separation
    `U1 = 0 < Var* = 1/2 = O3 < O2 = 3/4 < O1 = 5/6`.
  - Five compiled statement discrepancies (piecewise sign negation in `(2)`–`(3)` and Figure 1,
    the `0`-anchoring claim in Definition 1, strict monotonicity `<` vs `≤` in Lemma 1 and
    Corollary 1, universal vs existential optimal-weight ordering in Lemma 2, and literal `w' = 0`
    initialization in Algorithm 2) are recorded with compiling counterexamples and proved sharp
    repairs in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section / items | Lean module | Key formalized declarations |
|:--- |:--- |:--- |
| §2–§2.1 continuous `(2)`–`(3)`, Fig. 1, Def. 1, Prop. 1 | `QuantileExpectation.lean` | `rangeExpectation`, `paperPiecewiseE1`, `paperPiecewiseE`, `integratedDist`, `iqfFenchel`, `iqfFenchel_eq_intervalIntegral`, `convexOn_iqfFenchel`, `slope_iqfFenchel_eq_rangeExpectation`, `subgradient_iqfFenchel`, `hasDerivAt_iqfFenchel`, `tendsto_rangeExpectation_nhdsLT` |
| §2.1 discrete `(4)`–`(11)` | `DiscreteRisk.lean` | `weightPolytope`, `stPolytope`, `discTailIntegral`, `discUpperExp`, `discRangeExp`, `discRangeExp_eq_rangeExpectation`, `discRangeExp_eq_maximin_and_minimax`, `sInf_dualInnerObj_stPolytope`, `discRangeExp_eq_sInf_dualInnerObj` |
| §2.2 discrete Prop. 1, Alg. 1, Prop. 2 | `DiscreteProperties.lean` | `finVaR_mono`, `tendsto_discRangeExp_nhdsLT`, `algoAlphaSeq`, `algoSubproblemOpt`, `exists_algoStop_lt_gamma`, `algoAlpha`, `discRangeExp_eq_finVaR_of_algoAlpha` |
| §2.2 Lem. 1, Cor. 1, Lem. 2 | `DiscreteMonotonicity.lean` | `discRangeExp_convex_combination`, `discRangeExp_mono_partition`, `discUpperExp_mono`, `isSaddlePointOn_bilinearRangeKernel_iff`, `exists_optimal_weight_ge_of_optimal_weight'`, `exists_saddlePointOn_bilinearRangeKernel_weight_le` |
| §3–§3.1 Assumption A3, `(15)`–`(19)`, Prop. 3, Cor. 2 | `BilinearFormulation.lean` | `jointPolytope`, `bilinearFeasible`, `nuStar`, `nuStar_eq_sInf_bilinear`, `nuStar_one_eq_sInf_finCVaR`, `nuStar_mono_right`, `varStar`, `nuStar_eq_varStar_of_algoAlpha`, `varBigMFeasible`, `varStar_eq_sInf_varBigM` |
| §3.2 RLT `(R)` `(20)` & Tables 1–2 | `RltRelaxation.lean` | `rltTableConstraints`, `rltFeasible`, `rltObj`, `rltStar`, `rltExactLift`, `rltStar_le_nuStar`, `convex_rltFeasible`, `isClosed_rltFeasible` |
| §3.2 Propositions 4 and 5 | `RltExactness.lean` | `weightSimplex`, `weightPolytope_eq_closedInterior_weightSimplex`, `exists_simplex_weightPolytope`, `rltStar_eq_nuStar_of_lt_min_prob`, `tightenedRltFeasible`, `tightenedRltStar`, `tightenedRltStar_sandwich_varStar` |
| §3.3 Prop. 6, Cor. 3, Rem. 4, `(22)`–`(23)`, Alg. 2, Prop. 7 | `OverestimationAM.lean` | `nuStar_le_of_shift`, `varStar_le_nuStar_of_gt`, `nuStar_le_rltStar_overestimate`, `varStar_le_rltStar_overestimate`, `findXtVal`, `findWVal`, `exists_findXt_optimal`, `exists_cvar_optimal`, `altMinRound`, `altMinVal_antitone`, `altMinOutput_bounds`, `altMinVaROutput_bounds` |
| §4 `(24)`–`(28)`, `U1`–`U2`, `O1`–`O3`, 3-node witness | `TrafficEngineering.lean` | `TrafficNetwork`, `ntePolytope`, `nteVarStar`, `nteVarStar_eq_sInf_ip`, `nteU1Star`, `nteU2Star`, `nteO1Star`, `nteO2Star`, `nteO3Star`, `triNetwork_estimator_separation` |
| Root export module | `../arxiv-2511.23175.lean` | Re-exports all nine modules above |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2511_23175'
```
