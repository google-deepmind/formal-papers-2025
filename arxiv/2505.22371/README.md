# Adaptive Tail Index Estimation: Minimal Assumptions and Non-Asymptotic Guarantees (`arXiv:2505.22371v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, conditions, lemmas, propositions, theorems, corollaries, analytical remarks, and heavy-tailed distribution constructions of `arXiv:2505.22371v2` inside `namespace Papers.arxiv_2505_22371`.

## Formalization Notes

The notes below record statement discrepancies observed during the Lean 4 formalization of Johannes Lederer, Anne Sabourin, and Mahsa Taheri, *"Adaptive tail index estimation: minimal assumptions and non-asymptotic guarantees"*, `arXiv:2505.22371v2` (https://arxiv.org/abs/2505.22371). Each item refers to compiled LaTeX in the source archive and is accompanied by both a compiling counterexample theorem on canonical probability and measure spaces and the amended theorem proved under standard Lean axioms inside `namespace Papers.arxiv_2505_22371`.

---

### 1. Grid Quantification of Pairwise Deviations in Proposition 3 (`Contents2/SectionAV.tex`, lines 406–423)

- **Source statement**: On the uniform deviation event $\mathcal{E}$ from Lemma 1, Proposition 3 (`Contents2/SectionAV.tex`, lines 412–418) states the pairwise deviation bound for all $(j, k) \in \{1, \ldots, k^*(\delta_{\mathcal{K}}, n)\}$ with $j \le k$ and $k \ge k_0(\delta, n)$.
- **Note**: Lemma 1 takes a union bound of size $|\mathcal{K}|$ over indices $k \in \mathcal{K}$, so $\mathcal{E}$ does not control estimator values at non-grid integers $j \notin \mathcal{K}$. Consistently, the paper's proof (`Contents2/SectionAV.tex`, lines 433–449) restricts to $j, k \in \mathcal{K}$ (matching the commented author query `% \MH{$j,k\in\grid$?}` on line 413).
- **Counterexample**: `Papers.arxiv_2505_22371.counterexample_prop_hatk_nonGrid` (`Papers/arxiv_2505_22371/AdaptiveValidation.lean`) constructs an estimator on $(\mathbb{R}, \mathrm{Uniform}(0, 1))$ with $n = 11$, $\mathcal{K} = \{1, 10, 11\}$, and $\delta = 3 / 4$ ($\delta_{\mathcal{K}} = 1 / 4$) satisfying `HasBiasVarianceDecomp`, `IsWideGrid`, $k_0 = 1$, and $k^* = 10$, for which no event of probability at least $1 - \delta$ satisfies the pairwise deviation bound across all $j \in \{1, \ldots, k^*\}$.
- **Formalization**: `Papers.arxiv_2505_22371.prop_hatk_on_event` and `Papers.arxiv_2505_22371.prop_hatk_prob` establish the pairwise deviation bound for all $j, k \in \mathcal{K}$ with $j \le k \le k^*(\delta_{\mathcal{K}}, n)$ and $k_0 \le k$, from which $\hat{k}_{\mathrm{EAV}} \ge k^*(\delta_{\mathcal{K}}, n)$ follows unchanged.

---

### 2. Logarithmic vs. Multiplicative Karamata Prefactor in Section 3 (`Contents2/SectionHill.tex`, lines 20–58, 88–99, and 165–204)

- **Source statement**: `Contents2/SectionHill.tex` writes the Karamata representation of $L(t) = Q(t) t^{-\gamma}$ in multiplicative form $L(t) = a(t)\exp\bigl(\int_{t_0}^t b(u)/u\,\mathrm{d}u\bigr)$ with $\lim_{t \to \infty} a(t) = A \ge 0$ (lines 22–26) and defines $\bar{a}(t) = \sup_{x \ge t} \lvert a(x) - A \rvert$ (line 34), while writing the additive difference $a((1 - U_{(i)})^{-1}) - a((1 - U_{(k+1)})^{-1})$ upon taking $\log Q$ (line 53), Lemma 2, and Theorem 2.
- **Note**: Taking $\log Q(t)$ converts a positive multiplicative prefactor $a_{\mathrm{mult}}(t) \to A_{\mathrm{mult}} > 0$ into $\log a_{\mathrm{mult}}(t) \to \log A_{\mathrm{mult}}$, whose oscillation is $\lvert \log a_{\mathrm{mult}}(x) - \log a_{\mathrm{mult}}(y) \rvert$ rather than $\lvert a_{\mathrm{mult}}(x) - a_{\mathrm{mult}}(y) \rvert$ when $A_{\mathrm{mult}} < 1$ (and requires $A_{\mathrm{mult}} > 0$ so $\log a_{\mathrm{mult}}(t)$ converges to a finite real limit).
- **Counterexample**: `Papers.arxiv_2505_22371.counterexample_hillDecomposition_unlogged_prefactor` (`Papers/arxiv_2505_22371/HillDecomposition.lean`) constructs a continuous-CDF shifted Pareto probability measure $\mu$ supported on $[201 / 20000, \infty)$ with regularly varying survival of index $-1$ ($\gamma = 1$) and $Q(t) = a_{\mathrm{mult}}(t)\,t$ ($a_{\mathrm{mult}}(t) \to A_{\mathrm{mult}} = 1 / 20000 > 0$, $b \equiv 0$) for which plugging unlogged $a_{\mathrm{mult}}$ into $\bar{a}$ and $B$ violates both the almost-sure bound of Lemma 2 ($n = 2, k = 1$) and the high-probability bound of Theorem 2 ($n = 65, k = 64, \delta = 1 / 4$).
- **Formalization**: `Papers.arxiv_2505_22371.IsLogKaramataTailQuantile` (`Papers/arxiv_2505_22371/TailQuantile.lean`) writes the Karamata prefactor in logarithmic form $Q(t) = t^\gamma \exp\bigl(a(t) + \int_1^t b(u)/u\,\mathrm{d}u\bigr)$ with $a(t) \to A \in \mathbb{R}$ (equivalently $a = \log a_{\mathrm{mult}}$). `exists_isLogKaramataTailQuantile` derives this representation for every positive-support distribution with regularly varying survival, and `hillEstimator_error_le_ae`, `hillEstimator_error_bound_prob`, `hasBiasVarianceDecompOn_hillEstimator`, and `eav_hillEstimator_error_bound_prob` prove Lemma 2, Theorem 2, and Corollary 1 cleanly.

---

### 3. Floor-Rounding Consecutive Grid Ratios in Remark 5 (`Contents2/SecondOrder.tex`, lines 210–227)

- **Source statement**: Remark 5 (`Contents2/SecondOrder.tex`, lines 216–222) states that the floored geometric grid $\mathcal{K} = \{\lfloor \beta^m \rfloor : 0 \le m \le \log_\beta(n)\}$ ($\beta > 1$) satisfies Condition 4 (consecutive ratio $\le \beta$), and that the floored uniform grid $\mathcal{K} = \{\lfloor m n / M \rfloor : 1 \le m \le M\}$ ($M < n$) satisfies Condition 4 with $\beta = 2$.
- **Note**: Integer floor rounding can reduce a grid point more sharply than its successor: for $\beta = 3 / 2, n = 10$, $\mathcal{K}_{\mathrm{geom}}$ contains consecutive points $1$ and $2$ with ratio $2 > 3 / 2$ (and for $\beta = 13 / 5, n = 10$, $\mathcal{K}_{\mathrm{geom}} = \{1, 2, 6\}$ has ratio $6 / 2 = 3 > 13 / 5$); for $(n, M) = (5, 3)$ and $(1009, 10)$, $\mathcal{K}_{\mathrm{unif}}$ has consecutive ratios $3 / 1 = 3 > 2$ and $201 / 100 > 2$, respectively.
- **Counterexamples**: `Papers.arxiv_2505_22371.counterexample_geometricGrid_not_isFineGrid_self` and `Papers.arxiv_2505_22371.counterexample_uniformGrid_not_isFineGrid_two` (`Papers/arxiv_2505_22371/SecondOrder.lean`).
- **Formalization**: `Papers.arxiv_2505_22371.isFineGrid_geometricGrid` proves that `geometricGrid β n` satisfies `IsFineGrid (2 * β)` for every $\beta > 1$ (so choosing base $\sqrt{\beta}$ or $\beta / 2$ achieves a target ratio), `Papers.arxiv_2505_22371.isFineGrid_uniformGrid` proves `IsFineGrid 3 (uniformGrid n M)` for all $1 \le M \le n$, and `Papers.arxiv_2505_22371.isFineGrid_two_uniformGrid_of_dvd` proves `IsFineGrid 2 (uniformGrid n M)` whenever $M \mid n$.

---

### 4. Logarithmic $\delta$-Factor, $C_2(\rho)$ Denominator Exponent, and $V^* < 1 / 6$ Condition in Theorem 3 and Corollary 3 (`Contents2/SecondOrder.tex`, lines 324–383, and `Contents2/Proofs.tex`, lines 214–218)

- **Source statement**: Theorem 3 (`Contents2/SecondOrder.tex`, lines 324–339), the accompanying oracle variance bound (line 345), and Corollary 3 (lines 357–383) bound $V(k^*(\delta, n), \delta)$ and $\lvert \hat{\gamma}(k^*(\delta, n)) - \gamma \rvert$ with confidence factor $\sqrt{1 + \log(4 / \delta)}$, write $C_2(\rho)^{-1/2}$ in the denominator on lines 345 and 378, and state $\lvert \hat{\gamma}(\hat{k}_{\mathrm{EAV}}) - \gamma \rvert \le \frac{6\gamma V^*}{1 - 6 V^*}$ in Corollary 3 without assuming $V^* < 1 / 6$ (or $k_0 \le k^*(\delta_{\mathcal{K}}, n)$).
- **Note**:
  1. In `Contents2/Proofs.tex` (lines 215–216), substituting Proposition 4's lower bound $\beta k^*(\delta, n) + 1 \ge C_2(\rho)\,\gamma^{2 / (1 - 2\rho)}\,\frac{n^{-2\rho / (1 - 2\rho)}}{\log(4 / \delta)}$ into $\sqrt{\frac{1 + \log(4 / \delta)}{\beta k^*(\delta, n) + 1}}$ brings out an additional factor of $\sqrt{\log(4 / \delta)}$, yielding $\sqrt{\log(4 / \delta)(1 + \log(4 / \delta))}$ rather than $\sqrt{1 + \log(4 / \delta)}$ alone; moreover, lines 345 and 378 write $1 / C_2(\rho)^{-1/2} = \sqrt{C_2(\rho)}$ in place of $1 / \sqrt{C_2(\rho)}$.
  2. In Corollary 3, the simplified adaptive bound $\frac{6\gamma V^*}{1 - 6 V^*}$ invokes the comparison step after Theorem 1 (`Contents2/SectionAV.tex`, lines 510–539; cf. Corollary 1, `Contents2/SectionHill.tex`, line 271), which requires $V^* = V(k^*(\delta_{\mathcal{K}}, n), \delta_{\mathcal{K}}) < 1 / 6$ (and $k_{\min}(\delta, \mathcal{K}) \le k_0 \le k^*(\delta_{\mathcal{K}}, n)$); the assumption $k^*(\delta_{\mathcal{K}}, n) \ge \log(4\lvert\mathcal{K}\rvert / \delta)$ alone permits $V^* \ge 1 / 5 > 1 / 6$, making $1 - 6 V^* < 0$.
- **Counterexamples**:
  - `Papers.arxiv_2505_22371.counterexample_vonMises_oracle_unrepaired_sqrt_log` (`Papers/arxiv_2505_22371/VonMisesSharpness.lean`) proves universally for every $c_1 \in (0, 1]$ and $c_2 \in (0, 2]$ that on `shiftedParetoMeasure 1 1` there exist $\delta \in (0, 1)$ and $n \ge 3$ satisfying all hypotheses of Theorem 3 for which both un-repaired $V(k^*, \delta)$ bounds (with $\sqrt{C_2(\rho)}$ and $C_2(\rho)^{-1/2}$ denominators) and the un-repaired $1 - \delta$ high-probability oracle bound fail.
  - `Papers.arxiv_2505_22371.counterexample_vonMises_eav_missing_variance_lt_sixth` (`Papers/arxiv_2505_22371/VonMisesSharpness.lean`) exhibits $(\delta, n, k_0, \mathcal{K})$ on `shiftedParetoMeasure 10 1` ($\mathcal{K} = \{600, 1200\}$, $k_0 = 600 = k^*$) satisfying all stated hypotheses of Corollary 3 while $V^* \ge 1 / 5$, so $\frac{6\gamma V^*}{1 - 6 V^*} < 0$ and the event probability is $0 < 1 - \delta$.
- **Formalization**: `Papers.arxiv_2505_22371.vonMisesOracleDevBound`, `hillDevV_oracleK_le_of_vonMises`, `oracle_hillEstimator_error_bound_vonMises`, `eav_hillEstimator_error_bound_vonMises`, and `eav_hillEstimator_error_bound_vonMises_explicit` (`Papers/arxiv_2505_22371/SecondOrder.lean`) restore the $\sqrt{\log(4 / \delta)}$ factor, denominator $\sqrt{C_2(\rho)}$, and explicit $V^* < 1 / 6$ (or `vonMisesOracleDevBound ... < 1 / 6`) and $k_0$ hypotheses, with joint satisfiability verified on `shiftedParetoMeasure 1 1` in `eventually_joint_secondOrder_shiftedPareto` and `exists_joint_secondOrder_shiftedPareto`.

---

### 5. Support Threshold Typo in Appendix 2, §A.6 (`Contents2/Appendix.tex`, lines 5–6)

- **Source statement**: `Contents2/Appendix.tex` (lines 5–6) defines the Perturbed Pareto CDF by $F(x) = 1 - c x^{-\alpha}(\log x)^\beta$ for $x > x_0 = \exp(\alpha / \beta)$ with $c = (e\alpha / \beta)^\beta$ and writes $F(c) = 0$.
- **Note**: Solving $-\beta + \alpha \log x_0 = 0$ and $c x_0^{-\alpha}(\log x_0)^\beta = 1$ yields $x_0 = \exp(\beta / \alpha)$ and $F(x_0) = 0$ (matching `Contents2/Simulations.tex`, line 73). When $\alpha < \beta$, $-\beta + \alpha \log x < 0$ on $(\exp(\alpha / \beta), \exp(\beta / \alpha))$, so $1 - c x^{-\alpha}(\log x)^\beta$ has negative derivative there and is not monotone on $(\exp(\alpha / \beta), \infty)$.
- **Counterexample**: `Papers.arxiv_2505_22371.counterexample_perturbedPareto_transposed_threshold` (`Papers/arxiv_2505_22371/PerturbedPareto.lean`) proves at $\alpha = 1, \beta = 2$ that $g(x) = 1 - (e / 2)^2 x^{-1}(\log x)^2$ satisfies $g'(x) < 0$ on $(\exp(1 / 2), \exp 2)$ and is not monotone on $(\exp(1 / 2), \infty)$.
- **Formalization**: `Papers.arxiv_2505_22371.perturbedParetoThreshold` sets $x_0 = \exp(\beta / \alpha)$, on which `perturbedParetoMeasure` is a Borel probability measure satisfying $F(x_0) = 0$, regular variation of index $-\alpha$, von Mises hazard ratio limit $\alpha$, standardized Karamata representation, and universal failure of Condition 3.

---

### 6. Gap-Interval Piecewise Displays in Appendix 2, §A.7 (`Contents2/Appendix.tex`, lines 98–112)

- **Source statement**: After defining $X = \lfloor Z^s \rfloor^{1/s} + \frac{1}{2}(Z - \lfloor Z^s \rfloor^{1/s})$ for $Z \sim \mathrm{Pareto}(1 / \gamma)$ (lines 71–74), `Contents2/Appendix.tex` displays $X = \frac{n^{1/s} + (n + 1)^{1/s}}{2}$ for $Z \in J_n$ (lines 98–101) and $H(x) = F\bigl(\frac{\lfloor x^s \rfloor^{1/s} + (\lfloor x^s \rfloor + 1)^{1/s}}{2}\bigr)$ for $r(x) > 1 / 2$ (lines 108–112).
- **Note**: Under the generative definition (lines 71–74), the affine contraction on $[n^{1/s}, (n + 1)^{1/s})$ maps the entire interval onto $\bigl[n^{1/s}, \frac{n^{1/s} + (n + 1)^{1/s}}{2}\bigr)$, whereas collapsing $Z \in J_n$ to the constant $\frac{n^{1/s} + (n + 1)^{1/s}}{2}$ would create discrete point masses instead of an atomless density, and the second branch of $H(x)$ evaluates $F$ at the midpoint rather than at $(\lfloor x^s \rfloor + 1)^{1/s}$, causing $H(x)$ to drop strictly downward on $J_n$.
- **Counterexample**: `Papers.arxiv_2505_22371.counterexample_holePareto_piecewise_displays` (`Papers/arxiv_2505_22371/HoleDistribution.lean`) shows at $\gamma = 1, s = 1 / 2, n = 1$ ($I_1 = [1, 5 / 2], J_1 = (5 / 2, 4)$) that any measurable map sending $J_1$ to $5 / 2$ disagrees with `holeTransform` and creates an atom of `paretoMeasure 1 1` pushforward mass $\ge 4 / 35 > 0$ at $5 / 2$, and that the displayed second CDF branch drops from $3 / 4$ at $x = 5 / 2$ to $3 / 5$ at $x = 3 \in J_1$, violating monotonicity and disagreeing with `cdf (holeParetoMeasure 1 (1 / 2))`.
- **Formalization**: `Papers.arxiv_2505_22371.holeParetoMeasure` is defined as the pushforward of `paretoMeasure (1 / γ) 1` under `holeTransform s`, for which zero mass on $\bigcup_{n \ge 1} J_n$, continuity of $H$, piecewise survival $1 - H(x) = (n + 1)^{-1 / (s\gamma)}$ on $\overline{J_n}$, regular variation of index $-1 / \gamma$, jump discontinuities of `tailQuantile`, failure of `IsStandardKaramataTailQuantile`, and existence of `IsLogKaramataTailQuantile` all hold.

## Source & Attribution

- **Title**: *Adaptive tail index estimation: minimal assumptions and non-asymptotic guarantees*
- **Author(s)**: Johannes Lederer, Anne Sabourin, Mahsa Taheri
- **Copyright**: Copyright © 2025 Johannes Lederer, Anne Sabourin, Mahsa Taheri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.22371 (`arXiv:2505.22371v2`); arXiv stat.OT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Covers Sections 1–4 (`Contents2/Introduction.tex`, `Contents2/SectionAV.tex`, `Contents2/SectionHill.tex`, `Contents2/SecondOrder.tex`), all deferred proofs in Appendix 1 (`Contents2/Proofs.tex`, §A.1–A.5), and both heavy-tailed analytical constructions in Appendix 2 (`Contents2/Appendix.tex`, §A.6–A.7), together with the pure and shifted Pareto models referenced in Sections 4–5. Monte-Carlo simulation plots and empirical RMSE tables in Section 5 (`Contents2/Simulations.tex`) and Appendix 2 (`Contents/Addsim.tex`, §A.8) are numerical benchmarks rather than mathematical theorems.
- **Shared mathematical foundations**: Statements are formulated directly on shared probability, order-statistic, regular-variation, and extreme-value definitions (`ProbabilityTheory.cdf`, `ProbabilityTheory.survivalFun`, `MeasureTheory.Measure.quantile`, `TauCeti.orderStatistic`, `ProbabilityTheory.thresholdOrderStat`, `ProbabilityTheory.upperOrderStats`, `ProbabilityTheory.hillEstimator`, `ProbabilityTheory.logSurvivalSpacingStat`, `ProbabilityTheory.InMaxDomainOfAttraction`, `Asymptotics.IsRegularlyVarying`, `Asymptotics.IsKaramataRepresentation`, `ProbabilityTheory.paretoMeasure`, `ProbabilityTheory.gammaMeasure`, `TauCeti.Probability.uniformMeasure`).
- **Statement discrepancies**: Six minor statement discrepancies in `arXiv:2505.22371v2` (such as grid-restricted pairwise deviations in Proposition 3, logarithmic Karamata prefactors in Lemma 2 / Theorem 2, floor-rounding grid ratios in Remark 5, the $\sqrt{\log(4/\delta)}$ factor and $V^* < 1/6$ threshold in Theorem 3 / Corollary 3, and display typos in Appendix 2, §A.6–A.7) are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Module | Lines | Mathematical Content |
|:--- | ---: |:--- |
| `Papers/arxiv_2505_22371.lean` | 82 | Top-level umbrella module exporting `Papers.arxiv_2505_22371`. |
| `Papers/arxiv_2505_22371/AdaptiveValidation.lean` | 797 | Section 2 (`SectionAV.tex`): Conditions 1–2 (`IsVarianceProfile`, `IsBiasProfile`, `HasBiasVarianceDecompOn`, `IsWideGrid`), oracle `oracleK` error and optimality bounds (Propositions 1–2, Remark 1), sample-size thresholds `minExtremeKInf` and `minSampleN`, EAV selector `eavK`, uniform deviation event (Lemma 1), stopping lower bound (Proposition 3), adaptive error guarantees (Theorem 1 and oracle-comparison Remark 2 simplification), and non-grid counterexample (`counterexample_prop_hatk_nonGrid`). |
| `Papers/arxiv_2505_22371/ConcentrationBounds.lean` | 504 | Lemmas 3–4 (`SectionHill.tex`, `Proofs.tex` §A.1): multiplicative Chernoff upper-tail bound `orderStatDevR` for uniform survival order statistics, two-sided sub-gamma bound `subGammaUpperV` for centered `Gamma(k, k)` means, exact deviation quantile `hillDevV`, and Remark 4 upper bound on $k_0(\delta)$. |
| `Papers/arxiv_2505_22371/GammaQuantileMono.lean` | 674 | Stochastic concentration dominance of $\lvert Z_k - 1 \rvert$ for $Z_k \sim \mathrm{Gamma}(k, k)$ via symmetric Erlang density single-crossing, antitonicity of `hillDevV k δ` in $k \ge 1$, and `isVarianceProfile_hillDevV`. |
| `Papers/arxiv_2505_22371/GammaQuantileLower.lean` | 472 | Lemma 5 (`SecondOrder.tex`, `Proofs.tex` §A.3): Zhang–Zhou `Gamma(k, 1)` right-tail lower bound, small-deviation anti-concentration, and universal quantile lower bound `gammaLowerBound_le_hillDevV` with explicit constants $c_1 = 1/90$ and $c_2 = \sqrt{2}$. |
| `Papers/arxiv_2505_22371/TailQuantile.lean` | 568 | Tail quantile function `tailQuantile`, regular-variation inversion from `survivalFun`, logarithmic (`IsLogKaramataTailQuantile`), standardized (`IsStandardKaramataTailQuantile`), and von Mises (`IsVonMisesTailQuantile`) Karamata representations on $(1, \infty)$, running suprema `karamataSupA` and `karamataSupB`, and Hill bias profile `hillBiasB` (`isBiasProfile_hillBiasB`). |
| `Papers/arxiv_2505_22371/HillDecomposition.lean` | 800 | Section 3 (`SectionHill.tex`, `Proofs.tex` §A.2): monotone commutation with order statistics, Rényi `Gamma(k, k)` spacing law, almost-sure Karamata decomposition and Lemma 2 (`hillEstimator_error_le_ae`), Theorem 2 (`hillEstimator_error_bound_prob`, `hasBiasVarianceDecompOn_hillEstimator`, `exists_hasBiasVarianceDecompOn_hillEstimator_of_regularVariation`), Corollary 1 (`eav_hillEstimator_error_bound_prob`, `eav_hillEstimator_error_bound_simplified_prob`), and `counterexample_hillDecomposition_unlogged_prefactor`. |
| `Papers/arxiv_2505_22371/PerturbedPareto.lean` | 743 | Appendix 2, §A.6 (`Appendix.tex`): Perturbed Pareto measure `perturbedParetoMeasure`, regular variation of index $-\alpha$, von Mises hazard ratio limit $\alpha$, standardized Karamata representation with $b(s) \sim (\beta / \alpha) / \log s$, Potter lower bound, universal failure of Condition 3 (`not_isVonMisesTailQuantile_perturbedPareto`), and `counterexample_perturbedPareto_transposed_threshold`. |
| `Papers/arxiv_2505_22371/HoleDistribution.lean` | 760 | Appendix 2, §A.7 (`Appendix.tex`): support-hole Pareto law `holeParetoMeasure`, discrepancy $\liminf / \limsup$ oscillation, zero mass on gap intervals, continuous CDF, non-convergent hazard ratio, regularly varying survival, jump-discontinuous `tailQuantile` refuting `IsStandardKaramataTailQuantile` while satisfying `IsLogKaramataTailQuantile`, and `counterexample_holePareto_piecewise_displays`. |
| `Papers/arxiv_2505_22371/SecondOrder.lean` | 794 | Section 4 (`SecondOrder.tex`, `Proofs.tex` §A.4–A.5): von Mises bias constant `vonMisesC1`, Condition 4 (`IsFineGrid`), Remark 5 exhaustive/geometric/uniform grid constructions and floor-ratio counterexamples, `vonMisesC2`, Proposition 4 (`oracleK_ge_of_vonMises`), Corollary 2 (`minSampleN_minExtremeKInf_le_of_vonMises`), Theorem 3 (`oracle_hillEstimator_error_bound_vonMises`), Corollary 3 (`eav_hillEstimator_error_bound_vonMises`, `eav_hillEstimator_error_bound_vonMises_explicit`), and Remark 6 logarithmic-grid rate (`vonMisesOracleDevBound_log_grid_le`). |
| `Papers/arxiv_2505_22371/ShiftedPareto.lean` | 524 | Pure and shifted Pareto second-order models (`isVonMisesTailQuantile_paretoMeasure`, `isVonMisesTailQuantile_shiftedParetoMeasure`), Fréchet maximum domain-of-attraction entry point (`exists_hasBiasVarianceDecompOn_hillEstimator_of_inMaxDomainOfAttraction`), Carpentier–Kim bound (`carpentier_kim_bound_shiftedParetoMeasure`), positive-bias Hill lower bound, and end-to-end EAV Hill guarantees on the Perturbed Pareto and support-hole Pareto laws. |
| `Papers/arxiv_2505_22371/VonMisesSharpness.lean` | 785 | Universal sharpness disproof of the un-repaired $\sqrt{1 + \log(4/\delta)}$ second-order displays (`counterexample_vonMises_oracle_unrepaired_sqrt_log`), disproof of Corollary 3 without $V^* < 1/6$ (`counterexample_vonMises_eav_missing_variance_lt_sixth`), and joint intended-domain satisfiability of all second-order hypotheses on `shiftedParetoMeasure 1 1` (`eventually_joint_secondOrder_shiftedPareto`, `exists_joint_secondOrder_shiftedPareto`). |

## Key Correspondence Table

| Source Item (`arXiv:2505.22371v2`) | Lean Declaration(s) in `Papers.arxiv_2505_22371` |
|:--- |:--- |
| Condition 1 (Bias-Variance Decomposition) | `IsVarianceProfile`, `IsBiasProfile`, `HasBiasVarianceDecompOn`, `HasBiasVarianceDecomp` |
| Condition 2 (Sufficiently Wide Grid) | `IsWideGrid`, `eventually_isWideGrid_Icc` |
| Proposition 1 (Oracle Error Bound) | `oracle_error_bound_on`, `oracle_error_bound` |
| Proposition 2 & Remark 1 (Oracle Optimality) | `errorUpperE_le_inf'_add_variance`, `oracleK_minimizes_explicit_bound` |
| Minimum $k_0, n_0$ | `minExtremeKInf`, `minSampleN`, `le_oracleK_gridTol_iff`, `minSampleN_const_eq`, `exists_sampleN_bias_le` |
| EAV rule & stopping criterion | `eavPairwiseCond`, `stoppingIndicator`, `eavAdmissibleSet`, `eavK`, `measurable_eavK` |
| Lemma 1 (Uniform Deviation Event) | `unifDevEvent`, `lemma_unifDev_eventE` |
| Proposition 3 (EAV Lower Bound) | `prop_hatk_on_event`, `prop_hatk_prob` |
| Theorem 1 & Remark 2 (AV Guarantee) | `av_error_bound_on_event`, `av_error_bound_prob`, `av_error_bound_simplified_on_event`, `av_error_bound_simplified_prob` |
| Tail quantile & Karamata representation | `tailQuantile`, `isRegularlyVarying_tailQuantile`, `IsLogKaramataTailQuantile`, `exists_isLogKaramataTailQuantile` |
| Lemma 2 (Hill Decomposition) | `hillEstimator_eq_karamata_sum_ae`, `hillEstimator_error_le_ae` |
| Lemma 3 (Uniform Order Statistic Bound) | `orderStatDevR`, `measureReal_one_sub_orderStatistic_le_mul_one_add_orderStatDevR`, `measureReal_one_sub_thresholdOrderStat_le_mul_one_add_orderStatDevR` |
| Lemma 4 (Centered Gamma Tail Bound) | `subGammaUpperV`, `gammaMeasure_abs_sub_one_le_subGammaUpperV`, `measureReal_abs_sub_one_le_subGammaUpperV` |
| Theorem 2 & Remark 4 (Hill Bias-Variance) | `hillDevV`, `hillBiasB`, `hillEstimator_error_bound_prob`, `hasBiasVarianceDecompOn_hillEstimator`, `minExtremeKInf_hillDevV_le` |
| Corollary 1 (EAV Hill Guarantee) | `eav_hillEstimator_error_bound_on_event`, `eav_hillEstimator_error_bound_prob`, `eav_hillEstimator_error_bound_simplified_prob` |
| Condition 3 (Von Mises Condition) | `IsVonMisesTailQuantile`, `hillBiasB_le_vonMisesC1` |
| Lemma 5 (Gamma Quantile Lower Bound) | `gammaLowerC1`, `gammaLowerC2`, `gammaLowerBound_le_hillDevV`, `exists_gamma_quantile_lower_constants` |
| Condition 4 & Remark 5 (Fine Grid & Grid Choices) | `IsFineGrid`, `isFineGrid_Icc`, `isFineGrid_geometricGrid`, `isFineGrid_uniformGrid`, `isFineGrid_two_uniformGrid_of_dvd` |
| Proposition 4 (Oracle Lower Bound) | `oracleK_ge_of_vonMises_general`, `oracleK_ge_of_vonMises` |
| Corollary 2 (Minimum Sample Size) | `minSampleN_le_of_vonMises`, `minSampleN_minExtremeKInf_le_of_vonMises` |
| Theorem 3 (Second-Order Oracle Bound) | `vonMisesOracleDevBound`, `hillDevV_oracleK_le_of_vonMises`, `oracle_hillEstimator_error_bound_vonMises` |
| Corollary 3 & Remark 6 (Second-Order EAV & Chaining) | `eav_hillEstimator_error_bound_vonMises`, `eav_hillEstimator_error_bound_vonMises_explicit`, `vonMisesOracleDevBound_log_grid_le` |
| Appendix 2, §A.6 (Perturbed Pareto) | `perturbedParetoMeasure`, `tendsto_vonMisesRatio_perturbedPareto`, `isStandardKaramataTailQuantile_perturbedPareto`, `not_isVonMisesTailQuantile_perturbedPareto`, `eav_hillEstimator_guarantees_perturbedPareto` |
| Appendix 2, §A.7 (Support-Hole Counterexample) | `holeParetoMeasure`, `isRegularlyVarying_survivalFun_holeParetoMeasure`, `not_isStandardKaramataTailQuantile_holePareto`, `exists_isLogKaramataTailQuantile_holePareto`, `eav_hillEstimator_guarantees_holePareto` |
