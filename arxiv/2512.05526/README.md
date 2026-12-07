# Credal and Interval Deep Evidential Classifications (`arXiv:2512.05526v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of *Credal and Interval Deep Evidential Classifications* by Michele Caprio, Shireen K. Manchingal, and Fabio Cuzzolin.

## Formalization Notes

All notes below refer strictly to the compiled text of Caprio, Manchingal, and Cuzzolin, *Credal and Interval Deep Evidential Classifications*, `arXiv:2512.05526v1` (`aoas-sample.tex`). Each entry is accompanied by a formal counterexample on genuine normalizing-flow or interval-of-measures carriers and an amended theorem verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Variance Upper Bound in Algorithm 2 (`aoas-sample.tex:907, 920-922`)

- **Compiled claim (`arXiv:2512.05526v1`, `aoas-sample.tex:907, 920-922`)**: Section 5.4 asserts that a Categorical random variable $\tilde{Y} \sim \mathrm{Cat}(\pi')$ on $\{1, \ldots, k\}$ achieves maximum variance at the discrete uniform distribution $\mathrm{Cat}(\mathbf{1}/k)$, yielding
  $$\mathbb{V}[(1+d)\tilde{Y}] \le \mathbb{V}[(1+d)Y^{\max}] = \frac{(1+d)^2(k+1)(k-1)}{12},$$
  and Step 5 of Algorithm 2 (`aoas-sample.tex:907`) tests $\mathbb{V}[(1+d^\star)Y^{\max}] - \mathbb{V}[(1+d^\star)\tilde{Y}] \ge \epsilon$ against $\epsilon > 0$.
- **Note**: For every $k \ge 3$, $\mathrm{Cat}(\mathbf{1}/k)$ has variance $(k+1)(k-1)/12$, which is strictly smaller than the Popoviciu maximum $(k-1)^2/4$ attained by $\mathrm{Cat}(1/2, 0, \ldots, 0, 1/2)$. Consequently, $\mathbb{V}[(1+d)Y^{\max}] - \mathbb{V}[(1+d)\tilde{Y}]$ can be strictly negative for bimodal normalizing-flow predictive distributions, causing the literal Step 5 test in Algorithm 2 to abstain even for arbitrarily small $\epsilon > 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2512_05526.erratumUniformMaxVar_fin3_nf_witness` ([`ErrataAndWitnesses.lean`](Papers/arxiv_2512_05526/ErrataAndWitnesses.lean)): explicit positive normalizing-flow witness on `Fin 3` (`n = ![8, 8, 8]`, `q = ![1, 1/8, 1]`, $\pi' = (9/20, 1/10, 9/20)$) with $\mathrm{AU}(\mathrm{Cat}(1/3)) = 2/3 < 9/10 = \mathrm{AU}(\pi')$, where `idecUniformMaxVar 3 d < idecTU π' d` for all $d \ge 0$ and the literal rule `idecDecideNaive` abstains falsely at $\gamma = 1/5, \epsilon = 1/4$ while `idecDecideRepaired` returns `.predict {0, 2}`.
  - `Papers.arxiv_2512_05526.erratumUniformMaxVar_forall_ge_three` ([`ErrataAndWitnesses.lean`](Papers/arxiv_2512_05526/ErrataAndWitnesses.lean)): uniform family showing `idecUniformMaxVar k d < idecTU π' d` for every $k \ge 3$ and every $d \ge 0$ with strictly positive training counts $n_j = k^3 > 0$ and normalizing-flow densities $q_j > 0$.
- **Formalized statement**: [`IDECVariance.lean`](Papers/arxiv_2512_05526/IDECVariance.lean) proves the sharp Popoviciu bound `variance_catIndex_le_popoviciu` and equality characterization `variance_catIndex_eq_popoviciu_iff` via `PaperLib.Probability.PopoviciuVariance`, defines `idecPopoviciuMaxVar k d := (1 + d)^2 * (k - 1)^2 / 4`, and defines `idecDecideRepaired` with `idecDecideRepaired_gap_nonneg` and `idecDecideRepaired_predict_isIHDR`.

### 2. Solvability of the $d^\star$-Equation and Boundary Behavior of the Augmented HDR When $\mathcal{R}_\gamma^\star = \mathcal{Y}$ or $\gamma = 1$ (`aoas-sample.tex:845-857, 891`)

- **Compiled claim (`arXiv:2512.05526v1`, `aoas-sample.tex:845-857, 891`)**: Section 5.3 defines the augmented HDR $\mathcal{R}_\gamma^\star$, sets $1 - \xi = \sum_{j \in \mathcal{R}_\gamma^\star} \pi'_j$, states that $1 - \xi > 1 - \gamma$, and solves $\xi = \gamma / (1 + (1 - \gamma) d^\star)$ analytically for $d^\star \ge 0$ with parameter range $\gamma \in [0, 1]$ (`aoas-sample.tex:863, 891`).
- **Note**: When $\mathcal{R}_\gamma^\star = \mathcal{Y}$ (for example whenever $\gamma < \pi'_j$ for all $j \in \mathcal{Y}$ with $|\mathcal{Y}| \ge 2$), the actual coverage is $\mathrm{cov} = 1$, so $\xi = 0$. For $0 < \gamma < 1$, the equation $0 = \gamma / (1 + (1 - \gamma)d^\star)$ has no real solution $d^\star$ with nonzero denominator $1 + (1 - \gamma)d^\star \ne 0$ (and in particular no $d^\star \ge 0$). Additionally, at the boundary $\gamma = 1$ permitted in Definition 4.2 (`aoas-sample.tex:467`) and Algorithm 2 (`aoas-sample.tex:891`), the unique $(1-1)$-HDR is $\emptyset$ with coverage $0 = 1 - \gamma$, so the equality branch of the augmented HDR definition enlarges $\mathcal{R}_1^\star$ to a singleton ($|\mathcal{R}_1^\star| = 1$) that is never a $(1-1)$-IHDR of $\mathcal{I}(\ell, (1+d)\ell)$ for any $d \ge 0$, while $\xi(d) = 1$ identically gives no solution to the $d^\star$-equation in $\mathbb{R}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2512_05526.erratumEqD_fin2_nf_witness` ([`ErrataAndWitnesses.lean`](Papers/arxiv_2512_05526/ErrataAndWitnesses.lean)): strictly positive `Fin 2` NF witness (`n = ![8, 8]`, `q = ![1, 1/8]`, $\pi' = (9/11, 2/11)$) at $\gamma = 1/20$, where `augHDR = Finset.univ`, $\mathrm{cov} = 1$, $\xi = 0$, and the $d^\star$-equation has no solution $d$ with $1 + (1 - \gamma)d \ne 0$ (nor $d \ge 0$).
  - `Papers.arxiv_2512_05526.erratumEqD_forall_of_lt_weights`, `erratumEqD_gamma_one`, `erratumAugHDR_at_one`, and `erratumAugHDR_exInt_gamma_one` ([`ErrataAndWitnesses.lean`](Papers/arxiv_2512_05526/ErrataAndWitnesses.lean)): general theorems and a strictly positive `Fin 4` NF witness realizing `exIntSimplex` showing failure of the $d^\star$-equation whenever $0 < \gamma < \pi'_j$ for all $j$, and failure of both the augmented HDR definition and the $d^\star$-equation at $\gamma = 1$ (plus `erratumAugHDR_at_zero_zeroWeight` on boundary simplex vectors at $\gamma = 0$).
- **Formalized statement**: `isIHDR_idecInterval_optimalDStar_of_lt_one` in [`IDECVariance.lean`](Papers/arxiv_2512_05526/IDECVariance.lean) proves $(1 - \gamma)$-IHDR soundness of `optimalDStar` under the exact condition $\mathrm{cov} < 1$ and $0 < \gamma < 1$; `repairedDStar` and `repairedHDR` handle the $\mathrm{cov} = 1$ and $\gamma \in \{0, 1\}$ boundary regimes, yielding universal $(1 - \gamma)$-IHDR soundness `isIHDR_idecInterval_repairedDStar` for all $\pi'$ and all $0 \le \gamma \le 1$.

### 3. Degree of Conservativeness in Appendix E (`aoas-sample.tex:1097-1100`)

- **Compiled claim (`arXiv:2512.05526v1`, `aoas-sample.tex:1097-1100`)**: Appendix E states that for a generic $d \ge 0$, Definition 4.2 gives $\underline{P}(Y \in IR_\gamma[\mathcal{I}(\ell, (1+d)\ell)]) = 1 - \gamma$, and deduces
  $$\overline{P}\!\left(Y \in IR_\gamma[\mathcal{I}(\ell, (1+d)\ell)]\right) - (1 - \gamma) = \frac{\gamma(1-\gamma)d(2+d)}{(1-\gamma)(1+d)^2 + \gamma}.$$
- **Note**: Definition 4.2 (`aoas-sample.tex:467`) requires the inequality $\underline{P}(Y \in IR_\gamma) \ge 1 - \gamma$. On finite discrete label sets with generic $d \ge 0$, the lower probability of the $(1-\gamma)$-IHDR is typically strictly greater than $1 - \gamma$, in which case neither $\underline{P} = 1 - \gamma$ nor the conservativeness identity in Appendix E holds.
- **Lean counterexample**: `Papers.arxiv_2512_05526.erratumConservativeness_fin2_nf_witness` ([`ErrataAndWitnesses.lean`](Papers/arxiv_2512_05526/ErrataAndWitnesses.lean)): strictly positive `Fin 2` NF witness (`n = ![5, 1]`, `q = ![1, 1]`, $\pi' = (3/4, 1/4)$, $\gamma = 1/2$, $d = 1$) where `{0}` is the unique $(1 - 1/2)$-IHDR, $\underline{P}(\{0\}) = 3/5 \ne 1/2$, and $\overline{P}(\{0\}) - (1 - 1/2) = 5/14 \ne 3/10$.
- **Formalized statement**: `idecConservativeness_eq` and `idecConservativeness_at_optimalDStar` in [`IntervalMeasures.lean`](Papers/arxiv_2512_05526/IntervalMeasures.lean) establish the conservativeness identity under the exact assumption $\underline{P}(R) = 1 - \gamma$ (which holds automatically at $d^\star = \mathrm{optimalDStar}\,\gamma\,\mathrm{cov}$ when $0 < \gamma < 1$ and $1 - \gamma < \mathrm{cov} < 1$).

### 4. $2|\mathcal{Y}|$-Generator Construction in the Proof of Corollary 1 (`aoas-sample.tex:1138-1145`)

- **Compiled claim (`arXiv:2512.05526v1`, `aoas-sample.tex:1138-1145`)**: While the statement of Corollary 1 (`aoas-sample.tex:767-769`) is true, its proof in Appendix G attempts to construct an equivalent finitely generated credal set $\mathcal{P} = \mathrm{Conv}(\{Q_r\}_{r=1}^K)$ using only $K = 2|\mathcal{Y}|$ distributions matching singleton lower and upper probabilities, claiming this matches the subset envelope formulas (8)–(9) on all subsets $A \subseteq \mathcal{Y}$.
- **Note**: Matching singleton lower and upper envelopes does not determine the subset lower probability formula (9) on multi-element subsets $A \subseteq \mathcal{Y}$ with $2 \le |A| \le |\mathcal{Y}| - 2$. For general intervals on finite $\mathcal{Y}$, reproducing all subset envelopes requires exponentially many extreme corners rather than $2|\mathcal{Y}|$ generators.
- **Lean counterexamples**:
  - `Papers.arxiv_2512_05526.corEquiv_2Y_counterexample_in_interval` ([`ErrataAndWitnesses.lean`](Papers/arxiv_2512_05526/ErrataAndWitnesses.lean)): for `idecInterval (uniformSimplex 4) 1` on `Fin 4`, any finite set $S \subseteq \mathcal{I}(\ell, 2\ell)$ whose credal hull matches all subset lower probabilities must contain all $14$ proper nonempty corner measures, forcing $14 \le |S|$ whereas $2|\mathcal{Y}| = 8$.
  - `Papers.arxiv_2512_05526.corEquiv_2Y_counterexample_arbitrary` ([`ErrataAndWitnesses.lean`](Papers/arxiv_2512_05526/ErrataAndWitnesses.lean)): for `idecInterval (uniformSimplex 6) 1` on `Fin 6`, any finite set $S$ of probability measures whatsoever (even outside the interval) whose credal hull matches all subset lower probabilities satisfies $15 \le |S|$ whereas $2|\mathcal{Y}| = 12$.
- **Amended proof**: [`IntervalMeasures.lean`](Papers/arxiv_2512_05526/IntervalMeasures.lean) proves the full statement of Corollary 1 (`intervalOfMeasures_eq_credalHull_corners` and `idecInterval_isFGCS_equiv`) via the family of $2^{|\mathcal{Y}|}$ subset-extremal corner measures `cornerMeasure`.

### Minor Notational Notes

- **Appendix F pruning subscript (`aoas-sample.tex:1122`)**: The formula $\max_{j \in \{1,\ldots,K\}} {}^{\mathrm{ex}}\hat{\pi}_j^{m,s} \le \varepsilon$ has a subscript slip on $\max$; the maximum is taken over the extreme elements $(m, s)$ for each fixed category $j$, as verified in `upperProb_unknownKPredictiveCredalSet_singleton_eq_sup'` ([`CredalDecisions.lean`](Papers/arxiv_2512_05526/CredalDecisions.lean)).
- **Theorem G.1 citation note (`aoas-sample.tex:1173-1179`)**: Appendix G invokes an independence assumption from the secondary reference for the mixture-entropy upper bound in the proof of Theorem G.1. The mixture-entropy inequalities hold without independence via KL-divergence and Shannon grouping calculus (`CredalEntropy.lean`).

## Source & Attribution

- **Title**: *Credal and Interval Deep Evidential Classifications*
- **Author(s)**: Michele Caprio, Shireen K. Manchingal, Fabio Cuzzolin
- **Copyright**: Copyright © 2025 Michele Caprio, Shireen K. Manchingal, Fabio Cuzzolin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.05526 (`arXiv:2512.05526v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Theoretical coverage**: All mathematical definitions, propositions, theorems, corollaries, decision algorithms, and worked numerical examples from the compiled paper (`aoas-sample.tex` Sections 2–5, Remark 1, Appendices C–G, plus `sm_experiments.tex` Section 6.2 and `sm_exp_appendix.tex` Appendix H evaluation metric algorithms) are formalized inside `namespace Papers.arxiv_2512_05526`.
- **Empirical exclusions**: Neural-network training benchmarks, GPU experiments, empirical plots, and dataset tables on MNIST, CIFAR-10, CIFAR-100, SVHN, F-MNIST, K-MNIST, Intel-Image, and TinyImageNet in `sm_experiments.tex` and `sm_exp_appendix.tex` Section I.1–I.2 are experimental software evaluations rather than mathematical theorems and are not formalized; all mathematical metric definitions and identities (top-1 accuracy, Brier score, Expected Calibration Error, and trapezoidal/Mann–Whitney AUROC and AUPRC in Appendix H) are formalized in `EvaluationMetrics.lean`.
- **Strengthenings and source discrepancies**:
  - Four mathematical discrepancies in the compiled preprint (`aoas-sample.tex`) are documented with formal Lean counterexamples on genuine normalizing-flow and interval-of-measures models, together with amended theorems, in `## Formalization Notes` and [`ErrataAndWitnesses.lean`](Papers/arxiv_2512_05526/ErrataAndWitnesses.lean).
  - Theorem G.1 (`aoas-sample.tex:1149-1187`) cites Śmieja et al. (Theorem III.1) with an independence assumption on the extreme distributions; `CredalEntropy.lean` proves the mixture-entropy bounds directly via KL-divergence and Shannon grouping calculus without any independence hypothesis.
  - Appendix F (`aoas-sample.tex:1122`) writes a subscript slip $\max_j$ where the upper predictive probability maximization runs over extreme elements $(m, s)$ for each fixed class $j$; `upperProb_unknownKPredictiveCredalSet_singleton_eq_sup'` in `CredalDecisions.lean` formalizes the intended extreme-element supremum.

## Canonical Upstream Foundations

All statements are formulated directly on canonical shared carriers across `Mathlib`, `TauCeti`, and `PaperLib`:
- Standard simplices and finite categorical/Dirichlet distributions: `Convexity.StdSimplex`, `TauCeti.Probability.categoricalMeasure`, `TauCeti.Probability.dirichletMeasure`, `TauCeti.Probability.dirichletMultinomialMeasure`, and `MeasureTheory.Measure.weighted`
- Imprecise probability envelopes and credal hulls: `ProbabilityTheory.lowerProb`, `ProbabilityTheory.upperProb` (`PaperLib.Probability.SublinearExpectation.Capacity`), `convexHull ℝ`, `Set.extremePoints ℝ`, and `MeasureTheory.ProbabilityMeasure`
- Base-2 Shannon entropy and source coding bounds: `InformationTheory.pmfEntropyBase 2` (`PaperLib.InformationTheory.Entropy.Shannon` and `SourceCoding`)
- Variance bounds and predictive evaluation metrics: `ProbabilityTheory.variance`, `ProbabilityTheory.classificationAccuracy`, `ProbabilityTheory.empiricalAuc`, `ProbabilityTheory.trapezoidalRocArea`, `Statistics.binaryPrecision`, `Statistics.brierScore`, and `PaperLib.Probability.PopoviciuVariance`

## Module Inventory and Source Mapping

| Module | Source reference (`arXiv:2512.05526v1`) | Key declarations (`Papers.arxiv_2512_05526`) |
|:--- |:--- |:--- |
| [`DirichletCategorical.lean`](Papers/arxiv_2512_05526/DirichletCategorical.lean) | §2.1, §2.2 | `posteriorParams`, `weighted_dirichletMeasure_prod_rpow`, `posteriorPredictiveSimplex_eq_dirichletMean`, `map_piSingle_posteriorPredictiveMeasure`, `virtualCounts`, `nfPredictiveSimplex`, `nfPredictiveSimplex_pos`, `nfPredictiveSimplex_zero_flow` |
| [`CredalSets.lean`](Papers/arxiv_2512_05526/CredalSets.lean) | Remark 1, §3.1 (Definition 3.1, Eq. (2)) | `eventFun`, `simplexHomeomorphProbabilityMeasure`, `IsCredalSet`, `isCredalSet_iff_measureToFun`, `extremeMeasures`, `IsFGCS`, `isFGCS_eq_credalHull_extremeMeasures`, `likelihoodCredalSet`, `predictiveCredalSet`, `posteriorPredictive_mem_predictiveCredalSet_of_mem_likelihoodCredalSet`, `exists_mem_likelihoodCredalSet_posteriorPredictive_eq`, `mem_predictiveCredalSet_iff_exists_mem_likelihoodCredalSet` |
| [`IHDR.lean`](Papers/arxiv_2512_05526/IHDR.lean) | §4.1 (Definition 4.2, Theorem 4.3, Table 1) | `lowerProb_credalHull`, `upperProb_credalHull`, `lowerProb_eq_lowerProb_extremeMeasures`, `lowerProb_predictiveCredalSet_singleton`, `IsIHDR`, `exists_isIHDR`, `isIHDR_coverage`, `lowerBound_ihdr`, `tableEx_isIHDR`, `tableEx_ihdr_unique` |
| [`CredalEntropy.lean`](Papers/arxiv_2512_05526/CredalEntropy.lean) | §3.2 (Eqs. (3)–(5), Theorem 3.2), App. C (Theorem C.1), App. G (Theorem G.1, Proposition G.2) | `shannonEntropyBase2`, `totalUncertainty_eq_aleatoric_add_epistemic`, `shannonEntropyBase2_mixMeasure_le_add_entropy`, `totalUncertainty_mem_Icc`, `epistemicUncertainty_mem_Icc`, `predictiveCredalSet_tu_le`, `predictiveCredalSet_au_eq`, `exists_bool_fgcs_attaining_tuUpperBound` |
| [`IntervalMeasures.lean`](Papers/arxiv_2512_05526/IntervalMeasures.lean) | §5.1 (Definition 5.1, Example, Proposition 5.2, Eqs. (8)–(9), Corollary 1), §5.3, App. E | `intervalOfDensityMeasures`, `intervalOfMeasures`, `idecInterval`, `lowerProb_intervalOfDensityMeasures`, `upperProb_intervalOfDensityMeasures`, `isCredalSet_intervalOfMeasures`, `cornerMeasure`, `idecInterval_isFGCS_equiv`, `xiParam`, `isIHDR_idecInterval_iff_isHDR`, `augHDR`, `optimalDStar`, `idecConservativeness_eq`, `exInt_optimalDStar_and_ihdr` |
| [`CredalDecisions.lean`](Papers/arxiv_2512_05526/CredalDecisions.lean) | §4.2 (Algorithm 1, Remark $S \ge k$), §4.3, App. D (Generalized Hartley measure), App. F | `CredalDecision`, `cdecIHDR`, `cdecDecide`, `cdecDecide_predict_isIHDR`, `cdecDecide_abstain_of_card_le`, `IsLeastImplausibleClass`, `cdecSingleDecide`, `mobiusInverse`, `generalizedHartley`, `totalUncertainty_eq_gh_decomp`, `unknownKPredictiveCredalSet`, `ncard_extremeMeasures_unknownKPredictiveCredalSet_le` |
| [`EvaluationMetrics.lean`](Papers/arxiv_2512_05526/EvaluationMetrics.lean) | §6.2, App. H (ECE, AUROC, and AUPRC algorithms) | `predConf`, `predClass`, `predictiveAccuracy`, `multiclassBrierScore`, `expectedCalibrationError`, `expectedCalibrationError_le_one_of_stdSimplex`, `rocAucScore`, `rocTrapezoidalAuc_eq_rocAucScore`, `precisionAt`, `auprcScore`, `auprcScore_eq_sum_delta_recall` |
| [`IDECVariance.lean`](Papers/arxiv_2512_05526/IDECVariance.lean) | Proposition 5.2 (general), §5.2, §5.3–5.4 (Algorithm 2) | `convex_intervalOfDensityMeasures`, `isCredalSet_intervalOfDensityMeasures`, `prop_cred_int_intervalOfDensityMeasures`, `variance_catIndex_eq`, `variance_catIndex_le_popoviciu`, `idecTU_eq_idecAU_add_idecEU`, `exInt_entropy_gt_and_scaled_neg`, `variance_catIndex_uniformSimplex`, `isIHDR_idecInterval_optimalDStar_of_lt_one`, `repairedDStar`, `repairedHDR`, `isIHDR_idecInterval_repairedDStar`, `idecDecideRepaired`, `idecDecideRepaired_predict_isIHDR` |
| [`ErrataAndWitnesses.lean`](Papers/arxiv_2512_05526/ErrataAndWitnesses.lean) | Discrepancies in `aoas-sample.tex`, joint CDEC/IDEC witnesses | `erratumUniformMaxVar_fin3_nf_witness`, `erratumUniformMaxVar_forall_ge_three`, `erratumEqD_fin2_nf_witness`, `erratumEqD_forall_of_lt_weights`, `erratumEqD_gamma_one`, `erratumAugHDR_at_one`, `erratumAugHDR_exInt_gamma_one`, `erratumAugHDR_at_zero_zeroWeight`, `erratumConservativeness_fin2_nf_witness`, `corEquiv_2Y_counterexample_in_interval`, `corEquiv_2Y_counterexample_arbitrary`, `fullCDEC_pipeline_witness`, `fullIDEC_pipeline_witness` |

## Verification

```bash
lake build
lake exe axioms
```
