# Quantization Dimension for a Generalized Inhomogeneous Bi-Lipschitz Iterated Function System

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in:

> Shivam Dubey, Mrinal Kanti Roychowdhury, and Saurabh Verma,
> *"Quantization dimension for a generalized inhomogeneous bi-Lipschitz iterated function system"*,
> `arXiv:2503.11105v2` (2026), https://arxiv.org/abs/2503.11105.

## Source & Attribution

- **Title**: *Quantization dimension for a generalized inhomogeneous bi-Lipschitz iterated function system*
- **Author(s)**: Shivam Dubey, Mrinal Kanti Roychowdhury, Saurabh Verma
- **Copyright**: Copyright © 2026 Shivam Dubey, Mrinal Kanti Roychowdhury, Saurabh Verma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.11105 (`arXiv:2503.11105v2`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv_2503_11105/Defs.lean`:
  - Equation (1): Distortion `quantizationDistortion`, $n$th quantization error
    `quantizationError` ($V_{n,r}(\mu)$), and optimal sets of $n$-means `IsOptimalNMeans`.
  - Equation (2): Lower, upper, and exact quantization dimensions
    `lowerQuantizationDim` ($\underline{D}_r(\mu)$ in `EReal`), `upperQuantizationDim`
    ($\overline{D}_r(\mu)$ in `EReal`), `HasQuantizationDim`, `quantizationDim` ($D_r(\mu)$), and
    $\kappa$-dimensional quantization coefficients `lowerQuantizationCoeff` (in `EReal`),
    `upperQuantizationCoeff` (in `EReal`), `HasQuantizationCoeff`.
  - Equations (3)–(7): Bi-Lipschitz IFSs (`IsBiLipschitzIFS`), Remark 1.2
    (`isContractingSimilarity_of_isBiLipschitzIFS_eq`, `norm_sub_affine_bounds`,
    `remark1_2_conformal_dist_bounds` on `Dynamics.IsConformalIFS`), inhomogeneous attractors
    (`IsInhomogeneousAttractor`), condensation weights and measures (`IsCondensationWeights`,
    `IsCondensationMeasure`), condensation Strong Separation Condition (`SatisfiesCondensationSSC`),
    condensation Open Set Condition (`SatisfiesCondensationOSC`), bounded distortion code measures
    (`IsBoundedDistortionCodeMeasure`), Remark 1.5 (`\label{Duby1}`,
    `bernoulliSymMeasure_wordCylinder_append`), Section 2 finite maximal antichains
    (`WordsIncomparable`, `IsFiniteMaxAntichain`, `wordExtensionsAt`, `wordStrictExtensions`,
    `minAntichainLen`, `maxAntichainLen`, `antichainStemAt`, `antichainStem`), and Section 2
    Voronoi regions and Voronoi diagrams (`voronoiRegion`, `mem_voronoiRegion_iff_dist_eq_infDist`,
    `voronoiDiagram` on `Metric.voronoiCell`).
- `Papers/arxiv_2503_11105/QuantizationPreliminaries.lean`:
  - Remark 1.1: `hasQuantizationDim_of_eventually_quantizationCoeffSeq_bounds`,
    `hasQuantizationDim_of_lower_upperQuantizationCoeff_pos`.
  - Proposition 2.2:
    `tendsto_quantizationError_rpow_zero_of_upperQuantizationDim_lt`,
    `frequently_gt_of_lt_upperQuantizationDim`,
    `tendsto_quantizationError_rpow_atTop_of_lt_lowerQuantizationDim`,
    `frequently_lt_of_lowerQuantizationDim_lt`,
    `upperQuantizationDim_le_of_eventually_bdd`,
    `le_lowerQuantizationDim_of_eventually_pos_lower_bound`.
  - Section 2 iteration formulas and Lemma 2.5 / Lemma 3.3 antichain decompositions:
    `inhomogeneousAttractor_iterate_eq`, `condensationMeasure_iterate_eq`,
    `inhomogeneousAttractor_antichain_decomp`, and SSC measure evaluations
    `condensationMeasure_wordMap_image_K`, `condensationMeasure_wordMap_image_sub_C`,
    `quantizationError_condensation_ge`.
- `Papers/arxiv_2503_11105/ConformalPressure.lean`:
  - Conformal cylinder weights `conformalCylinderWeight`, partition sums `conformalPartitionSum`,
    and topological pressure `conformalPressure` ($h(t)$) on `Dynamics.IsConformalIFS`.
  - Lemma 2.4: `tendsto_conformalPressure`,
    `lemma2_4_conformalPartitionSum_bounds`, `lemma2_4_conformalPartitionSum_at_root`,
    `lemma2_4_conformalPartitionSum_at_conformalDimRoot`.
  - Dimension roots `biLipschitzDimRoot` ($d_r, l_r$) and `existsUnique_conformalDimRoot` ($k_r$).
- `Papers/arxiv_2503_11105/ConformalQuantization.lean`:
  - Conformal stopping-word antichains `conformalStoppingWords`, cardinality bounds
    `card_conformalStoppingWords_bounds`, and two-sided asymptotic error bounds
    `lemma2_3_eventually_quantizationError_bounds`.
  - Lemma 2.3: `lemma2_3_hasQuantizationDim`,
    `lemma2_3_quantizationDim_eq`, `lemma2_3_lowerQuantizationDim_eq`,
    `lemma2_3_upperQuantizationDim_eq`.
- `Papers/arxiv_2503_11105/WordStopping.lean`:
  - Finite-word stopping antichains `wordStoppingWords` and super-threshold prefix sets
    `wordStoppingPrefixes`, prefix-freeness, maximal-antichain, stem-union, and telescoping sum
    identities used in Section 3.
- `Papers/arxiv_2503_11105/MainResult.lean`:
  - Section 3 stopping-word antichains `condensationMinScale` ($\xi_r$),
    `condensationUpperAntichain` ($\Gamma_n^r$), `condensationPrefixSet` ($\Phi_n^r$), `conformalRelAntichain` ($\Gamma_n^r(\omega)$),
    `condensationAntichainCount` ($\psi_{n,r}$), and Lemma 3.3
    (`lemma3_3_inhomogeneousAttractor_decomp`).
  - Lemma 3.4: `lemma3_4_quantizationError_le`,
    `eq19_quantizationError_le`, and existential literal-$c$ form
    `lemma3_4_and_eq19_exists_const`.
  - Proposition 3.5: `prop3_5_quantizationError_rpow_eventually_bdd`.
  - Remark 3.2: `remark3_2_max_le_lowerQuantizationDim`.
  - Theorem 3.1: `thm1_quantizationDim_bounds` and `thm1_lower_bound`.
- `Papers/arxiv_2503_11105/CondensationExample.lean`:
  - Example 3.6: Concrete Cantor bi-Lipschitz IFS $f_1(x) = x/3, f_2(x) = (x+2)/3$ and conformal IFS
    $g_1(x) = \frac{2}{5} + \frac{1}{3}(x - \frac{2}{5}),
    g_2(x) = \frac{3}{5} + \frac{1}{3}(x - \frac{3}{5})$, strong separation, condensation OSC, and
    ergodicity checks (`satisfiesCondensationSSC_example36`, `satisfiesCondensationOSC_example36`,
    `ergodic_example36CodeMeasure`), exact
    dimension roots $l_2 = d_2 = \frac{2 \log(1/2)}{\log(2/27)}$ (`example36_dimRoot_eq`) and
    $k_2 = \frac{\log 2}{\log 3}$ (`example36_conformalDimRoot_eq`), concrete instantiation of
    Theorem 3.1 (`example36_thm1_lower_bound`, `example36_thm1_quantizationDim_bounds`,
    `example36_lower_upper_quantizationDim_eq`), and counterexample `prop3_5_literal_pb_false` for
    the literal $p_i b_i$ relation printed at `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:443`.
- `Papers/arxiv_2503_11105/DiscreteQuantization.lean`:
  - Section 4: Infinite geometric discrete distribution `discreteDistMeasure` on
    $a_j = \frac{2}{5} + \frac{1}{5} \frac{2^{j-1}-1}{2^{j-1}}$, tail sets `discreteTailSet`, and
    conditional means `discreteTailMean` ($b_k = \frac{3}{5} - \frac{4}{15} 2^{-k}$).
  - Lemma 4.1 and Note 4.2: `lemma001_expectedValue`, `lemma001_variance`,
    `note_oneMean_optimal`, `note_quantizationError_one`.
  - Proposition 4.3: `prop1000_voronoi_cover`,
    `prop1000_voronoiCell_measure_pos`, `prop1000_voronoiCell_frontier_measure_zero`,
    `prop1000_centroid_eq`, `prop1000_optimalNMeans_voronoi_properties`.
  - Lemma 4.4 and Proposition 4.5:
    `lemma0002_twoMeans_optimal`, `lemma0002_quantizationError_two`, `prop0003_optimalNMeans`,
    `prop0003_quantizationError` ($V_{n,2}(\nu) = \frac{2^{6-3n}}{1575}$).
  - Theorem 4.6: `theo2_hasQuantizationDim_zero`,
    `theo2_quantizationDim_eq_zero`, `theo2_no_pos_quantizationDim_and_coeff_zero`.
- `Papers/arxiv_2503_11105/ZeroCoefficientExample.lean`:
  - Example 4.8 and Remark 4.9: Infinite discrete distribution `exam23Measure`
    on $a_j = 4 \cdot 3^{j-1}$ ($j \ge 3$), exact literal quantization error bounds
    `exam23_quantizationError_lower` ($V_{n,2}(\nu) \ge \frac{k}{9 n^2 \log(n+2)}$) and
    `exam23_quantizationError_upper` ($V_{n,2}(\nu) \le \frac{16k}{9 n^2 \log(n+1)}$),
    `exam23_hasQuantizationDim_one` ($D_2(\nu) = 1$), `exam23_hasQuantizationCoeff_zero`
    ($\lim_{n\to\infty} n^2 V_{n,2}(\nu) = 0$), `remark_converse_rem24_false`, and disproofs for
    the literal $3^j$ denominator printed in the PMF display
    (`exam23LiteralMeasure_lintegral_infDist_sq_eq_top`,
    `not_integrable_infDist_sq_exam23LiteralMeasure`).

## Formalization Notes

- **Proposition 3.5 (`\label{prop00}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:443`, `arXiv:2503.11105v2`)**:
  The defining relation for $l_r$ is printed on line 443 as
  $\sum_{i=1}^N (p_i b_i)^{\frac{l_r}{r+l_r}} = 1$, omitting the exponent $r$ on $b_i$ (whereas
  Theorem 3.1 on line 380 and the proof of Proposition 3.5 on lines 450 and 456 use
  $\sum_{i=1}^N (p_i b_i^r)^{\frac{l_r}{r+l_r}} = 1$). For $r = 1/2$, the literal $p_i b_i$
  wording is refuted on a concrete condensation system satisfying all standing and local
  hypotheses (`Papers.arxiv_2503_11105.prop3_5_literal_pb_false` in `CondensationExample.lean`,
  where $s = 1/3 > \max\{l_{1/2}^{\mathrm{lit}}, k_{1/2}\}$ yet $n V_{n,1/2}^{2/3}(\mu) \to \infty$).
  Using the intended $p_i b_i^r$ relation, Proposition 3.5 (`prop3_5_quantizationError_rpow_eventually_bdd`)
  and Theorem 3.1 (`thm1_quantizationDim_bounds`) are proved in full in `MainResult.lean`.
- **Example 4.8 (`\label{exam23}`, `QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:585, 589, 603, 610, 619`, `arXiv:2503.11105v2`)**:
  In the displayed definition of the probability mass function $f(a_j)$ ($j \ge 3$) and normalizing
  constant $k$ on lines 585 and 589, the denominator is printed with $3^j$ instead of $3^{2j}$
  (whereas the distortion calculations on lines 603 and 619 use $3^{2j}$), and the series on lines
  589, 603, and 619 write the lower summation limit as $j = 2$ (where the factor
  $(j - 2)^3 \log^2(j - 1)$ vanishes) rather than $j = 3$ (as stated on lines 585 and 589,
  $\sum_{j=3}^\infty f(a_j) = 1$, with corresponding finite test codebook
  $B = \{a_3, \dots, a_{n+2}\}$ in place of $\{a_2, \dots, a_{n+1}\}$ on line 610). With the
  literal $3^j$ denominator (summed over $j \ge 3$), the resulting measure
  `Papers.arxiv_2503_11105.exam23LiteralMeasure` is a valid Borel probability measure on
  $\mathbb{R}$ (`Papers.arxiv_2503_11105.isProbabilityMeasure_exam23LiteralMeasure`), but for
  every finite nonempty codebook $A \subseteq \mathbb{R}$ the squared distortion Lebesgue integral
  diverges to $+\infty$ (`Papers.arxiv_2503_11105.exam23LiteralMeasure_lintegral_infDist_sq_eq_top`,
  `Papers.arxiv_2503_11105.not_integrable_infDist_sq_exam23LiteralMeasure`), so the claimed
  finite upper bound $V_{n,2}(\nu) \le \frac{16k}{9 n^2 \log(n+1)}$ fails for the literal $3^j$
  formula. Using the $3^{2j}$ denominator from lines 603 and 619 summed over $j \ge 3$
  (`exam23Measure`), all conclusions of Example 4.8 and Remark 4.9 — including both the exact
  literal lower bound $V_{n,2}(\nu) \ge \frac{k}{9 n^2 \log(n+2)}$ (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:609`)
  and upper bound $V_{n,2}(\nu) \le \frac{16k}{9 n^2 \log(n+1)}$
  (`QUANTIZATION_DIMENSION_FOR_A_GENERALIZE.tex:623`) — are proved in
  `ZeroCoefficientExample.lean` (`exam23_quantizationError_lower`,
  `exam23_quantizationError_upper`, `exam23_hasQuantizationDim_one`,
  `exam23_hasQuantizationCoeff_zero`, `remark_converse_rem24_false`).
