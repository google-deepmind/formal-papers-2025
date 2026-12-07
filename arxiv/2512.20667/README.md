# Best Approximation Results for Fuzzy-Number-Valued Continuous Functions (`arXiv:2512.20667v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Best approximation results for fuzzy-number-valued continuous functions*
- **Author(s)**: Juan J. Font, Sergio Macario
- **Copyright**: Copyright © 2025 Juan J. Font, Sergio Macario (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.20667 (`arXiv:2512.20667v1`); DOI: https://doi.org/10.3390/axioms12020192; Axioms AXIOMS 2023, 12(2), 192
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` / `formalization.yaml` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope & Architecture

All declarations are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms or `megatheorem`s.

### Shared Library Carriers (`PaperLib/`)
- `PaperLib/Analysis/FuzzyNumber/{Defs,Arithmetic,Metric}.lean`:
  Canonical fuzzy number space $\mathbb{E}^1$ (`FuzzyNumber`), $\lambda$-level intervals $[u]^\lambda = [u^-(\lambda), u^+(\lambda)]$, Goetschel–Voxman characterization (`FuzzyNumber.IsGoetschelVoxmanPair`, `FuzzyNumber.isGoetschelVoxmanPair`, `FuzzyNumber.ofLevelBounds`, `FuzzyNumber.existsUnique_of_isGoetschelVoxmanPair`), crisp real embedding `FuzzyNumber.crisp`, levelwise addition (`AddCommMonoid FuzzyNumber`), real scalar multiplication (`SMul ℝ FuzzyNumber`), supremum metric $d_\infty$ (`MetricSpace FuzzyNumber`), and metric inequalities (`FuzzyNumber.dist_sum_le_sum_dist`, `FuzzyNumber.dist_smul`, `FuzzyNumber.dist_smul_left_of_nonneg`, `FuzzyNumber.dist_smul_le_of_nonneg`).

### Paper Formalization (`Papers/arxiv_2512_20667/`)
All paper declarations live inside `namespace Papers.arxiv_2512_20667`:

- `Papers/arxiv_2512_20667.lean`: root re-export module.
- `Papers/arxiv_2512_20667/MultiplierSeparation.lean` (Section 2):
  - `goetschelVoxman_pair`, `existsUnique_of_goetschelVoxman_pair` (Theorem 2.1)
  - `fuzzyDist_eq_sSup` (Definition 2.2)
  - `fuzzyDist_sum_le_sum_dist`, `fuzzyDist_smul_of_pos`, `fuzzyDist_smul_left_eq_of_nonneg`, `fuzzyDist_smul_le_of_nonneg` (Proposition 2.3)
  - `convSet` ($\mathrm{Conv}(W)$, Definition 2.4)
  - `one_mem_convSet`, `one_sub_mem_convSet`, `mul_mem_convSet`, `pow_mem_convSet` (Proposition 2.5)
  - `SeparatesPoints` (Definition 2.6), `exists_nhds_approx_of_separatesPoints` (Lemma 2.7)
- `Papers/arxiv_2512_20667/SubspaceApproximation.lean` (Section 3):
  - `IsFuzzySubspace`, `distToSet` ($d(f, A)$), `pointwiseDistToSet` ($d_x(f, A)$) (Definition 3.1)
  - `upperSemicontinuous_pointwiseDistToSet`, `exists_distToSet_eq_pointwiseDistToSet` (Theorem 3.2)
  - `zeroAtZeroSubspace`, `isFuzzySubspace_zeroAtZeroSubspace`, `zeroAtZeroSubspace_ne_univ`, `convSet_zeroAtZeroSubspace_eq_univ`, `separatesPoints_convSet_zeroAtZeroSubspace`, `witness_subspaceApproximation` (non-degenerate joint-hypothesis witness on $[0, 1]$)
  - `pointwiseDistToSet_const_one_zeroAtZeroSubspace_zero`, `pointwiseDistToSet_const_one_zeroAtZeroSubspace_of_ne_zero`, `not_continuous_pointwiseDistToSet_erratum` (counterexample showing pointwise distance need not be continuous in the proof of Theorem 3.2)
- `Papers/arxiv_2512_20667/RealContinuousApproximation.lean` (Section 4):
  - `pointwiseLevelDist`, `levelDist` ($D_\lambda(f, F)$), `coreDist` ($D(f, F)$), `coreDist_eq_sSup_max`, `levelDist_antitone`, `iInf_levelDist_eq_coreDist`, `iSup_levelDist_eq_levelDist_zero` (Definition 4.1, Remark 4.2)
  - `levelDistToContinuous`, `distToContinuous` ($D(f, C(K, \mathbb{R}))$), `pointwiseLevelRadius`, `pointwiseRadius` ($\mathrm{rad}(x, f)$), `pointwiseLevelRadius_eq_half_width`, `pointwiseRadius_eq_half_width`, `levelRadius`, `radius` ($\mathrm{rad}(f)$), `levelRadius_le_levelDist`, `radius_le_coreDist`, `levelRadius_le_levelDistToContinuous`, `radius_le_distToContinuous` (Definitions 4.3–4.5, Remarks 4.2 & 4.6)
  - `exists_best_continuous_approx_level`, `exists_best_continuous_approx` ($D(f, C(K, \mathbb{R})) = D(f, F_0) = \mathrm{rad}(f)$, Theorem 4.7 via Michael's selection theorem), `exists_best_continuous_approx_support` (support-level $\lambda = 0$ best approximation, Remark 4.2), and non-crisp witnesses `tentScaled` (`radius_tentScaled`, `levelRadius_tentScaled_zero`) and `coreIntervalScaled` (`radius_coreIntervalScaled`, `witness_best_continuous_approx`)

## Formalization Notes

### Proof of Theorem 3.2: Upper Semicontinuity vs. Continuity of $\gamma(x) = d_x(f, W)$

- **Location**: `BestApproxFuzzyRevised.tex:498–501` (`arXiv:2512.20667v1`, Section 3, proof of Theorem 3.2).
- **Source statement**: The proof defines $\gamma(x) := \inf_{g \in W} d_\infty(f(x), g(x)) = d_x(f, W)$ and states that $\gamma : K \to \mathbb{R}$ is continuous and therefore attains its supremum on compact $K$.
- **Observation and counterexample**: As a pointwise infimum of the family of continuous functions $\{x \mapsto d_\infty(f(x), g(x))\}_{g \in W}$, $\gamma$ is in general **upper semicontinuous** rather than continuous. On $K = [0, 1]$ with the proper fuzzy subspace $W = \{g \in C([0, 1], \mathbb{E}^1) : g(0) = \tilde{0}\}$ (`Papers.arxiv_2512_20667.zeroAtZeroSubspace`, whose multiplier set $\mathrm{Conv}(W)$ equals all of $C([0, 1], [0, 1])$ and thus separates points) and $f(x) = \tilde{1}$, we have $\gamma(0) = 1$ while $\gamma(x) = 0$ for every $x \in (0, 1]$, via the ramp functions $g_x(t) = \min(t / x, 1) \cdot \tilde{1} \in W$; hence $\gamma = \mathbf{1}_{\{0\}}$ is discontinuous at $0$ (`Papers.arxiv_2512_20667.not_continuous_pointwiseDistToSet_erratum`).
- **Resolution in Lean**: Theorem 3.2 itself (`Papers.arxiv_2512_20667.exists_distToSet_eq_pointwiseDistToSet`) holds unconditionally as stated with no extra hypotheses: we prove upper semicontinuity via `Papers.arxiv_2512_20667.upperSemicontinuous_pointwiseDistToSet` (`upperSemicontinuous_ciInf`) and obtain attainment of the supremum on nonempty compact $K$ via `UpperSemicontinuousOn.exists_isMaxOn`.

## Source Correspondence Table

| Paper Item (`BestApproxFuzzyRevised.tex`, `arXiv:2512.20667v1`) | Lean Declaration |
|---|---|
| Section 2, Fuzzy number space $\mathbb{E}^1$ (lines 194–211) | `FuzzyNumber`, `FuzzyNumber.levelSet`, `FuzzyNumber.lower`, `FuzzyNumber.upper` |
| Section 2, Theorem 2.1 (`\label{GW1}`, lines 215–238) | `Papers.arxiv_2512_20667.goetschelVoxman_pair`, `Papers.arxiv_2512_20667.existsUnique_of_goetschelVoxman_pair` (`FuzzyNumber.IsGoetschelVoxmanPair`, `FuzzyNumber.isGoetschelVoxmanPair`, `FuzzyNumber.existsUnique_of_isGoetschelVoxmanPair`) |
| Section 2, Definition 2.2 (`\label{GW2}`, lines 246–254) | `Papers.arxiv_2512_20667.fuzzyDist_eq_sSup` (`FuzzyNumber.instMetricSpace`, `FuzzyNumber.dist_def`) |
| Section 2, Proposition 2.3 (`\label{properties}`, lines 271–278) | `Papers.arxiv_2512_20667.fuzzyDist_sum_le_sum_dist`, `Papers.arxiv_2512_20667.fuzzyDist_smul_of_pos`, `Papers.arxiv_2512_20667.fuzzyDist_smul_left_eq_of_nonneg`, `Papers.arxiv_2512_20667.fuzzyDist_smul_le_of_nonneg` |
| Section 2, Definition 2.4 (`\label{multi}`, lines 316–318) | `Papers.arxiv_2512_20667.convSet` |
| Section 2, Proposition 2.5 (`\label{multiplier}`, lines 320–327) | `Papers.arxiv_2512_20667.one_mem_convSet`, `Papers.arxiv_2512_20667.one_sub_mem_convSet`, `Papers.arxiv_2512_20667.mul_mem_convSet`, `Papers.arxiv_2512_20667.pow_mem_convSet` |
| Section 2, Definition 2.6 (lines 343–345) | `Papers.arxiv_2512_20667.SeparatesPoints` |
| Section 2, Lemma 2.7 (`\label{pat3}`, lines 359–366) | `Papers.arxiv_2512_20667.exists_nhds_approx_of_separatesPoints` |
| Section 3, Definition 3.1 (lines 403–410) | `Papers.arxiv_2512_20667.IsFuzzySubspace`, `Papers.arxiv_2512_20667.distToSet`, `Papers.arxiv_2512_20667.pointwiseDistToSet` |
| Section 3, Theorem 3.2 (`\label{main}`, lines 414–503) | `Papers.arxiv_2512_20667.exists_distToSet_eq_pointwiseDistToSet`, `Papers.arxiv_2512_20667.upperSemicontinuous_pointwiseDistToSet`, `Papers.arxiv_2512_20667.witness_subspaceApproximation`, `Papers.arxiv_2512_20667.not_continuous_pointwiseDistToSet_erratum` |
| Section 4, Definition 4.1 (`\label{def:dist1}`, lines 509–512) | `Papers.arxiv_2512_20667.coreDist`, `Papers.arxiv_2512_20667.coreDist_eq_sSup_max` |
| Section 4, Remark 4.2 (lines 514–529) | `Papers.arxiv_2512_20667.pointwiseLevelDist`, `Papers.arxiv_2512_20667.levelDist`, `Papers.arxiv_2512_20667.levelDist_antitone`, `Papers.arxiv_2512_20667.iInf_levelDist_eq_coreDist`, `Papers.arxiv_2512_20667.iSup_levelDist_eq_levelDist_zero`, `Papers.arxiv_2512_20667.levelDistToContinuous`, `Papers.arxiv_2512_20667.pointwiseLevelRadius`, `Papers.arxiv_2512_20667.levelRadius`, `Papers.arxiv_2512_20667.exists_best_continuous_approx_level`, `Papers.arxiv_2512_20667.exists_best_continuous_approx_support`, `Papers.arxiv_2512_20667.tentScaled` |
| Section 4, Definition 4.3 (lines 533–536) | `Papers.arxiv_2512_20667.distToContinuous` |
| Section 4, Definition 4.4 (lines 539–546) | `Papers.arxiv_2512_20667.pointwiseRadius`, `Papers.arxiv_2512_20667.pointwiseRadius_eq_half_width` |
| Section 4, Definition 4.5 (lines 551–557) | `Papers.arxiv_2512_20667.radius` |
| Section 4, Remark 4.6 (lines 560–565) | `Papers.arxiv_2512_20667.radius_le_coreDist`, `Papers.arxiv_2512_20667.radius_le_distToContinuous` |
| Section 4, Theorem 4.7 (lines 578–655) | `Papers.arxiv_2512_20667.exists_best_continuous_approx`, `Papers.arxiv_2512_20667.coreIntervalScaled`, `Papers.arxiv_2512_20667.witness_best_continuous_approx` |
