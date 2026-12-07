# Formalization of `arXiv:2505.21217`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kenneth J. Falconer and Shuqin Zhang, *Frostman and Fourier characterisations of fractal dimensions* (`arXiv:2505.21217`, *Mathematische Zeitschrift*, 2026).

## Formalization Notes

Reference source: Kenneth J. Falconer and Shuqin Zhang, *Frostman and Fourier characterisations of fractal dimensions*, `arXiv:2505.21217` (`FalconerZhang-MZ-05-01-26.tex`), *Mathematische Zeitschrift* (2026), DOI: `10.1007/s00209-026-03961-5`.

The entry below records a statement-level mathematical discrepancy in the compiled source under the paper's standing assumptions, together with a compiling Lean counterexample and the repaired formalization.

### 1. Unrestricted supremum in the lower Minkowski dimension of a measure

- **Location**: Section 2.1, displayed definition on line 317 of `FalconerZhang-MZ-05-01-26.tex`.
- **Statement in source**: The lower Minkowski dimension of a Borel probability measure $\mu$ on $\mathbb{R}^d$ (citing [FFK]) is displayed as
  $$\underline{\dim}_{\mathrm{M}} \mu := \liminf_{r \to 0} \sup_{x \in \mathbb{R}^d} \frac{\log \mu(B(x, r))}{\log r}.$$
- **Note**: For every ambient dimension $d \ge 1$, every finite Borel measure $\mu$ on $\mathbb{R}^d$, and every radius $0 < r < 1$, packing countably many disjoint balls of radius $r$ in $\mathbb{R}^d$ shows $\inf_{x \in \mathbb{R}^d} \mu(B(x, r)) = 0$, so $\sup_{x \in \mathbb{R}^d} \log \mu(B(x, r)) / \log r = \infty$ for every $0 < r < 1$. Consequently, the displayed right-hand side evaluates identically to $\infty$ for every finite Borel measure on $\mathbb{R}^d$ (including $\delta_0$ on $\mathbb{R}^1$, whose lower Minkowski dimension is $0$, as well as measures of full support).
- **Compiling counterexample**: `Papers.arxiv_2505_21217.iSup_scaleLogRatio_closedBall_eq_top`, `Papers.arxiv_2505_21217.literal_lowerMinkowskiDimMeasure_eq_top`, and `Papers.arxiv_2505_21217.lowerMinkowskiDimMeasure_dirac_eq_zero` in `Papers/arxiv-2505.21217/ErrataCounterexamples.lean`.
- **Formalization**: Restrict the supremum to $x \in \mathrm{spt}\,\mu$ (matching the definition in Falconer–Fraser–Käenmäki [FFK]), implemented in `Papers.arxiv_2505_21217.lowerMinkowskiDimMeasure` (`Papers/arxiv-2505.21217/Defs.lean`), under which bilateral incomparability between $\overline{\dim}_{\mathrm{C}} \mu$ and $\underline{\dim}_{\mathrm{M}} \mu$ is proved in `Papers.arxiv_2505_21217.incomparable_upperCorrelationDim_lowerMinkowskiDimMeasure` (`Papers/arxiv-2505.21217/DimensionSeparation.lean`).

## Source & Attribution

- **Title**: *Frostman and Fourier characterisations of fractal dimensions*
- **Author(s)**: Kenneth J. Falconer, Shuqin Zhang
- **Copyright**: Copyright © 2026 Kenneth J. Falconer, Shuqin Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.21217v2 (`arXiv:2505.21217v2`); DOI: https://doi.org/10.1007/s00209-026-03961-5; *Mathematische Zeitschrift*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All 17 numbered lemmas, propositions, theorems, and corollaries of `FalconerZhang-MZ-05-01-26.tex`, together with the Section 3.1 dimension-inequality diagram, dimension incomparability witnesses, and the Fourier disproof of Fraser's conjecture, are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

All declarations live inside `namespace Papers.arxiv_2505_21217` and are stated on canonical `Mathlib` and `PaperLib` carriers (`EuclideanSpace ℝ (Fin d)`, `MeasureTheory.Measure`, `MeasureTheory.charFun`, `dimH`, `Metric.lowerBoxDim`, `Metric.upperBoxDim`, `Metric.packingDim`, `Metric.assouadDim`). One statement-level discrepancy in the compiled source is documented with a compiling counterexample and amended formulation in `## Formalization Notes`.

## Module Map

| Module | Paper Coverage | Key Theorems |
|:--- |:--- |:--- |
| `Papers/arxiv-2505.21217.lean` | Umbrella export | Re-exports all 16 leaf modules |
| `Defs.lean` | §1.2, §2.1, §2.3, §2.4 | `probMeasuresOn`, `euclideanDyadicCube`, `scaleLogRatio`, `ballCorrelation`, `rieszEnergy`, `lowerCorrelationDim`, `upperCorrelationDim`, `frostmanDim`, `lowerMinkowskiDimMeasure`, `modifiedLowerBoxDim`, `modifiedUpperBoxDim` |
| `GaussianFourierMeasure.lean` | §4 Proposition 4.1 & Riesz–Fourier identity | `exists_measure_closedBall_fourier_bounds`, `exists_measure_closedBall_fourier_bounds_of_isProbabilityMeasure`, `lintegral_rpow_norm_charFun_sq_eq`, `lintegral_rpow_norm_charFun_sq_lt_top_iff` |
| `Correlation.lean` | §1.1, §2.1.1 (Eqs. (1.1)–(1.3), (2.6)–(2.7)) | `exists_probMeasuresOn_frostman_iff_hausdorffMeasure_pos`, `dimH_eq_lowerCorrelationDimSet`, `dimH_eq_iSup_rieszEnergy_lt_top`, `frostmanDim_le_lowerCorrelationDim` |
| `UpperCorrelation.lean` | §2.1.2 Proposition 2.1 (Eqs. (2.8)–(2.11)) & §2.1 remark | `upperCorrelationDimSet_eq_iInf_eventually_ge`, `upperCorrelationDimSet_eq_iSup_exists_ballCorrelation_le`, `upperCorrelationDimSet_eq_iSup_exists_closedBall_le`, `upperCorrelationDimSet_eq_iSup_exists_dyadicCube_le`, `upperCorrelationDimSet_eq_iSup_limsup_iInf_mem`, `exists_upperCorrelationDim_lt_lowerMinkowskiDimMeasure_euclideanOne` |
| `BoxCounting.lean` | §2.2 Lemma 2.2 & Proposition 2.3 (Eqs. (2.17)–(2.18)) | `exists_const_iInf_ballCorrelation_asymp_coveringNumber`, `lowerBoxDim_eq_liminf_iInf_ballCorrelation`, `upperBoxDim_eq_limsup_iInf_ballCorrelation`, `lowerBoxDim_eq_liminf_iSup_iInf_scaleLogRatio`, `upperBoxDim_eq_limsup_iSup_iInf_scaleLogRatio` |
| `BoxCountingAntiFrostman.lean` | §2.2 Proposition 2.4 (Eqs. (2.19)–(2.20)) | `exists_probMeasuresOn_attaining_lowerBoxDim`, `exists_probMeasuresOn_attaining_upperBoxDim`, `lowerBoxDim_eq_iInf_antiFrostman`, `upperBoxDim_eq_iInf_antiFrostman` |
| `PackingDimEquiv.lean` | §2.3.1 Eq. (2.21) & Lemma 2.6 | `packingDim_eq_modifiedUpperBoxDim`, `le_packingDim_of_forall_le_limsup_scaleLogRatio`, `le_packingDim_of_forall_le_limsup_dyadicLogRatio` |
| `PackingFrostman.lean` | §2.3.1 Lemma 2.5, analytic approximation & Eq. (2.22) | `exists_probMeasuresOn_packing_frostman_of_isCompact`, `exists_probMeasuresOn_packing_frostman_of_analyticSet`, `packingDim_eq_iSup_iInf_limsup_scaleLogRatio`, `packingDim_eq_iSup_iInf_limsup_dyadicLogRatio`, `packingDim_eq_iSup_exists_const_ball_seq`, `packingDim_eq_iSup_exists_frequently_dyadicCube` |
| `ModifiedLowerBox.lean` | §2.4 Theorem 2.7, Eqs. (2.35) & (2.36) | `modifiedLowerBoxDim_eq_iSup_exists_subseq_measure_closedBall_le`, `modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_scaleLogRatio`, `modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_ballCorrelation`, `modifiedLowerBoxDim_eq_iSup_exists_subseq_measure_dyadicCube_le`, `modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_dyadicLogRatio` |
| `ModifiedLowerBoxInequality.lean` | §3.1 Proposition 3.1 (first inequality) | `modifiedLowerBoxDim_le_upperCorrelationDimSet_of_analyticSet`, `modifiedLowerBoxDim_le_upperCorrelationDimSet` |
| `CantorSetDim.lean` | §3.2 auxiliary Cantor set | `exists_compact_dimH_eq_packingDim_euclideanOne` |
| `ExampleModifiedLowerBox.lean` | §3.2 Proposition 3.2 & §2.1 reverse measure witness | `exists_compact_modifiedLowerBoxDim_eq_lowerBoxDim_and_upperCorrelationDimSet_eq_packingDim`, `exists_lowerMinkowskiDimMeasure_lt_upperCorrelationDim_euclideanOne` |
| `ExampleUpperCorrelation.lean` | §3.2 Proposition 3.3 | `exists_compact_upperCorrelationDimSet_eq_and_packingDim_eq` |
| `DimensionSeparation.lean` | §3.1 Proposition 3.1, dimension diagram, countable separation, §3.2 Proposition 3.4, §2.1 remark | `upperCorrelationDimSet_le_packingDim`, `modifiedLowerBoxDim_le_upperCorrelationDimSet_and_le_packingDim`, `dimension_diagram_of_analyticSet`, `dimension_diagram_of_isBounded`, `exists_countable_compact_upperCorrelationDimSet_lt_lowerBoxDim`, `incomparable_upperCorrelationDimSet_lowerBoxDim`, `incomparable_lowerBoxDim_packingDim`, `exists_compact_modifiedLowerBoxDim_upperCorrelationDimSet_packingDim`, `incomparable_upperCorrelationDim_lowerMinkowskiDimMeasure` |
| `FourierDimensions.lean` | §4 Corollaries 4.2–4.6 & Fraser's conjecture disproof | `lowerBoxDim_eq_liminf_iInf_fourier`, `upperBoxDim_eq_limsup_iInf_fourier`, `modifiedLowerBoxDim_eq_iSup_iInf_iSup_limsup_fourier`, `lowerCorrelationDim_eq_liminf_fourier`, `upperCorrelationDim_eq_limsup_fourier`, `upperCorrelationDimSet_eq_iInf_fourier`, `dimH_eq_iSup_fourier_ball`, `dimH_eq_iSup_fourier_energy`, `exists_compact_fourier_upperCorrelation_lt_packingDim` |
| `ErrataCounterexamples.lean` | Compiling counterexamples for `## Formalization Notes` & boundary observations | `literal_lowerMinkowskiDimMeasure_eq_top`, `zero_measure_counterexample_thm_MB`, `zero_measure_counterexample_cor_fourier_MB`, `empty_borel_counterexample_prop_boxprop2`, `not_exists_pos_dim_subset_euclideanZero` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2505_21217'
lake exe axioms --module 'Papers.arxiv_2505_21217'
```
