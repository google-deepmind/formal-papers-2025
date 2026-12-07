# A Measurement Report Data-Driven Framework for Localized Statistical Channel Modeling

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xinyu Qin, Ye Xue, Qi Yan, Shutao Zhang, Bingsheng Peng, and Tsung-Hui Chang, *"A Measurement Report Data-Driven Framework for Localized Statistical Channel Modeling"* (`arXiv:2509.19342v1`).

## Source & Attribution

- **Title**: *A Measurement Report Data-Driven Framework for Localized Statistical Channel Modeling*
- **Author(s)**: Xinyu Qin, Ye Xue, Qi Yan, Shutao Zhang, Bingsheng Peng, Tsung-Hui Chang
- **Copyright**: Copyright © 2025 Xinyu Qin, Ye Xue, Qi Yan, Shutao Zhang, Bingsheng Peng, Tsung-Hui Chang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.19342 (`arXiv:2509.19342v1`); arXiv eess.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical models, algorithms, and theorems formalized**: the uniform planar array (UPA) downlink channel model and statistical linear RSRP-to-APS relation $\mathbf{y} = \mathbb{E}[\mathbf{r}] = \mathbf{A}\mathbf{x}$ (Section III-A), the single-grid and joint clustering-plus-sparse-recovery optimization problems together with localization error, decibel conversion, linear and dB-domain RSRP mean absolute error, and nearest-training-sample test-grid assignment metrics (Sections III-A, III-B, and V-C/D), the HGNN-Loc multi-modal distance-aware hypergraph construction with within-modality set deduplication ($\mathcal{E} = \mathcal{E}_1 \uplus \mathcal{E}_2$), four-stage hypergraph convolution, and semi-supervised localization loss (Section IV-A), the equivalence of the empirical and sample-mean multi-grid channel APS sparse recovery subproblems (`Lemma 1`, Section IV-B.2), and both Algorithm 1 (GM-NNOMP) and Algorithm 2 (JGCCAE) outer-loop transitions, reachable partition/sparsity invariants, and exact block-minimization descent properties (Sections IV-B.2 and IV-C).
- **Empirical boundary**: numerical experiments, empirical baseline comparisons, and benchmark plots on the real-world 12,254-sample 5G measurement report dataset in Section V (Tables I–II and Figures 2, 4–9) are empirical evaluations rather than mathematical theorems; their underlying mathematical evaluation formulas (`meanDistanceError`, `toDb`, `gridRsrpMae`, `datasetRsrpMae`, `gridDbRsrpMae`, `datasetDbRsrpMae`, `minSqDistToGrid`, `IsTestGridAssignment`) are formalized in `ProblemAndGrid.lean`.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2509_19342.lean` | Top-level umbrella exporting `Papers.arxiv_2509_19342`. |
| `Papers/arxiv_2509_19342/ChannelModel.lean` | Section III-A UPA channel coefficients, unit-modulus beam precoding, beam RSRP, statistical relation $\mathbf{y} = \mathbb{E}[\mathbf{r}] = \mathbf{A}\mathbf{x}$ under independent zero-mean circular phase errors, $(0, 2\pi]$ zero-mean integral, and multi-path random-phase verification. |
| `Papers/arxiv_2509_19342/ProblemAndGrid.lean` | Sections III-A/B, IV-B.1, and V-C/D single-grid and joint MR-LSCM problems on `NormedSpace.l0Encard`, `ProbabilityTheory.IsClusterPartition`, `ProbabilityTheory.clusterWCSS`, and `Finset.centroid`, plus linear and dB-domain RSRP MAE metrics, dB conversion, geographic test-grid assignment, centroid optimality, and masked valid-beam assignment. |
| `Papers/arxiv_2509_19342/HypergraphLocalization.lean` | Section IV-A `{0, 1}` multi-hypergraph incidence matrices, multi-cell RSRP concatenation and missing-beam imputation, Euclidean-cosine beam-space distance, deduplicated modality hyperedge sets and multi-modal hypergraph $H = [H_1, H_2]$, four-stage hypergraph convolution, three-layer HGNN-Loc predictor, semi-supervised MSE loss, and unlabeled propagation verification. |
| `Papers/arxiv_2509_19342/SparseApsEstimation.lean` | Section IV-B.2 multi-grid empirical and sample-mean channel APS subproblems, explicit two-step inner-product expansion, solution-set identity (`Lemma 1`), per-grid decoupling, and 2-grid nonzero-variance verification. |
| `Papers/arxiv_2509_19342/AlternatingAlgorithms.lean` | Sections IV-B.2 and IV-C column normalization, BS-to-grid relative angles, RBF geometric weights, missing-value-aware constrained NNLS, Algorithm 1 (`GM-NNOMP`) and Algorithm 2 (`JGCCAE`) transition relations and reachable invariants, exact block-minimization descent, and missing-beam / multi-grid verifications. |

## Formalization Notes

None.
