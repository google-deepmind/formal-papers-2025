# GeoClip: Geometry-Aware Clipping for Differentially Private SGD (`arXiv:2506.06549v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, optimal clipping transformation, adaptive covariance and streaming low-rank PCA algorithms, and non-convex convergence guarantees from *GeoClip: Geometry-Aware Clipping for Differentially Private SGD* (`arXiv:2506.06549v3`).

## Source & Attribution

- **Title**: *GeoClip: Geometry-Aware Clipping for Differentially Private SGD*
- **Author(s)**: Atefeh Gilani, Naima Tasnim, Lalitha Sankar, Oliver Kosut
- **Copyright**: Copyright © 2025 Atefeh Gilani, Naima Tasnim, Lalitha Sankar, Oliver Kosut (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.06549 (`arXiv:2506.06549v3`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Formalizes all mathematical definitions, optimization problems, closed-form optimality and soft-whitening theorems, full-covariance and streaming rank-$k$ PCA algorithms, and non-convex convergence theorems from Sections 2, 3, and Appendices A–C of `arXiv:2506.06549v3`, as well as the analytical eigenvalue-clamping trace bounds and $\gamma$-scaling absorption in Section 4. Empirical experiments on synthetic, tabular, Fashion-MNIST, and USPS datasets (Section 4 and Appendix D) are outside scope.

## Module Overview

| Module | Paper Section(s) | Key Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2506_06549.lean` | All | Top-level module re-exporting all eight paper modules |
| `Papers/arxiv_2506_06549/Framework.lean` | Sec. 2 (Eqs. 1–9), Remark 1, App. A | Empirical loss/gradient, unit-ball clipping, forward/noisy/inverse GeoClip transforms, AdaClip and DP-SGD reductions, distortion bounds, $\beta(a_t)$ scale bound, and Markov clipping-probability inequality |
| `Papers/arxiv_2506_06549/OptimalTransform.lean` | Sec. 2 (Eqs. 10–13), Thm. 2, Remark 2, App. B | Closed-form optimal transform $M_t^*$, global optimality over all invertible $d \times d$ matrices, $O(d)$ uniqueness characterization, and strict soft-whitening advantage over standard whitening |
| `Papers/arxiv_2506_06549/MeasurableSpectrum.lean` | Sec. 3 (Alg. 1, line 12), Thm. 1 | Constructive Borel-measurable sorted orthogonal eigendecomposition via spectral projectors for filtration measurability |
| `Papers/arxiv_2506_06549/Algorithms.lean` | Sec. 3 (Alg. 1, Eqs. 14–16), Sec. 4 | EMA mean/covariance updates, $1/|B|$ mini-batch covariance scaling, eigenvalue clamping to $[h_1, h_2]$ with $\gamma$-absorption, Borel-measurable full-covariance GeoClip step (`Algorithm 1`), and trajectory invariants |
| `Papers/arxiv_2506_06549/LowRankPCA.lean` | Sec. 3 (Alg. 2, Eqs. 18–19), App. C (Alg. 3) | Streaming rank-$k$ PCA update (`Algorithm 2`), exact rank-$\le k$ recovery, rectangular low-rank transforms, and low-rank PCA GeoClip (`Algorithm 3`) |
| `Papers/arxiv_2506_06549/Convergence.lean` | Sec. 2.1–2.2, Thm. 1, Eq. 9, App. A | Non-convex GeoClip convergence theorem (`thm_convergence`), conditional Markov clipping-probability bound, empirical gradient covariance (`empiricalCov`), and specialization under optimal transform and conditional-mean anchor (`thm_convergence_with_optimalTransform`) |
| `Papers/arxiv_2506_06549/ProductTrajectory.lean` | Sec. 2.1, Sec. 3, App. A | Canonical infinite-product sample space, natural history filtration, abstract measurable-step realization, and end-to-end instantiation of Theorem 1 for Algorithm 1 (`thm_convergence_geoClipFullRun`) |
| `Papers/arxiv_2506_06549/Witnesses.lean` | Secs. 2–4, App. C | Non-degenerate 2D and 3D intended-domain witnesses verifying joint hypothesis satisfiability and strict quantitative gaps across Theorem 1 (`thm_convergence_geoClipFullRun` and `thm_convergence_with_optimalTransform`), Theorem 2, Remark 2, mini-batch covariance scaling, and Algorithms 1–3 |

## Formalization Notes

None.
