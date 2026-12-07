# Spectral Perturbation Bounds for Low-Rank Approximation with Applications to Privacy

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of `arXiv:2510.25670v1`, imported via [`Papers/arxiv_2510_25670.lean`](Papers/arxiv_2510_25670/).

## Source & Attribution

- **Title**: *Spectral Perturbation Bounds for Low-Rank Approximation with Applications to Privacy*
- **Author(s)**: Phuc Tran, Nisheeth K. Vishnoi, Van H. Vu
- **Copyright**: Copyright © 2025 Phuc Tran, Nisheeth K. Vishnoi, Van H. Vu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.25670 (`arXiv:2510.25670v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: Every mathematical definition, lemma, theorem, corollary, remark, and worked example in the compiled source `spectral-arxiv.tex` (`arXiv:2510.25670v1`, up to `\end{document}`) is formalized inside `namespace Papers.arxiv_2510_25670`:
  - Main positive-semidefinite spectral perturbation bounds (Theorems 2.1, 2.2, 2.3; Remark 3.2; cubic functional corollary; `E = μ I` tightness).
  - Contour bootstrapping framework (Cauchy–Dunford rectangular representation, Dyson–Neumann series, Lemma 3.1 `F(f) ≤ 2 F₁(f)`, and all vertical/horizontal segment estimates including Lemma 5.1).
  - Symmetric indefinite extensions (Theorem 4.1, Lemmas 4.2–4.4, Theorem 4.5, Lemma 4.6, Weyl singular-split preservation, and the `2 × 2` counterexample illustrating failure without a singular-value gap).
  - Differentially private low-rank approximation guarantees (Corollary 2.4 for complex Hermitian and real symmetric Wigner noise under finite-all-moments and sub-Gaussian / Gaussian DP scaling, via spectral-edge outlier elimination in [`WignerEdgeTail.lean`](Papers/arxiv_2510_25670/WignerEdgeTail.lean)).
  - Classical perturbation baselines and error metric bridges (Theorem A.1 Eckart–Young–Mirsky, Theorem A.2 Weyl, Frobenius-to-spectral rank bridges, and Example C.1 with a compiling counterexample and isotropic-floor repair in [Formalization Notes](#formalization-notes)).
  - Explicit non-degenerate witness constructions (`exists_psd_perturbation_witness`, `exists_symm_perturbation_witness`, `exists_dp_gaussian_wigner_witness`).
- **Axioms**:
  - All definitions, lemmas, theorems, corollaries, and witness constructions across the entire formalization—including [`WignerEdgeTail.lean`](Papers/arxiv_2510_25670/WignerEdgeTail.lean) and the asymptotic differentially private low-rank approximation guarantees in [`PrivacyAndClassical.lean`](Papers/arxiv_2510_25670/PrivacyAndClassical.lean)—are proved purely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Empirical evaluation sections**: Monte Carlo simulation sections (`Section 7`, `Section C` empirical evaluation on US Census, KDD-Cup, Adult, and synthetic matrices, and `Section D` experiments on the colon-cancer dataset, together with Figures 1–3 and empirical tables) report numerical experiments rather than mathematical theorems.

## Module Inventory

| Module | Contents | Source References |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2510_25670/Defs.lean) | Descending eigenvalues, eigengaps, singular values, ordered eigenbases, `spectralSubsum`, complexification, `spectralTrunc`, halving distances, interaction terms, rectangular contour functionals | Sections 2–6 |
| [`SegmentIntegrals.lean`](Papers/arxiv_2510_25670/SegmentIntegrals.lean) | Arctan and logarithmic segment integral bounds (`lemma_integral_inv_sq_add_sq_of_le`) and numerical contour consolidations | Lemma 5.1, Sections 4–6 |
| [`ClassicalAndMetrics.lean`](Papers/arxiv_2510_25670/ClassicalAndMetrics.lean) | Eckart–Young–Mirsky and Weyl inequalities, Frobenius/spectral rank comparison bridges, rank-one planar rotation metrics, counterexample, and isotropic-floor repair | Theorems A.1, A.2; Example C.1 |
| [`ContourBootstrap.lean`](Papers/arxiv_2510_25670/ContourBootstrap.lean) | Rectangular Cauchy–Dunford projector/functional representation, resolvent bounds, Dyson–Neumann series, contour bootstrapping lemma (`contour_bootstrapping_lemma`) | Eq. (1)–(3), Lemma 3.1 |
| [`MainBounds.lean`](Papers/arxiv_2510_25670/MainBounds.lean) | PSD spectral perturbation bounds (`psd_spectral_perturbation_bound`, `psd_interaction_perturbation_bound`, `psd_general_functional_perturbation_bound`), Remark 3.2, cubic corollary, PSD witness | Theorems 2.1, 2.2, 2.3; Remark 3.2 |
| [`SymmetricSplit.lean`](Papers/arxiv_2510_25670/SymmetricSplit.lean) | Two-sided top singular split (`IsTopSingularSplit`), Weyl sign preservation, `2 × 2` eigengap-without-singular-gap counterexample, `N₁`–`N₄` estimates, Theorem 4.1 (`symm_spectral_perturbation_bound`) | Section 4.1, Theorem 4.1, Lemmas 4.2–4.4 |
| [`SymmetricBounds.lean`](Papers/arxiv_2510_25670/SymmetricBounds.lean) | Three-block left-contour bound (`lemma_symmContourM1_bound`), symmetric interaction-aware bound (`symm_interaction_perturbation_bound`, combined-log corollary), indefinite `4 × 4` witness | Section 4.2, Theorem 4.5, Lemma 4.6 |
| [`WignerEdgeTail.lean`](Papers/arxiv_2510_25670/WignerEdgeTail.lean) | Spectral-edge outlier elimination (`prob_exists_eigenvalue_gt_two_add_le`) and high-probability `‖H_n‖ ≤ 2 + ε` convergence for finite-all-moments and sub-Gaussian complex/real Wigner ensembles | Section 2 (Wigner spectral-norm tail) |
| [`PrivacyAndClassical.lean`](Papers/arxiv_2510_25670/PrivacyAndClassical.lean) | Unnormalized Wigner matrices (`unnormWignerMatrix`, `unnormRealWignerMatrix`), high-probability DP low-rank bounds (`dp_lowrank_complexWigner_highProb`, `dp_lowrank_realWigner_highProb`, `dp_lowrank_complexWigner_subgaussian_highProb`, `dp_lowrank_realWigner_subgaussian_highProb`, `dp_gaussian_mechanism_privacy_utility`), Gaussian DP witness | Corollary 2.4 |

## Formalization Notes

### Source Notes & Errata (`arXiv:2510.25670v1`)

The discrepancies below are verified directly against the compiled TeX source `spectral-arxiv.tex` (`arXiv:2510.25670v1`).

### 1. Cross-Residual Error in Example C.1 (lines 1499–1517)

- **Compiled statement (`arXiv:2510.25670v1`, `spectral-arxiv.tex`, lines 1499–1517)**:
  For
  $$A = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}, \qquad p = 1, \qquad \tilde{A} = R_\theta A R_\theta^\top$$
  with planar rotation matrix $R_\theta = \begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta \end{pmatrix}$, lines 1509–1511 write:
  > Then $\tilde{A}_p = \tilde{A}$, and although the top eigenspace has rotated by $\theta$, the change-in-error is zero:
  > $$\|A - A_p\| = \|A - \tilde{A}_p\| = 0.$$

- **Discrepancy**:
  Since $A_1 = A$ and $\tilde{A}_1 = \tilde{A}$, the two approximation residuals relative to their respective matrices vanish ($\|A - A_1\| = \|\tilde{A} - \tilde{A}_1\| = 0$), whereas the cross-residual $\|A - \tilde{A}_1\|$ equals $\|\tilde{A}_1 - A_1\| = |\sin \theta|$ (consistent with line 1515 of the preprint). Thus $\|A - \tilde{A}_1\| \neq 0$ whenever $\sin \theta \neq 0$, and at $\theta = \pi / 2$ one has $\|A - \tilde{A}_1\| = 1 \neq 0$ and $|\|A - A_1\| - \|A - \tilde{A}_1\|| = 1$.

- **Formalized counterexample & sharp repair ([`ClassicalAndMetrics.lean`](Papers/arxiv_2510_25670/ClassicalAndMetrics.lean))**:
  - `Papers.arxiv_2510_25670.example_rankOne_rotation_metrics` proves the exact identities for arbitrary $\theta \in \mathbb{R}$, including `‖rankOneBaseMat - (rotatedRankOneMat θ).truncatedSVD 1‖ = |Real.sin θ|`.
  - `Papers.arxiv_2510_25670.counterexample_example_utility_metrics_pi_div_two` proves the concrete counterexample at $\theta = \pi / 2$: `rankOneBaseMat = diag(1, 0)` is positive semidefinite with `rankOneBaseMat.truncatedSVD 1 = rankOneBaseMat`, yet `‖rankOneBaseMat - (rotatedRankOneMat (Real.pi / 2)).truncatedSVD 1‖ = 1 ≠ 0` and the change-in-error equals `1`.
  - `Papers.arxiv_2510_25670.repaired_isotropic_rotation_zero_recon_change` establishes a sharp rank-one rotation family realizing the intended phenomenon: replacing `A = diag(1, 0)` by the isotropic reference $I_2$ and perturbing to $\tilde{A}(\varepsilon, \theta) = I_2 + \varepsilon R_\theta \mathrm{diag}(1, 0) R_\theta^\top$ ($0 < \varepsilon \le 1$) gives $\|I_2 - (I_2)_1\| = \|I_2 - \tilde{A}(\varepsilon, \theta)_1\| = 1$ and identically zero change-in-error $|\|I_2 - (I_2)_1\| - \|I_2 - \tilde{A}(\varepsilon, \theta)_1\|| = 0$ for every $\theta \in \mathbb{R}$, alongside nonzero spectral drift $(1 + \varepsilon)|\sin \theta|$ and Frobenius drift $(1 + \varepsilon)\sqrt{2}|\sin \theta|$ relative to $\theta = 0$.

### 2. Formalization Notes on Minor Standing Conventions

The remaining minor conventions in the compiled TeX require no separate erratum entry beyond faithful hypotheses in the formalization:
- In Theorems 2.1–2.3 and Corollary 2.4, $n \ge 2$ (`1 ≤ p < n` and $0 < \delta_p$) ensures that $\delta_p = \lambda_p - \lambda_{p+1}$ and the top-$p$ subspace separation are well defined.
- In Theorem 4.1, Eq. (4)–(5), and Theorem 4.5, $1 \le k < p < n$ ensures both positive and negative index blocks are nonempty, and the singular-value gap $2\|E\| < \sigma_p - \sigma_{p+1}$ is required alongside $4\|E\| \le \min\{\delta_k, \delta_{n-(p-k)}\}$ (as explicitly demonstrated by the paper's $2 \times 2$ counterexample formalized as `counterexample_eigengap_without_singVal_gap` in [`SymmetricSplit.lean`](Papers/arxiv_2510_25670/SymmetricSplit.lean)).
- In Lemma 4.6 (line 986), a missing right parenthesis in `20 + 4\pi/\log(10) \|E\|` is parsed cleanly as $(20 + 4\pi / \log 10) \|E\|$ as in lines 992–993 and 1152–1153.
