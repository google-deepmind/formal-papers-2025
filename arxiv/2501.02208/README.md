# Robust Multi-Dimensional Scaling via Accelerated Alternating Projections (`arXiv:2501.02208v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of all mathematical definitions,
algorithms, perturbation lemmas, convergence theorems, Procrustes point-recovery guarantees, and
implementation reductions in Tong Deng and Tianming Wang, *"Robust Multi-Dimensional Scaling via
Accelerated Alternating Projections"* (`arXiv:2501.02208v1`). Every declaration is proved in
`namespace Papers.arxiv_2501_02208` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms or external megatheorems.

## Formalization Notes

The notes below record two mathematical discrepancies encountered in the compiled LaTeX source
`main.tex` of Tong Deng and Tianming Wang, *"Robust
Multi-Dimensional Scaling via Accelerated Alternating Projections"* (`arXiv:2501.02208v1`).
Neither item affects the hypotheses, sparsity constant $1/1624$, or conclusions of Theorem 1 or
Proposition 1, both of which hold verbatim as stated in `arXiv:2501.02208v1`.

---

### 1. Eigenvalue Denominator in Lemma 8 (`main.tex:280–285`, `arXiv:2501.02208v1`)

- **Compiled source statement (`main.tex:280–285`)**: For a rank-$r$ positive semidefinite matrix
  $L = U \Lambda U^T$ and tangent-space projection $\mathcal{P}_T$ at $L$, the inequality is
  printed as
  $$\|(\mathcal{I} - \mathcal{P}_T)(L^\star)\|_2 \le \frac{\|L - L^\star\|_2^2}{\lambda_1^\star}.$$
- **Literature comparison and amended bound**: Lemma 8 cites Lemma 6 of H. Cai, J.-F. Cai, and
  K. Wei, *"Accelerated alternating projections for robust principal component analysis"*, *Journal
  of Machine Learning Research* 20(20), 1–33, 2019 (originally Lemma 4.1 of K. Wei, J.-F. Cai,
  T. F. Chan, and S. Leung, *SIAM Journal on Matrix Analysis and Applications* 37(3), 2016), where
  the singular values of $L^\star$ are ordered $\sigma_1(L^\star) \ge \dots \ge \sigma_r(L^\star) > 0$
  and the denominator is the smallest positive singular value $\sigma_r(L^\star) = \lambda_r^\star$:
  $$\|(\mathcal{I} - \mathcal{P}_T)(L^\star)\|_2 \le \frac{\|L - L^\star\|_2^2}{\lambda_r^\star}.$$
  This amended bound is formalized as
  `Papers.arxiv_2501_02208.spectralNorm_sub_lowRankTangentProj_le` in
  `Papers/arxiv-2501.02208/SpectralLemmas.lean`.
- **Counterexamples to the printed $\lambda_1^\star$ denominator**: When the condition number
  $\kappa = \lambda_1^\star / \lambda_r^\star$ exceeds $1$, the printed bound with $\lambda_1^\star$
  does not hold in general, even inside the local basin $\|L - L^\star\|_2 < \frac{1}{2}\lambda_r^\star$
  and under centering $L^\star \mathbf{1} = 0$ and $\mu = 1$ incoherence:
  - `Papers.arxiv_2501_02208.lem_T_diff_printed_counterexample` (`SpectralLemmas.lean`) constructs
    $3 \times 3$ rank-$2$ positive semidefinite matrices with $\lambda^\star = \lambda = (100, 1)$,
    $\|L - L^\star\|_2 \le \frac{5}{13} < \frac{1}{2}\lambda_2^\star$, and
    $$\|(\mathcal{I} - \mathcal{P}_T)(L^\star)\|_2 \ge \frac{25}{169} > \frac{25}{16900} \ge
      \frac{\|L - L^\star\|_2^2}{\lambda_1^\star}.$$
  - `Papers.arxiv_2501_02208.lem_T_diff_centered_counterexample` (`SpectralLemmas.lean`) embeds
    this rank-$2$ construction into $\mathbb{R}^{4 \times 4}$ via a centered rational orthonormal
    frame so that $L^\star = X_c X_c^T$, $L^\star \mathbf{1} = 0$, $L \mathbf{1} = 0$, and $U^\star$
    is $1$-incoherent while the strict reversal above persists.
- **Impact on downstream results**: In Section 4.3 (`main.tex:461–465`), replacing $\lambda_1^\star$
  by $\lambda_r^\star$ multiplies the quadratic tangent-curvature term by $\kappa$. Because
  Theorem 1 already assumes $\alpha \le \frac{1}{1624} \frac{\gamma}{\mu r \kappa^2}$ with
  $\kappa \ge 1$, the resulting coefficient satisfies $64 \alpha \mu r \kappa \le \frac{64}{1624}\gamma < \frac{1}{3}\gamma$,
  so the inductive step $\|E^k\|_2 \le 4(\alpha n)\|D^\star\|_\infty \gamma^k$ holds without any
  change to Theorem 1 or Proposition 1.

---

### 2. Intermediate Spectral Step $\|L^k - L^\star\|_2 \le \|E^{k-1}\|_2$ in Section 4.3 (`main.tex:462, 500`, `arXiv:2501.02208v1`)

- **Compiled source step (`main.tex:462` and `main.tex:500`)**: For $L^k = \mathcal{H}_r^+(L^\star - E^{k-1})$
  with symmetric perturbation $E^{k-1}$, two intermediate display inequalities in Section 4.3
  bound $\|L^k - L^\star\|_2$ by $\|E^{k-1}\|_2$.
- **Counterexamples and repaired intermediate bound**: Because $\mathcal{H}_r^+$ projects onto the
  nonconvex set of positive semidefinite matrices of rank at most $r$, it is $2$-quasi-optimal in
  the spectral norm rather than $1$-nonexpansive around $L^\star$:
  - `Papers.arxiv_2501_02208.psdRankTrunc_sub_gt_perturbation_counterexample`
    (`Convergence.lean`) and its centered $4 \times 4$ counterpart
    `Papers.arxiv_2501_02208.psdRankTrunc_sub_gt_perturbation_centered_counterexample`
    (`PointRecovery.lean`, satisfying $L^\star \mathbf{1} = 0$, $E \mathbf{1} = 0$, and $1$-incoherence)
    exhibit rank-$1$ matrices with $\lambda_1^\star = 25$ and $\|E\|_2 \le 12 < \frac{1}{2}\lambda_1^\star$
    such that $\|\mathcal{H}_1^+(L^\star - E) - L^\star\|_2 \ge 15 > \|E\|_2$.
  - By Weyl's inequality, `Papers.arxiv_2501_02208.spectralNorm_psdRankTrunc_sub_le_two_mul`
    (`Convergence.lean`) proves $\|\mathcal{H}_r^+(L^\star + E) - L^\star\|_2 \le 2\|E\|_2$ whenever
    $\|E\|_2 \le \frac{1}{2}\lambda_r^\star$.
- **Impact on downstream results**: Pairing $\|L^k - L^\star\|_2 \le 2\|E^{k-1}\|_2$ with the
  subspace identity $(I - U^k (U^k)^T) U^\star = -(I - U^k (U^k)^T)\Delta^k (G^k)^T$ yields
  $\|(I - U^k (U^k)^T) U^\star\|_{2,\infty} \le \frac{21}{19}\sqrt{\mu r / n}$ under the inductive
  bounds $\|\Delta^k\|_{2,\infty} \le \sqrt{\mu r / n}$ and $\|E^{k-1}\|_2 \le \frac{1}{20}\lambda_r^\star$,
  recovering $B_1 \le \frac{42}{19}\sqrt{\mu r / n}\|E^{k-1}\|_2 \le 3\sqrt{\mu r / n}\|E^{k-1}\|_2$
  (`b1_row_bound` in `Convergence.lean`). Consequently, all subsequent estimates in Sections 4.3
  and 4.4, as well as Theorem 1 and Proposition 1, hold unchanged.

## Source & Attribution

- **Title**: *Robust Multi-Dimensional Scaling via Accelerated Alternating Projections*
- **Author(s)**: Tong Deng, Tianming Wang
- **Copyright**: Copyright © 2025 Tong Deng, Tianming Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.02208 (`arXiv:2501.02208v1`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

Given $n$ points $\{x_i\}_{i=1}^n \subseteq \mathbb{R}^r$ stacked as $X \in \mathbb{R}^{n \times r}$
with centered configuration $X_c = J X$, clean squared Euclidean distance matrix
$D^\star = \mathcal{A}(X_c X_c^T)$, and corrupted observation $D = D^\star + S^\star$ where
$S^\star \in \mathbb{S}^{n \times n}$ is an $\alpha$-sparse outlier matrix and
$L^\star = X_c X_c^T = U^\star \Lambda^\star (U^\star)^T$ is $\mu$-incoherent with condition number
$\kappa = \lambda_1^\star / \lambda_r^\star$, Algorithm 1 (RMDS-AAP) alternates hard thresholding
$S^k = \mathcal{T}_{\xi^0 \gamma^k}(D - \mathcal{A}(L^k))$ with tangent-space-projected
rank-$r$ positive semidefinite spectral truncation
$L^{k+1} = \mathcal{H}_r^+(\mathcal{P}_{T^k}(\mathcal{B}(D - S^k)))$.

- **Main Convergence Theorem (Theorem 1)**: Formalized in Gram/EDM form as
  `rmds_aap_linear_convergence` and in point-cloud form as `rmds_aap_linear_convergence_points`
  (`Convergence.lean`). Under $\|D^\star\|_\infty \le \xi^0 \le 3\|D^\star\|_\infty$,
  $\gamma \in [\frac{1}{3}, 1)$, and $\alpha \le \frac{1}{1624} \frac{\gamma}{\mu r \kappa^2}$, for
  all $k \ge 0$:
  $$\mathrm{supp}(S^k) \subseteq \mathrm{supp}(S^\star), \qquad
    \|S^k - S^\star\|_\infty \le 4\|D^\star\|_\infty \gamma^k, \qquad
    \|L^{k+1} - L^\star\|_\infty \le \frac{\|D^\star\|_\infty}{4}\gamma^{k+1}.$$
- **Uniform Point-Cloud Recovery (Proposition 1 and Remark 2)**: Formalized as
  `rmds_aap_point_recovery` and `rmds_aap_point_recovery_centered` (`PointRecovery.lean`), together
  with `procrustes_alignment_optimal` (`Implementation.lean`). Reconstructed points
  $X^{k+1} = U^{k+1}(\Lambda^{k+1})^{1/2}$ satisfy
  $$\|X^{k+1} - X^\star R^{k+1}\|_{2,\infty} =
    \|X^{k+1} - X_c (Q^\star)^T R^{k+1}\|_{2,\infty} \le
    \sqrt{\frac{\mu r \kappa \lambda_1^\star}{n}}\,\gamma^{k+1},$$
  where $(Q^\star)^T R^{k+1} \in \mathcal{O}(r)$ minimizes the Frobenius alignment error
  $\|X^{k+1} - X_c G\|_{\mathrm{F}}$ over $\mathcal{O}(r)$.
- **Numerical Figures & Statement Notes**: Section 3 (Figures 1 and 2)
  consists solely of empirical simulation plots. In Lemma 7 part 1, $\|J\|_2 = 1$
  requires $n \ge 2$ (`spectralNorm_centeringMatrix_eq_one`, since $J_1 = 0$ at $n = 1$), which
  follows automatically from the standing assumptions $r \ge 1$ and $L^\star \mathbf{1} = 0$
  (`params_pos_of_assumptions`). Two mathematical statement/proof discrepancies in Lemma 8
  and Section 4.3 (neither affecting Theorem 1 or Proposition 1) are documented with concrete
  counterexamples in `## Formalization Notes`.

## Source-to-Lean Correspondence

| Source Item (`main.tex`) | Module | Primary Lean Declarations |
|:--- |:--- |:--- |
| Section 1.1: Notations, $\mathcal{A}$, $\mathcal{B}$, EDM, $X_c = X^\star Q^\star$, Assumptions 1–2 | `Defs.lean`, `Implementation.lean`, `Convergence.lean` | `entryInfNorm`, `matSupport`, `IsIncoherent`, `IsAlphaSparse`, `centeringMatrix`, `opA`, `opB`, `edmFromPoints`, `centeredMatrix`, `edmFromPoints_eq_opA_centered`, `exists_orthogonal_centeredMatrix_eq`, `exists_eigenDecomp_of_rank_eq`, `entryInfNorm_Lstar_le_of_isIncoherent` |
| Section 2: Algorithm 1, $\mathcal{T}_\xi$, $\mathcal{H}_r^+$, $\mathcal{P}_{T^k}$ | `Defs.lean` | `hardThresh`, `psdRankTrunc`, `rmdsSeq`, `rmdsS`, `rmdsL`, `lowRankTangentProj_eq_proj_formula` |
| Theorem 1 | `Convergence.lean` | `rmds_aap_linear_convergence`, `rmds_aap_linear_convergence_points` |
| Proposition 1 | `PointRecovery.lean` | `rmds_aap_point_recovery`, `rmds_aap_point_recovery_raw`, `exists_rmds_point_estimate_and_svd` |
| Remark 2 (Orthogonal Procrustes alignment) | `Implementation.lean`, `PointRecovery.lean` | `procrustes_alignment_optimal`, `rmds_aap_point_recovery_centered` |
| Lemma 1 (Ding & Chen 2020, Lem. 19) | `SubspacePerturbation.lean` | `entryInfNorm_sub_le_of_psdRankTrunc` |
| Lemma 2 (Ding & Chen 2020, Lem. 1) | `SubspacePerturbation.lean` | `spectralNorm_diagonal_rotation_comm_le`, `spectralNorm_diagonal_mul_sub_mul_diagonal_of_svd` |
| Lemma 3 (Ma et al. 2019, Lem. 47) | `RotationPerturbation.lean` | `spectralNorm_rotation_sub_le`, `spectralNorm_rotation_sub_le_fourteen`, `spectralNorm_polar_sub_le` |
| Lemma 4 (Netrapalli et al. 2014, Lem. 4) | `Defs.lean` | `spectralNorm_le_of_isAlphaSparse` |
| Lemma 5 (and Appendix B.1) | `Defs.lean` | `entryInfNorm_opA_le`, `opB_opA_eq_self` |
| Lemma 6 (and Appendix B.2) | `Defs.lean` | `matSupport_hardThresh_subset`, `entryInfNorm_hardThresh_sub_le` |
| Lemma 7 (and Appendix B.3) | `SpectralLemmas.lean` | `spectralNorm_centeringMatrix_eq_one`, `centeringMatrix_mul_of_eq_mul_diagonal`, `maxRowEuclideanNorm_centeringMatrix_mul_le` |
| Lemma 8 (Cai et al. 2019, Lem. 6) | `SpectralLemmas.lean` | `spectralNorm_sub_lowRankTangentProj_le`, `lem_T_diff_printed_counterexample`, `lem_T_diff_centered_counterexample` |
| Lemma 9 (Cai et al. 2019, Lem. 8) | `SpectralLemmas.lean` | `spectralNorm_lowRankTangentProj_le`, `spectralNorm_lowRankTangentProj_le_sqrt_three_div_two` |
| Section 4.2: Initialization Phase | `Convergence.lean` | `rmds_init_bounds` |
| Section 4.3: Iteration Phase | `Convergence.lean` | `rmdsE`, `rmds_iteration_invariant`, `spectralNorm_psdRankTrunc_sub_le_two_mul`, `psdRankTrunc_sub_gt_perturbation_counterexample` |
| Section 4.4: Proof of Proposition 1 (Schmitt 1992, Lem. 2.1) | `SpectralLemmas.lean`, `RotationPerturbation.lean`, `PointRecovery.lean` | `spectralNorm_sqrt_sub_conj_le`, `spectralNorm_sqrt_diagonal_sub_le_of_psdRankTrunc`, `spectralNorm_rotation_sqrt_comm_le`, `rmds_aap_point_recovery`, `rmds_aap_intended_domain_witness` |
| Appendix A: Fast Computation of $L^{k+1}$ | `Implementation.lean` | `opB_apply_rowColAvg`, `lowRankTangentProj_eq_fromCols_fromBlocks`, `exists_orth_compl_qr_tangent_block`, `psdRankTrunc_lowRankTangentProj_eq_block` |
