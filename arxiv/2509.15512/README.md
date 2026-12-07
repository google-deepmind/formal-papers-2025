# Formalization of `arXiv:2509.15512` — *Spotlight inversion by orthogonal projections*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source file: `ProjectionPaperRevision.tex` (`arXiv:2509.15512v2`;
D. Calvetti, N. Hyvönen, V. Kolehmainen, and E. Somersalo, *Spotlight inversion by orthogonal
projections*).

Three statement discrepancies identified during formalization are recorded below, each with its
exact compiled source location in `arXiv:2509.15512`, mathematical explanation, compiling Lean
counterexample satisfying the paper's standing assumptions, and amended theorem(s).

---

### Note 1 — Rescaling factor $\alpha^{-n_2}$ on the normalized marginal posterior (Section 3.2, line 446)

1. **Source location**: `ProjectionPaperRevision.tex`
   (`arXiv:2509.15512`), Section 3.2, Theorem 3.2 (lines 439–448, display on line 446).
2. **Note**:
   Theorem 3.2 writes
   \[
     \lim_{\alpha \to 0} \alpha^{-n_2} \pi^\alpha_{X_1 \mid B'}(x_1 \mid b')
     = C\,\pi_{X_1}(x_1)\,\pi_{B' \mid X_1}(b' \mid x_1)
   \]
   for the normalized marginal posterior density (also writing $B', b'$ in place of $B, b$).
   However, the proof on lines 452–495 establishes $\lim_{\alpha \to 0} \alpha^{-n_2} I_\alpha = C$,
   where $\alpha^{-n_2}$ rescales the *unnormalized* joint marginal
   $\int \pi_{X_1}(x_1)\,\pi^\alpha_{X_2}(x_2)\,\pi_{B \mid X_1, X_2}(b \mid x_1, x_2)\,dx_2$.
   In the normalized conditional probability density $\pi^\alpha_{X_1 \mid B}(x_1 \mid b)$, the
   factor $\alpha^{n_2}$ cancels between numerator and denominator; multiplying the normalized
   posterior by $\alpha^{-n_2}$ diverges to $+\infty$ as $\alpha \to 0^+$ whenever the limiting
   posterior density is positive.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2509_15512.erratum_normalized_posterior_rescaled_tendsto_atTop` in
   `Papers/arxiv-2509.15512/UninformativeLimitWitnesses.lean` (for $A_1 = [1; 0]$, $A_2 = [0; 1]$
   with $\mathrm{rank}(A_2) = 1 < 2$, standard Gaussian prior $\pi_1 = \mathcal{N}(0, 1)$, and
   $b = 0$, $x_1 = 0$, proves $\alpha^{-1} \pi^\alpha_{X_1 \mid B}(0 \mid 0) \to +\infty$ as
   $\alpha \to 0^+$).
4. **Amended theorems**:
   - Unnormalized joint marginal with $\alpha^{-n_2}$ (and $\alpha^{-r}$ for arbitrary rank $r$,
     as well as general SPD covariance $G$) in `Papers/arxiv-2509.15512/UninformativeLimitTheorems.lean`:
     `Papers.arxiv_2509_15512.tendsto_unnormalized_marginal_of_mulVec_injective`,
     `Papers.arxiv_2509_15512.tendsto_unnormalized_marginal_rank`,
     `Papers.arxiv_2509_15512.tendsto_unnormalized_marginal_spd_of_mulVec_injective`.
   - Normalized marginal posterior converging directly without $\alpha^{-n_2}$ to the normalized
     projected posterior density in `Papers/arxiv-2509.15512/UninformativeLimitTheorems.lean`:
     `Papers.arxiv_2509_15512.tendsto_normalized_posterior_of_integrable_projected`,
     `Papers.arxiv_2509_15512.tendsto_normalized_posterior`,
     `Papers.arxiv_2509_15512.tendsto_normalized_posterior_spd`.

---

### Note 2 — Left vs. right singular-vector projector in the rank-deficient remark (Section 3.2, line 504)

1. **Source location**: `ProjectionPaperRevision.tex`
   (`arXiv:2509.15512`), Section 3.2, lines 498–505 (line 500 writes $U_r D_r V_r$ instead of
   $U_r D_r V_r^\top$, and line 504 writes $A_2 x_2 = A_2 x_2'$ with $x_2' = U_r U_r^\top x_2$).
2. **Note**:
   The columns of $U_r$ lie in $\mathbb{R}^m$ (codomain of $A_2$), whereas $x_2 \in \mathbb{R}^{n_2}$
   (domain of $A_2$). Even when $m = n_2$ so the product $U_r U_r^\top x_2$ is dimensionally
   defined, projecting $x_2$ onto the column space $\mathcal{R}(A_2)$ via $U_r U_r^\top$ fails to
   preserve $A_2 x_2$ on non-normal matrices. The valid domain-side reduction projects $x_2$ onto
   the row space $\mathcal{R}(A_2^\top)$ via the right singular vectors $x_2' = V_r V_r^\top x_2$.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2509_15512.erratum_rank_deficient_left_vs_right_projector` in
   `Papers/arxiv-2509.15512/UninformativeLimitWitnesses.lean` (for the rank-$1$ matrix
   $A_2 = \begin{pmatrix}0 & 1\\ 0 & 0\end{pmatrix}$ and $x_2 = (0, 1)^\top$, proves
   $P_U = \mathrm{clutterProj}(A_2) = \mathrm{diag}(1,0)$,
   $P_V = \mathrm{clutterProj}(A_2^\top) = \mathrm{diag}(0,1)$,
   $A_2 (P_U x_2) \neq A_2 x_2$, and $A_2 (P_V x_2) = A_2 x_2$).
4. **Amended theorems**:
   `Papers.arxiv_2509_15512.toEuclideanLin_starProjection_range_transpose_eq` and
   `Papers.arxiv_2509_15512.tendsto_nuisanceMarginalIntegral_rank` in
   `Papers/arxiv-2509.15512/UninformativeLimitSVD.lean`, and
   `Papers.arxiv_2509_15512.tendsto_unnormalized_marginal_rank` in
   `Papers/arxiv-2509.15512/UninformativeLimitTheorems.lean`.

---

### Note 3 — Missing matrix square root in clutter-plus-noise expected power (Section 3.4, line 621)

1. **Source location**: `ProjectionPaperRevision.tex`
   (`arXiv:2509.15512`), Section 3.4, line 621.
2. **Note**:
   Line 621 prints $\mathbb{E}(\|\widetilde{\varepsilon}\|^2) = \|A_2 D_2\|_F^2 + m \sigma^2$,
   omitting the matrix square root on the covariance matrix $D_2$ (lines 627 and 680 use
   $\|A_2 D_2^{1/2}\|_F^2$). For $X_2 \sim \mathcal{N}(0, D_2)$ independent of
   $E \sim \mathcal{N}(0, \sigma^2 I_m)$,
   $\mathbb{E}(\|A_2 X_2 + E\|^2) = \mathrm{Tr}(A_2 D_2 A_2^\top) + m\sigma^2 = \|A_2 D_2^{1/2}\|_F^2 + m\sigma^2$.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2509_15512.clutter_noise_power_erratum_fin_two_witness` in
   `Papers/arxiv-2509.15512/SignalToNoiseRatio.lean` (for $A_2 = I_2$, $D_2 = 4 I_2$, $\sigma = 1$,
   proves $\|A_2 D_2\|_F^2 = 32 \neq 8 = \|A_2 D_2^{1/2}\|_F^2$ and
   $\mathbb{E}(\|A_2 X_2 + E\|^2) = 10 \neq 34 = \|A_2 D_2\|_F^2 + 2\sigma^2$).
4. **Amended theorems**:
   `Papers.arxiv_2509_15512.integral_norm_sq_clutter_add_noise` and
   `Papers.arxiv_2509_15512.fullSNR_eq` in `Papers/arxiv-2509.15512/SignalToNoiseRatio.lean`.

---

### Minor Typographical Notes (Non-Blocking)

- **Section 3.3, line 587 (`arXiv:2509.15512`)**: Writes $\lim_{r \to n_2} R_r = 0$ for discrete
  integer $0 \le r < m$; formalized as exact vanishing $R_r = 0$ for $\mathrm{rank}(A_2) \le r < m$
  (`Papers.arxiv_2509_15512.clutterNoiseRatio_eq_zero_of_rank_le` in
  `Papers/arxiv-2509.15512/ClutterNoiseRatio.lean`).
- **Section 3.4, line 607 (`arXiv:2509.15512`)**: Prose reads "does not affect the mapping $A_2$,
  i.e., $A_1' = P^\perp A_1 = A_1$" ($A_2$ is a typo for $A_1$).
- **Section 3.4, line 661 (`arXiv:2509.15512`)**: Sums $j = 1, \ldots, k$ instead of
  $1, \ldots, n_1$.
- **Section 3.3, lines 518–544 (`arXiv:2509.15512`)**: Exact projector equality
  `partialClutterProj u r = clutterProj A₂` holds at `r = A₂.rank`, whereas nuisance annihilation
  `partialSpotlightProj u r * A₂ = 0` holds for all `A₂.rank ≤ r`
  (`Papers/arxiv-2509.15512/PartialProjection.lean`).
- **Section 3.4, line 637 (`arXiv:2509.15512`)**: Defining $\cos\theta = \sqrt{1 - \delta^2}$
  requires $0 \le \delta \le 1$; `sq_mul_norm_sq_le_norm_starProjection_orthogonal_sq`,
  `sq_mul_frobenius_norm_sq_le_spotlightProj_mul`, and `spotlightSNR_ge_mul_fullSNR` make
  $\delta \le 1$ explicit (witnessed as necessary under totalized `Real.sqrt` by
  `spotlightSNR_delta_le_one_sharpness_witness`).
- **Section 4.1, lines 741, 746, 751 (`arXiv:2509.15512`)**: Line 746 writes the Galerkin RHS as
  $[0; \beta]$ after line 741 gives the Gram-matrix inner product
  $\sum_{\ell=1}^{L-1} \langle \overline{\psi}_{n_v+\ell}, \overline{\psi}_k\rangle \beta_\ell$
  (matching $[0; \beta]$ when $\{\mathcal{E}_\ell\}$ is orthonormal; both the general Gram form and
  the orthonormal form are proved in `Papers/arxiv-2509.15512/EitForwardModel.lean`); line 751 also
  writes $K^{21}_{\ell j}$ for $A^{21}_{\ell j}$.
- **Section 4.2, lines 802–892 (`arXiv:2509.15512`)**: For orthogonal clutter
  (`range A₁ ⟂ range A₂`), exact equality `projectedRoiMap u r A₁ σ ζ b = fullModelRoiMap A₁ A₂ σ ζ b`
  holds at `r = A₂.rank` (or when `range A₁ ⟂ span {u j | j < r}`), whereas over-truncating
  (`A₂.rank < r`) can project out $A_1$ (`localTomography_overtruncation_sharpness_witness` in
  `Papers/arxiv-2509.15512/LocalTomographyWitnesses.lean`).

## Source & Attribution

- **Title**: *Spotlight Inversion by Orthogonal Projections*
- **Author(s)**: D. Calvetti, N. Hyvönen, V. Kolehmainen, E. Somersalo
- **Copyright**: Copyright © 2026 D. Calvetti, N. Hyvönen, V. Kolehmainen, E. Somersalo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.15512v2 (`arXiv:2509.15512v2`); DOI: https://doi.org/10.1137/25m1807150; SIAM Journal on Matrix Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

- **Authors**: D. Calvetti, N. Hyvönen, V. Kolehmainen, and E. Somersalo
- **Source**: `ProjectionPaperRevision.tex` (`arXiv:2509.15512v2`)
- **Umbrella module**: `Papers.arxiv_2509_15512` (`Papers/arxiv-2509.15512.lean`)
- **Namespace**: `Papers.arxiv_2509_15512`
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`, zero custom axioms.

## Module Overview & Source Correspondence

| Module | Paper Section(s) | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv-2509.15512/ForwardSpotlight.lean` | Sections 1, 3.2 (lines 132–190, 408–414) | Clutter/spotlight orthogonal projectors $P, P^\perp$; $\mathcal{R}(A_2)^\perp = \mathcal{N}(A_2^*)$; projected forward model $b' = A_1' x_1 + \varepsilon'$; Pythagorean residual splitting |
| `Papers/arxiv-2509.15512/SpotlightRecovery.lean` | Section 2 (lines 191–286) | Column-block injectivity; direct-sum splitting $\mathbb{R}^m = \mathcal{R}(A_1) \oplus \mathcal{R}(A_2)$; Theorem 2.1 exact spotlight least-squares recovery; witnesses |
| `Papers/arxiv-2509.15512/BayesianLinearModel.lean` | Section 3.1 (lines 287–341, 375–401) | Whitened Bayesian linear model; Woodbury precision & log-posterior completion of squares; ROI marginalized posterior mean $\mu_1$ and covariance $D_1$ |
| `Papers/arxiv-2509.15512/GaussianConditioning.lean` | Section 3.1 (lines 299–373) | Joint Gaussian covariances and laws; regular conditional distributions (`condDistrib`) for full state and marginalized ROI; pushforward equivalence |
| `Papers/arxiv-2509.15512/GaussianMarginalization.lean` | Section 3.1 (lines 312–403) | Schur-complement density factorization; Bayes' rule; Theorem 3.1 equivalence of conditioning and posterior marginalization; canonical realization & witnesses |
| `Papers/arxiv-2509.15512/UninformativeLimit.lean` | Section 3.2 (lines 404–495) | Likelihood factorization of the whitened Gaussian model; nuisance precision $H_\alpha = A_2^\top A_2 + \alpha^2 I$ and resolvent identity; Gaussian integral $I_\alpha$ and full-rank limit |
| `Papers/arxiv-2509.15512/UninformativeLimitSVD.lean` | Section 3.2 (lines 498–512) | Right-singular projection $A_2 (V_r V_r^\top x_2) = A_2 x_2$; SVD determinant and quadratic residual expansion; rank-deficient nuisance integral asymptotics |
| `Papers/arxiv-2509.15512/UninformativeLimitTheorems.lean` | Section 3.2 (lines 435–512) | Theorem 3.2 unnormalized full-rank, arbitrary-rank, and general-SPD-whitened limits; normalized Bayesian posterior convergence via dominated convergence |
| `Papers/arxiv-2509.15512/UninformativeLimitWitnesses.lean` | Section 3.2 (lines 446, 504) | Positive uninformative-limit witness and compiling counterexamples for Formalization notes 1 and 2 |
| `Papers/arxiv-2509.15512/PartialProjection.lean` | Section 3.3 (lines 514–568) | Rank-$r$ SVD partial projectors $P_r, P_r^\perp$; complete SVD orthonormal basis; residual expansion $P_r^\perp A_2 = \sum_{j>r} \lambda_j u_j v_j^\top$; Frobenius norm identity |
| `Papers/arxiv-2509.15512/ClutterNoiseRatio.lean` | Section 3.3 (lines 544–603) | Gaussian expected clutter and noise powers; clutter-to-noise ratio curve $R_r$, cSNR upper bound $R_0$, truncation criterion $R_r < 1$, minimizer existence, and witnesses |
| `Papers/arxiv-2509.15512/SubspaceAngle.lean` | Section 3.4 (lines 605–673) | Subspace cosine angle $\cos\theta$ and bridge to `Submodule.cosThetaMap` / principal cosines; orthogonal projection lower bound $\|P^\perp u\|^2 \ge \delta^2 \|u\|^2$; Frobenius signal bound |
| `Papers/arxiv-2509.15512/SignalToNoiseRatio.lean` | Section 3.4 (lines 607–683) | Full and spotlight SNR formulas; Theorem 3.3 SNR comparison inequality; ideal orthogonal improvement; witnesses, Note 3 counterexample, and $\delta \le 1$ sharpness witness |
| `Papers/arxiv-2509.15512/EitWeakForm.lean` | Section 4.1 (lines 690–726) | Grounded electrode subspace $\mathbb{R}^L_0$; abstract CEM bilinear form; infinite-dimensional Sobolev CEM formulation on $W^{1,2}(\Omega) \times \mathbb{R}^L_0$ with Rellich–Kondrachov/Peetre coercivity, Lax–Milgram uniqueness, and 2D unit-ball witness |
| `Papers/arxiv-2509.15512/EitForwardModel.lean` | Section 4.1 (lines 726–800) | FEM Galerkin SPD stiffness matrix and product-basis block form; collar-domain partition and exact spotlight recovery (including Sobolev FEM instantiation); 2-node and unit-ball Galerkin witnesses |
| `Papers/arxiv-2509.15512/LocalTomography.lean` | Section 4.2 (lines 802–892) | Isotropic Gaussian MAP estimator; full, marginalized, naive, and projected ROI MAP estimators; exact identity of full and marginalized ROI MAP estimates; orthogonal exactness; relative reconstruction error |
| `Papers/arxiv-2509.15512/LocalTomographyWitnesses.lean` | Section 4.2 (lines 840–892) | Concrete orthogonal, non-orthogonal, and over-truncation sharpness witnesses for local tomography |
