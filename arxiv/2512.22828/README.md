# Beyond Beam Sweeping: One-Shot Satellite Acquisition (`arXiv:2512.22828v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Juha Park, Ian P. Roberts, and Wonjae Shin, *"Beyond Beam Sweeping: One-Shot Satellite Acquisition with Doppler-Aware Rainbow Beamforming"* (`arXiv:2512.22828v1`), exported via `Papers/arxiv_2512_22828.lean` inside `namespace Papers.arxiv_2512_22828`.

## Formalization Notes

The notes below record minor mathematical statement discrepancies encountered while formalizing `arXiv:2512.22828v1` (*"Beyond Beam Sweeping: One-Shot Satellite Acquisition with Doppler-Aware Rainbow Beamforming"*, Juha Park, Ian P. Roberts, and Wonjae Shin) under standard Lean axioms, together with the amended formulations and machine-checked witnesses proved in `namespace Papers.arxiv_2512_22828`.

---

### 1. Interior Satellite Angle Sign in Subsection II-A (`\psi - \theta` vs. `\theta - \psi`)

- **Source location (`arXiv:2512.22828v1`)**: Subsection II-A, `arXiv.tex` lines 137–145, Eq. (4), Eq. (5), and the interior angle label at vertex $\mathrm{S}$ in Figure 2 (`Fig_arXiv/Doppler_Geometry.png`).
- **Source statement**: Eq. (4) writes
  $$f_{\mathsf{D}}(\theta) = \frac{f_{\mathsf{p}} v_{\mathsf{sat}}}{c}\cos\!\left(\frac{\pi}{2} + (\psi - \theta)\right) = -\frac{f_{\mathsf{p}} v_{\mathsf{sat}}}{c}\sin(\psi - \theta),$$
  and Eq. (5) applies the law of sines to triangle $\mathrm{SUO}$ as
  $$\frac{\sin(\psi - \theta)}{r_{\mathsf{E}}} = \frac{\sin\psi}{d},$$
  before combining Eqs. (4)–(6) to obtain Eq. (7), $f_{\mathsf{D}}(\theta) = -\alpha \sin\theta$.
- **Note**: In the planar satellite-user-Earth triangle $\mathrm{SUO}$ with Earth center $O = (0, 0)$, user terminal $U = (0, r_{\mathsf{E}})$ ($r_{\mathsf{E}} > 0$), orbital altitude $a_{\mathsf{sat}} > 0$, earth-central angle $\psi$, and off-boresight angle $\theta$ measured from the zenith ray at $U$, the exterior angle at $U$ is $\pi - \theta$, so the interior angle at vertex $S$ opposite side $\overline{OU}$ of length $r_{\mathsf{E}}$ is $\theta - \psi$ rather than $\psi - \theta$. For any positive off-boresight angle $0 < \theta < \pi / 2$, since $r_{\mathsf{E}} + a_{\mathsf{sat}} > r_{\mathsf{E}} > d\sin\psi / \sin\theta$ implies $\theta > \psi > 0$, one has $\sin(\psi - \theta) / r_{\mathsf{E}} = -\sin\psi / d < 0 < \sin\psi / d$. Moreover, if Eqs. (4) and (5) had the same sign on $\sin(\psi - \theta)$, substituting Eq. (5) into Eq. (4) would agree with $f_{\mathsf{D}}(\theta) = -\alpha \sin\theta$, whereas evaluating Eq. (4) directly on the true Euclidean geometry gives $+\alpha\sin\theta$ instead of $-\alpha\sin\theta$.
- **Formalization & machine-checked witnesses**:
  - `SatelliteGeometry` (`Papers/arxiv_2512_22828/Defs.lean`) models $O, U, S \in \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;2)$ directly from $(r_{\mathsf{E}}, a_{\mathsf{sat}}, \psi)$ with slant range $d = \mathrm{dist}\;S\;U$.
  - `sin_sub_div_radius`, `doppler_cosine_projection`, and `doppler_from_geometry` (`Papers/arxiv_2512_22828/SystemModel.lean`) prove the repaired law of sines $\sin(\theta - \psi) / r_{\mathsf{E}} = \sin\psi / d$ and velocity projection $(f_{\mathsf{p}} v_{\mathsf{sat}} / c)\cos(\pi / 2 + (\theta - \psi)) = -\alpha\sin\theta = f_{\mathsf{D}}(\theta)$, recovering Eq. (7) without downstream changes.
  - `source_sine_law_counterexample` and `source_doppler_projection_counterexample` (`Papers/arxiv_2512_22828/SystemModel.lean`) verify on the concrete $30^\circ$ off-boresight LEO configuration `leoThirtyDegGeometry` ($r_{\mathsf{E}} = 6371\text{ km}$, $a_{\mathsf{sat}} = 500\text{ km}$, $\theta = \pi / 6 \in \mathrm{fov}\;\beta$) and `simLink` that $\sin(\psi - \theta) / r_{\mathsf{E}} \neq \sin\psi / d$ and $(f_{\mathsf{p}} v_{\mathsf{sat}} / c)\cos(\pi / 2 + (\psi - \theta)) \neq f_{\mathsf{D}}(\theta)$.

---

### 2. Conjugate-Transpose vs. Holomorphic Formulation of the Root-MUSIC Polynomial in Eq. (24)

- **Source location (`arXiv:2512.22828v1`)**: Subsection IV-C, `arXiv.tex` lines 281–285, Eq. (24).
- **Source statement**: With $\mathbf{a}(z) = [1, z, z^2, \dots, z^{M-1}]^{\mathsf{T}}$ and noise-subspace eigenvector matrix $\mathbf{E}_{\mathsf{n}}$, Eq. (24) defines the noise-subspace polynomial
  $$g(z) = \mathbf{a}(z)^{\mathsf{H}} \mathbf{E}_{\mathsf{n}} \mathbf{E}_{\mathsf{n}}^{\mathsf{H}} \mathbf{a}(z)$$
  and extracts the $K$ roots of $g(z) = 0$ nearest to the unit circle to estimate the Doppler frequencies under noise.
- **Note**: Because $(\cdot)^{\mathsf{H}}$ takes the conjugate transpose, $\mathbf{a}(z)^{\mathsf{H}} = [1, \bar{z}, \dots, \bar{z}^{M-1}]$, so $g(z) = \|\mathbf{E}_{\mathsf{n}}^{\mathsf{H}} \mathbf{a}(z)\|_2^2 \ge 0$ is a real-valued sesquilinear form in $(z, \bar{z})$ rather than a holomorphic polynomial in $\mathbb{C}[z]$. While $g(z) = 0$ on the unit circle $|z| = 1$ accurately characterizes $\mathbf{E}_{\mathsf{n}}^{\mathsf{H}} \mathbf{a}(z) = \mathbf{0}$ in the exact noiseless regime, for perturbed noise subspaces $g(z) = 0$ requires $M - K$ simultaneous linear equations $\mathbf{E}_{\mathsf{n}}^{\mathsf{H}} \mathbf{a}(z) = \mathbf{0}$ in a single complex variable $z$; in particular, whenever the first standard basis vector $e_0 = [1, 0, \dots, 0]^{\mathsf{T}}$ belongs to $\mathrm{range}(\mathbf{E}_{\mathsf{n}})$, $g(z) \neq 0$ for every $z \in \mathbb{C}$, leaving zero complex roots to select. In standard Root-MUSIC (Rao and Hari, 1989), $\mathbf{a}(z)^{\mathsf{H}}$ is replaced on the unit circle by the Laurent transpose $\mathbf{a}(z^{-1})^{\mathsf{T}}$ and cleared of negative powers via $z^{M-1}$, yielding the holomorphic polynomial $P(z) = z^{M-1} \mathbf{a}(z^{-1})^{\mathsf{T}} \mathbf{E}_{\mathsf{n}} \mathbf{E}_{\mathsf{n}}^{\mathsf{H}} \mathbf{a}(z) \in \mathbb{C}[z]$.
- **Formalization & machine-checked witnesses**:
  - Both formulations are formalized in `Papers/arxiv_2512_22828/RootMusicEstimation.lean`: `paperRootMusicExpr` models $g(z) = \mathbf{a}(z)^{\mathsf{H}} \mathbf{E}_{\mathsf{n}} \mathbf{E}_{\mathsf{n}}^{\mathsf{H}} \mathbf{a}(z)$, and `holomorphicRootMusicPoly` models $P(z) = z^{M-1} \mathbf{a}(z^{-1})^{\mathsf{T}} \mathbf{E}_{\mathsf{n}} \mathbf{E}_{\mathsf{n}}^{\mathsf{H}} \mathbf{a}(z)$ via `Matrix.rootMusicPoly`.
  - `holomorphicRootMusicPoly_eval_unit_circle`, `exists_root_holomorphicRootMusicPoly`, and `rootMusic_exact_recovery` prove that $P(z) = z^{M-1} g(z)$ for all $|z| = 1$, that $P(z)$ always admits at least one complex root whenever $2 \le M$ and $K < M$ ($\mathbf{E}_{\mathsf{n}}^{\mathsf{H}} \mathbf{E}_{\mathsf{n}} = \mathbf{I}_{M-K}$), and that unit-circle roots recover the exact satellite angles in the noiseless regime.
  - `paperRootMusicExpr_ne_zero_of_e0_mem_range`, `paperRootMusicExpr_no_root_witness`, and the end-to-end spatially smoothed covariance witness `spatialSmoothedCov_no_root_witness` ($L = 4$, $M = 3$, $K = 2$, $\mathbf{y} = [0, 0, 1, 1]^{\mathsf{T}}$, $\mathrm{rank}(\mathbf{R}_{\mathbf{y}}) = 2$) prove that `paperRootMusicExpr` can vanish nowhere on $\mathbb{C}$ even when `holomorphicRootMusicPoly` has complex roots.

---

### 3. Parameter-Regime Qualification in Remark 1 (Algorithm Complexity Comparison)

- **Source location (`arXiv:2512.22828v1`)**: Section IV, Remark 1, `arXiv.tex` line 286.
- **Source statement**: Remark 1 lists the algorithm complexities in ascending order as $\mathcal{O}(L \log L)$ (FFT), $\mathcal{O}(L^3)$ (Root-MUSIC), and $\mathcal{O}(N_{\mathsf{grid}}^K (L + K^3))$ (MLE).
- **Formalization note**: Because the three expressions depend on three parameters $(L, K, N_{\mathsf{grid}})$, the comparison between $L^3$ and $N_{\mathsf{grid}}^K (L + K^3)$ depends on the asymptotic regime: if $N_{\mathsf{grid}} \ge 1$ and $K \ge 1$ are held fixed while $L \to \infty$, $N_{\mathsf{grid}}^K (L + K^3) = \mathcal{O}(L)$ grows slower than $L^3$ (`not_rootMusicOps_isBigO_mleOps_fixed`), whereas in the multi-satellite scaling $K \to \infty$ (`const_rootMusicOps_isBigO_mleOps_in_K`), under fine grid scaling $L^2 \le N_{\mathsf{grid}}(L)^K$ (`rootMusicOps_isBigO_mleOps_of_grid_growth`), and pointwise whenever $L^2 < N_{\mathsf{grid}}^K$ (`rootMusicOps_lt_mleOps`, instantiated on `simLink` in `simLink_complexity_ordering`), Root-MUSIC is dominated by MLE as stated in Remark 1.

## Source & Attribution

- **Title**: *Beyond Beam Sweeping: One-Shot Satellite Acquisition with Doppler-Aware Rainbow Beamforming*
- **Author(s)**: Juha Park, Ian P. Roberts, Wonjae Shin
- **Copyright**: Copyright © 2025 Juha Park, Ian P. Roberts, Wonjae Shin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.22828 (`arXiv:2512.22828v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, propositions, lemmas, theorems, complexity comparisons, and numerical parameter bounds across Sections II–V of `arXiv:2512.22828v1` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms, megatheorems, or open-conjecture hypotheses.

- **Analytical scope (Sections II–V)**:
  - **Section II (System Model & Angle-Dependent Doppler Geometry)**: Uniform linear array (ULA) steering, joint phase-time array (JPTA) receive beamforming, continuous-time passband delay-phase factorization, discrete-time sampled baseband signal model, Euclidean satellite-user-Earth triangle geometry in `EuclideanSpace ℝ (Fin 2)` (law of sines and sinusoidal Doppler projection $f_{\mathrm{D}}(\theta) = -\alpha \sin \theta$), and Nyquist sampling inequalities on the Section V LEO configuration `simLink`.
  - **Section III (Closed-Form Rainbow Beamformer Design & Proposition 1)**: Fejér–Dirichlet closed form and peak-gain characterization $G \le N$ with equality iff the progressive phase residual lies in $2\pi\mathbb{Z}$, proof that no constant JPTA pair $(\tau, \phi)$ achieves exact gain $N$ across the entire field of view when $2 \le N$, closed-form rainbow parameters $(\tau^\star, \phi^\star)$ cancelling the linear $\sin\theta$ phase term, and non-asymptotic upper/lower Taylor enclosures and worst-case attainment at $\theta = \pm(\pi / 2 - \beta)$ for Proposition 1 (including the two-sided rational enclosure $(1.1 \times 10^{-4}, 1.25 \times 10^{-4})$ on `simLink` at $v_{\mathrm{sat}} = 7617\text{ m/s}$).
  - **Section IV (One-Shot Multi-Satellite Angle Estimation & Remark 1)**: Rectangular Vandermonde signal model $\mathbf{y} = \mathbf{F}(\boldsymbol{\Theta})\mathbf{s} + \mathbf{z}$ with full column rank and positive-definite Gram matrix under Nyquist separation; Subsection IV-A DFT and zero-padded peak extraction with exact single-satellite noiseless recovery; Subsection IV-B concentrated maximum likelihood orthogonal projection objective, single-satellite matched-filter reduction, and noiseless global optimality and identifiability up to permutation; Subsection IV-C spatial-smoothing sample covariance rank/subspace recovery, Hermitian eigendecomposition, holomorphic Root-MUSIC polynomial root characterization and exact noiseless recovery; and Remark 1 operation-count inequalities and `Asymptotics.IsBigO` comparisons.
  - **Section V (Effective SNR, Conventional Beamforming & Beam Sweeping)**: Moment-based and measure-theoretic (`MeasureTheory.MemLp` / Bochner integral) effective SNR and post-beamforming SNR scaling, dual-angle failure of fixed-angle conventional narrowband beamforming vs. uniform near-full gain of rainbow beamforming on `simLink`, conventional uniform $N_{\mathrm{TS}}$-slot beam-sweeping grid quantization and covering radius, two-stage coarse-to-fine hierarchical beam-search slot budgeting and fine-grid step bounds (including $N_{\mathrm{TS}} = 1024$), and coherent $N_{\mathrm{TS}}$-slot time-averaging SNR scaling under pairwise uncorrelated slot noise.
- **Empirical plots outside theorem scope**: Empirical Monte Carlo root-mean-square error (RMSE) curves and numerical RCRB evaluations plotted in Figures 4–5 of Section V (`Simul_SingleSAT.pdf`, `Simul_MultiSAT.pdf`) are simulation experiments rather than analytical theorems and are not claimed as formal theorems.
- **Formalization notes**: Minor statement discrepancies in `arXiv:2512.22828v1` (the interior angle sign $\psi - \theta$ vs. $\theta - \psi$ in Subsection II-A intermediate steps, the conjugate-transpose vs. holomorphic Laurent formulation of the Root-MUSIC polynomial in Subsection IV-C Eq. (24), and asymptotic parameter regimes in Remark 1) are documented with machine-checked witnesses in `## Formalization Notes`.

## Module Structure

- `Papers/arxiv_2512_22828.lean`: Top-level export module re-exporting all paper modules.
- `Papers/arxiv_2512_22828/Defs.lean`: Link parameters (`SatelliteLink`, `simLink`), Euclidean triangle carrier (`SatelliteGeometry`, `leoThirtyDegGeometry`), field of view (`fov`), Doppler shift (`dopplerCoeff`, `dopplerFreq`), and ULA/JPTA passband and baseband signal models.
- `Papers/arxiv_2512_22828/SystemModel.lean`: Field-of-view monotonicity, Euclidean triangle law-of-sines identities, Doppler derivation, JPTA passband identity, Nyquist bounds on `simLink`, and Subsection II-A sign-convention witnesses.
- `Papers/arxiv_2512_22828/RainbowBeamformer.lean`: Fejér–Dirichlet beamforming gain identities, infeasibility of exact constant-gain JPTA beamforming over `fov`, closed-form rainbow beamformer `(optimalDelay, optimalPhase)`, and Proposition 1 non-asymptotic bounds.
- `Papers/arxiv_2512_22828/FftEstimation.lean`: Vandermonde matrix signal model (`dopplerSteerMatrix`) and Subsection IV-A DFT / zero-padded peak angle estimation.
- `Papers/arxiv_2512_22828/MleEstimation.lean`: Subsection IV-B concentrated maximum likelihood projection objective (`mleProjection`, `mleObjective`), single-satellite simplification, and noiseless global optimality and uniqueness up to permutation.
- `Papers/arxiv_2512_22828/RootMusicEstimation.lean`: Subsection IV-C spatial-smoothing covariance (`spatialSmoothedCov`), subspace recovery, Hermitian eigendecomposition, holomorphic Root-MUSIC polynomial (`holomorphicRootMusicPoly`), Eq. (24) rootlessness witnesses, and Remark 1 complexity comparisons.
- `Papers/arxiv_2512_22828/EffectiveSnrAndConventional.lean`: Section V effective and post-beamforming SNR and Subsection V-A conventional vs. rainbow dual-angle gain bounds.
- `Papers/arxiv_2512_22828/BeamSweepingComparison.lean`: Subsection V-B uniform and hierarchical beam-sweeping quantization bounds, multi-slot coherent time-averaging SNR law, and tight rational enclosures for Proposition 1 on `simLink`.

### Shared Mathematical Prerequisites (`PaperLib/`)

General paper-independent results used by this formalization are proved under standard Lean axioms in:

- `PaperLib/Analysis/Fourier/DirichletKernel/Basic.lean` and `PaperLib/Analysis/Fourier/DirichletKernel/Bounds.lean`: Geometric phase sums, Fejér–Dirichlet sine-ratio identities, main-lobe monotonicity, and explicit quadratic/quartic gain-loss enclosures.
- `PaperLib/LinearAlgebra/Matrix/RectangularVandermonde/Basic.lean`, `PaperLib/LinearAlgebra/Matrix/RectangularVandermonde/Subspace.lean`, and `PaperLib/LinearAlgebra/Matrix/RectangularVandermonde/Annihilator.lean`: Rectangular power-Vandermonde full rank, Hermitian Gram positive-definiteness, Hankel spatial-smoothing Gram subspace recovery, and holomorphic unit-circle subspace annihilator polynomials.
