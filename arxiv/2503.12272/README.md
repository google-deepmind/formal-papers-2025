# Mean Exit Time from a Ball for a Symmetric Stable Process (`arXiv:2503.12272v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michał Ryznar, *"On the mean exit time from a ball for a symmetric stable process"* (`arXiv:2503.12272v1`).

## Source & Attribution

- **Title**: *On the mean exit time from a ball for a symmetric stable process*
- **Author(s)**: Michał Ryznar (Michal Ryznar)
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2503.12272 (`arXiv:2503.12272v1`); arXiv math.PR (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every theorem, lemma, and corollary in the compiled source (`main.tex`, `arXiv:2503.12272v1`) is proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms:

- **Root umbrella (`Papers.arxiv_2503_12272`, `Papers/arxiv_2503_12272.lean`)**:
  - Exports all modules of the formalization.
- **One-dimensional Getoor fractional Laplacian (`Papers.arxiv_2503_12272.OneDimGetoor`)**:
  - Exit-time constants $\kappa_\alpha = \bigl(\Gamma(1 - \alpha/2)\Gamma(1 + \alpha/2)\bigr)^{-1}$ and $c_\alpha = \frac{\alpha}{2}\kappa_\alpha$ (`stableExitKappa`, `stableProfileConst`), positivity for $\alpha \in (0, 2)$, and $2c_\alpha / \alpha = \kappa_\alpha$.
  - One-dimensional radial ball profile $s_r(u) = c_\alpha (r^2 - |u|^2)_+^{\alpha / 2}$ (`oneDimBallProfile`) and a complete proof of Getoor's principal-value fractional Laplacian identity $\mathrm{p.v.}\int_{\mathbb{R}} (s_r(u + w) - s_r(u))\,|w|^{-(1+\alpha)}\,\mathrm{d}w = -1$ on $(-r, r)$ (`getoor_oneDimBallProfile_pv`).
- **Directional and spherical matrix-weighted jump operators (`Papers.arxiv_2503_12272.DirectionalOperator`)**:
  - $d$-dimensional radial ball profile $S_r(x) = c_\alpha (r^2 - \|x\|^2)_+^{\alpha / 2}$ (`ballProfile`), continuity, uniform continuity, and $C^2$ smoothness on the open ball $B_r$.
  - Directional principal-value jump operator $\mathcal{K}_v f(x)$ (`truncDirJumpOp`, `HasDirJumpPVAt`, `dirJumpOp`) with positive homogeneity $\mathcal{K}_v f(x) = \|v\|^\alpha \mathcal{K}_{v/\|v\|} f(x)$ and orthogonal equivariance, proving Lemma 2.1 ($\mathcal{K}_v S_r(x) = -\|v\|^\alpha$ for $\|x\| < r$, `dirJumpOp_ballProfile`).
  - Spherical matrix-weighted jump operator $\mathcal{K} f(x) = \int_{\mathcal{S}} \mathcal{K}_{A(x)z} f(x)\,\mu(\mathrm{d}z)$ (`sphericalMatrixJumpOp`), proving Corollary 2.2 ($\mathcal{K} S_r(x) = -\int_{\mathcal{S}} \|A(x)z\|^\alpha\,\mu(\mathrm{d}z)$ and $\mathcal{K} S_r(x) = -\mu(\mathcal{S})$ when $A(x)$ is an isometry, `sphericalMatrixJumpOp_ballProfile` and `sphericalMatrixJumpOp_ballProfile_of_isometry`).
- **Mean exit time from a Euclidean ball (`Papers.arxiv_2503_12272.MeanExitTime`)**:
  - Identification of the symmetric pure-jump generator $\mathcal{L}_{\nu_{\alpha, \mu}}^{\mathrm{sym}} S_r(x) = -\frac{1}{2}\mu(\mathcal{S})$ on $B_r$ (`symJumpGenerator_ballProfile_of_polar`) from the polar spectral representation of an arbitrary $d$-dimensional symmetric $\alpha$-stable Lévy process.
  - Complete proof of Theorem 1.1 (`mean_exit_time_ball`, `mean_exit_time_ball_of_polar_triplet`, `mean_exit_time_ball_compl_closedBall`, `mean_exit_time_unit_ball`): for every $d$-dimensional symmetric $\alpha$-stable Lévy process $X$ ($\alpha \in (0, 2)$) with Lévy measure $\nu$, every radius $r > 0$, and every $x \in \mathbb{R}^d$, the first exit time $\tau_{B_r}^x = \inf\{t > 0 : \|x + X_t\| \ge r\}$ is almost surely finite and integrable with
    $$\mathbb{E}^x\bigl[\tau_{B_r}^X\bigr] = \frac{\kappa_\alpha}{\nu(B_1^c)} (r^2 - \|x\|^2)_+^{\alpha / 2}.$$
  - Concrete non-vacuity instantiation on a one-dimensional symmetric $(3/2)$-stable process (`mean_exit_time_three_halves_unit_ball_origin`).

## Reusable Library Modules

The general symmetric pure-jump generator, stopped Dynkin exit-time theory, Blumenthal boundary exit law, concentric-ball quasi-left-continuity, canonical Lévy triplet representation, and Sato polar spectral characterization for symmetric $\alpha$-stable processes are formalized in:

- `PaperLib.Probability.LevyProcess.SymmetricGenerator`
- `PaperLib.Probability.LevyProcess.SymmetricDynkin`
- `PaperLib.Probability.LevyProcess.SymmetricStable`
- `PaperLib.Probability.LevyProcess.PolarStableMeasure`
