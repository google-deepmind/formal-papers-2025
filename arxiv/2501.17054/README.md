# Generative Diffusion Models from a PDE Perspective (`arXiv:2501.17054`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), of Fei Cao, Kimball Johnston, Thomas Laurent, Justin Le, and Sébastien Motsch, *"Generative diffusion models from a PDE perspective"* (`arXiv:2501.17054`).

## Formalization Notes

The notes below record three minor formula discrepancies identified in `reverse_diff.tex` (`arXiv:2501.17054`, submitted 2025-01-28) during formalization—together with the repaired Lean 4 statements and compiling counterexamples to the printed formulas—as well as two benign domain regularizations needed for integrability and global-in-time Itô SDE well-posedness.

---

### 1. Bias–Variance Decomposition (Eq. (4.29), `reverse_diff.tex`, lines 1024 and 1032)

#### Printed statement
In Section 4.4 (`reverse_diff.tex`, line 1024, Eq. (4.29)), the bias–variance identity for the score-matching loss $\ell[\theta]$ is written as
$$\ell[\theta] = \mathop{\mathbb{E}}_{\substack{t \sim U([0, T_*]) \\ X_0 \sim \rho_0}} \Big[c^2(t)\big(\overline{\mathbf{x}}_\theta(X_t, t) - X_0\big)^2\Big] - \mathop{\mathrm{Var}}_{\substack{t \sim U([0, T_*]) \\ X_0 \sim \rho_0}}\big[c(t)\,\overline{\mathbf{x}}_0(X_t, t)\big],$$
and line 1032 states that the total loss $\ell_{\mathrm{total}}[\theta]$ is lower bounded by that unconditional variance term.

#### Note
By the law of total expectation, $\mathbb{E}[\langle \overline{\mathbf{x}}_\theta(X_t, t) - \overline{\mathbf{x}}_0(X_t, t),\, \overline{\mathbf{x}}_0(X_t, t) - X_0 \rangle \mid X_t, t] = 0$, so the residual defect $\ell_{\mathrm{total}}[\theta] - \ell[\theta]$ is the **expected conditional variance**
$$\mathbb{E}\big[c^2(t)\,\|X_0 - \overline{\mathbf{x}}_0(X_t, t)\|^2\big] = \mathbb{E}\big[c^2(t)\big(\mathbb{E}[\|X_0\|^2 \mid X_t, t] - \|\overline{\mathbf{x}}_0(X_t, t)\|^2\big)\big],$$
not the unconditional variance $\mathrm{Var}[c(t)\,\overline{\mathbf{x}}_0(X_t, t)]$. When $\rho_0 = \delta_{x_0}$ is a single point mass, $\overline{\mathbf{x}}_0(X_t, t) \equiv x_0$ and $\ell[\theta^*] = \ell_{\mathrm{total}}[\theta^*] = 0$, whereas $\mathrm{Var}_{t \sim U([t_{\min}, T_*])}[c(t)\,x_0] > 0$ whenever $x_0 \neq 0$, making $\ell_{\mathrm{total}}[\theta^*] - \mathrm{Var}[c(t)\,\overline{\mathbf{x}}_0(X_t, t)] < 0$.

#### Lean formalization and counterexamples
- **Amended statements**: `Papers.arxiv_2501_17054.pointwiseOriginLoss_eq_pointwiseTotalLoss_sub` and `Papers.arxiv_2501_17054.intervalOriginLoss_eq_intervalTotalLoss_sub` in `Papers/arxiv_2501_17054/ScoreMatchingAndVoronoi/LossesAndOptimality.lean`.
- **Counterexamples**:
  - `Papers.arxiv_2501_17054.erratum1_interval_loss_counterexample` (`Papers/arxiv_2501_17054/ScoreMatchingAndVoronoi/NoisePredictionAndErratum.lean`): takes $d = 1$, $\mu_0 = \delta_{(1)}$, $t \sim U([1, 2])$, and $\overline{\mathbf{x}}_\theta = \overline{\mathbf{x}}_0 \equiv (1)$, proving $\ell = \ell_{\mathrm{total}} = 0 < \mathrm{Var}[c(t)\,\overline{\mathbf{x}}_0(X_t, t)]$.
  - `Papers.arxiv_2501_17054.erratum1_pointwise_stdGaussian_counterexample` (`Papers/arxiv_2501_17054/ScoreMatchingAndVoronoi/NoisePredictionAndErratum.lean`): takes $d = 1$, $\mu_0 = \mathcal{N}(0, 1)$ at $t = 1$, and $\overline{\mathbf{x}}_\theta = \overline{\mathbf{x}}_0$, proving $\ell = 0$ while $\ell_{\mathrm{total}} - \mathrm{Var}[c(1)\,\overline{\mathbf{x}}_0(X_1)] = c(1)^2(1 - 2\mathrm{e}^{-2}) > 0$.

---

### 2. Stiff-Relaxation Linear-Mean Interpolation Weight (`reverse_diff.tex`, line 751)

#### Printed statement
In Section 4.1 (`reverse_diff.tex`, line 751), with $t = T_* - s$ and constant $\overline{\mathbf{x}}_0$, the integrating-factor solution of $\mathrm{d}\cev{X}_s = \frac{1}{t}(\overline{\mathbf{x}}_0 - \cev{X}_s)\,\mathrm{d}s + \sqrt{2}\,\mathrm{d}B_s$ is printed as
$$\cev{X}_s = \cev{X}_0 + \frac{t}{T_*}(\overline{\mathbf{x}}_0 - \cev{X}_0) + Z_s, \qquad Z_s = \sqrt{2}\,t \int_0^s \frac{\mathrm{d}B_r}{T_* - r}.$$

#### Note
Applying the integrating factor $(T_* - s)^{-1}$ yields $\mathrm{d}\big(\frac{\cev{X}_s}{T_* - s}\big) = \frac{\overline{\mathbf{x}}_0}{(T_* - s)^2}\,\mathrm{d}s + \frac{\sqrt{2}}{T_* - s}\,\mathrm{d}B_s$. Integrating over $[0, s]$ gives $\int_0^s (T_* - r)^{-2}\,\mathrm{d}r = \frac{1}{T_* - s} - \frac{1}{T_*} = \frac{s}{T_*(T_* - s)}$, so multiplying by $t = T_* - s$ produces the coefficient $\frac{s}{T_*}$ (which vanishes at $s = 0$ and equals $1$ at $s = T_*$), whereas $\frac{t}{T_*} = \frac{T_* - s}{T_*}$ evaluates to $1$ at $s = 0$ and $0$ at $s = T_*$.

#### Lean formalization and counterexample
- **Amended statements**: `Papers.arxiv_2501_17054.isMultiLocalItoProcess_stiffRelaxationCoord` and `Papers.arxiv_2501_17054.hasLaw_stiffRelaxationNoise` in `Papers/arxiv_2501_17054/ExplicitAndDiscrete/StiffRelaxation.lean` (using $y_0 + \frac{s}{T_*}(\overline{\mathbf{x}}_0 - y_0) + Z_s$ via `stiffRelaxationProcess` and `stiffRelaxationNoise`).
- **Counterexample**: `Papers.arxiv_2501_17054.stiffRelaxation_paper_formula_ne_of_ne` (`Papers/arxiv_2501_17054/ExplicitAndDiscrete/StiffRelaxation.lean`), showing that for any $y_0 \neq \overline{\mathbf{x}}_0$, the printed formula evaluates at $s = 0$ to $\overline{\mathbf{x}}_0 \neq y_0$ almost surely and its expectation differs from that of the true Itô solution at every $s \neq T_* / 2$.

---

### 3. Euler–Maruyama Noise Coefficient (Eq. (4.19), `reverse_diff.tex`, line 914)

#### Printed statement
In Section 4.3 (`reverse_diff.tex`, line 914, Eq. (4.19)), the Euler–Maruyama discretization of the reverse SDE Eq. (4.6) ($\mathrm{d}\cev{X}_s = \dots\,\mathrm{d}s + \sqrt{2}\,\mathrm{d}B_s$) is printed with noise increment $+\sqrt{\Delta s_n}\,\epsilon_n$, $\epsilon_n \sim \mathcal{N}(\mathbf{0}, \mathrm{Id})$.

#### Note
Because the Brownian diffusion coefficient in both the forward SDE Eq. (2.11) and the reverse SDE Eq. (4.6) is $\sqrt{2}\,\mathrm{d}B_s$, the exact Brownian increment $\sqrt{2}(B_{s_{n+1}} - B_{s_n})$ has distribution $\mathcal{N}(\mathbf{0}, 2\,\Delta s_n\,\mathrm{Id})$, corresponding to $+\sqrt{2\,\Delta s_n}\,\epsilon_n$ rather than $+\sqrt{\Delta s_n}\,\epsilon_n$.

#### Lean formalization and counterexample
- **Amended statements**: `Papers.arxiv_2501_17054.ouReverseEulerStep` and `Papers.arxiv_2501_17054.hasLaw_ouReverseEulerStep` in `Papers/arxiv_2501_17054/ExplicitAndDiscrete/DiscreteAndAppendix.lean` (with $\sqrt{2\,\Delta s_n}\,\epsilon_n$).
- **Counterexample**: `Papers.arxiv_2501_17054.ouReverseEulerStepPaperRaw_variance_mismatch` (`Papers/arxiv_2501_17054/ExplicitAndDiscrete/DiscreteAndAppendix.lean`), proving that for every dimension $d \ge 1$ and step $\Delta s > 0$, the law of the printed formula `ouReverseEulerStepPaperRaw` has covariance $\Delta s\,\mathrm{Id}$ and differs strictly from the true Euler–Maruyama step law with covariance $2\,\Delta s\,\mathrm{Id}$.

---

### 4. Benign Domain Regularizations (`reverse_diff.tex`, lines 751, 805, and 1024)

- **Time-averaged score-matching losses over $(t_{\min}, T_*]$ (`Papers/arxiv_2501_17054/ScoreMatchingAndVoronoi/LossesAndOptimality.lean`, lines 133–236)**: In Eq. (4.26), Eq. (4.28), and Eq. (4.30), the score weight $c(t) = \mathrm{e}^{-t}/(1 - \mathrm{e}^{-2t})$ satisfies $c(t)^2 \sim (4t^2)^{-1}$ as $t \to 0^+$, which is not integrable on $(0, T_*]$. Accordingly, `intervalScoreLoss`, `intervalOriginLoss`, `intervalTotalLoss`, and `uniformTimeMeasure` integrate over $(t_{\min}, T_*]$ for an arbitrary cutoff $0 < t_{\min} < T_*$, while the pointwise identities and MSE optimality theorems (`pointwiseScoreLoss_scoreAnsatz`, `pointwiseOriginLoss_eq_pointwiseTotalLoss_sub`, `pointwiseTotalLoss_ouExpectedOrigin_le`, `pointwiseTotalLoss_eq_ouExpectedOrigin_iff`) hold for every $t > 0$.
- **Smoothly clamped singular-drift Itô SDEs (`Papers/arxiv_2501_17054/ExplicitAndDiscrete/StiffRelaxation.lean`, lines 425–660, and `Papers/arxiv_2501_17054/ExplicitAndDiscrete/DiracExplicitAndW2.lean`, lines 100–410)**: `IsMultiLocalItoProcess` models processes defined globally on $[0, \infty)$, whereas the stiff-relaxation drift $(T_* - s)^{-1}$ (line 751) and Dirac reverse drift $\mathrm{csch}(T_* - s)$ (Theorem 2, line 805) blow up at $s = T_*$. Accordingly, `stiffRelaxationProcess` and `ouReverseDiracProcess` employ the smooth positive continuation `smoothClampRem` beyond an arbitrary horizon $T_1 < T_*$, agreeing identically with the exact unregularized SDEs on $[0, T_1]$ (`stiffRelaxationProcess_eq_of_le`, `ouReverseDiracProcess_eq_of_le`), while the distributional law `ouReverseDiracLaw` and $W_2$ convergence (`tendsto_wassersteinEDist_ouReverseDiracLaw`) cover the entire closed horizon $[0, T_*]$.

## Source & Attribution

- **Title**: *Generative diffusion models from a PDE perspective*
- **Author(s)**: Fei Cao, Kimball Johnston, Thomas Laurent, Justin Le, Sébastien Motsch
- **Copyright**: Copyright © 2025 Fei Cao, Kimball Johnston, Thomas Laurent, Justin Le, Sébastien Motsch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.17054 (`arXiv:2501.17054v1`, submitted 2025-01-28); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

This formalization covers all compiled mathematical definitions, lemmas, propositions, theorems, corollaries, and analytic remarks in `reverse_diff.tex` (compiled lines 1–1545 up to `\end{document}`, excluding `%`-commented draft lines) on Euclidean space `EuclideanSpace ℝ (Fin d)` and `MultiWienerSpace (Fin d)`:

1. **PDE Operators & Time-Reversal Identities** (`Papers.arxiv_2501_17054.PDE`):
   - Forward Ornstein–Uhlenbeck generator $L[\varphi]\,(x) = -\langle x, \nabla\varphi(x)\rangle + \Delta\varphi(x)$ (`ouGenerator`) and Fokker–Planck adjoint $L^*[\varphi]\,(x) = \nabla\cdot(x\varphi(x)) + \Delta\varphi(x)$ (`ouFokkerPlanckOp`).
   - Logarithmic diffusion-to-transport identities $\Delta\varphi = \nabla\cdot(\varphi\nabla\log\varphi)$ and $\Delta\varphi = 2\nabla\cdot(\varphi\nabla\log\varphi) - \Delta\varphi$, and the product rule $L^*[p\varphi] = L^*[p]\varphi + (xp + 2\nabla p)\cdot\nabla\varphi + p\Delta\varphi$ (Lemma 2.2).
   - Time-reversal PDEs along $q(x, s) = \rho(x, T_* - s)$: the unstable backward equation $\partial_s q = -L^*[q]$, the stabilized reverse Fokker–Planck equation $\partial_s q = R^*[q, s]$, the deterministic probability-flow transport equation $\partial_s q = \nabla\cdot([-x - \nabla\log\rho(\cdot, T_* - s)]q)$, and the Brownian generalization $\partial_t\rho = \Delta\rho$, $\partial_s q = -\nabla\cdot(2\nabla\log\rho(\cdot, T_* - s)q) + \Delta q$.

2. **Ornstein–Uhlenbeck Kernel, Forward Fokker–Planck & Forward SDE** (`Papers.arxiv_2501_17054.KernelAndForward`):
   - Explicit transition density $p_t(y, x) = (2\pi\sigma_t^2)^{-d/2}\exp(-\|x - \mathrm{e}^{-t}y\|^2/(2\sigma_t^2))$ with $\sigma_t^2 = 1 - \mathrm{e}^{-2t}$, bridge to `ouEuclideanKernelMeasure`, and Chapman–Kolmogorov semigroup composition (`Papers.arxiv_2501_17054.KernelAndForward.TransitionKernel`).
   - Forward measure $\mu_t = \mu_0 \circ p_t$, smooth density $\rho(x, t) = \int p_t(y, x)\,\mathrm{d}\mu_0(y)$, classical solution of $\partial_t\rho = L^*[\rho]$, and initial convergence as $t \to 0^+$ (`Papers.arxiv_2501_17054.KernelAndForward.ForwardFokkerPlanck`).
   - Pathwise integrating-factor solution $X_t = \mathrm{e}^{-t}X_0 + \sqrt{2}\mathrm{e}^{-t}\int_0^t \mathrm{e}^z\,\mathrm{d}B_z$ of the forward Ornstein–Uhlenbeck SDE $\mathrm{d}X_t = -X_t\,\mathrm{d}t + \sqrt{2}\,\mathrm{d}B_t$ on `MultiWienerSpace (Fin d)`, Kolmogorov backward equation $\partial_t u = L[u]$, Feynman–Kac equation $\partial_t v = -L[v]$, and convergence to the standard Gaussian stationary law $\mathcal{N}(0, \mathrm{Id})$ (`Papers.arxiv_2501_17054.KernelAndForward.ForwardSDE`).

3. **Reverse Process, Past–Future Duality & Support Containment** (`Papers.arxiv_2501_17054.ReverseProcess`):
   - Reverse terminal expectation $\cev{v}(x, s) = \mathbb{E}[\varphi(X_0) \mid X_{T_* - s} = x]$, conditional expectation identification, and Kolmogorov backward PDE $\partial_s \cev{v} = (-x - 2\nabla\log\rho(x, T_* - s))\cdot\nabla\cev{v} - \Delta\cev{v}$ (Proposition 2.1, `Papers.arxiv_2501_17054.ReverseProcess.CevVAndPDE`).
   - Detailed balance wrt the standard Gaussian density, `ProbabilityTheory.DoobTimeReversal` semigroup duality, and the reverse Fokker–Planck equation $\partial_s q = R^*[q, s]$ (`Papers.arxiv_2501_17054.ReverseProcess.DoobTimeReversal`).
   - Backward and reverse Markov transition kernels, swapped joint-law disintegration, time-homogeneity of the forward kernel vs. non-homogeneity witness for the reverse kernel, and past–future duality $\rho(\cdot, t_1 \mid \cdot, t_2) = q(\cdot, T_* - t_1 \mid \cdot, T_* - t_2)$ (Theorem 1, `Papers.arxiv_2501_17054.ReverseProcess.KernelsAndPastFuture`).
   - Terminal reverse kernel $q(\cdot, T_* \mid x, 0)$, generated terminal distribution $q(\cdot, T_*)$ (Corollary 3.2), exact recovery at $q_0 = \mu_{T_*}$, large-$T_*$ convergence $q(y, T_*) \to \rho_0(y)$, support containment $\mathrm{Supp}(q(\cdot, T_*)) \subseteq \mathrm{Supp}(\rho_0)$ (Corollary 3.3), and empirical Dirac mixture weights (`Papers.arxiv_2501_17054.ReverseProcess.GeneratedSupportAndDirac`).

4. **Conditional Origin, Stiff Relaxation, Dirac Explicit Solution & Discrete Schemes** (`Papers.arxiv_2501_17054.ExplicitAndDiscrete`):
   - Conditional origin $\overline{\mathbf{x}}_0(x, t) = \mathbb{E}[X_0 \mid X_t = x]$, score identity $\nabla\log\rho(x, t) = \frac{\mathrm{e}^{-t}\overline{\mathbf{x}}_0(x, t) - x}{1 - \mathrm{e}^{-2t}}$ (Lemma 4.1), reverse drift forms (Proposition 4.2 and hyperbolic forms), and large-$t$ / small-$t$ asymptotics (`Papers.arxiv_2501_17054.ExplicitAndDiscrete.ConditionalOrigin`).
   - Exact Itô SDE solution and Gaussian law for the $t \sim 0$ stiff-relaxation SDE (`Papers.arxiv_2501_17054.ExplicitAndDiscrete.StiffRelaxation`).
   - Exact integrating-factor solution of the $\rho_0 = \delta_{x_0}$ reverse SDE, law preservation at $q_0 = \mathcal{N}(\mathrm{e}^{-T_*}x_0, \sigma_{T_*}^2\mathrm{Id})$, exact $W_2^2$ formula, and $W_2(q(\cdot, s), \delta_{x_0}) \to 0$ as $s \to T_*$ (Theorem 2, `Papers.arxiv_2501_17054.ExplicitAndDiscrete.DiracExplicitAndW2`).
   - Euler–Maruyama vs. frozen-$\overline{\mathbf{x}}_0$ linear SDE discretization, Stable Diffusion equivalence (Proposition 4.3, Eqs. (4.22)–(4.24)), and the Appendix A Gaussian product and Bayes derivation (Lemma A.2, `Papers.arxiv_2501_17054.ExplicitAndDiscrete.DiscreteAndAppendix`).

5. **Score-Matching Losses, Noise Prediction & Voronoi Asymptotics** (`Papers.arxiv_2501_17054.ScoreMatchingAndVoronoi`):
   - Score ansatz equivalence, repaired conditional bias–variance decomposition, and MSE optimality and uniqueness of $\overline{\mathbf{x}}_0$ (`Papers.arxiv_2501_17054.ScoreMatchingAndVoronoi.LossesAndOptimality`).
   - Noise-prediction ansatz equivalence, discrete non-uniform loss optimality, three-step score reconstruction, and counterexamples to the unconditional-variance form of Eq. (4.29) (`Papers.arxiv_2501_17054.ScoreMatchingAndVoronoi.NoisePredictionAndErratum`).
   - Empirical kernel formulation (Proposition 4.4), `Finset.softmax` representation, large-$t$ sample-barycenter limit, and small-$t$ Voronoi cell interior convergence (`Papers.arxiv_2501_17054.ScoreMatchingAndVoronoi.EmpiricalKernelAndVoronoi`).

## Source Notes & Discrepancies

Three minor formula discrepancies and two benign domain regularizations relative to `reverse_diff.tex` are documented in [Formalization Notes](#formalization-notes):
1. **Line 1024/1032 (Eq. (4.29))**: subtracts the unconditional variance $\mathrm{Var}[c(t)\,\overline{\mathbf{x}}_0(X_t, t)]$ instead of the expected conditional variance $\mathbb{E}[c^2(t)\,\|X_0 - \overline{\mathbf{x}}_0(X_t, t)\|^2]$.
2. **Line 751**: prints the stiff-relaxation linear-mean interpolation weight as $t / T_*$ with $t = T_* - s$ instead of $s / T_*$.
3. **Line 914 (Eq. (4.19))**: prints the Euler–Maruyama Gaussian noise coefficient as $\sqrt{\Delta s_n}$ rather than $\sqrt{2\,\Delta s_n}$.
4. **Lines 751, 805, 1024**: integrates time-averaged score losses over $(t_{\min}, T_*]$ ($0 < t_{\min} < T_*$) for integrability of $c(t)^2$ and smoothly clamps singular-drift Itô SDEs beyond arbitrary $T_1 < T_*$ via `smoothClampRem`.
