# Cut-Off Phenomenon and Asymptotic Mixing for Multivariate General Linear Processes (`arXiv:2502.07911v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical definitions, lemmas,
propositions, theorems, corollaries, examples, and appendices of `arXiv:2502.07911v1`, proved
unconditionally under standard Lean axioms (`0` `sorry`, `0` megatheorems) in
`namespace Papers.arxiv_2502_07911`.

## Formalization Notes

This document records the minor typographical and hypothesis discrepancies encountered when
formalizing Gerardo Barrera, Michael A. Högele, Pauliina Ilmonen, and Lauri Viitasaari,
*"Cut-off phenomenon and asymptotic mixing for multivariate general linear processes"*
(`arXiv:2502.07911v1`), together with the formulations adopted in the Lean 4 formalization and the
corresponding machine-checked counterexamples proved under standard Lean axioms in
`Papers/arxiv_2502_07911/ErrataWitnesses.lean`, `Papers/arxiv_2502_07911/ErrataGaussian.lean`, and
`Papers/arxiv_2502_07911/ErrataExamples.lean`.

---

### 1. Scaling Factor $\varepsilon^2$ in the Limiting Variance of Lemma 2.1

- **Source location**: `arXiv:2502.07911v1`, Section 2, Lemma 2.1, page 4.
- **Source statement**: States that as $t \to \infty$ the law of $X^{\varepsilon,H}_t(x)$ converges
  in total variation distance and in $\mathcal{W}_p$ ($p \ge 1$) to a normal random variable
  $X^{\varepsilon,H}_\infty$ with zero mean and variance $\mathcal{R}_{U^H}(0)$.
- **Formalization note**: Because the finite-time variance in equation (2.3) is
  $\sigma^2(t; \varepsilon, H) = \varepsilon^2 (\mathcal{R}_{U^H}(0) + e^{-2\lambda t}\mathcal{R}_{U^H}(0) - 2 e^{-\lambda t}\mathcal{R}_{U^H}(t)) \to \varepsilon^2 \mathcal{R}_{U^H}(0)$,
  the limiting normal law has variance $\varepsilon^2 \mathcal{R}_{U^H}(0)$, as used directly by the
  authors in the proofs of Theorems 2.2 and 2.4. In `Papers/arxiv_2502_07911/Defs.lean`,
  `fouLimitLaw` is defined with variance $\varepsilon^2 \mathcal{R}_{U^H}(0)$.
- **Machine-checked counterexample**:
  `Papers.arxiv_2502_07911.errata_lemma2_1_unscaled_variance_counterexample`
  (`Papers/arxiv_2502_07911/ErrataWitnesses.lean`) shows on the canonical continuous fractional
  Brownian motion path space with $H = 1/2$, $\lambda = 1$, $\varepsilon = 1/2$, and $x = 1$ that
  neither $\mathcal{W}_1(\mathrm{Law}(X^{\varepsilon,H}_t(x)), \mathcal{N}(0, \mathcal{R}_{U^H}(0)))$
  nor $\mathrm{d}_{\mathrm{TV}}(\mathrm{Law}(X^{\varepsilon,H}_t(x)), \mathcal{N}(0, \mathcal{R}_{U^H}(0)))$
  converges to $0$ as $t \to \infty$.

---

### 2. Conjugate-Pair Indexing of Angular Velocities in Lemma 3.1

- **Source location**: `arXiv:2502.07911v1`, Section 3, Lemma 3.1, item (3), page 7.
- **Source statement**: States that the angular velocities $\theta_1, \dots, \theta_{m_*} \in \mathbb{R}$
  satisfy "whenever $\theta_j \neq 0$ we have $\theta_{j+1} = -\theta_j$."
- **Formalization note**: Read literally for every index $j$, $\theta_j \neq 0$ implies
  $\theta_{j+1} = -\theta_j \neq 0$, which inductively requires $\theta_{j+2}, \theta_{j+3}, \dots$
  and forces $\theta_j = 0$ for all $j$ on any finite index set $\{1, \dots, m_*\}$. In
  `exists_hartmanGrobman_asymptotics` (`Papers/arxiv_2502_07911/HartmanGrobman.lean`), item (3) is
  stated in its intended disjoint conjugate-pair form: $m_* = 2k$ or $2k + 1$, with nonzero
  frequencies arranged in consecutive pairs $(\theta_{2p+1}, \theta_{2p+2} = -\theta_{2p+1})$ and
  conjugate mode vectors $v_{2p+2} = \overline{v_{2p+1}}$, plus at most one real zero-frequency mode.
- **Machine-checked counterexample**:
  `Papers.arxiv_2502_07911.errata_lemma3_1_consecutive_sign_flip_counterexample`
  (`Papers/arxiv_2502_07911/ErrataWitnesses.lean`) verifies on the Hurwitz-stable $2 \times 2$
  damped oscillator matrix $\Lambda = \begin{pmatrix} 1 & -1 \\ 1 & 1 \end{pmatrix}$ and
  $x = (1, 0)^\top \neq 0$ that any finite family $(\theta_1, \dots, \theta_{m_*})$ satisfying
  $\forall j,\; \theta_j \neq 0 \implies (j + 1 \le m_* \land \theta_{j+1} = -\theta_j)$ has all
  $\theta_j = 0$, for which no constant vector $v \neq 0$ can match the rescaled flow as
  $t \to \infty$.

---

### 3. Lebesgue Absolute Continuity for Shift Continuity of Total Variation (Lemma B.1(iii) & Theorem 3.2)

- **Source location**: `arXiv:2502.07911v1`, Appendix B, Lemma B.1(iii) and Section 3.1,
  Theorem 3.2.
- **Source statement**: Lemma B.1(iii) states for an arbitrary random vector $X_1 : \Omega \to \mathbb{R}^m$
  that $\|v_\varepsilon - v\| \to 0$ implies
  $\lim_{\varepsilon \to 0^+} \mathrm{d}_{\mathrm{TV}}(v_\varepsilon + X_1, X_1) = \mathrm{d}_{\mathrm{TV}}(v + X_1, X_1)$
  (citing continuity of translations in $L^1(\mathbb{R}^m)$), and Theorem 3.2 applies Lemma B.1(iii)
  to the limiting random vector $Z$ without explicitly assuming absolute continuity of the law of
  $Z$ with respect to Lebesgue measure.
- **Formalization note**: Continuity of $v \mapsto \mathrm{d}_{\mathrm{TV}}(v + X_1, X_1)$ holds when
  $\mathbb{P}_{X_1} \ll \mathrm{Leb}$ (`P.map X₁ ≪ volume`), which is included explicitly in
  `continuous_probTvDist_map_add_left`, `tendsto_rvTvDist_const_add`, and the multivariate total
  variation cut-off theorems (note that Lemma B.1(iv), `tendsto_rvTvDist_const_add_atTop`, holds for
  every probability measure without absolute continuity).
- **Machine-checked counterexamples**:
  `Papers.arxiv_2502_07911.errata_lemmaB1_iii_discrete_shift_counterexample` and
  `Papers.arxiv_2502_07911.errata_thm3_2_discrete_noise_counterexample`
  (`Papers/arxiv_2502_07911/ErrataWitnesses.lean`) show on the centered Rademacher law
  $Z \sim \frac{1}{2}(\delta_1 + \delta_{-1})$ with $\Lambda = 1$, $x = (1)$, $\sigma \equiv 1$,
  $S_t = Z$, and $w \equiv 1$ that $\mathrm{d}_{\mathrm{TV}}(\varepsilon e_1 + Z, Z) = 1 \neq 0 = \mathrm{d}_{\mathrm{TV}}(0 + Z, Z)$
  for small $\varepsilon > 0$ and that the right-tail total variation limit as $r \to +\infty$ is
  $1$ rather than $0$.

---

### 4. Scale Regularity Along $t^{\mathsf{cut}}_\varepsilon + r w_\varepsilon$ vs. $t^*_\varepsilon$ (Theorems 3.2 & 3.5, Equation (A.11))

- **Source location**: `arXiv:2502.07911v1`, Section 3, Theorems 3.2 and 3.5 and Appendix A,
  equation (A.11).
- **Source statement**: Assumes fixed-shift ratio invariance $\lim_{t \to \infty} \sigma_t / \sigma_{t+r} = 1$
  for every $r > 0$, and deduces in equation (A.11) that
  $\lim_{\varepsilon \to 0^+} (t^{\mathsf{cut}}_\varepsilon + r w_\varepsilon)^{\ell-1} e^{-\lambda(t^{\mathsf{cut}}_\varepsilon + r w_\varepsilon)} / (\varepsilon \sigma_{t^{\mathsf{cut}}_\varepsilon + r w_\varepsilon}) = \lambda^{1-\ell} e^{-\lambda r w}$.
- **Formalization note**: Substituting equation (3.8) for $t^{\mathsf{cut}}_\varepsilon$ leaves a
  residual factor $\sigma_{t^*_\varepsilon} / \sigma_{t^{\mathsf{cut}}_\varepsilon + r w_\varepsilon}$,
  where $t^{\mathsf{cut}}_\varepsilon - t^*_\varepsilon = \frac{\ell-1}{\lambda}\ln(\lambda t^*_\varepsilon) - \frac{1}{\lambda}\ln \sigma_{t^*_\varepsilon}$
  can grow at rate $o(t^*_\varepsilon)$ rather than remaining bounded. In
  `Papers/arxiv_2502_07911/Defs.lean` and `HartmanGrobman.lean`, Remark 3.3 is proved under the
  original `HasFixedShiftRatioOne σ`, while equation (A.11) and Theorems 3.2–3.6 use
  `IsAsymptoticCutoffScale σ` ($\sigma_t / \sigma_s \to 1$ whenever $t \to \infty$ and $s / t \to 1$),
  which holds for every measurable regularly varying scale (`isAsymptoticCutoffScale_of_isRegularlyVarying`,
  covering $\sigma_t \equiv c > 0$, $\sigma_t = \sqrt{t}$, and $\sigma_t = t^{1/\alpha}$).
- **Machine-checked counterexample**:
  `Papers.arxiv_2502_07911.errata_cutoff_scale_exp_sqrt_counterexample`
  (`Papers/arxiv_2502_07911/ErrataWitnesses.lean`) shows that $\sigma_t = e^{\sqrt{t}}$ ($t \ge 0$)
  satisfies `HasFixedShiftRatioOne` while for $\Lambda = 1$, $\ell = 1$, $x = (1)$, $r = 0$, and
  $Z \sim \mathcal{N}(0, 1)$, the prefactor in (A.11) and the $\mathcal{W}_1$ window limit equal
  $e^{1/2} \neq 1 = \lambda^{1-\ell} e^{-\lambda r w} \|x\|$.

---

### 5. Left-Tail Limit $+\infty$ of the Wasserstein Cut-Off Profile in Theorem 3.5

- **Source location**: `arXiv:2502.07911v1`, Section 3.2, Theorem 3.5, equation (3.15).
- **Source statement**: Displays
  $\lim_{r \to -\infty} \liminf_{\varepsilon \to 0^+} \mathcal{W}_p(X^\varepsilon_{t^{\mathsf{cut}}_\varepsilon + r w_\varepsilon}(x) / (\varepsilon \sigma_{t^{\mathsf{cut}}_\varepsilon + r w_\varepsilon}), Z) = 1$.
- **Formalization note**: By equation (3.14) immediately preceding it, the $\liminf$ equals
  $\lambda^{1-\ell} e^{-\lambda r w} \|\check{v}(x)\|$ with $\check{v}(x) \in \omega(x)$ and
  $0 \notin \omega(x)$, which diverges to $+\infty$ as $r \to -\infty$ (matching Theorem 2.4 and
  Section 1, where $\mathrm{diam}(\mathcal{W}_p) = \infty$). Theorem 3.5 (`window_cutoff_wasserstein`)
  is formalized with left-tail limit `Filter.atTop` ($+\infty$).
- **Machine-checked counterexample**:
  `Papers.arxiv_2502_07911.errata_thm3_5_left_tail_limit_not_one`
  (`Papers/arxiv_2502_07911/ErrataGaussian.lean`) verifies for $\Lambda = 1$, $x = (1)$,
  $\sigma \equiv 1$, $w \equiv 1$, and $Z \sim \mathcal{N}(0, 1)$ that the $\mathcal{W}_1$
  discrepancy equals $e^{-r}$ for all $\varepsilon > 0$ and diverges to $+\infty$ as $r \to -\infty$.

---

### 6. Stationary Prefactor and Cross-Term Sign in Subsection 4.4

- **Source location**: `arXiv:2502.07911v1`, Subsection 4.4, equations (4.3) and (4.4) and the
  covariance display immediately following equation (4.4).
- **Source statement**: Equation (4.3) writes $U_t = e^{-\Lambda t} \int_{-\infty}^t e^{-\Lambda(t-s)}\,\mathrm{d}D_s$
  with an extra leading $e^{-\Lambda t}$, equation (4.4) writes $S_t = e^{-\Lambda t} U_0 + U_t$,
  and the covariance display for $S_t$ writes $+$ signs on the two cross terms
  $+ e^{-\Lambda t} \mathcal{R}_U(t) + \mathcal{R}_U(t)^* e^{-\Lambda^* t}$.
- **Formalization note**: Splitting $\int_{-\infty}^t = \int_{-\infty}^0 + \int_0^t$ without an
  extra $e^{-\Lambda t}$ gives the stationary process $U_t = \int_{-\infty}^t e^{-\Lambda(t-s)}\,\mathrm{d}D_s$
  (`stationaryOUConv`) and the relation $S_t = U_t - e^{-\Lambda t} U_0$ (matching
  $X^\varepsilon_t(x) = e^{-\Lambda t}(x - \varepsilon U_0) + \varepsilon U_t$ two lines below in
  Subsection 4.4 and $S_0 = 0$), with $-$ signs on the two cross terms in
  `covMatrix_stationary_sub_flow_eq`.
- **Machine-checked counterexample**:
  `Papers.arxiv_2502_07911.errata_subsec4_4_stationary_prefactor_and_plus_sign_counterexample`
  (`Papers/arxiv_2502_07911/ErrataExamples.lean`) verifies for $m = 1$, $\Lambda = 1$,
  $P = \mathcal{N}(0, 1)$, and $D_t(\omega) = t \omega$ that `stationaryOUConv` is stationary
  ($U_t(\omega) = \omega$) and $S_0 = 0$, whereas multiplying $U_t$ by $e^{-\Lambda t}$ breaks
  stationarity between $t = 0$ and $t = 1$, $e^{-\Lambda \cdot 0} U_0 + U_0 = 2\omega \neq S_0$, and
  the $+$-sign covariance display evaluates at $t = 0$ to $4 \neq 0 = \mathrm{Cov}(S_0)$.

---

### 7. Integration-by-Parts Sign, Double-Integral Lag, and Positive Definiteness in Subsections 4.1 & 4.5

- **Source location**: `arXiv:2502.07911v1`, Subsection 4.1 (integration-by-parts display) and
  Subsection 4.5, Proposition 4.5 (equation (4.7) and proof).
- **Source statement**: Writes pathwise integration by parts for $S_t = \int_0^t e^{-\Lambda(t-s)}\,\mathrm{d}D_s$
  with a $+$ sign on $\int_0^t \Lambda e^{-\Lambda(t-s)} D_s\,\mathrm{d}s$ (propagating $+$ signs
  onto the two single integrals in $\Sigma$), writes $\mathcal{R}_D(s - v)$ with the outer kernel
  variables $(s, v)$ in the double integral $\int_0^\infty \int_0^\infty \Lambda e^{-\Lambda s} \mathcal{R}_D(s - v) e^{-\Lambda^* v} \Lambda^*\,\mathrm{d}s\,\mathrm{d}v$,
  and states that $S_t \to \mathcal{N}(0, \Sigma)$ in both total variation and $\mathcal{W}_p$
  ($p \ge 1$) for any centered, continuous, stationary Gaussian process $D$.
- **Formalization note**:
  1. Differentiating $s \mapsto e^{-\Lambda(t-s)}$ gives $+\Lambda e^{-\Lambda(t-s)}$, so
     integration by parts yields a $-$ sign (`pathwiseStochasticConv` in `Defs.lean`) and $-$ signs
     on the two single-integral cross terms in `iteratedOUFiniteCov` and `iteratedOULimitCov`.
  2. Under $\mathcal{R}_D(s) = \mathbb{E}[D_s D_0^*]$, changing variables $u = t - s$, $v = t - w$
     in $\mathbb{E}[D_s D_w^*] = \mathcal{R}_D(s - w)$ gives $s - w = v - u$, i.e.,
     $\mathcal{R}_D(v - u)$ in `iteratedOUFiniteCov` and `iteratedOULimitCov`.
  3. While $\mathcal{W}_p$ convergence and cut-off hold for every positive-semidefinite $\Sigma$,
     total variation convergence and cut-off require positive definiteness
     `(iteratedOULimitCov Λ R).PosDef`.
- **Machine-checked counterexamples**:
  1. `Papers.arxiv_2502_07911.errata_prop4_5_ibp_plus_sign_counterexample`
     (`Papers/arxiv_2502_07911/ErrataGaussian.lean`) shows for $D_t(\omega) = \omega \sim \mathcal{N}(0, 1)$
     and $\Lambda = 1$ that `pathwiseStochasticConv` vanishes identically, whereas the $+$-sign
     formula gives $\Sigma_+ = 4$ and $\mathrm{d}_{\mathrm{TV}}(\mathrm{Law}(S_t), \mathcal{N}(0, 4)) = 1$.
  2. `Papers.arxiv_2502_07911.errata_prop4_5_double_integral_lag_sign_counterexample`
     (`Papers/arxiv_2502_07911/ErrataExamples.lean`) shows in dimension $m = 2$ with
     $\Lambda = \mathrm{diag}(1, 2)$ and planar stationary harmonic Gaussian driver
     $D_t(\omega) = R_t \omega$ ($\mathcal{R}_D(s) = \begin{pmatrix} \cos s & -\sin s \\ \sin s & \cos s \end{pmatrix}$)
     that the double integral with $\mathcal{R}_D(v - u)$ has $(0, 1)$-entry $+1/5$ (giving
     $\Sigma_{0,1} = +1/10$), whereas $\mathcal{R}_D(u - v)$ gives $-1/5$ and $(0, 1)$-entry
     $-3/10 \neq \Sigma_{0,1}$.
  3. `Papers.arxiv_2502_07911.errata_prop4_5_singular_cov_tv_counterexample`
     (`Papers/arxiv_2502_07911/ErrataGaussian.lean`) constructs on $\mathbb{R}^3$ with
     $\Lambda = \mathrm{diag}(1, 2, 3)$ and rank-$2$ limiting covariance $\Sigma$ a centered,
     continuous, stationary Gaussian driver satisfying
     $\mathrm{d}_{\mathrm{TV}}(\mathrm{Law}(S_t), \mathcal{N}(0, \Sigma)) = 1$ for all $t > 0$.

---

### 8. Variance Factor $\varepsilon^2$ in the Marginal Law of Subsection 4.6

- **Source location**: `arXiv:2502.07911v1`, Subsection 4.6, inline display following equation (4.8).
- **Source statement**: Writes
  $X^\varepsilon_t \stackrel{\mathrm{Law}}{=} \mathcal{N}\!\left(e^{-\lambda t} x,\; e^{-2\lambda t} \int_0^t e^{2\lambda s} (\tau(s))^2\,\mathrm{d}s\right)$,
  omitting the factor $\varepsilon^2$ on the variance.
- **Formalization note**: Because equation (4.8) has diffusion coefficient $\varepsilon \tau(t)$,
  $S_t$ has variance $e^{-2\lambda t} \int_0^t e^{2\lambda s} (\tau(s))^2\,\mathrm{d}s$ while
  $X^\varepsilon_t(x) = e^{-\lambda t} x + \varepsilon S_t$ has variance
  $\varepsilon^2 e^{-2\lambda t} \int_0^t e^{2\lambda s} (\tau(s))^2\,\mathrm{d}s$
  (`map_inhomogeneousOUProcess_eq_gaussianReal` in `Papers/arxiv_2502_07911/ExamplesInhomogeneous.lean`).
- **Machine-checked counterexample**:
  `Papers.arxiv_2502_07911.errata_subsec4_6_inhomogeneous_variance_missing_eps_sq_counterexample`
  (`Papers/arxiv_2502_07911/ErrataExamples.lean`) verifies on a filtered standard Brownian motion
  with $\lambda = 1$, $\tau \equiv 1$, $\varepsilon = 1/2$, $x = 1$, and $t = 1$ that the law of
  $X^{1/2}_1(1)$ is strictly distinct from the unscaled Gaussian law without $\varepsilon^2$.

## Source & Attribution

- **Title**: *Cut-off phenomenon and asymptotic mixing for multivariate general linear processes*
- **Author(s)**: Gerardo Barrera, Michael A. Högele, Pauliina Ilmonen, Lauri Viitasaari
- **Copyright**: Copyright © 2025 Gerardo Barrera, Michael A. Högele, Pauliina Ilmonen, Lauri Viitasaari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.07911 (`arXiv:2502.07911v1`); arXiv math.PR
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope and Architecture

The paper establishes universal window cut-off and profile cut-off criteria in total variation
distance ($\mathrm{d}_{\mathrm{TV}}$) and Wasserstein-$p$ distance ($\mathcal{W}_p$, $p \ge 1$) for
small-noise multivariate general linear processes in law on $\mathbb{R}^m$,

$$X^\varepsilon_t(x) \stackrel{\mathrm{Law}}{=} e^{-\Lambda t} x + \varepsilon S_t, \qquad t \ge 0,\; \varepsilon > 0,$$

where $-\Lambda \in \mathbb{R}^{m \times m}$ is Hurwitz stable, $x \in \mathbb{R}^m \setminus \{0\}$,
and $\sigma_t^{-1} S_t \to Z$ as $t \to \infty$ in $\mathrm{d}_{\mathrm{TV}}$ or $\mathcal{W}_p$.
All carriers use canonical `Mathlib`, `TauCeti`, and `PaperLib` types (`EuclideanSpace ℝ (Fin m)`,
`Matrix.IsHurwitzStable`, `NormedSpace.exp`, `ProbabilityTheory.probTvDist`,
`TauCeti.wassersteinEDist`, `ProbabilityTheory.gaussianReal`,
`ProbabilityTheory.multivariateGaussian`, `ProbabilityTheory.IsFractionalBrownianMotion`,
`TauCeti.Probability.IsFilteredPreBrownianReal`, `ProbabilityTheory.IsLevyProcess`,
`TauCeti.Probability.stableMeasure`, `Asymptotics.IsSlowlyVarying`, and
`Asymptotics.HasKaramataRepresentation`).

### Paper-to-Lean Correspondence

| Paper Section / Result | Module | Key Lean Declarations |
|:--- |:--- |:--- |
| **Section 1** — Cut-off definitions (profile, window, no cut-off) | `Defs.lean` | `HasProfileCutoff`, `HasWindowCutoff`, `HasNoCutoff`, `linearDriftFlow`, `HasLinearProcessLaw`, `cutoffTime` |
| **Section 2 & Appendix C** — Univariate fractional OU: Lemma 2.1, Theorem 2.2, Remark 2.3, Theorem 2.4 | `Defs.lean`, `FractionalOU.lean` | `fouMean`, `fouStationaryVar`, `fouAutocovariance`, `fouVariance`, `fouProcess`, `fou_ergodic_asymptotics`, `fou_cutoff_tv`, `hasProfileCutoff_fouTv`, `fouTvCutoffCurve_eq_erf`, `fou_cutoff_wasserstein`, `hasProfileCutoff_fouWp` |
| **Section 3** — Spectral decomposition (Lemma 3.1), $\omega$-limit set, scale regularity (Remark 3.3), mean remark | `HartmanGrobman.lean`, `MultivariateCutoff.lean` | `exists_hartmanGrobman_asymptotics`, `hartmanRate`, `hartmanSize`, `hartmanOmegaSet`, `multivariateCutoffTime`, `hasFixedShiftRatioOne_of_isSlowlyVarying`, `isAsymptoticCutoffScale_of_isRegularlyVarying`, `integral_linearProcess_eq_linearDriftFlow` |
| **Subsection 3.1 & Appendix A** — Multivariate TV window and profile cut-off (Theorems 3.2 & 3.4) | `MultivariateCutoff.lean` | `multivariateTvDiscrepancy`, `window_cutoff_tv`, `profile_cutoff_tv_iff`, `hasProfileCutoff_multivariate_tv` |
| **Subsection 3.2 & Appendix A** — Multivariate $\mathcal{W}_p$ window and profile cut-off (Theorems 3.5 & 3.6, Remark 3.7) + $m=2$ witness | `MultivariateWasserstein.lean` | `multivariateWpDiscrepancy`, `window_cutoff_wasserstein`, `multivariateWpCutoffCurve_eq`, `profile_cutoff_wasserstein_iff`, `profile_cutoff_wasserstein_iff_norm`, `hasProfileCutoff_multivariate_wasserstein`, `exists_fin_two_cutoff_tv_and_wasserstein` |
| **Subsections 4.1–4.3** — Pathwise convolution ODE, reflection invariance, fractional OU specialization | `ExamplesConvolution.lean`, `FractionalOU.lean` | `linearDriftFlow_exp_decay`, `pathwiseStochasticConv_integral_eq`, `pathwiseStochasticConv_eq_forwardConv_reflected`, `pathwiseStochasticConv_law_of_stationary_increments` |
| **Subsection 4.4** — Generalized stationary OU processes (Proposition 4.1) + cut-off & witness | `ExamplesStationary.lean` | `stationaryOUConv`, `stationaryOUConv_sub_linearDriftFlow_zero`, `map_stationaryOUConv_eq`, `covMatrix_stationary_sub_flow_eq`, `stationaryOU_convergence`, `stationaryOU_cutoff_wasserstein`, `stationaryOU_cutoff_tv`, `stationaryOU_cutoff_witness` |
| **Subsection 4.5** — Iterated Gaussian OU processes (Proposition 4.5) + cut-off & witness | `ExamplesIteratedKernel.lean`, `ExamplesIteratedGaussianCov.lean`, `ExamplesIteratedGaussian.lean` | `iteratedOUKernel`, `iteratedOUFiniteCov`, `iteratedOULimitCov`, `hasGaussianLaw_pathwiseStochasticConv`, `covMatrix_iteratedOUTildeConv`, `tendsto_covMatrix_pathwiseStochasticConv_atTop`, `tendsto_wassersteinDist_iteratedGaussianOU`, `tendsto_probTvDist_iteratedGaussianOU`, `iteratedGaussianOU_cutoff_tv`, `iteratedGaussianOU_cutoff_wasserstein`, `iteratedGaussianOU_posDef_witness` |
| **Subsection 4.6** — Non-homogeneous (simulated annealing) OU process + witness | `ExamplesInhomogeneous.lean` | `brownianIntegrable_of_continuous_det`, `inhomogeneousOUProcess`, `map_inhomogeneousOUProcess_eq_gaussianReal`, `tendsto_probTvDist_inhomogeneousOUStochasticConv`, `tendsto_wassersteinDist_inhomogeneousOUStochasticConv`, `hasProfileCutoff_inhomogeneousOU_tv`, `hasProfileCutoff_inhomogeneousOU_wasserstein`, `exists_inhomogeneousOU_cutoff_witness` |
| **Subsection 4.7** — Integrated OU processes: Brownian ($\alpha = 2$, $\sigma_t = \sqrt{t}$) and symmetric $\alpha$-stable ($\alpha \in (1, 2)$, $\sigma_t = t^{1/\alpha}$) + witnesses | `ExamplesIntegratedOU.lean`, `ExamplesStableIntegral.lean`, `ExamplesIntegratedOUStable.lean` | `integratedOUY_eq_add_integratedOUStochasticConv`, `hasProfileCutoff_integratedOU_tv`, `hasProfileCutoff_integratedOU_wasserstein`, `IsSymmetricAlphaStableLevy`, `pathwiseLevyIntegral`, `stableOUY_eq_add_stableIntegratedStochasticConv`, `tendsto_probTvDist_stableIntegratedStochasticConv`, `tendsto_wassersteinDist_stableIntegratedStochasticConv`, `hasProfileCutoff_stableIntegratedOU_tv`, `hasProfileCutoff_stableIntegratedOU_wasserstein`, `exists_stableIntegratedOU_cutoff_witness` |
| **Appendix B** — Total variation and Wasserstein-$p$ properties (Lemmas B.1 & B.2) | `DistanceProperties.lean` | `rvTvDist_const_add`, `rvTvDist_const_smul`, `tendsto_rvTvDist_const_add`, `tendsto_rvTvDist_const_add_atTop`, `rvWassersteinDist_const_add`, `rvWassersteinDist_const_smul`, `rvWassersteinDist_const_add_self`, `tendsto_probTvDist_multivariateGaussian`, `tendsto_wassersteinDist_multivariateGaussian` |
| **Statement Discrepancies** — Machine-checked counterexamples for `## Formalization Notes` | `ErrataWitnesses.lean`, `ErrataGaussian.lean`, `ErrataExamples.lean` | `errata_lemma2_1_unscaled_variance_counterexample`, `errata_lemma3_1_consecutive_sign_flip_counterexample`, `errata_lemmaB1_iii_discrete_shift_counterexample`, `errata_thm3_2_discrete_noise_counterexample`, `errata_cutoff_scale_exp_sqrt_counterexample`, `errata_thm3_5_left_tail_limit_not_one`, `errata_subsec4_4_stationary_prefactor_and_plus_sign_counterexample`, `errata_prop4_5_ibp_plus_sign_counterexample`, `errata_prop4_5_double_integral_lag_sign_counterexample`, `errata_prop4_5_singular_cov_tv_counterexample`, `errata_subsec4_6_inhomogeneous_variance_missing_eps_sq_counterexample` |

## Formalization Adjustments

Several minor typographical slips and implicit regularity hypotheses in `arXiv:2502.07911v1` (such
as the $\varepsilon^2$ variance factor in Lemma 2.1 and Subsection 4.6, disjoint conjugate-pair
indexing in Lemma 3.1(3), Lebesgue absolute continuity of $Z$ in Lemma B.1(iii) and Theorem 3.2,
uniform asymptotic ratio scale regularity `IsAsymptoticCutoffScale` in equation (A.11), the
left-tail divergence $+\infty$ in Theorem 3.5, and the integration-by-parts signs, lag variable,
and positive-definiteness assumption for total variation in Subsections 4.4–4.5) are documented in
detail in [Formalization Notes](#formalization-notes), each accompanied by a machine-checked counterexample proved
under standard Lean axioms.
