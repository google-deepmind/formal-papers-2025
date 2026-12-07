# Explore-then-Commit for Nonstationary Linear Bandits with Latent Dynamics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of the mathematical definitions, lemmas, propositions, claims,
corollaries, and main theorems of Sunmook Choi, Yahya Sattar, Yassir Jedra, Maryam Fazel, and
Sarah Dean, *Explore-then-Commit for Nonstationary Linear Bandits with Latent Dynamics*
(`arXiv:2510.16208v1`).

## Formalization Notes

This section logs mathematical discrepancies discovered in the compiled source of
Sunmook Choi, Yahya Sattar, Yassir Jedra, Maryam Fazel, and Sarah Dean,
*Explore-then-Commit for Nonstationary Linear Bandits with Latent Dynamics* (`arXiv:2510.16208v1`),
together with formal counterexamples (proved under standard Lean axioms) and amended statements
that preserve all downstream theorems.

### 1. Missing Conditional Centering and Conditional Sub-Gaussianity in Lemma 1

- **Source location**: Appendix Lemma 1 (`supplement.tex:222-227`, `arXiv:2510.16208v1`).
- **Note**: Lemma 1 states that $(\boldsymbol{\eta}_t)_{t \ge 1}$ is a sequence
  of unconditionally zero-mean, $\sigma^2$-sub-Gaussian random vectors that are
  $\mathcal{F}_t$-measurable, with $\mathcal{F}_{t-1}$-measurable predictable vectors
  $\|\mathbf{x}_t\|_2 \le K$ almost surely, without requiring conditional zero mean
  $\mathbb{E}[\boldsymbol{\eta}_t \mid \mathcal{F}_{t-1}] = 0$ or conditional
  $\sigma^2$-sub-Gaussianity given $\mathcal{F}_{t-1}$. Without conditioning on
  $\mathcal{F}_{t-1}$, $\mathbf{x}_t$ can correlate with $\boldsymbol{\eta}_t$ (for example,
  $\mathcal{F}_t = \top$ and $\mathbf{x}_t = \boldsymbol{\eta}_t$), causing
  $\sum_{t=1}^T \mathbf{x}_t^\top \boldsymbol{\eta}_t$ to grow linearly in $T$.
- **Formal counterexample**:
  `Papers.arxiv_2510_16208.freedman_unconditional_counterexample` in
  `Papers/arxiv_2510_16208/ErrataCounterexamples.lean` constructs $\Omega = \mathbb{R}$ with
  Rademacher measure, constant filtration $\mathcal{F}_t = \top$, and
  $\boldsymbol{\eta}_t(\omega) = \mathbf{x}_t(\omega) = (\omega) \in \mathbb{R}^1$ satisfying every
  unconditional hypothesis with $\sigma = 1$, $K = 1$, $T = 4$, and $\delta = 1/2$, while the
  claimed concentration event has probability $0 < 1 - \delta$.
- **Formalization**: Conditioning each step on $\mathcal{F}_{t-1}$—requiring
  $\mathbb{E}[\exp(\lambda \mathbf{u}^\top \boldsymbol{\eta}_t) \mid \mathcal{F}_{t-1}] \le
  \exp(\lambda^2 \sigma^2 / 2)$ a.s. for all unit $\mathbf{u}$ and $\lambda \in \mathbb{R}$—recovers
  the exact claimed tail bound $\sigma K \sqrt{2 T \log(2/\delta)}$ in
  `Papers.arxiv_2510_16208.freedman_cond_subgaussian_bound`
  (`Papers/arxiv_2510_16208/MartingaleBounds.lean`).

### 2. Omitted $\sqrt{L}$ Cauchy–Schwarz Factor in Proposition 6

- **Source location**: Proposition 6 (`main.tex:385-392`) and its appendix restatement
  Proposition 8 (`supplement.tex:783-790, 838-840`, `arXiv:2510.16208v1`).
- **Note**: In `supplement.tex:838-840`, the proof of Proposition 6 writes
  $\sum_{k=0}^{L-1} \|\mathbf{C}\mathbf{A}^k\mathbf{B} - \hat{\mathbf{G}}_k\|_F =
  \|\mathbf{G} - \hat{\mathbf{G}}\|_F \le \epsilon$, whereas the Frobenius norm of the horizontal
  block concatenation $\mathbf{G} - \hat{\mathbf{G}}$ is
  $\bigl(\sum_{k=0}^{L-1} \|\mathbf{C}\mathbf{A}^k\mathbf{B} - \hat{\mathbf{G}}_k\|_F^2\bigr)^{1/2}$.
  By Cauchy–Schwarz, the sum of block Frobenius norms can be as large as
  $\sqrt{L}\|\mathbf{G} - \hat{\mathbf{G}}\|_F$, making the stated unscaled bound
  $\max\{R_{2,T}, R_{3,T}\} \le 2p(T-H)(\epsilon + \kappa^2 \gamma_L)$ false for $L > 1$.
- **Formal counterexample**:
  `Papers.arxiv_2510_16208.prop_regret_bc_unscaled_counterexample` in
  `Papers/arxiv_2510_16208/ErrataCounterexamples.lean` exhibits a $1 \times 1$ Schur-stable system
  $(A, B, C) = (1/4, 1/100, 1/100)$ with $\rho = 1/2$, $L = 9$, $H = 5$, $T = 25$, $\epsilon = 3$,
  and $\hat{\mathbf{G}} = \mathbf{G} + \mathbf{1}_{1 \times 9}$ satisfying
  $\|\mathbf{G} - \hat{\mathbf{G}}\|_F = 3 \le \epsilon$, where every commit-phase maximizer
  $\mathbf{u}^\pi \in \{-1, +1\}^{20 \times 1}$ incurs
  $R_{3,T} > 197 > 121 \ge 2p(T-H)(\epsilon + \kappa^2 \gamma_L)$.
- **Formalization**: Replacing $\epsilon$ with $\sqrt{L}\,\epsilon$ yields the sharp bound
  $\max\{R_{2,T}, R_{3,T}\} \le 2p(T-H)(\sqrt{L}\,\epsilon + \kappa^2 \gamma_L)$ proved in
  `Papers.arxiv_2510_16208.regretR2_regretR3_max_le`
  (`Papers/arxiv_2510_16208/RegretBounds.lean`). Since $L = \Theta(\log T)$, the extra
  $\sqrt{L} = \mathcal{O}(\sqrt{\log T})$ factor leaves the $\tilde{\mathcal{O}}(T^{2/3})$ regret
  guarantee of Theorem 3 intact.

### 3. Supremum Placement and Filtration Conditioning in Truncation-Bias Proof (Section 2.3)

- **Source location**: Appendix Section 2.3 (`supplement.tex:214-231`, `arXiv:2510.16208v1`),
  and the inconsistent truncation-bias prefactor in the appendix restatement of Theorem 4
  (`supplement.tex:168` vs. `main.tex:323` and `supplement.tex:465`).
- **Note**:
  1. In `supplement.tex:215-218`, the supremum over unit vectors $\boldsymbol{\theta} \in S^{p^2L-1}$
     is moved inside the double sum $\sum_t \sum_i$ as an equality rather than keeping the vector
     sum intact, and in line 230 the filtration $\mathcal{F}_0 = \sigma(\mathbf{u}_{0:H})$ makes
     $\mathbf{B}\mathbf{u}_{i-1}$ already $\mathcal{F}_0$-measurable (hence not conditionally
     zero-mean given $\mathcal{F}_{i-1}$).
  2. In `supplement.tex:168`, the appendix restatement of Theorem 4 omits the $p^2 L$ factor inside
     the truncation-bias square root (writing $\sqrt{p \lambda_{\max}(\mathbf{B}\mathbf{B}^\top +
     \boldsymbol{\Sigma}_w)\log(1/\delta)/(H-L)}$ instead of the $\sqrt{p^3 L \cdots}$ form proved
     in `main.tex:323` and `supplement.tex:465`).
- **Formalization**: In `Papers/arxiv_2510_16208/TruncationBias.lean` and
  `Papers/arxiv_2510_16208/GaussianVectorMartingale.lean`, the truncation-bias vector sum is split
  into the action-excitation part (conditioned on the filtration generated by past actions with
  future actions fixed) and the process-noise part (conditioned on all actions and past process
  noise), and bounded directly in Euclidean norm via a Gaussian Fubini–Jensen vector-matrix
  martingale inequality. This yields the explicit finite-sample bound in `main.tex:323` /
  `supplement.tex:465` with the $p^{3/2} \sqrt{L}$ scaling (`sysID_estimation_error_bound` in
  `Papers/arxiv_2510_16208/MainTheorems.lean`).

## Source & Attribution

- **Title**: *Explore-then-Commit for Nonstationary Linear Bandits with Latent Dynamics*
- **Author(s)**: Sunmook Choi, Yahya Sattar, Yassir Jedra, Maryam Fazel, Sarah Dean
- **Copyright**: Copyright © 2025 Sunmook Choi, Yahya Sattar, Yassir Jedra, Maryam Fazel, Sarah Dean (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.16208 (`arXiv:2510.16208v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled mathematical statements in `main.tex`
  and `supplement.tex` (`arXiv:2510.16208v1`) are formalized,
  including Propositions 1–2, 5–10, Lemmas 2–3, amended Appendix Lemma 1, Corollaries 1–2,
  Claims 1–3, Persistence of Excitation (Appendix Theorem 3), Theorem 4, Theorem 3,
  the rank-1 SDP equivalence and Goemans–Williamson rounding lower bound (Appendix Proposition 10),
  Sign-Iteration monotonicity, and a joint non-vacuity witness on the concrete $3 \times 3$
  Schur-stable benchmark system. Empirical simulation plots in Section 6 and Appendix Section 4.3
  are non-theorem experimental illustrations.
- **Repaired discrepancies**: Minor statement discrepancies in Appendix Lemma 1 (missing
  $\mathcal{F}_{t-1}$ conditioning), Proposition 6 (missing $\sqrt{L}$ Cauchy–Schwarz lag factor),
  and the truncation-bias proof (Appendix Section 2.3) are formally shown not to hold as stated via
  counterexample on genuine carriers in `Papers/arxiv_2510_16208/ErrataCounterexamples.lean` and
  repaired cleanly with all downstream theorems proved; see [Formalization Notes](#formalization-notes).

## Module Map

### Paper Modules (`Papers/arxiv_2510_16208/`)

- `Papers/arxiv_2510_16208.lean`: Public umbrella module re-exporting all paper declarations.
- `Papers/arxiv_2510_16208/Defs.lean`: Controlled latent linear dynamical system (Equation (1)),
  hypercube and vertex action sets (Equation (2)), block-Toeplitz matrices $M_T, S_T, \hat{M},
  \hat{S}$ (Equation (6)), Markov parameter matrix $G$, Kronecker covariates $\tilde{u}_t$, OLS
  estimator $\hat{G}$ (Equation (15)), Gelfand stability factor $\phi(A, \rho)$, system
  identification and persistence-of-excitation assumptions (Assumption 1), ETC regret decomposition
  $R_{1,T}, R_{2,T}, R_{3,T}$, SDP relaxation sets, and Sign-Iteration operators.
- `Papers/arxiv_2510_16208/ProblemFormulation.lean`: Latent-state unrolling, Proposition 1 and
  $\frac{1}{2}\lambda_{\max}(S_T)$ benchmark lower bound, Proposition 2, exploration zero expected
  reward and commit-phase objective (Equation (10)), OLS normal-equation optimality and error
  identity (Equation (16)), Appendix Lemma 2, Appendix Corollary 1, Appendix Proposition 5, and
  Appendix Corollary 2.
- `Papers/arxiv_2510_16208/RademacherMoments.lean`: Fourth-moment bound $m_4 = 9$ for Kronecker
  Rademacher covariates (Appendix Section 2.5) and Rademacher sub-Gaussianity lemmas.
- `Papers/arxiv_2510_16208/PersistenceExcitation.lean`: Persistence of excitation via
  $(L+1)$-strided window decoupling under bounded-norm and fourth-moment assumptions
  (Appendix Theorem 3), Rademacher sample complexity $N(p, L, \delta)$, and almost-sure asymptotic
  persistence of excitation (`IsPersistentlyExciting`).
- `Papers/arxiv_2510_16208/MartingaleBounds.lean`: Uniform directional conditional sub-Gaussian
  lifting and the repaired conditional vector Freedman inequality (Appendix Lemma 1).
- `Papers/arxiv_2510_16208/GaussianVectorMartingale.lean`: Gaussian Fubini–Jensen vector-matrix
  martingale norm concentration bound.
- `Papers/arxiv_2510_16208/TruncationBias.lean`: Appendix Claims 1–2 and the two-filtration
  truncation-bias norm concentration bound (Appendix Section 2.3).
- `Papers/arxiv_2510_16208/MultiplierReduction.lean`: Appendix Claim 3
  ($\lambda_{\max}(\tilde{U}) \le d(H-L)$) and inverse-Gram norm reduction.
- `Papers/arxiv_2510_16208/MultiplierProcess.lean`: High-probability self-normalized
  multiplier-process bounds for $\epsilon_{2,1}$ and $\epsilon_{2,2}$.
- `Papers/arxiv_2510_16208/RegretBounds.lean`: Appendix Lemma 3, Appendix Proposition 9, exact
  regret decomposition, Proposition 5, and repaired Proposition 6 (with $\sqrt{L}\,\epsilon$).
- `Papers/arxiv_2510_16208/OptimizationMethods.lean`: Rank-1 SDP equivalence (Equation (19)) and
  relaxation bound, Goemans–Williamson random hyperplane rounding lower bound for indefinite QUBO
  (Appendix Proposition 10), Sign-Iteration vertex invariance and monotone ascent (Section 6.2),
  and concrete $3 \times 3$ Schur-stable benchmark witness (Section 6.3).
- `Papers/arxiv_2510_16208/MainTheorems.lean`: Theorem 4, expected-reward bridge to
  `openLoopRegret`, finite-sample ETC regret bound, Theorem 3 ($\tilde{\mathcal{O}}(T^{2/3})$
  regret), and joint non-vacuity witness on the $3 \times 3$ Schur-stable benchmark system.
- `Papers/arxiv_2510_16208/ErrataCounterexamples.lean`: Counterexamples refuting unconditioned
  Appendix Lemma 1 and unscaled Proposition 6.

### Reusable Library Modules (`PaperLib/`)

- `PaperLib/Probability/Martingale/SelfNormalized.lean`: Positive-definite Loewner resolvent
  bounds and the Abbasi-Yadkori–Pál–Szepesvári (2011) self-normalized vector martingale
  concentration theorem (Appendix Theorem 6).
- `PaperLib/Optimization/Conic/HyperplaneRounding.lean`: Sheppard's bivariate Gaussian orthant
  angle formula, Goemans–Williamson constant $\alpha_{\mathrm{GW}}$, and indefinite QUBO hyperplane
  rounding lower bounds.
