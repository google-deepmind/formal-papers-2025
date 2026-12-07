# Global stabilization of the planar Ricker system with noisy PBC (`arXiv:2512.10919v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Elena Braverman and Alexandra Rodkina, *Global stabilization of the
planar Ricker system with noisy PBC* (`arXiv:2512.10919v1`, 2025-12-11), compiling cleanly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records mathematical and typographical discrepancies observed in the compiled LaTeX
source `Pl_Rick_Dec_9_2025_0213_R1_clean.tex` of
Elena Braverman and Alexandra Rodkina, *Global stabilization of the planar Ricker system with
noisy PBC* (`arXiv:2512.10919v1`, 2025-12-11), together with the corresponding counterexamples
and amended formulations formalized under standard Lean axioms in `Papers/arxiv_2512_10919/`.

### 1. Missing `x` factor in Eq. (6) (Section 1, line 167)

- **Source statement**: Line 167 displays the second component of $T_{\alpha,\beta}(U)$ as
  `y [(1 - β) exp{s - b - y} + β]`.
- **Issue**: The factor `x` in `-bx` is omitted (for any parameter choice with $b > 0$ and
  $x \ne 1$, the printed expression differs from $g(\beta, x, y)$). Compare Eq. (4)
  on line 148, which defines $g(\beta, x, y) = y[(1 - \beta)e^{s - b x - y} + \beta]$.
- **Formalization**: `RickerParams.g` and `RickerParams.pbcMap` (`Defs.lean`) use the intended
  expression $y[(1 - \beta)e^{s - b x - y} + \beta]$ from Eq. (4).

### 2. Lemma 2.1, Eq. (15), and Appendix Section 8.4

- **Lemma 2.1(b) (line 292)**: States $H_2(\beta) < s$ for $\beta > \beta_2$ before the condition
  $s > 2$ is introduced in Section 2.2 (line 380). Under the standing coexistence hypotheses
  (7), `lem_locmax_b_counterexample` (`InvariantSet.lean`) exhibits
  $(r, s, a, b) = (1, 3/2, 1/2, 1/2)$ and $\beta = 1/2 > \beta_2$ with $H_2(\beta) > s$.
  `RickerParams.lem_locmax_b` explicitly assumes $2 < P.s$ and $\beta \in (\max\{\beta_2, 0\}, 1)$.
- **Lemma 2.1(f) (line 300)**: Prints $H_1(\alpha) < s$ for $\alpha > \alpha_2$ instead of
  $H_1(\alpha) < r$. Even when $r > 2$ and $s > 2$, `lem_locmax_f_counterexample`
  (`InvariantSet.lean`) exhibits $(r, s, a, b) = (10, 3, 1/5, 1/4)$ and
  $\alpha = (\alpha_2 + 1)/2 \in (\alpha_2, 1)$ with $H_1(\alpha) = 6 > 3 = s$.
  `RickerParams.lem_locmax_f` proves the sharp bound $H_1(\alpha) < r$ for $r > 2$ and
  $\alpha \in (\alpha_2, 1)$.
- **Eq. (15) (lines 387, 396)**: Prints $\beta_2 = (e^{s-1} - s)/(e^{r-1} - 2)$ with
  denominator $e^{r-1} - 2$ instead of $e^{s-1} - 2$ from Eq. (13) (line 272).
  `RickerParams.beta2` (`InvariantSet.lean`) uses $e^{s-1} - 2$.
- **Appendix Section 8.4 (lines 2411–2419)**: In the proof of Lemma 2.4(c),
  $\Delta_1 := (1 - \bar\alpha)\mathcal{H}_1(\underline\alpha)[1 - e^{r - \mathcal{H}_1(\underline\alpha)}]$
  is claimed positive from $\mathcal{H}_1(\underline\alpha) \ge r$. Whenever
  $\underline\alpha \ge \alpha_2$, $\mathcal{H}_1(\underline\alpha) = r$, giving $\Delta_1 = 0$
  (and making $\bar m_1$ undefined). `RickerParams.lem_Tninvar_c_uniform` and
  `RickerParams.lem_Tninvar_c` (`InvariantSet.lean`) establish finite-time entry into
  $D_{\underline\alpha, \underline\beta}(h)$ across the entire range
  $\underline\alpha \in (\tilde\alpha, 1)$, $\underline\beta \in (\tilde\beta, 1)$ by estimating
  descent directly on $(r, \mathcal{H}_1(\underline\alpha)]$ and above $\mathcal{H}_1(\underline\alpha)$.

### 3. Remark claiming `\beta_* = 0` when `q < 2` (Section 3.1, line 725)

- **Source statement**: Line 725 asserts that $\beta_* = 0$ whenever $q < 2$, leaving no lower
  restriction on $\beta$.
- **Counterexample**: Using the paper's Example 6.1 parameters $(r, s, a, b) = (3, 5/2, 1/2, 1/2)$
  and $\alpha = 0.36 > \alpha_* = 1/7$, `RickerParams.example61_betaStar_pos` (`LocalStability.lean`)
  verifies $q = 4/3 < 2$, yet $\beta_*(0.36) = 3/22 > 0$, and at $\beta = 0.132 < 3/22$,
  `condIFFPBC`, `IsSchurStable`, and `IsDiscreteLyapunovStable` all fail.
- **Formalization**: `RickerParams.lem_locstPBCpar_b` (`LocalStability.lean`) establishes
  `condIFFPBC` on $(\alpha_*, 1) \times (\beta_*(\alpha), 1)$ using the exact formula
  $\beta_*(\alpha) = \max\{1 - g(p_\alpha)/q, 0\}$ without dropping positive values when $q < 2$.

### 4. Marginal vs. joint positivity in Assumption 2 and Lemma 5.3 (Section 5.1, lines 1181–1232)

- **Source statement**: Assumption 2 (lines 1181–1185) assumes only separate marginal
  positivity $\mathbb{P}(\xi_n \in (1 - \varepsilon, 1]) > 0$ and
  $\mathbb{P}(\chi_n \in (1 - \varepsilon, 1]) > 0$ for each $\varepsilon > 0$, without specifying
  joint positivity or independence between the two coordinates $\xi_n$ and $\chi_n$ at step $n$
  (compare lines 1707–1708, where $\chi = \xi$ is explicitly permitted). Lemma 5.3
  (lines 1225–1232) concludes almost sure existence of a block of consecutive
  steps with $(\xi_{\mathcal{N} + i}, \chi_{\mathcal{N} + i}) \in (1 - \varepsilon, 1]^2$.
- **Counterexample**: `lem_topor_marginal_counterexample` (`StochasticPreliminaries.lean`) exhibits
  i.i.d. Rademacher pairs $(\xi_n, \chi_n)$ with $\chi_n = -\xi_n$: both marginals take $+1$ with
  probability $1/2 > 0$, satisfying `NoiseAssumptions2`, yet the joint upper-right event
  $(\xi_n, \chi_n) \in (1/2, 1]^2$ has probability $0$.
- **Formalization**: `NoiseAssumptions2Joint` (`StochasticPreliminaries.lean`) strengthens
  marginal positivity to joint upper-right corner positivity
  $0 < \nu((1 - \varepsilon, 1] \times (1 - \varepsilon, 1])$, which holds whenever `NoiseAssumptions2`
  is paired either with `IndepFun (ξ 0) (χ 0) μ` (`NoiseAssumptions2Joint.of_indep_noise2`) or
  with shared noise $\chi = \xi$ (`NoiseAssumptions2Joint.of_noise2_eq`), yielding `lem_topor`.

### 5. Missing exponent in the Taylor remainder bound (Section 5.2, line 1315) and backward suffix estimate in Appendix Section 8.9 (line 2791)

- **Taylor remainder bound (Section 5.2, line 1315)**: Prints $\|\hat G_n\| \le \hat C \|Y\|$ (omitting the
  quadratic exponent on $\|Z_n\|^2$), whereas the Taylor expansion on line 1291 yields
  quadratic remainder decay. `RickerParams.exists_uniform_pbcRemainder_bound` (`StochasticLocal.lean`)
  proves the quadratic bound $\hat M \|e(Z)\|^2$ for any norm on $\mathbb{R}^2$.
- **Appendix Section 8.9 (lines 2774–2794)**: Claims the backward
  sliding-suffix estimate $\prod_{j=0}^i \|J(n + 1 - j)\| \le e^{-i\nu/2}$ for $i \ge N$ by
  applying the forward prefix estimate from $0$. The prefix-event hypothesis
  gives only a wide forward prefix band $(-3\nu/2) r \le S_r \le (-\nu/2) r$,
  which cannot prevent positive suffix sums $S_{n+1} - S_{n-i}$.
  `backward_log_sum_not_implied_by_forward_prefix_bounds` (`StochasticLocal.lean`) gives an explicit
  sequence with nonpositive entries satisfying the literal prefix band whose backward suffix sum is
  strictly positive ($+i\nu/2 > 0$). `RickerParams.exists_exp_decay_of_log_sum_bounds`,
  `RickerParams.lem_locKolmtauk`, and `RickerParams.thm_locKolm` (`StochasticLocal.lean`) repair
  the induction by tightening the Kolmogorov SLLN prefix band to $(-\nu \pm \varepsilon) r$ with
  $\varepsilon = \mu_{\mathrm{rate}} / 4$ and $\mu_{\mathrm{rate}} = \min\{1, \nu / 4\}$.

### 6. Bounded stopping time and boundary initial states in Theorem 5.7 (Section 5.3, lines 1466–1530)

- **Uniformly bounded stopping time (lines 1469, 1507, 1528)**: Theorem 5.7(a)
  and the stopping-time definition in Section 5.3 claim a deterministically bounded random moment
  $\tau \le N(\delta)$ hitting $B(\delta, K)$ a.s., invoking $\bigcup_{j=0}^S \Omega_j = \Omega$ on line 1507. For any
  i.i.d. noise assigning positive probability to a non-target state, arbitrary-length bad prefixes
  occur with positive probability. `thm_globstabst0_bounded_tau_counterexample`
  (`NoisyGlobalWitnesses.lean`) exhibits $(r, s, a, b) = (4, 4, 1/10, 1/10)$,
  $(\alpha, \beta, \ell, \bar\ell) = (1/2, 1/2, 3/10, 3/10)$, independent Rademacher noise,
  $u_0 = (1, 1) \in D_{0,0}$, and $\delta = 1/12$ such that for every $N \in \mathbb{N}$,
  $\mathbb{P}(\forall k \le N,\; \delta \le \|U_k - K\|) > 0$.
- **Boundary points of $D_{\tilde\alpha, \tilde\beta}$ (line 1466)**: Theorem 5.7
  takes $(x_0, y_0) \in D_{\tilde\alpha, \tilde\beta}$ (and the proof assumes
  $(x_0, y_0) \in D_{\tilde\alpha, \tilde\beta}(h)$ in lines 1509–1523). When $\tilde\alpha > 0$,
  $\mathcal{H}_1(\tilde\alpha) = s/b$, so $c_2(\tilde\alpha) = 0$ and
  $\underline c_2(\tilde\alpha, \tilde\beta) = 0$, placing $(p, 0)$ inside
  $D_{\tilde\alpha, \tilde\beta}$. `thm_globstabst0_boundary_counterexample`
  (`NumericalExamples62_63.lean`) shows that for Example 6.1 parameters and
  $(\alpha, \beta, \ell, \bar\ell) = (0.458, 0.2, 0.01, 0.1)$, $u_0 = (p, 0) \in D_{\tilde\alpha, \tilde\beta}$
  satisfies all remaining conditions of Theorem 5.7, yet $U_n(1) = 0$ for every
  $n \in \mathbb{N}$ and trajectories never converge to $K$.
- **Formalization**: `RickerParams.thm_globstabst0_a` and `RickerParams.thm_globstabst0_b`
  (`NoisyGlobalStability.lean`) assume strict initial positivity $\forall i,\, 0 < u_0(i)$ and use
  the almost-surely finite stopping time `RickerParams.firstHitBall` rather than a uniformly
  bounded $\tau$.

### 7. Comparison of $\mathcal{A}$ and $\mathcal{B}$ for equal controls (Section 5.4, line 1590; Appendix Section 8.10, lines 2824–2828)

- **Source statement**: Line 1590 asserts that $\mathcal{A} > \mathcal{B}$ is possible when
  $a \ne b$, and Appendix Section 8.10 (lines 2824–2828) tests
  $a = 0.5$, $b = 0.7$, $q = 0.9 p$, writing $2 p (1 + a) = 1.33 p < 3.026 p$ on line 2826 to claim
  $\mathcal{A} > \mathcal{B}$.
- **Counterexample & proof**: In fact $2 p (1 + 0.5) = 3 p$ (not $1.33 p$); while $3 p$ alone is
  still smaller than $(1.9 + \sqrt{1.27}) p \approx 3.02694 p$, the second branch in
  $\mathcal{B} = \max\{1 - 2 / (p(1 + a)),\, 1 - 2 / (q(1 + b))\}$ satisfies
  $2 q (1 + b) = 2 (0.9 p)(1.7) = 3.06 p > (1.9 + \sqrt{1.27}) p$, giving
  $\mathcal{B} = 1 - 4 / (3.06 p) > \mathcal{A}$ at those parameters.
  `RickerParams.scriptA_le_scriptB` (`EqualControls.lean`) proves $\mathcal{A} \le \mathcal{B}$
  unconditionally for every `RickerParams`, `RickerParams.scriptA_lt_scriptB_iff` characterizes
  $\mathcal{A} < \mathcal{B} \iff p(1 + a) \ne q(1 + b)$, and
  `RickerParams.appendix810_scriptA_lt_scriptB` proves $\mathcal{A} < \mathcal{B}$ across the entire
  Appendix 8.10 parameter family.

### 8. Numerical values and figure captions in Section 6

- **Example 6.1(1) $\rho_2$ value (lines 1638, 1644, 1646)**: Reports $\rho_2 = 0.2249$ for
  $(e^{0.5} - 1)/(e^{0.5} + 1)$ and claims global stability for $\alpha > 0.46$ and
  $\beta > 0.2249$. Actually $\rho_2 \in (0.2449, 0.2450)$ (`example61_det_global_thresholds`),
  and `example61_rho2_typo_lyap_counterexample` (`NumericalExamples61Det.lean`) exhibits
  $(\alpha, \beta) = (0.47, 0.23)$ and $u = (10^{-4}, 7/4) > 0$ where
  $\Delta V_{0.47, 0.23}(u) > 0$.
- **Figure 1 filename and text vs. caption (lines 1651, 1689–1690, 1724–1740)**:
  Figure 1 includes `ex_2_no_noise_al_0_34_bet_0_2*.pdf`, whereas text (lines 1651, 1689) and
  caption (line 1737) specify $\alpha = 0.34$, $\beta = 0.1$; additionally, line 1690 prints
  $(\ell, \bar\ell) = (0.12, 0.08)$ whereas the Figure 1 caption (line 1740) and filename (line 1727)
  use $(0.2, 0.08)$. `example61_fig1_filename_stability` (`NumericalExamples61Det.lean`) shows
  $(0.34, 0.2)$ is locally asymptotically stable, `example61_unstable_deterministic_points` shows
  $(0.34, 0.1)$ is unstable, and `example61_2a_below_threshold_spectral_norm_ge`
  (`NumericalExamples61Stoch.lean`) verifies that direct spectral-norm evaluation fails at
  $(0.34, 0.1)$ for all four noise pairs $(0.08, 0.02)$, $(0.12, 0.05)$, $(0.12, 0.08)$, and
  $(0.2, 0.08)$.
- **Example 6.3 controls and equilibrium caption (lines 1878, 1901, 1906)**: Line 1878 specifies
  $\alpha = 0.3$, $\beta = 0.45$, whereas the Figure 5 caption (line 1901)
  specifies $\alpha = 0.35$, $\beta = 0.45$, and line 1906 prints $(7/3, 4/3)$ for the coexistence
  equilibrium instead of $(5/4, 7/2)$. `example63_thresholds_and_instability`
  (`NumericalExamples62_63.lean`) verifies $K = (5/4, 7/2) \ne (7/3, 4/3)$ and proves
  deterministic instability at both $(0.3, 0.45)$ and $(0.35, 0.45)$.

## Source & Attribution

- **Title**: *Global stabilization of the planar Ricker system with noisy PBC*
- **Author(s)**: Elena Braverman, Alexandra Rodkina
- **Copyright**: Copyright © 2025 Elena Braverman, Alexandra Rodkina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.10919 (`arXiv:2512.10919`, version `arXiv:2512.10919v1`);
  arXiv math.DS (`Pl_Rick_Dec_9_2025_0213_R1_clean.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Scope

- **Faithfulness & Amended Claims**: Every mathematical definition, lemma, proposition,
  theorem, corollary, remark, and numerical example in `arXiv:2512.10919v1` is formalized on
  canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers inside
  `namespace Papers.arxiv_2512_10919`. Empirical numerical simulation plots in Figures 1–5 are
  non-theorem illustrations, while all stability, threshold, norm, and parameter claims stated in
  Section 6 and Figure captions are formally verified. Discrepancies in the compiled source text
  (together with explicit Lean counterexamples and sharp amended formulations) are documented in
  `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2512_10919.lean` — Root export importing all modules of the paper.
- `Papers/arxiv_2512_10919/Defs.lean` — Standing competition parameters `RickerParams`,
  equilibrium $K = (p, q)$, maps $T$, $T_{\alpha,\beta}$, Jacobian $J_{\alpha,\beta}$, and
  non-autonomous trajectories `varTrajectory` (Section 1).
- `Papers/arxiv_2512_10919/InvariantSet.lean` — Thresholds $\alpha_1, \alpha_2, \beta_1, \beta_2$,
  $\tilde\alpha, \tilde\beta$, upper bounds $\mathcal{H}_1, \mathcal{H}_2$, invariant rectangles
  $D_{\alpha,\beta}$ and $D_{\alpha,\beta}(h)$, Lemmas 2.1–2.4, Appendix Sections 8.1–8.4, and
  counterexamples for Lemma 2.1(b),(f).
- `Papers/arxiv_2512_10919/Lyapunov.lean` — Auxiliary functions $\kappa, \nu, \Phi, \Psi$,
  quadratic Lyapunov function $V$, one-step difference $\Delta V_{\alpha,\beta}$, thresholds
  $\rho_1, \rho_2$, Lemma 4.1 (`lem_alphaLyap`), Lemma 4.2 (`lem_XYxy`), Remark 1,
  and Appendix Section 8.7.
- `Papers/arxiv_2512_10919/Linearization.lean` — Fréchet derivative $D T_{\alpha,\beta}(u)$ on
  $\mathbb{R}^2$, Jacobian evaluation at $K$, and uniform quadratic Taylor remainder bound.
- `Papers/arxiv_2512_10919/LocalStability.lean` — Jury-type condition `condIFFPBC`, eigenvalues
  `pbcEigenvalueMin`/`Max`, constant-control thresholds $\alpha_*, \beta_*(\alpha)$, Lemma 3.1,
  Corollary 3.2, Appendix Section 8.5, and refutation of $\beta_* = 0$ for $q < 2$.
- `Papers/arxiv_2512_10919/VariableControlStability.lean` — Operator conjugation `conjCLM`, exact
  $2 \times 2$ formulas for $\ell^\infty$, $\ell^1$, and $\ell^2$ norms, Lemma 3.3
  (`lem_locstabst1_var`), the other-norms remark, and Appendix Section 8.6.
- `Papers/arxiv_2512_10919/EqualControls.lean` — Uncontrolled eigenvalues
  $\lambda_{\min}, \lambda_{\max}$, equal-control thresholds $\mathcal{A}, \mathcal{B}$, proof
  of $\mathcal{A} \le \mathcal{B}$ unconditionally, Appendix Section 8.10 refutation, and
  Example 6.2 eigenvalue setup (`example62_eigenvalues`).
- `Papers/arxiv_2512_10919/GlobalStability.lean` — Thresholds $\eta_1, \eta_2$, explicit step
  bounds `stepsBound`/`stepsBoundDh`, Lemma 4.3 (`lem_stepsconsta`), Theorem 4.4 (`thm_glstab`),
  Appendix Section 8.8, and joint non-vacuity witness `exists_thm_glstab_witness`.
- `Papers/arxiv_2512_10919/StochasticPreliminaries.lean` — Noise models `NoiseAssumptions1`,
  `NoiseAssumptions2`, `NoiseAssumptions2Joint`, `stochFiltration`, `stochTrajectory`,
  Kolmogorov SLLN (`lem_Kolm`, `cor_Kolm1`), joint Borel–Cantelli hitting (`lem_topor`) +
  marginal counterexample, Lemma 5.4 (`lem_locstabst0`), and Remark 2.
- `Papers/arxiv_2512_10919/StochasticLocal.lean` — Stochastic Taylor remainder bound (Section 5.2),
  negative expected log-norm criterion (`thm_locKolm`), Appendix Section 8.9 refutation
  (`backward_log_sum_not_implied_by_forward_prefix_bounds`), and repaired shifted SLLN induction
  (`lem_locKolmtauk`).
- `Papers/arxiv_2512_10919/NoisyGlobalStability.lean` — Stochastic-global control condition
  (Section 5.3), first-hitting stopping time `firstHitBall`, amended Theorem 5.7
  (`thm_globstabst0_a`, `thm_globstabst0_b`, `thm_globstabst0`), and deterministic attraction
  Corollary 5.8 (`cor_globstabst0`).
- `Papers/arxiv_2512_10919/NoisyGlobalWitnesses.lean` — Product and diagonal Rademacher models
  (`rademacherProd_*`, `rademacherDiag_*`), uniform bounded-$\tau$ refutation
  (`thm_globstabst0_bounded_tau_counterexample`), and joint witness `exists_thm_globstabst0_witness`.
- `Papers/arxiv_2512_10919/StochasticEqualControls.lean` — Simultaneous eigenvector diagonalization
  `eigenvectorMatrix`/`eigenvectorEquiv`, integral identity (Section 5.4), and equal-control
  Duhamel theorem `thm_locKolm_equalControls` / `thm_locKolm_equalControls_of_neg_one_lt_lambdaMax`.
- `Papers/arxiv_2512_10919/NumericalExamples61Det.lean` — Deterministic Example 6.1(1)
  thresholds, refutation of the $\rho_2 = 0.2249$ typo, unstable control points, and Figure 1
  filename check (`example61_fig1_filename_stability`).
- `Papers/arxiv_2512_10919/NumericalExamples61Stoch.lean` — Stochastic Example 6.1(2a) spectral-norm
  and 6.1(2b) maximum-norm stabilizations.
- `Papers/arxiv_2512_10919/NumericalExamples62_63.lean` — Example 6.2 equal-control stabilization
  (with direct operator-norm failure contrast), Example 6.3 thresholds and Figure 5
  checks, and boundary initial-state counterexample
  `thm_globstabst0_boundary_counterexample`.
