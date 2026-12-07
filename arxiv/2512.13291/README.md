# A Non-Local Quenching System with Coupled and Uncoupled Singular Absorption Terms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sergio Junquera, *"A non-local quenching system with coupled and uncoupled
singular absorption terms"* (`arXiv:2512.13291v1`,
[`https://arxiv.org/abs/2512.13291`](https://arxiv.org/abs/2512.13291)).

## Scope and Verification Summary

All declarations live in `namespace Papers.arxiv_2512_13291` and compile with zero `sorry`s
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Unconditional Banach-space well-posedness**: Local existence, uniqueness, maximal
  continuation dichotomy (global existence or finite-time quenching with $\lim_{t \nearrow T}
  \min\{\min_{\overline{\Omega}} u(\cdot, t), \min_{\overline{\Omega}} v(\cdot, t)\} = 0$), and
  continuous dependence on initial data for system `(1.1)` on $C(\overline{\Omega},
  \mathbb{R})^2$ — cited in Section 1 of `arXiv:2512.13291v1` from `[AFJ]` (`arXiv:2503.23994`) —
  are proved unconditionally in [`WellPosednessNemytskii.lean`](Papers/arxiv_2512_13291/WellPosednessNemytskii.lean) and
  [`WellPosedness.lean`](Papers/arxiv_2512_13291/WellPosedness.lean) (`afjWellPosedness : AFJWellPosednessHypothesis`).
  Consequently, `Theorem 1.1`, `Theorem 1.2`, `Lemma 3.2(i)`, and all shooting and stationary
  results hold unconditionally without unproved well-posedness hypotheses.
- **Formalization notes and sharp repairs**: Three mathematical discrepancies identified in
  `arXiv:2512.13291v1` (`Theorem 1.1(iii)`, `Theorem 1.4(ii)–(iii)`, and `Theorem 1.4(iv)`) are
  accompanied by compiling counterexamples in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2512_13291/ErrataCounterexamples.lean) and proved in sharp corrected form in
  [`StationaryMain.lean`](Papers/arxiv_2512_13291/StationaryMain.lean), [`SimultaneousRates.lean`](Papers/arxiv_2512_13291/SimultaneousRates.lean),
  and [`SimultaneousLogRates.lean`](Papers/arxiv_2512_13291/SimultaneousLogRates.lean); see
  [Formalization Notes](#formalization-notes) below.

## Formalization Notes

This section records mathematical discrepancies identified in the compiled LaTeX source
`quenching_system_with_extra_terms_251021.tex` (`arXiv:2512.13291v1`,
Sergio Junquera, *"A non-local quenching system with coupled and uncoupled singular absorption
terms"*) under the paper's standing hypotheses ($\lambda, \mu, p, q, \alpha, \beta > 0$ on a
bounded connected open domain $\Omega \subset \mathbb{R}^N$), together with compiling Lean 4
counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2512_13291/ErrataCounterexamples.lean) and the sharp
statements proved unconditionally in the formalization.

### 1. Unrestricted Monotonicity of Stationary Solutions in Theorem 1.1(iii)

- **Source location (`arXiv:2512.13291v1`)**:
  `quenching_system_with_extra_terms_251021.tex:167` (Section 1, Theorem 1.1(iii);
  see also Section 3, lines 605–616).
- **Printed statement**:
  > *"Moreover, if $(w_1, z_1)$ and $(w_2, z_2)$ are stationary solutions of (1.1) for
  > $(\lambda_1, \mu_1)$ and $(\lambda_2, \mu_2)$ respectively with $\lambda_1 \le \lambda_2$ and
  > $\mu_1 \le \mu_2$, then $w_1(x) \ge w_2(x)$ and $z_1(x) \ge z_2(x)$ for every
  > $x \in \overline{\Omega}$."*
- **Mathematical discrepancy**: Under the paper's standing assumptions, stationary solutions are
  not unique for small $(\lambda, \mu) \in (0, \infty)^2$: near $(\lambda, \mu) = (0, 0)$ there
  exist both a maximal stationary solution $(w_{\lambda,\mu}^*, z_{\lambda,\mu}^*)$ (obtained as the
  uniform limit of the global solution starting from $(1, 1)$) and a strictly smaller positive
  stationary solution $(w_{\lambda,\mu}^{\mathrm{low}}, z_{\lambda,\mu}^{\mathrm{low}})$. Taking
  $(\lambda_1, \mu_1) = (\lambda_2, \mu_2) = (\lambda, \lambda)$,
  $(w_1, z_1) = (w_{\lambda,\lambda}^{\mathrm{low}}, z_{\lambda,\lambda}^{\mathrm{low}})$, and
  $(w_2, z_2) = (w_{\lambda,\lambda}^*, z_{\lambda,\lambda}^*)$ gives
  $w_1(x) < w_2(x)$ and $z_1(x) < z_2(x)$ everywhere on $\overline{\Omega}$. In the proof
  (lines 605–616), monotonicity is in fact derived for the family $(w_{\lambda,\mu}, z_{\lambda,\mu})$
  constructed as limits from initial data $(1, 1)$, i.e., the maximal stationary solutions.
- **Counterexample in Lean 4**:
  `Papers.arxiv_2512_13291.theorem1_1_iii_unrestricted_stationary_monotonicity_false` in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2512_13291/ErrataCounterexamples.lean) constructs an open 1D ball
  $\Omega = B_R(0) \subset \mathbb{R}^1$ with normalized Gaussian kernel $J_1$, exponents
  $p = q = \alpha = \beta = 1$, an explicit parameter $\lambda = \mu > 0$, and two stationary
  solutions $(w_1, w_1)$ and $(w_2, w_2)$ for $(\lambda, \lambda)$ satisfying
  $w_1(x) < w_2(x)$ for every $x \in \overline{\Omega}$.
- **Sharp repair formalized**: In [`StationaryMain.lean`](Papers/arxiv_2512_13291/StationaryMain.lean),
  `existence_dichotomy_stationary_quenching` states monotonicity under the hypothesis that
  $(w_1, z_1)$ is the maximal stationary solution for $(\lambda_1, \mu_1)$
  (`IsMaximalStationarySolution`, realized by the $(1, 1)$-limit in
  `unit_init_global_maximal_stationary`).

### 2. Sign Error in the Logarithmic Quenching Exponent in Theorem 1.4(ii)–(iii)

- **Source location (`arXiv:2512.13291v1`)**:
  `quenching_system_with_extra_terms_251021.tex:241–257` (Section 1, Theorem 1.4(ii)–(iii);
  proof in Section 5, lines 958–973).
- **Printed statement**:
  - For $p - \beta > 1 = q - \alpha$ (case (ii)):
    $$u(x_u(t), t) \sim (T - t)^{\frac{1}{1+\alpha}} |\log(T - t)|^{\frac{-p}{(1 - p - \beta)(1 + \alpha)}}, \qquad v(x_u(t), t) \sim |\log(T - t)|^{\frac{1}{1 - p + \beta}}$$
    (and identically at $x_v(t)$).
  - For $p - \beta = 1 < q - \alpha$ (case (iii)):
    $$u(x_u(t), t) \sim |\log(T - t)|^{\frac{1}{1 - q + \alpha}}, \qquad v(x_u(t), t) \sim (T - t)^{\frac{1}{1+\beta}} |\log(T - t)|^{\frac{-q}{(1 - q - \alpha)(1 + \beta)}}$$
    (and identically at $x_v(t)$).
- **Mathematical discrepancy**: In case (ii), Corollary 4.6 (line 716)
  gives $v^{1 - p + \beta}(x_u(t), t) \sim |\log u(x_u(t), t)| \sim |\log(T - t)|$. Raising both
  sides to the power $\frac{-p}{1 - p + \beta} = \frac{p}{p - 1 - \beta} > 0$ yields
  $v^{-p}(x_u(t), t) \sim |\log(T - t)|^{\frac{p}{p - 1 - \beta}}$, and integrating
  $u^{1+\alpha}(x_u(t), t) \sim \int_t^T |\log(T - s)|^{\frac{p}{p - 1 - \beta}}\,ds$ gives
  $$u(x_u(t), t) \sim (T - t)^{\frac{1}{1+\alpha}} |\log(T - t)|^{\frac{p}{(p - 1 - \beta)(1 + \alpha)}} = (T - t)^{\frac{1}{1+\alpha}} |\log(T - t)|^{\frac{-p}{(1 - p + \beta)(1 + \alpha)}}.$$
  Since $-p < 0$ and $1 - p - \beta < 0$ for $p - \beta > 1$ and $\beta > 0$, mistyping
  $1 - p + \beta$ as $1 - p - \beta$ in lines 958–967 produces the strictly smaller positive
  logarithmic exponent
  $$\frac{-p}{(1 - p - \beta)(1 + \alpha)} = \frac{p}{(p - 1 + \beta)(1 + \alpha)} > 0$$
  rather than the true exponent $\frac{p}{(p - 1 - \beta)(1 + \alpha)} > 0$ (for
  $(p, q, \alpha, \beta) = (3, 2, 1, 1)$, giving $|\log(T - t)|^{1/2}$ instead of
  $|\log(T - t)|^{3/2}$). Symmetrically, in case (iii), the denominator
  $(1 - q - \alpha)(1 + \beta)$ should be
  $(1 - q + \alpha)(1 + \beta) = -(q - 1 - \alpha)(1 + \beta)$.
- **Counterexamples in Lean 4**:
  `Papers.arxiv_2512_13291.theorem1_4_case_ii_printed_log_exponent_false` in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2512_13291/ErrataCounterexamples.lean) verifies for
  $(\lambda, \mu, p, q, \alpha, \beta) = (1, 1, 3, 2, 1, 1)$ ($p - \beta = 2 > 1 = q - \alpha$)
  and $T = 1/2$ that the true rate $(T - t)^{1/2} |\log(T - t)|^{3/2}$ and printed rate
  $(T - t)^{1/2} |\log(T - t)|^{1/2}$ are not asymptotically equivalent (`¬ AsympEquiv`).
  In addition, the PDE-carrier counterexamples
  `Papers.arxiv_2512_13291.theorem1_4_case_ii_printed_rate_false` (for
  $(\lambda, \mu, p, q, \alpha, \beta) = (1, 1, 3, 2, 1, 1)$) and
  `Papers.arxiv_2512_13291.theorem1_4_case_iii_printed_rate_false` (for
  $(\lambda, \mu, p, q, \alpha, \beta) = (1, 1, 2, 3, 1, 1)$) construct concrete quenching
  classical solutions $(u, v)$ on $\Omega = B_R(0) \subset \mathbb{R}^1$ with normalized Gaussian
  kernel $J_1$ refuting the printed Theorem 1.4(ii) and 1.4(iii) rates (`¬ AsympEquiv`).
- **Sharp repair formalized**: In [`SimultaneousLogRates.lean`](Papers/arxiv_2512_13291/SimultaneousLogRates.lean),
  `simultaneous_quenching_rate_case_ii`, `simultaneous_quenching_rate_case_iii`, and
  `simultaneous_quenching_rate` prove cases (ii) and (iii) with the true logarithmic exponents
  $\frac{p}{(p - 1 - \beta)(1 + \alpha)}$ and $\frac{q}{(q - 1 - \alpha)(1 + \beta)}$.

### 3. Omitted Uncoupled-Exponent Factors in Theorem 1.4(iv)

- **Source location (`arXiv:2512.13291v1`)**:
  `quenching_system_with_extra_terms_251021.tex:259–266` (Section 1, Theorem 1.4(iv);
  proof in Section 5, line 975).
- **Printed statement**: For $p - \beta = 1 = q - \alpha$,
  $$u(x_u(t), t) \sim (T - t)^{\frac{\lambda}{\lambda + \mu}}, \qquad v(x_u(t), t) \sim (T - t)^{\frac{\mu}{\lambda + \mu}}$$
  (and identically at $x_v(t)$).
- **Mathematical discrepancy**: When $p - \beta = 1 = q - \alpha$, Proposition 4.1
  gives $|\mu \ln u - \lambda \ln v| \le D$, so
  $v(x_u(t), t) \sim u(x_u(t), t)^{\mu / \lambda}$. Substituting this into
  $u_t(x_u(t), t) \sim -v^{-p}(x_u(t), t) u^{-\alpha}(x_u(t), t)$ gives
  $$u_t(x_u(t), t) \sim -u(x_u(t), t)^{-\left(\alpha + \frac{p\mu}{\lambda}\right)},$$
  and integrating from $t$ to $T$ yields
  $$u(x_u(t), t)^{1 + \alpha + \frac{p\mu}{\lambda}} = u(x_u(t), t)^{\frac{(1 + \alpha)\lambda + (1 + \beta)\mu}{\lambda}} \sim T - t$$
  (using $q = 1 + \alpha$ and $p = 1 + \beta$). Thus the true exponents are
  $$\frac{\lambda}{(1 + \alpha)\lambda + (1 + \beta)\mu} = \frac{\lambda}{q\lambda + p\mu} \quad\text{and}\quad \frac{\mu}{(1 + \alpha)\lambda + (1 + \beta)\mu} = \frac{\mu}{q\lambda + p\mu},$$
  which reduce to $\frac{\lambda}{\lambda + \mu}$ and $\frac{\mu}{\lambda + \mu}$ only when
  $\alpha = \beta = 0$ ($p = q = 1$), and strictly disagree for every $\alpha, \beta > 0$.
- **Counterexamples in Lean 4**:
  `Papers.arxiv_2512_13291.theorem1_4_case_iv_printed_exponent_false` in
  [`ErrataCounterexamples.lean`](Papers/arxiv_2512_13291/ErrataCounterexamples.lean) verifies for
  $(\lambda, \mu, p, q, \alpha, \beta) = (1, 1, 2, 2, 1, 1)$ and $T = 1/4$ that the true rate
  $(T - t)^{1/4}$ and the printed rate $(T - t)^{1/2}$ are not asymptotically equivalent
  (`¬ AsympEquiv`). In addition, the PDE-carrier counterexample
  `Papers.arxiv_2512_13291.theorem1_4_case_iv_printed_rate_false` constructs a concrete
  quenching classical solution $(u, v)$ on $\Omega = B_R(0) \subset \mathbb{R}^1$ with normalized
  Gaussian kernel $J_1$ and $(\lambda, \mu, p, q, \alpha, \beta) = (1, 1, 2, 2, 1, 1)$ refuting
  the printed Theorem 1.4(iv) rate $(T - t)^{1/2}$ (`¬ AsympEquiv`).
- **Sharp repair formalized**: In [`SimultaneousRates.lean`](Papers/arxiv_2512_13291/SimultaneousRates.lean)
  (`simultaneous_quenching_rate_case_iv`) and
  [`SimultaneousLogRates.lean`](Papers/arxiv_2512_13291/SimultaneousLogRates.lean) (`simultaneous_quenching_rate`), case
  (iv) is proved with the true exponents
  $\frac{\lambda}{(1 + \alpha)\lambda + (1 + \beta)\mu}$ and
  $\frac{\mu}{(1 + \alpha)\lambda + (1 + \beta)\mu}$.

## Module Structure

| Module | Role |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2512_13291/Defs.lean) | Domain `IsNonlocalDomain`, kernel `IsNonlocalKernel`, parameters `IsPosParams`, nonlocal operator `kernelOp` on $C(\overline{\Omega}, \mathbb{R})$, compactness, and spectral radius $< 1$ |
| [`Solutions.lean`](Papers/arxiv_2512_13291/Solutions.lean) | Classical solutions (`Definition 1.1`), stationary solutions, sub/supersolutions (`Definition 1.2`), spatial minima, quenching times/sets (`Definition 1.3`), and asymptotic equivalence |
| [`Comparison.lean`](Papers/arxiv_2512_13291/Comparison.lean) | Comparison principle (`Lemma 2.1`), linear cooperative comparison, and `AFJWellPosednessHypothesis` specification |
| [`WellPosednessNemytskii.lean`](Papers/arxiv_2512_13291/WellPosednessNemytskii.lean) | Smooth Nemytskii real-power calculus on `posContinuousCone`, Banach-space system field `afjSystemField`, trajectory equivalence, and local Lipschitz/norm bounds on positive boxes |
| [`WellPosedness.lean`](Papers/arxiv_2512_13291/WellPosedness.lean) | Unconditional Banach-space Picard–Lindelöf well-posedness (`afjWellPosedness : AFJWellPosednessHypothesis`), finite-endpoint quenching limit, uniqueness, and Grönwall continuous dependence |
| [`QuenchingCriteria.lean`](Papers/arxiv_2512_13291/QuenchingCriteria.lean) | Uniform upper bounds (`Corollary 2.2`), time monotonicity (`Corollary 2.3`), and finite-time quenching criterion (`Lemma 2.4`) |
| [`Stationary.lean`](Papers/arxiv_2512_13291/Stationary.lean) | Implicit function existence near $(0, 0)$ (`Lemma 2.5`), a priori bounds (`Lemma 3.1`), Dini convergence, and unconditional quenching propagation from $(1, 1)$ (`Lemma 3.2(i)`) |
| [`StationaryMain.lean`](Papers/arxiv_2512_13291/StationaryMain.lean) | Convergence of global $(1, 1)$-solutions (`Lemma 3.2(ii)`), maximality, and unconditional stationary/quenching dichotomy (`Theorem 1.1`) |
| [`Simultaneous.lean`](Papers/arxiv_2512_13291/Simultaneous.lean) | Primitive estimate (`Proposition 4.1`), boundedness remark (`Remark 4.2`), exponent dichotomy (`Lemma 4.3`, `Corollaries 4.4–4.6`) |
| [`Shooting.lean`](Papers/arxiv_2512_13291/Shooting.lean) | Admissible shooting family, continuity of quenching time, openness of one-sided quenching sets (`Lemmas 4.7–4.9`), and unconditional simultaneous vs. non-simultaneous quenching (`Theorem 1.2`) |
| [`QuenchingRates.lean`](Papers/arxiv_2512_13291/QuenchingRates.lean) | Danskin-type envelope differentiation a.e. and non-simultaneous quenching rates (`Theorem 1.3`) |
| [`SimultaneousRates.lean`](Papers/arxiv_2512_13291/SimultaneousRates.lean) | Simultaneous quenching rates in the supercritical regime $p - \beta > 1, q - \alpha > 1$ (`Theorem 1.4(i)`) and critical regime $p - \beta = 1 = q - \alpha$ (`Theorem 1.4(iv)`) |
| [`SimultaneousSubcriticalRates.lean`](Papers/arxiv_2512_13291/SimultaneousSubcriticalRates.lean) | Simultaneous quenching rates in the subcritical regime $p - \beta < 1, q - \alpha < 1$ (`Theorem 1.4(v)`) |
| [`SimultaneousLogRates.lean`](Papers/arxiv_2512_13291/SimultaneousLogRates.lean) | Simultaneous logarithmic quenching rates for $p - \beta > 1 = q - \alpha$ (`Theorem 1.4(ii)`), $p - \beta = 1 < q - \alpha$ (`Theorem 1.4(iii)`), and unified `Theorem 1.4` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2512_13291/ErrataCounterexamples.lean) | Compiling counterexamples to the printed statements of `Theorem 1.1(iii)`, `Theorem 1.4(ii)–(iii)`, and `Theorem 1.4(iv)` |

## Correspondence with `arXiv:2512.13291v1`

| Paper Item | Lean Declaration (`Papers.arxiv_2512_13291.*`) |
| :--- | :--- |
| Definition 1.1 (Classical solution) | `IsClassicalSolution` (`Solutions.lean`) |
| Definition 1.2 (Sub- and supersolutions) | `IsSubsolution`, `IsSupersolution` (`Solutions.lean`) |
| Definition 1.3 (Quenching time and quenching sets) | `Quenches`, `QuenchesComponent`, `quenchingSet`, `quenchingSetU`, `quenchingSetV`, `IsSimultaneousQuenching` (`Solutions.lean`) |
| Theorem 1.1 (Stationary solutions and quenching dichotomy) | `existence_dichotomy_stationary_quenching` (`StationaryMain.lean`) |
| Theorem 1.2 (Existence of simultaneous and non-simultaneous quenching) | `simultaneous_vs_nonsimultaneous_quenching` (`Shooting.lean`) |
| Theorem 1.3 (Non-simultaneous quenching rates) | `nonsimultaneous_quenching_rate` (`QuenchingRates.lean`) |
| Theorem 1.4 (Simultaneous quenching rates, cases (i)–(v)) | `simultaneous_quenching_rate_case_i`, `simultaneous_quenching_rate_case_iv` (`SimultaneousRates.lean`), `simultaneous_quenching_rate_case_v` (`SimultaneousSubcriticalRates.lean`), `simultaneous_quenching_rate_case_ii`, `simultaneous_quenching_rate_case_iii`, `simultaneous_quenching_rate` (`SimultaneousLogRates.lean`) |
| Lemma 2.1 (Comparison principle) | `comparison_principle` (`Comparison.lean`) |
| Corollary 2.2 (Uniform upper bound from initial data) | `solution_le_const_bound` (`QuenchingCriteria.lean`) |
| Corollary 2.3 (Monotonicity in time) | `timeDeriv_nonpos_of_init_nonpos` (`QuenchingCriteria.lean`) |
| Lemma 2.4 (Finite-time quenching for small initial data) | `finite_time_quenching_of_small_point` (`QuenchingCriteria.lean`) |
| Lemma 2.5 (Stationary solutions near $(\lambda, \mu) = (0, 0)$) | `exists_stationarySolution_near_zero` (`Stationary.lean`) |
| Lemma 3.1 (A priori bounds and non-existence of stationary solutions) | `global_solution_eventually_le_one`, `stationarySolution_bounds`, `no_stationarySolution_of_ge_one` (`Stationary.lean`) |
| Lemma 3.2 (Behaviour of solutions starting from $(1, 1)$) | `unit_init_quenching_implies_all_quench` (`Stationary.lean`), `unit_init_global_converges_to_stationary`, `unit_init_global_maximal_stationary` (`StationaryMain.lean`) |
| Proposition 4.1 (Primitive energy estimate) | `primitivePsi`, `key_primitive_estimate` (`Simultaneous.lean`) |
| Remark 4.2 (Boundedness of $\Psi_r$ for $r < 1$) | `primitivePsi_bounded_of_lt_one` (`Simultaneous.lean`) |
| Lemma 4.3 (Quenching dichotomy for $p - \beta \ge 1$ or $q - \alpha \ge 1$) | `quenching_dichotomy_ge_one` (`Simultaneous.lean`) |
| Corollary 4.4 (Simultaneous quenching exponent dichotomy) | `simultaneous_quenching_exponent_dichotomy` (`Simultaneous.lean`) |
| Corollary 4.5 (Non-simultaneous quenching point exponents) | `nonsimultaneous_quenching_point_exponents` (`Simultaneous.lean`) |
| Corollary 4.6 (Asymptotic equivalence along sequences) | `simultaneous_sequence_asymptotics` (`Simultaneous.lean`) |
| Lemma 4.7 (Non-emptiness of one-sided quenching sets) | `shootingSets_nonempty` (`Shooting.lean`) |
| Lemma 4.8 (Continuity of the quenching time along the shooting curve) | `continuous_shootingQuenchingTime` (`Shooting.lean`) |
| Lemma 4.9 (Openness of one-sided quenching sets) | `shootingSets_open` (`Shooting.lean`) |

## Source & Attribution

- **Title**: *A non-local quenching system with coupled and uncoupled singular absorption terms*
- **Author / Creator**: Sergio Junquera
- **Copyright Notice**: Copyright © 2025 Sergio Junquera
- **Source**: [`https://arxiv.org/abs/2512.13291`](https://arxiv.org/abs/2512.13291) (`arXiv:2512.13291v1`)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/),
  legal code at
  [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is without
  warranties of any kind, as set forth in Section 5 of the CC BY 4.0 Legal Code
  ([`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an
  AI-generated adaptation of the original LaTeX preprint (`arXiv:2512.13291v1`), translating and
  formalizing its mathematical definitions, theorem statements, and proofs in Lean 4, together
  with the sharp repairs documented under [Formalization Notes](#formalization-notes).
- **Non-Endorsement Notice**: Neither Sergio Junquera nor arXiv endorses this formalization or its
  creators.
