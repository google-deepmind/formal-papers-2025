# Tseng's Type Methods in Continuous and Discrete Time for Quasi-Variational Inequalities (`arXiv:2505.04102`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Lkhamsuren Altangerel's preprint *"Tseng's Type Methods in
Continuous and Discrete Time for Quasi-Variational Inequalities"* (`arXiv:2505.04102v1`), proved in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on statement discrepancies and algebraic typos identified in Lkhamsuren Altangerel,
*"Tseng's Type Methods in Continuous and Discrete Time for Quasi-Variational Inequalities"*
(`arXiv:2505.04102v1`, source date `2025-05-07` in
`SOURCE_LICENSE.txt`), compiled
source `Tseng_QVI_L.Altangerel_May.tex` (`\end{document}` at line 481).

### 1. Closed-endpoint hypotheses in Proposition 1 and Remark 2

- **Source location**: Section 2 (`Preliminaries`), Proposition 1 (line 101) and
  Remark 2 (line 109) in `Tseng_QVI_L.Altangerel_May.tex` (`arXiv:2505.04102v1`).
- **Note**: Proposition 1 states existence and uniqueness of a solution to `(QVI)` under the
  closed inequality
  $$0 \le l \le \frac{1}{\gamma(\gamma + \sqrt{\gamma^2 - 1})}, \qquad \gamma := \frac{L}{\rho} \ge 1,$$
  and Remark 2 states uniqueness under $0 \le l \le \frac{1}{\gamma}$. At $\gamma = 1$, both
  thresholds equal $1$, and taking $l = 1$ admits instances violating both existence and uniqueness.
- **Counterexamples (Lean)**:
  - Non-existence: [`prop1_closed_endpoint_no_sol`](Papers/arxiv_2505_04102/Preliminaries.lean)
    and [`remark2_closed_endpoint_no_sol`](Papers/arxiv_2505_04102/Preliminaries.lean)
    (wrapping `Optimization.not_exists_isQuasiVariationalInequalitySol_real_shift_one`) on
    $H = \mathbb{R}$, $F = \mathrm{id}$ ($L = \rho = \gamma = 1$), $K(x) = \{x + 1\}$
    (projection Lipschitz modulus $l = 1$, no $x$ satisfies $x \in K(x)$).
  - Non-uniqueness: [`prop1_closed_endpoint_nonunique`](Papers/arxiv_2505_04102/Preliminaries.lean)
    and [`remark2_closed_endpoint_nonunique`](Papers/arxiv_2505_04102/Preliminaries.lean)
    (wrapping `Optimization.isQuasiVariationalInequalitySol_real_singleton_self`) on
    $H = \mathbb{R}$, $F = \mathrm{id}$, $K(x) = \{x\}$ (projection Lipschitz modulus $l = 1$,
    every $x \in \mathbb{R}$ solves `QVI(K, F)`).
- **Amended statements**:
  - Strict Noor–Oettli bound $0 \le l < (\gamma(\gamma + \sqrt{\gamma^2 - 1}))^{-1}$:
    `Optimization.existsUnique_isQuasiVariationalInequalitySol` and
    [`prop1_existsUnique_qvi`](Papers/arxiv_2505_04102/Preliminaries.lean).
  - Strict inverse condition-number bound $0 \le l < 1 / \gamma$:
    `Optimization.eq_of_isQuasiVariationalInequalitySol_of_lt_inv_cond`,
    `Optimization.existsUnique_isQuasiVariationalInequalitySol_of_lt_inv_cond`, and
    [`remark2_existsUnique_qvi`](Papers/arxiv_2505_04102/Preliminaries.lean).

### 2. Unsatisfiable step-size condition, Lyapunov factor, and scaling sign in Theorem 3.2 and Remark 3

- **Source location**: Section 3 (`Dynamical system of the Tseng type`), Theorem 3.2 (lines
  211–241) and Remark 3 (lines 243–249) in `Tseng_QVI_L.Altangerel_May.tex` (`arXiv:2505.04102v1`).
- **Discrepancies**:
  1. Theorem 3.2 (line 213) assumes $(1 + \lambda L)(1 + \theta) < 2$, where
     $\theta = l + \sqrt{1 - 2\lambda\rho + \lambda^2 L^2}$. On every nontrivial Hilbert space,
     strongly monotone $L$-Lipschitz operators satisfy $0 < \rho \le L$, hence
     $1 - 2\lambda\rho + \lambda^2 L^2 \ge (1 - \lambda L)^2$, so $\theta \ge |1 - \lambda L|$ and
     $(1 + \lambda L)(1 + \theta) \ge (1 + \lambda L)(1 + |1 - \lambda L|) \ge 2$ for every
     $\lambda > 0$ and $l \ge 0$. The theorem hypothesis is therefore never satisfied on any
     nontrivial space.
  2. Line 237 rewrites $c\|x(t) - x^*\|^2$ as $c V(t)$ for $V(t) = \frac{1}{2}\|x(t) - x^*\|^2$
     instead of $2c V(t)$, and line 240 deduces norm decay $e^{\Lambda t}$ from
     $V(t) \le V_0 e^{\Lambda t}$ (which gives $e^{(\Lambda / 2) t}$). Also line 236 prints
     $\sqrt{1 - \lambda\rho + \lambda^2 L^2}$ in place of $\sqrt{1 - 2\lambda\rho + \lambda^2 L^2}$.
  3. Remark 3 (lines 243–249) states convergence for the time-rescaled system
     $\dot{x}(t) = \alpha(t) f(x(t))$ assuming $\alpha \in C([0, +\infty))$ and
     $\int_{t_0}^\infty \alpha(t)\,dt = +\infty$, without explicitly stating $\alpha(t) \ge 0$ on
     $[0, \infty)$. Nonnegativity $\alpha(t) \ge 0$ is necessary for the rescaled Lyapunov
     dissipation inequality $\dot{V}(t) \le -2 c \alpha(t) V(t)$ (negative $\alpha(t)$ reverses the
     sign of $\alpha(t)\langle x - x^*, f(x)\rangle$ and permits faster-than-bound growth), and is
     included as `hα_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ α t` in
     [`remark3_rescaled_tseng_converges`](Papers/arxiv_2505_04102/DynamicalSystem.lean).
- **Lean 4 counterexample and amended statement (Lean)**:
  - Unsatisfiability: [`two_le_one_add_mul_one_add_thetaConst`](Papers/arxiv_2505_04102/Preliminaries.lean)
    and [`thm32_hyp_unsatisfiable`](Papers/arxiv_2505_04102/DynamicalSystem.lean)
    prove $\neg ((1 + \lambda L)(1 + \theta) < 2)$ on every `[Nontrivial H]`.
  - Amended statements and witness: [`thm32_inner_tsengField_le`](Papers/arxiv_2505_04102/DynamicalSystem.lean),
    [`thm32_exp_converges`](Papers/arxiv_2505_04102/DynamicalSystem.lean),
    [`thm32_exponentiallyStable`](Papers/arxiv_2505_04102/DynamicalSystem.lean),
    [`thm32_stable`](Papers/arxiv_2505_04102/DynamicalSystem.lean), and
    [`remark3_rescaled_tseng_converges`](Papers/arxiv_2505_04102/DynamicalSystem.lean)
    establish unique existence of the QVI solution (derived directly from
    `0 < tsengContDecayRate L ρ l λ`), global exponential/time-rescaled decay and stability under
    $0 < \lambda L < 1$, and (in Remark 3) unique existence and universal convergence across all
    forward global ODE solutions on `[0, ∞)` when `0 ≤ α t`, inhabited on
    `EuclideanSpace ℝ (Fin 2)` in
    [`thm32_nontrivial_witness`](Papers/arxiv_2505_04102/DynamicalSystem.lean).

### 3. Unsatisfiable step-size conditions and algebra typos in Theorem 4.1, Remark 5, and Proposition 2

- **Source location**: Section 4 (`Discrete system of the Tseng type`), Theorem 4.1 (lines
  268–350), Remark 5 (lines 352–355), and Proposition 2 (lines 417–420) in
  `Tseng_QVI_L.Altangerel_May.tex` (`arXiv:2505.04102v1`).
- **Discrepancies**:
  1. Theorem 4.1 (line 270) assumes $(1 + \theta)(1 + \lambda L) < \sqrt{4 - l^2 + 2l} - 1$, and
     Proposition 2 (line 418) assumes $(1 + \theta)(1 + \lambda L) < 2\sqrt{1 - \beta^2 + \beta} - 1$.
     Because $4 - l^2 + 2l \le 5$ and $4(1 - \beta^2 + \beta) \le 5$, both right-hand sides are at
     most $\sqrt{5} - 1 < 2$, whereas $(1 + \theta)(1 + \lambda L) \ge 2$ on every nontrivial Hilbert
     space.
  2. In the proof of Theorem 4.1, line 302 writes $=$ in place of $\ge$ after substituting the
     upper bounds from lines 299–301, line 309 assumes
     $\mu := \frac{1}{2} - \frac{l^2}{2} - \theta + l - \lambda L - \lambda L\theta > 0$ before
     dividing by $\mu$ in line 315 (whereas
     $\mu = \frac{3 - l^2 + 2l}{2} - (1 + \theta)(1 + \lambda L) \le \frac{4}{2} - 2 = 0$ on
     every nontrivial Hilbert space), and line 334 prints exponent $n / 2$ instead of $(k + 1) / 2$.
  3. Remark 5 (line 354) writes $\sqrt{5} - 1 \approx 1.13$; the actual numerical value is
     $\sqrt{5} - 1 \approx 1.236 > 1.23$
     ([`remark5_delta_max_and_approx_erratum`](Papers/arxiv_2505_04102/DiscreteAlgorithm.lean)).
- **Lean 4 counterexample and amended statement (Lean)**:
  - Unsatisfiability: [`thm41_hyp_unsatisfiable`](Papers/arxiv_2505_04102/DiscreteAlgorithm.lean)
    and [`prop2_hyp_unsatisfiable`](Papers/arxiv_2505_04102/DiscreteAlgorithm.lean)
    refute both hypotheses on every `[Nontrivial H]`.
  - Amended statements and witnesses: [`thm41_one_step_contraction`](Papers/arxiv_2505_04102/DiscreteAlgorithm.lean),
    [`thm41_linear_convergence`](Papers/arxiv_2505_04102/DiscreteAlgorithm.lean),
    [`prop2_linear_convergence`](Papers/arxiv_2505_04102/DiscreteAlgorithm.lean),
    [`thm41_nontrivial_witness`](Papers/arxiv_2505_04102/DiscreteAlgorithm.lean),
    and [`prop2_nontrivial_witness`](Papers/arxiv_2505_04102/DiscreteAlgorithm.lean)
    establish unique existence of the QVI solution (derived directly from `tsengDiscRate < 1`)
    and linear convergence under $0 < \lambda L < 1$ and `tsengDiscRate L ρ l λ < 1`.

### 4. Typographical and threshold notes in Example 1

- **Source location**: Section 4, Example 1 (lines 357–388) and Figure 1 caption/text (line 389) in
  `Tseng_QVI_L.Altangerel_May.tex` (`arXiv:2505.04102v1`).
- **Notes**:
  1. Lines 367 and 373 print $\langle F(x) + F(y), x - y \rangle$ instead of
     $\langle F(x) - F(y), x - y \rangle$, and line 372 applies the mean value theorem to
     $|\sin x_k - \sin y_k| \ge -|x_k - y_k|$ rather than $\langle |\sin x| - |\sin y|, x - y \rangle$.
     The strong monotonicity conclusion $(\alpha - 1)\|x - y\|^2$ for $\alpha > 1$ holds as stated
     and is proved in [`ex1Operator_stronglyMonotone`](Papers/arxiv_2505_04102/DiscreteAlgorithm.lean).
  2. Line 387 invokes Proposition 1 with $l = \frac{1}{10}$ to conclude unique existence of the
     solution $x^* = 0$. For $\alpha = 2$ (as in line 389), $L = 3$ and $\rho = 1$ give $\gamma = 3$,
     whose Noor–Oettli threshold is $(3(3 + \sqrt{8}))^{-1} \approx 0.0572 < 0.1$, whereas the
     inverse condition-number threshold in Remark 2 is $\frac{1}{3} > 0.1$
     ([`ex1_alpha2_exceeds_noorOettli`](Papers/arxiv_2505_04102/DiscreteAlgorithm.lean)). Moreover, $0$ is indeed the
     unique solution of `QVI(K, F)` for all $\alpha > 1$ by direct variational verification
     ([`ex1_unique_sol`](Papers/arxiv_2505_04102/DiscreteAlgorithm.lean)), the discrete Tseng iteration converges linearly
     at $\alpha = 2, \lambda = 0.1$ via direct coordinatewise contraction
     ([`ex1_alpha2_disc_converges`](Papers/arxiv_2505_04102/DiscreteAlgorithm.lean)), and the repaired generic modulus
     satisfies `tsengDiscRate 3 1 (1 / 10) (1 / 5) < 1` at $\lambda = 0.2$
     ([`ex1_alpha2_tsengDiscRate_witness`](Papers/arxiv_2505_04102/DiscreteAlgorithm.lean)).

## Source & Attribution

- **Title**: *Tseng's Type Methods in Continuous and Discrete Time for Quasi-Variational Inequalities*
- **Author(s)**: Lkhamsuren Altangerel
- **Copyright**: Copyright © 2025 Lkhamsuren Altangerel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.04102 (`arXiv:2505.04102`, source version `v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical definitions, propositions, lemmas, theorems, remarks, and
  Example 1 from the compiled LaTeX source `Tseng_QVI_L.Altangerel_May.tex` (`\end{document}` at
  line 481). Because several convergence inequalities and closed-endpoint thresholds in the source
  are either refutable or unsatisfiable on nontrivial Hilbert spaces (see
  `## Formalization Notes`), those results
  are paired with formal refutations and non-vacuous amended statements with nontrivial witnesses on
  `EuclideanSpace ℝ (Fin 2)` and `ℓ²`. Figure 1 (the empirical MATLAB comparison plot referencing
  `comparison.png`, absent from the LaTeX source archive) is not formalized, though linear
  convergence at the corresponding parameters $\alpha = 2, \lambda = 0.1$ on $\ell^2$ is proved
  (`ex1_alpha2_disc_converges`).

## Module Map

| Source section | Lean module | Main results formalized |
|:--- |:--- |:--- |
| Reusable QVI theory | [`PaperLib/Optimization/QuasiVariationalInequality.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/QuasiVariationalInequality.lean) | `Optimization.IsQuasiVariationalInequalitySol`, `Optimization.hilbertProjection_vadd`, `Optimization.norm_hilbertProjection_vadd_sub_le`, `Optimization.existsUnique_isQuasiVariationalInequalitySol`, `Optimization.existsUnique_isQuasiVariationalInequalitySol_of_lt_inv_cond` |
| Section 2 (`Preliminaries`) | [`Preliminaries.lean`](Papers/arxiv_2505_04102/Preliminaries.lean) | `(QVI)`, Remark 1, `(VI)`, Definition 1, Proposition 1 & Remark 2 (strict Noor–Oettli and Nesterov–Scrimali unique existence + closed-endpoint counterexamples), Lemmas 2.1–2.3, algebraic lower bound `two_le_one_add_mul_one_add_thetaConst` |
| Section 3 (`Dynamical system of the Tseng type`) | [`DynamicalSystem.lean`](Papers/arxiv_2505_04102/DynamicalSystem.lean) | Definition 2 (`IsEquilibrium`, `IsStableEquilibrium`, `IsExponentiallyStableEquilibrium`), `tsengField` (`(6)`), Theorem 3.1 (Lipschitzness `(7)`, global uniqueness on `ℝ` and `[0, ∞)`), Theorem 3.2 (unsatisfiability + repaired exponential stability/convergence + `Fin 2` witness), Remark 3 (time-rescaled system) |
| Section 4 (`Discrete system of the Tseng type`) | [`DiscreteAlgorithm.lean`](Papers/arxiv_2505_04102/DiscreteAlgorithm.lean) | Scheme `(8)` (`tsengDiscStep`, `tsengDiscSeq`), Remark 4 (VI reduction), Theorem 4.1 (unsatisfiability + repaired linear convergence + `Fin 2` witness), Remark 5 (`4 - l^2 + 2l` maximum & `√5 - 1 > 1.23`), Example 1 on `ℓ²` (`ex1Operator`, `ex1Constraint`, `ex1Proj`, `ex1_unique_sol`, `ex1_alpha2_exceeds_noorOettli`, `ex1_alpha2_disc_converges`, `ex1_alpha2_tsengDiscRate_witness`), Lemma 4.2, Remark 6 (`2 * β` and sharp `β` bounds), Proposition 2 (unsatisfiability + repaired convergence + witness) |
