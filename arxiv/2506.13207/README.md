# Formalization of `arXiv:2506.13207v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Research on Optimal Control Problem Based on Reinforcement Learning under Knightian Uncertainty*
- **Author(s)**: Ziyu Li, Chen Fei, Weiyin Fei
- **Copyright**: Copyright © 2026 Ziyu Li, Chen Fei, Weiyin Fei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.13207 (`arXiv:2506.13207v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*Title and version note*: This formalization targets `document.tex`
(`arXiv:2506.13207v2`), whose compiled `\title` is *"Randomized Optimal Control Problem via
Reinforcement Learning under Knightian Uncertainty"* while the arXiv record metadata lists *"Research
on Optimal Control Problem Based on Reinforcement Learning under Knightian Uncertainty"*.

## Overview & Mathematical Scope

All declarations in `Papers/arxiv_2506_13207.lean` and `Papers/arxiv_2506_13207/*.lean` live inside
`namespace Papers.arxiv_2506_13207` and compile with zero `sorry`s under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems or open
conjecture assumptions.

The formalization builds on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`
(including `SingleWienerSpace`, `IsSublinearExpectation`, `IsMultiItoProcess`,
`densityDiffEntropy`, `densityRelEntropy`, `gaussianReal`, `gaussianPDFReal`, and
`ProbabilityMeasure`) to cover every sound mathematical definition, theorem, proposition, lemma,
and example in `arXiv:2506.13207v2`, together with standard-Lean-axiom disproofs (and proved
repairs where applicable) of four erroneous claims/formulas listed in
[Formalization Notes](#formalization-notes) (Remark 2 / Table I Mode B /
Table III / Fig. 3 discount-rate monotonicity, fixed-`x` Lemma 1 / Proposition 2 `(b) → (a)`,
Appendix A necessity `ρ > α`, and the literal algebraic factors in `(17)`–`(20)`, `(22)`, and
Table II):

1. **Credal $G$-Brownian motion and sublinear empirical laws** (Section II-A, II-B):
   Denis–Hu–Peng volatility-uncertainty scenario representation (`IsAdmissibleVolatility`,
   `gBrownianPath`), upper/lower expectations (`gUpperExp`, `gLowerExp`), capacity and quasi-sure
   validity (`gUpperCapacity`, `HoldsQuasiSurely`), Peng's sublinear expectation axioms, exact
   $G$-normal moments, and sublinear SLLN empirical interval laws (`(4)`–`(5)` and Section II-B).
2. **Controlled 1D $G$-SDEs and discounted $G$-Itô calculus**:
   strong pathwise uniqueness and Picard existence (`exists_isStrongGSDESolution`), maximal $L^2$
   running-supremum estimates, discounted quadratic and $C^2$ $G$-Itô formulas, Grönwall bounds,
   asymptotic transversality, and infinite-horizon $L^2$ integrability.
3. **General HJB variational problem and optimal Gibbs feedback** (Section II-C, Section III):
   $\varphi$-max-mean batch variance estimators, $G$-generators $G(\alpha)$ and
   $\widetilde{G}[\gamma]$, action probability densities $\mathcal{P}(U)$, Theorem 1 HJB
   characterization (`hjb_equation_iff_eq_log_gibbsPartition`), unique Gibbs/Boltzmann optimal
   policy, and qualitative ambiguity-averse/ambiguity-loving regime laws.
4. **Linear-quadratic (LQ) control, Riccati existence, and verification** (Section IV, Section V-A):
   Gaussian policy reduction (`(12)`–`(16)`), Knightian volatility modulation
   (`lqFeedbackVar_strictMono_σLow_of_pos`, `lqFeedbackVar_strictAnti_σHigh_of_neg`), algebraic
   HJB equivalence (`isExploratoryLQHJBRoot_iff_isNonExploratoryLQHJBRoot`), global existence and
   uniqueness of stabilizing concave Riccati roots (`existsUnique_stabilizing_riccati_root`), and
   exploratory/non-exploratory verification theorems (`proposition1_exploratory_lq_verification`,
   `proposition1_exploratory_lq_of_pos_def`, `nonExploratory_lq_verification`, avoiding the
   intermediate sign slip detailed in [Formalization Notes](#formalization-notes)).
5. **Global solvability equivalence, exploration cost, vanishing exploration, and indoor temperature
   model** (Section V-B, V-C, V-D, Appendices A–C):
   global-over-`x` Lemma 1 (`lemma1_global_iff`, `lemma1_global_admissible_iff`), Appendix A
   Grönwall sufficiency (`appendixA_alpha_sufficient`), Proposition 2 equivalence
   (`proposition2_equivalence`, `proposition2_of_pos_def`), Proposition 3 exploration cost
   `λ / (2 ρ)` (`proposition3_explorationCost_of_statementA`), Proposition 4 vanishing exploration in
   `ProbabilityMeasure ℝ` and value convergence (`proposition4_vanishing_exploration_of_statementB`),
   and well-posedness of the Appendix C indoor temperature LQ example
   (`indoorTemp_pos_def_and_open`, `indoorTemp_well_posed_all_figs`).

**Empirical simulation and prose-outlook boundary**: Numerical Monte Carlo sampling,
Kolmogorov–Smirnov and Anderson–Darling statistical hypothesis tests (Fig. 2), Jupyter plots
(Figs. 1–5) in Appendices B–C, and the Section VI informal outlook on future algorithm design lie
outside deductive theorem scope. The underlying Appendix C LQ model equations, their unique
Proposition 2–4 solutions across all simulated parameter ranges, the variance-vs.-uncertainty
behavior mentioned in Section VI, and the analytical variance trend in Fig. 3 are formally verified
or disproved as detailed below.

## Module Map

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2506_13207` | Umbrella | Re-exports all 12 submodules |
| `CredalGBrownian` | Section II-A, II-B | `VolatilityProcess`, `gUpperExp`, `gLowerExp`, `gUpperCapacity`, `HoldsQuasiSurely`, `sublinear_empiricalMean_scaled_interval_law` |
| `ControlledGSDE` | Section II-B, IV | `IsStrongGSDESolution`, `IsLipschitzGSDECoeff`, `exists_isStrongGSDESolution`, `gUpperExp_sq_sSup_le` |
| `DiscountedGIto` | Section III–IV, App. A | `integral_exp_neg_mul_quad_eq`, `ae_exp_neg_mul_contDiff_eq`, `tendsto_exp_neg_mul_gUpperExp_sq_zero` |
| `HJBOptimalPolicy` | Section II–III (Thm. 1) | `phiMaxMeanLowerVar`, `gUpperGen`, `gLowerGen`, `IsActionDensity`, `optimalFeedbackDensity`, `hjb_equation_iff_eq_log_gibbsPartition` |
| `LQAlgebra` | Section IV–V, Rem. 2 | `lqFeedbackVar_strictAnti_σHigh_of_neg`, `IsExploratoryLQHJBRoot`, `existsUnique_stabilizing_riccati_root`, `lqOptimalPolicyVar_strictMono_ρ`, `not_hjb_of_literal_displayed_eq18` |
| `LQAdmissibility` | Section II-B, IV | `TransversalityCondition`, `IsAdmissibleExploratoryLQControl`, `exploratoryLQValue`, `nonExploratoryLQValue` |
| `LQClosedLoop` | Section IV, V-A, App. A | `optimalGaussianFeedbackPolicy`, `optimalExploratoryControl`, `optimalExploratoryControl_admissible` |
| `LQVerification` | Section IV (Prop. 1), V-A | `proposition1_exploratory_lq_verification`, `proposition1_exploratory_lq_of_pos_def`, `nonExploratory_lq_verification` |
| `ClosedLoopStability` | Section V-B (Lemma 1) | `lemma1_global_iff`, `lemma1_global_admissible_iff`, `lemma1_of_pos_def` |
| `GronwallStability` | Section V-B, App. A | `appendixAAlpha`, `appendixA_alpha_sufficient`, `not_appendixA_alpha_necessary`, `lemma1_fixed_x_counterexample` |
| `ExplorationEquivalence` | Section V-B (Prop. 2) | `IsProp2StatementA`, `IsProp2StatementB`, `proposition2_equivalence`, `proposition2_of_pos_def` |
| `ExplorationCost` | Section V-C–D, App. B–C | `explorationCost`, `proposition3_explorationCost_of_statementA`, `proposition4_vanishing_exploration_of_statementB`, `indoorTemp_well_posed_all_figs`, `not_remark2_policyVar_decreasing_of_pos_def`, `indoorTemp_remark2_fig3_refutation` |

## Building & Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2506_13207'
```

## Formalization Notes

This document records statement discrepancies and algebraic slips observed while formalizing
`document.tex` (`arXiv:2506.13207v2`, *"Randomized Optimal Control
Problem via Reinforcement Learning under Knightian Uncertainty"*, Ziyu Li, Chen Fei, Weiyin Fei).
All counterexamples and repaired results below are formally proved in Lean 4 inside
`namespace Papers.arxiv_2506_13207` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with every disproof verified under all standing and local paper hypotheses. None of
the downstream results in the paper were left unformalized: Propositions 1–4 and Appendix C model
well-posedness do not depend on the `Remark 2` / `Fig. 3` monotonicity claim, fixed-`x`
`Lemma 1` / `Proposition 2`, `Appendix A` necessity $\rho > \alpha$, or literal `(18)`, and all
hold under the repaired algebraic HJB characterization (`IsExploratoryLQHJBRoot`,
`IsNonExploratoryLQHJBRoot`) and global-over-`x` formulation of Lemma 1 and Proposition 2.

---

### 1. Discount-Rate Monotonicity in Remark 2, Table I Mode B, and Fig. 3

* **Compiled source locations (`arXiv:2506.13207v2`)**:
  `document.tex:702–704` (Remark 2), `document.tex:1098` (Appendix B Table I Mode B),
  `document.tex:1169` (Appendix B Table III Verification Criteria),
  `document.tex:1260–1271` and `fig3.eps` (Appendix C.3).
* **Reported claim**:
  Remark 2, Table I Mode B, Table III, and Section C.3 state that increasing the discount rate
  $\rho > 0$ decreases the optimal Gaussian exploration variance
  $\sigma_2^2 = \lambda / (K - k_2 D^2 \overline{\sigma}^2)$, asserting
  $\partial\mathrm{Var}/\partial\rho < 0$, and Fig. 3 reports $\sigma^2 = 0.28$
  ($\sigma = 0.545$) at $\rho = 0.1$ versus $\sigma^2 = 0.07$ ($\sigma = 0.264$) at $\rho = 1.5$
  on the indoor temperature LQ system.
* **Discrepancy**:
  Under the standing positive-definiteness condition $K > 0$ and $M > I^2 / K$, the unique concave
  Riccati solution $k_2(\rho) < 0$ satisfies $k_2(\rho_1) < k_2(\rho_2) < 0$ whenever
  $0 < \rho_1 < \rho_2$. Consequently, $K - k_2(\rho) D^2 \overline{\sigma}^2$ strictly *decreases*
  in $\rho$ (for $D \neq 0$, $\overline{\sigma} \neq 0$), so for $\lambda > 0$ the optimal
  exploration variance $\sigma_2^2(\rho)$ strictly **increases** with $\rho$
  ($\partial\mathrm{Var}/\partial\rho > 0$): higher myopia lowers $|k_2|$, reduces the effective
  risk-adjusted control curvature $K - k_2 D^2 \overline{\sigma}^2$, and widens exploration.
  The reversed numerical trend in Fig. 3 traces back to the `ρ` factor in Table II `solve_hjb`
  (`document.tex:1134`; see Item 4 below).
* **Formal disproof and verified model check**:
  * `Papers.arxiv_2506_13207.riccati_root_strictMono_ρ` and
    `Papers.arxiv_2506_13207.lqOptimalPolicyVar_strictMono_ρ` (`LQAlgebra.lean`) prove strict
    monotonicity of $k_2(\rho)$ and $\mathrm{lqOptimalPolicyVar}$ across general concave LQ
    systems, and `Papers.arxiv_2506_13207.not_remark2_policyVar_decreasing_of_pos_def`
    (`ExplorationCost.lean`) directly refutes $\mathrm{Var}(\rho_2) \le \mathrm{Var}(\rho_1)$ under
    all standing positive-definite LQ assumptions ($0 < \underline{\sigma} \le \overline{\sigma}$,
    $0 < \rho_1 < \rho_2$, $K > 0$, $I^2/K < M$, $D \neq 0$, $\lambda > 0$).
  * `Papers.arxiv_2506_13207.indoorTemp_pos_def_and_open` and
    `Papers.arxiv_2506_13207.indoorTemp_well_posed_all_figs` (`ExplorationCost.lean`) verify
    joint standing non-vacuity and Propositions 2–4 across all Appendix C sweeps.
  * `Papers.arxiv_2506_13207.indoorTemp_remark2_fig3_refutation` (`ExplorationCost.lean`) proves
    on the exact Fig. 3 sweep ($\rho \in \{1/10, 3/10, 4/5, 3/2\}$, $\overline{\sigma} = 1$,
    $\lambda = 3/5$) that the true variance strictly increases with $\rho$, satisfies
    $\mathrm{Var}(1/10) < 1/14 < 77/1000 < \mathrm{Var}(3/2)$, and explicitly refutes
    $\mathrm{Var}(3/2) \le \mathrm{Var}(1/10)$ as well as $(0.28, 0.07)$.

---

### 2. Fixed-`x` Quantifier Scope in Lemma 1 and Proposition 2 `(b) → (a)`

* **Compiled source locations (`arXiv:2506.13207v2`)**:
  `document.tex:735–753` (Proposition 2), `document.tex:763–766` (Lemma 1), and
  `document.tex:894` (Appendix A: `"Throughout this proof, we let x be fixed"`).
* **Reported claim**:
  Holding an initial state $x$ fixed (`document.tex:894`), Lemma 1 asserts that
  (i) $\liminf_{T \to \infty} e^{-\rho T} \hat{\mathbb{E}}[(X_T^*)^2] = 0 \iff
  \liminf_{T \to \infty} e^{-\rho T} \hat{\mathbb{E}}[(x_T^*)^2] = 0$ and
  (ii) $\hat{\mathbb{E}}[\int_0^\infty e^{-\rho t}(X_t^*)^2\,dt] < \infty \iff
  \hat{\mathbb{E}}[\int_0^\infty e^{-\rho t}(x_t^*)^2\,dt] < \infty$, from which Proposition 2
  deduces `(a) ↔ (b)` at $x$.
* **Discrepancy**:
  Under the paper's standing hypothesis $M \ge 0, K > 0$ (`document.tex:446`), for fixed $x = 0$
  with $P = Q = 0$ and $\alpha_1 = 0$, the affine intercepts vanish ($A_2 = \mathcal{B}_2 = 0$), so
  the non-exploratory state $x_t^* \equiv 0$ vanishes almost surely regardless of the closed-loop
  growth rate $2 A_1 + \overline{\sigma}^2 \mathcal{B}_1^2$. In contrast, whenever $D \neq 0$, the
  exploratory diffusion adds the constant exploration-noise variance $C_1 = \lambda D^2 / (K -
  \alpha_2 D^2 \overline{\sigma}^2) > 0$, forcing $\hat{\mathbb{E}}[(X_T^*)^2]$ to grow at rate at
  least $2 A_1 + \overline{\sigma}^2 \mathcal{B}_1^2$. Thus fixed-$x$ Lemma 1 `(i)`/`(ii)` and
  fixed-$x$ Proposition 2 `(b) → (a)` fail at $x = 0$. (Under the stronger condition $M > I^2 / K$,
  closed-loop discount dominance $2 A_1 + \overline{\sigma}^2 \mathcal{B}_1^2 < \rho$ holds
  automatically by `closedLoop_discount_dominance_of_pos_def`.)
* **Formal disproof and global repair**:
  * `Papers.arxiv_2506_13207.lemma1_fixed_x_counterexample` (`GronwallStability.lean`) exhibits
    $(x, A, F, C, D, M, I, K, P, Q, \underline{\sigma}, \overline{\sigma}, \rho, \lambda) =
    (0, 1, 0, 0, 1, 1, 2, 1, 0, 0, 1/2, 1, 1, 1)$ with $(\alpha_2, \alpha_1, \alpha_0) =
    (-1, 0, 0)$ satisfying all standing assumptions (`0 < σLow ≤ σHigh`, `0 < ρ`, `0 ≤ M`, `0 < K`,
    `0 < lam`) and both concave HJB equations `(17)` and `(22)`, where $x^* \equiv 0$ satisfies
    non-exploratory `(i)`, `(ii)`, admissibility, and $V^{\mathrm{ne}}(0) = 0$, whereas $X^*$ fails
    `(i)`, `(ii)`, and $\theta^* \in \mathcal{A}(0)$.
  * When Lemma 1 and Proposition 2 are formulated **globally over all** $x \in \mathbb{R}$, both
    directions hold unconditionally: `Papers.arxiv_2506_13207.lemma1_global_iff` and
    `Papers.arxiv_2506_13207.lemma1_global_admissible_iff` (`ClosedLoopStability.lean`) characterize
    global-in-$x$ `(i)`, `(ii)`, and admissibility as mutually equivalent to closed-loop discount
    dominance $2 A_1 + \overline{\sigma}^2 \mathcal{B}_1^2 < \rho$, and
    `Papers.arxiv_2506_13207.proposition2_equivalence` and
    `Papers.arxiv_2506_13207.proposition2_of_pos_def` (`ExplorationEquivalence.lean`) prove
    global Proposition 2 `(a) ↔ (b)` in all parameter regimes, preserving Propositions 1, 3, and 4
    (`Papers.arxiv_2506_13207.proposition3_explorationCost_of_statementA`,
    `Papers.arxiv_2506_13207.proposition4_vanishing_exploration_of_statementB`).

---

### 3. Non-Necessity and Division-by-Zero Singularity in Appendix A `(A.1)`–`(A.4)`

* **Compiled source locations (`arXiv:2506.13207v2`)**:
  `document.tex:949, 979, 983, 1008, 1017, 1021, 1057–1061` (Appendix A).
* **Discrepancy**:
  1. **Division by $\alpha = 0$**: Equations `(A.2)` and `(A.4)` (`document.tex:979, 983, 1017, 1021`)
     divide $\beta$ and $\tilde{\beta}$ by $\alpha = \tilde{\alpha}$, which is undefined when
     $\alpha = 0$.
  2. **Non-necessity of $\rho > \alpha$**: `document.tex:1057–1061` asserts that the discounted
     second-moment integrals converge *if and only if* $\rho > \alpha$ (where $\alpha$ in `(A.1)`
     adds the Young-inequality slack $|2 A_2 + 2 \overline{\sigma}^2 \mathcal{B}_1 \mathcal{B}_2|/2$
     to $2 A_1 + \overline{\sigma}^2 \mathcal{B}_1^2$). While $\rho > \alpha$ is sufficient, it is
     not necessary: global admissibility depends only on $2 A_1 + \overline{\sigma}^2
     \mathcal{B}_1^2 < \rho$, not on the affine intercept slack.
* **Formal disproof and repair**:
  * `Papers.arxiv_2506_13207.not_appendixA_alpha_necessary` (`GronwallStability.lean`) exhibits
    admissible positive-definite LQ parameters $(A, F, C, D, M, I, K, P, Q, \underline{\sigma},
    \overline{\sigma}, \rho, \lambda) = (-2, 1, 0, 0, 6, 0, 1, 40, 0, 1/2, 1, 1, 1)$ with unique
    concave HJB root $(\alpha_2, \alpha_1, \alpha_0) = (-1, -10, 50)$ satisfying both `(17)`/`(22)`,
    global admissibility, `(i)`, and `(ii)` for all $x \in \mathbb{R}$, explicitly proving
    `¬ (appendixAAlpha ... < ρ)` ($\rho = 1 \le 4 = \alpha$).
  * `DiscountedGIto.lean` establishes general integral Grönwall bounds valid for all $\alpha \in
    \mathbb{R}$ (including $\alpha = 0$), and `Papers.arxiv_2506_13207.appendixA_alpha_sufficient`
    (`GronwallStability.lean`) proves the sound sufficient half $\alpha < \rho$.

---

### 4. Algebraic Factors (`1 / 2` and `ρ` vs `1 / ρ`) in `(17)`–`(20)`, `(22)`, and Table II

* **Compiled source locations (`arXiv:2506.13207v2`)**:
  `document.tex:538` (Eq. `(17)`), `document.tex:555–557` (unnumbered Riccati display),
  `document.tex:562–576` (Eqs. `(18)`–`(20)`), `document.tex:721` (Eq. `(22)`), and
  `document.tex:1134–1136` (Appendix B Table II `solve_hjb`).
* **Discrepancy**:
  1. Completing the square on $-\frac{1}{2} S u^2 + B u$ in `(10)` yields $\frac{B^2}{2 S}$,
     with a denominator of $2(K - 2 D^2 \widetilde{G}[v''(x)])$ rather than $(K - 2 D^2
     \widetilde{G}[v''(x)])$ in `(17)` and `(22)`, eliminating the spurious factor of $2$ in the
     first term of `555–556`, `(18)`–`(19)`, and introducing $1/2$ in `557` and `(20)`.
  2. Dividing lines `555–556` by $\rho > 0$ yields $\frac{1}{\rho}$ multiplying the entire
     right-hand side, whereas `(18)`–`(19)` print $\rho[(C^2 \overline{\sigma}^2 + 2 A) k_2 - M]$
     and $\rho(A k_1 - P)$ in place of $\frac{1}{\rho}[\dots]$.
  3. Table II `solve_hjb` (`document.tex:1134–1136`) compounds these slips by omitting $F$ and
     $\overline{\sigma}^2$ in $k_2(F + C D \overline{\sigma}^2) - I$, retaining $\rho$ on
     $[(C^2\overline{\sigma}^2 + 2A)k_2 - M]$ alongside $\rho k_2$ on the left, omitting $k_1 F$ in
     $k_0$, and misplacing $(K - k_2 D^2 \overline{\sigma}^2)$ in the entropy log term.
* **Formal disproof and repair**:
  * `Papers.arxiv_2506_13207.exists_root_literal_displayed_eq18` (`LQAlgebra.lean`) proves that
    on admissible LQ parameters with $\rho = 2$, the literal displayed `(18)` has a negative root
    $k_2 \in (-4, -3)$; `Papers.arxiv_2506_13207.not_hjb_of_literal_displayed_eq18` proves that
    no concave root of literal `(18)` can solve the exploratory LQ HJB equation.
  * The exact algebraic HJB characterization and unique concave Riccati existence are proved in
    `Papers.arxiv_2506_13207.IsExploratoryLQHJBRoot`,
    `Papers.arxiv_2506_13207.IsNonExploratoryLQHJBRoot`,
    `Papers.arxiv_2506_13207.forall_isGreatest_exploratory_hjb_quadValue_iff`, and
    `Papers.arxiv_2506_13207.existsUnique_stabilizing_riccati_root` (`LQAlgebra.lean`).

---

### 5. Inequality Sign in the Proof of Proposition 1 (`document.tex:627–650`)

* **Compiled source location (`arXiv:2506.13207v2`)**:
  `document.tex:627–650` (Proof of Proposition 1).
* **Discrepancy**:
  In the upper-bound verification direction ($V(x) \le v(x)$), `document.tex:627–635` substitutes
  $d\langle B\rangle_t \le \overline{\sigma}^2\,dt$ to bound $+\frac{1}{2} v''(X_t^\theta)
  \tilde{\sigma}^2 d\langle B\rangle_t$, even though $v'' = k_2 < 0$ reverses the inequality sign
  for general admissible volatility scenarios; additionally, taking $\hat{\mathbb{E}}$ over stopped
  expectations at line `646` introduces $\hat{\mathbb{E}}[e^{-\rho T} v(X_T^\theta)]$ while
  `limsup` of $-\hat{\mathbb{E}}[-X_T^2]$ (rather than upper expectation) requires evaluating at a
  single scenario.
* **Formal repair**:
  Evaluating directly at the worst-case constant volatility scenario `constVolatility σHigh` (where
  $d\langle B\rangle_t = \overline{\sigma}^2\,dt$ holds with equality) along a diverging
  $\liminf$-realizing sequence $T_n \to \infty$ gives a sign-clean proof of Proposition 1 in
  `Papers.arxiv_2506_13207.exploratoryLQObjective_le_quadValue` and
  `Papers.arxiv_2506_13207.proposition1_exploratory_lq_verification` (`LQVerification.lean`).
