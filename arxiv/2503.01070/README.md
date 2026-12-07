# An Adaptive Forward-Backward-Forward Splitting Algorithm for Solving Pseudo-Monotone Inclusions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2503.01070v1` by Flavia Chorobura, Ion Necoara, and
Jean-Christophe Pesquet (*Mathematics of Operations Research*, DOI: `10.1287/moor.2025.0931`).

## Formalization Notes

The notes below record mathematical discrepancies identified while formalizing the compiled source
`MOR_feb25_vers1.tex` of Flavia Chorobura, Ion Necoara, and
Jean-Christophe Pesquet, *"An adaptive forward-backward-forward splitting algorithm for solving
pseudo-monotone inclusions"* (`arXiv:2503.01070v1`, DOI: `10.1287/moor.2025.0931`, licensed under
CC BY 4.0; see `## Source & Attribution` below for full attribution). Each item cites the exact
compiled statement in `arXiv:2503.01070v1`, links to a compiling Lean 4 counterexample on genuine
carriers satisfying the standing assumptions, and points to the amended theorem proved under
standard Lean axioms.

### 1. Example 3, Item 1: Linear-Fractional Generalized Lipschitz Modulus (`MOR_feb25_vers1.tex`, lines 803–810)

- **Compiled source statement (`arXiv:2503.01070v1`, Section 3, Example 3, item 1, lines 803–810)**:
  For the linear-plus-linear-fractional objective
  $$f(x) = r^\top x + \frac{h^\top x + h_0}{d^\top x + d_0} \quad \text{on} \quad D = \{x \in \mathbb{R}^n \mid d^\top x \ge 0\}$$
  with $d_0 > 0$, the Hessian estimate bounds the symmetric rank-two cross term
  $\|d h^\top + h d^\top\|$ by $2 |d^\top h|$ rather than $2 \|d\| \|h\|$, yielding the leading
  modulus
  $$a_{\mathrm{paper}}(z_1) = \frac{8}{d_0^4} \left(\frac{\|d\|^2}{d_0} |h^\top z_1 + h_0| + |d^\top h|\right)^2, \quad b(z_1) = \frac{8}{d_0^6} \|d\|^4 \|h\|^2, \quad c(z_1) = 0.$$
- **Discrepancy and counterexample**:
  When $d$ and $h$ are nonzero and orthogonal ($d^\top h = 0$), the rank-two symmetric operator
  $u \mapsto (h^\top u) d + (d^\top u) h$ has operator norm $\|d\| \|h\| > 0$, whereas $|d^\top h| = 0$.
  In `Papers.arxiv_2503_01070.linFracPaperModA_counterexample`
  (`Papers/arxiv_2503_01070/ExamplesFractional.lean`), taking $d = (1, 0)$, $h = (0, 1)$, $r = 0$,
  $d_0 = 1$, and $h_0 = 0$ on `EuclideanSpace ℝ (Fin 2)` gives a pseudo-convex objective
  $f(x) = x_2 / (x_1 + 1)$ on $D = \{x \mid x_1 \ge 0\}$ for which at $z_1 = (0, 0) \in D$ and
  $z_2 = (1/4, 0) \in D$,
  $$\|\nabla f(z_1) - \nabla f(z_2)\|^2 = \frac{1}{25} > \frac{1}{32} = a_{\mathrm{paper}}(z_1) \|z_1 - z_2\|^2 + b(z_1) \|z_1 - z_2\|^4.$$
- **Formalized statement**:
  Replacing $|d^\top h|$ by $\|d\| \|h\|$ in `Papers.arxiv_2503_01070.linFracModA` gives
  $$a(z_1) = \frac{8}{d_0^4} \left(\frac{\|d\|^2}{d_0} |h^\top z_1 + h_0| + \|d\| \|h\|\right)^2,$$
  for which the generalized Lipschitz inequality and full standing assumptions hold
  (`Papers.arxiv_2503_01070.isGeneralizedLipschitzOn_linFracGrad`,
  `Papers.arxiv_2503_01070.isAFBFStandingSplitting_linFrac_smul_left`, and
  `Papers.arxiv_2503_01070.isAFBFStandingSplitting_linFrac_smul_right`).

### 2. Lemma 1: Boundary Equality in the Stepsize Upper Bound (`MOR_feb25_vers1.tex`, lines 983–996 & 1036)

- **Compiled source statement (`arXiv:2503.01070v1`, Subsection 4.2, Lemma 1, lines 983–996)**:
  Under Assumption 1 with $\mu = 2$ and Stepsize Choice 1 (lines 945–958, where Step 2(a) on
  line 943 chooses $\alpha_k \in [\alpha_{\min}, \alpha_{\max}]$ with $0 < \alpha_{\min} \le
  \alpha_{\max} < 1$), Lemma 1 asserts the strict inequality
  $$\gamma_k < \eta := \sqrt{\frac{\alpha_{\max}}{2 L_B^2}},$$
  citing $\alpha_k < \alpha_{\max}$ on line 1036.
- **Discrepancy and counterexample**:
  Because Step 2(a) allows the closed-interval endpoint $\alpha_k = \alpha_{\max}$ (for instance
  when $\alpha_{\min} = \alpha_{\max}$, or as selected in Section 5 with $\alpha_k = 0.99$) and
  Assumption 1(vi) permits $a = b = c = 0$, the unique positive root $\bar{\gamma}_k$ of
  the Stepsize Choice 1 equation (line 957) satisfies $2 L_B^2 \bar{\gamma}_k^2 = \alpha_{\max}$, so
  $\gamma_k = \eta$. This is witnessed at the operator level on `EuclideanSpace ℝ (Fin 1)` in
  `Papers.arxiv_2503_01070.stepsize1_boundary_eta_counterexample`
  (`Papers/arxiv_2503_01070/StepsizeChoice1.lean`).
- **Formalized statement**:
  The non-strict upper bound $\gamma_k \le \eta$ holds unconditionally
  (`Papers.arxiv_2503_01070.IsStepsizeChoice1.gamma_le_stepsizeEta`, which suffices for all
  subsequent stepsize lower bounds and convergence proofs), and strictness $\gamma_k < \eta$ holds
  whenever $\alpha_k < \alpha_{\max}$, $a(x_k) + b(x_k) + c(x_k) > 0$, or $\gamma_k < \bar{\gamma}_k$
  (`Papers.arxiv_2503_01070.IsStepsizeChoice1.gamma_lt_stepsizeEta_of_α_lt`,
  `Papers.arxiv_2503_01070.IsStepsizeChoice1.gamma_lt_stepsizeEta_of_pos_coeff`, and
  `Papers.arxiv_2503_01070.IsStepsizeChoice1.gamma_lt_stepsizeEta_of_lt_barGamma`).

### 3. Remark 4(ii): Weak Minty Envelope Exponents and Contraction Margin (`MOR_feb25_vers1.tex`, lines 1286–1337)

- **Compiled source statement (`arXiv:2503.01070v1`, Subsection 4.2.1, Remark 4(ii), lines 1286–1337)**:
  On bounded $\mathrm{dom}(C)$, line 1290 defines upper bounds $R_a, R_b, R_c > 0$ via
  $a(z) \le R_a$, $b(z) d(z) \le R_b$, and $c(z) d(z) \le R_c$ for $z \in \mathrm{dom}(C)$, then
  deduces on line 1323 that
  $$\gamma_k \ge \sqrt{\frac{\alpha_{\min}}{2 \bigl(L_B^2 + R_a + R_b \eta^{\theta - 2} + R_c \eta^{\beta - 2}\bigr)}}$$
  and on line 1330 bounds $(1 - \rho / \rho_{\max})(1 - \alpha_k) \ge
  (1 - \rho / \rho_{\max})(1 - \alpha_{\min})$.
- **Discrepancy and counterexamples**:
  1. In the stepsize equation (line 957) and lower-bound derivation (lines 1210–1213), the
     higher-order coefficients are $b(x_k) d(x_k)^{\theta - 2}$ and
     $c(x_k) d(x_k)^{\beta - 2}$ rather than $b(x_k) d(x_k)$ and $c(x_k) d(x_k)$. When
     $\theta > 3$ and $d(z) > 1$, bounding $b(z) d(z) \le R_b$ does not bound
     $b(z) d(z)^{\theta - 2}$ by $R_b$. In
     `Papers.arxiv_2503_01070.weakMinty_exponent_omission_counterexample`
     (`Papers/arxiv_2503_01070/StepsizeChoice1.lean`), a bounded-domain operator instance on
     `EuclideanSpace ℝ (Fin 1)` ($D = \overline{B}(0, 1)$, $\theta = \beta = 4$, $\tau = 4$)
     satisfies every stated condition of Remark 4(ii) with the linear bounds on line 1290 while
     $\gamma_0 = \bar{\gamma}_0$ falls strictly below the radical on line 1323.
  2. Since $\alpha_{\min} \le \alpha_k \le \alpha_{\max}$, $1 - \alpha_k$ is bounded below by
     $1 - \alpha_{\max}$ rather than $1 - \alpha_{\min}$ whenever $\alpha_{\min} < \alpha_k$ and
     $0 \le \rho < \rho_{\max}$
     (`Papers.arxiv_2503_01070.weakMinty_alphaMin_margin_counterexample`).
- **Formalized statement**:
  Using the envelope bounds $a(z) \le R_a$, $b(z) d(z)^{\theta - 2} \le R_b$, and
  $c(z) d(z)^{\beta - 2} \le R_c$ on bounded $\mathrm{dom}(C)$ (whose existence is proved in
  `Papers.arxiv_2503_01070.exists_pos_domain_envelope_bounds_of_isBounded`) and the contraction
  margin $(1 - \rho / \rho_{\max})(1 - \alpha_{\max})$
  (`Papers.arxiv_2503_01070.weakMinty_contraction_margin_alphaMax_le`), Fejér monotonicity,
  square-summability, and strong convergence to a zero of $A + B + C$ hold in full
  (`Papers.arxiv_2503_01070.afbfStepsize1_weakMinty_convergence`,
  `Papers.arxiv_2503_01070.exists_weakMinty_convergence_of_isBounded`, and
  `Papers.arxiv_2503_01070.afbfStepsize1_weakMinty_convergence_euclideanSpace`).

### 4. Theorem 3: Zero-Set Nonemptiness and Sublinear Envelope Radius (`MOR_feb25_vers1.tex`, lines 1468–1500 & 1559)

- **Compiled source statement (`arXiv:2503.01070v1`, Subsection 4.2.2, Theorem 3, lines 1468–1500)**:
  Theorem 3 assumes Assumption 1 with $\mu = 2$, Stepsize Choice 1, and uniform pseudo-monotonicity
  of $A + B + C$ with modulus $q \ge 1$ and constant $\nu > 0$ (without assuming
  $\mathrm{zer}(A + B + C) \ne \varnothing$), sets
  $$R = \sup_{k \in \mathbb{N}} \|p_k - \bar{z}\| < +\infty, \qquad r = \min\{1 - \alpha_{\max}, \gamma_{\min} \nu R^{q - 2}\} < 1,$$
  and for $q > 2$ and $\bar{r} = r / (2^{q - 1} R^{q - 2})$ asserts
  $$\|x_k - \bar{z}\| \le \frac{\|x_0 - \bar{z}\|}{\bigl(\frac{q - 2}{2} \bar{r} \|x_0 - \bar{z}\|^{q - 2} k + 1\bigr)^{\frac{1}{q - 2}}},$$
  using $(1 - \alpha_{\max}) \|x_k - p_k\|^2 \ge \frac{1 - \alpha_{\max}}{R^{q - 2}} \|x_k - p_k\|^q$
  on line 1559.
- **Discrepancy and counterexamples**:
  1. Unlike uniform monotonicity, uniform pseudo-monotonicity on a real Hilbert space does not imply
     $\mathrm{zer}(A + B + C) \ne \varnothing$ (whereas the proof of Theorem 3 on line 1504 invokes
     Theorem 1, which assumes $\mathrm{zer}(A + B + C) \ne \varnothing$). On `EuclideanSpace ℝ (Fin 1)`,
     the constant unit operator $A(x) = e_0$ with $B = 0$ and $C = \{0\}$ satisfies Assumption 1
     with $\mu = 2$, Stepsize Choice 1, and $(1, 2)$-uniform pseudo-monotonicity while
     $\mathrm{zer}(A + B + C) = \varnothing$
     (`Papers.arxiv_2503_01070.uniformPseudoMonotone_empty_zeroSet_counterexample` in
     `Papers/arxiv_2503_01070/UniformPseudoMonotone.lean`).
  2. For $q > 2$, the inequality $\|x_k - p_k\|^2 \ge R^{2 - q} \|x_k - p_k\|^q$ on line 1559
     requires $\|x_k - p_k\| \le R$ (and $R > 0$), which is not implied by
     $R = \sup_{k \in \mathbb{N}} \|p_k - \bar{z}\|$ alone when the resolvent strongly contracts
     $z_k$ toward $\bar{z}$. In
     `Papers.arxiv_2503_01070.uniformPseudoMonotone_sup_pSeq_counterexample`
     (`Papers/arxiv_2503_01070/UniformPseudoMonotone.lean`), on `EuclideanSpace ℝ (Fin 1)` with
     $D = \overline{B}(0, 10)$, $A = 0$, $B = \mathrm{id}$, $C = N_D + 1998 \, \mathrm{id}$, $q = 4$,
     $\nu = 1999 / 200$, $\bar{z} = 0$, and $x_0 = 10$, all hypotheses hold with
     $R = \sup_k \|p_k - \bar{z}\| = 1 / 200 > 0$ and $r < 1$, yet at $k = 1$ we have
     $\|x_1 - \bar{z}\| = 2001 / 400 > 5$ while the printed sublinear bound evaluates to strictly
     less than $2$. (Moreover, when $x_0 = \bar{z}$, $\sup_k \|p_k - \bar{z}\| = 0$, making
     $R^{q - 2}$ singular for $q < 2$ and zero in the denominator of $\bar{r}$ for $q > 2$.)
- **Formalized statement**:
  Assuming $\mathrm{zer}(A + B + C) \ne \varnothing$ (which then contains a unique zero $\bar{z}$ by
  `Papers.arxiv_2503_01070.existsUnique_mem_zeroSet_of_isPowerUniformlyPseudoMonotone`):
  - For $q \in [1, 2]$, the linear rate holds for every positive envelope $R > 0$ satisfying
    $\sup_k \|p_k - \bar{z}\| \le R$
    (`Papers.arxiv_2503_01070.norm_afbfIter_sub_le_linear_of_isPowerUniformlyPseudoMonotone`,
    `Papers.arxiv_2503_01070.afbfStepsize1_linear_rate_of_isPowerUniformlyPseudoMonotone`, and
    `Papers.arxiv_2503_01070.afbfStepsize1_uniform_linear_rate_euclideanSpace`).
  - For $q > 2$, the sublinear rate holds for every positive envelope $R > 0$ bounding both
    $\|p_k - \bar{z}\| \le R$ and $\|x_k - p_k\| \le R$, such as
    $R = \max(1, \|x_0 - \bar{z}\| + \sup_k \|p_k - \bar{z}\|)$
    (`Papers.arxiv_2503_01070.norm_afbfIter_sub_le_sublinear_of_isPowerUniformlyPseudoMonotone`,
    `Papers.arxiv_2503_01070.afbfStepsize1_sublinear_rate_of_isPowerUniformlyPseudoMonotone`, and
    `Papers.arxiv_2503_01070.afbfStepsize1_uniform_sublinear_rate_euclideanSpace`).

### 5. Theorem 4: Nonempty Iteration Horizon $K > 0$ when $x_0 = \bar{z}$ (`MOR_feb25_vers1.tex`, lines 1667–1675)

- **Compiled source statement (`arXiv:2503.01070v1`, Subsection 4.3, Theorem 4, lines 1667–1675)**:
  For $\epsilon \in ]0, 1[$ and $\mu \in ]0, 2[$, Theorem 4 states that performing
  $$K \ge \frac{1}{\epsilon^2} \left( \frac{(1 + \sqrt{\alpha_{\max}})^2}{\gamma_{\min}^2(\epsilon) (1 - \alpha_{\max})} \right) \|x_0 - \bar{z}\|^2$$
  iterations ensures that there exists $k \in \{0, \dots, K - 1\}$ such that $\|u_k\| \le \epsilon$.
- **Boundary behavior and formalized statements**:
  When $x_0 \ne \bar{z}$, the right-hand side is strictly positive, so $0 < K$ holds automatically
  without an explicit positivity hypothesis
  (`Papers.arxiv_2503_01070.afbfStepsize2_iteration_complexity_of_bounds_of_ne`,
  `Papers.arxiv_2503_01070.afbfStepsize2_iteration_complexity_of_ne`, and
  `Papers.arxiv_2503_01070.afbfStepsize2_iteration_complexity_euclideanSpace_of_ne`).
  When $x_0 = \bar{z}$, the right-hand side is $0$, so $K = 0$ satisfies $0 \le 0$ while the index
  set $\{k \in \mathbb{N} \mid k < 0\}$ is empty (`Papers.arxiv_2503_01070.stepsize2_zero_iterations_boundary_counterexample`,
  whereas $k = 0$ already satisfies $u_0 = 0$ for every $K \ge 1$). The general `K : ℕ`
  complexity theorems (`Papers.arxiv_2503_01070.afbfStepsize2_iteration_complexity_of_bounds`,
  `Papers.arxiv_2503_01070.afbfStepsize2_iteration_complexity`, and
  `Papers.arxiv_2503_01070.afbfStepsize2_iteration_complexity_euclideanSpace`) therefore include
  the implicit positive-iteration guard `0 < K`, matching the mathematical intent of performing
  $K \in \mathbb{N}^*$ iterations.

## Source & Attribution

- **Title**: *An adaptive forward-backward-forward splitting algorithm for solving pseudo-monotone inclusions*
- **Author(s)**: Flavia Chorobura, Ion Necoara, Jean-Christophe Pesquet
- **Copyright**: Copyright © 2025 Flavia Chorobura, Ion Necoara, Jean-Christophe Pesquet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.01070 (`arXiv:2503.01070v1`); DOI: https://doi.org/10.1287/moor.2025.0931; *Mathematics of Operations Research*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical content of `arXiv:2503.01070v1` (Sections 1–4, Section 6 complexity specialization,
and the Appendix recurrence lemma) is formalized in `Papers/arxiv_2503_01070/` under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms
and zero conditional conjecture hypotheses. Section 5 (*Simulations*, lines 1783–1963 of
`MOR_feb25_vers1.tex`) consists of numerical MATLAB and Gurobi experiments on synthetic and OpenML
datasets and is outside the mathematical scope.

Set-valued pseudo-monotonicity, weak Minty regularity, power-uniform monotonicity and
pseudo-monotonicity, differentiable pseudo-convexity (including the Karamardian–Schaible and
Borwein–Lewis theorems), and interior-free Pasch–Hausdorff composite subdifferential and resolvent
growth bounds live in the reusable module
`PaperLib/Optimization/MonotoneOperator/PseudoMonotone.lean`. All paper-specific assumptions,
examples, adaptive stepsize rules, convergence theorems, counterexamples, and end-to-end
application corollaries live inside `namespace Papers.arxiv_2503_01070`.

Four mathematical discrepancies in compiled statements of `arXiv:2503.01070v1` (the rank-two
Hessian cross-term bound in Example 3, boundary attainment $\gamma_k = \eta$ in Lemma 1, envelope
exponents and contraction margin in Remark 4(ii), and zero-set nonemptiness plus the $q > 2$
envelope radius in Theorem 3) together with the nonempty-horizon guard $K > 0$ at $x_0 = \bar{z}$
in Theorem 4 are documented with compiling counterexamples and amended theorems in
`## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`MOR_feb25_vers1.tex`) | Lean Module | Main Formalized Content |
|:--- |:--- |:--- |
| Section 1–2 (Problem `(1)`, background definitions & bridges) | `Defs.lean`, `PaperLib/Optimization/MonotoneOperator/PseudoMonotone.lean` | `threeOpSum`, Hölder Taylor sandwich `abs_sub_sub_inner_le_of_hasHolderGradOn_univ`, set-valued pseudo-monotonicity, pseudo-convexity, resolvents, normal cones |
| Section 3 (`Assumption 1`, `Remark 1`) | `Defs.lean` | `HasResolventProjGrowth`, `afbfDirBound`, `IsGeneralizedLipschitzOn`, `IsMultiTermLipschitzOn`, `IsAFBFBaseSplitting`, `IsAFBFStandingSplitting` |
| Section 3 (`Example 1`, `Example 2` Cases a & b, `Remark 2` QCQP) | `ExamplesCompositeMinimax.lean` | Composite minimization (`isAFBFStandingSplitting_compositeThreeTerms`, `mem_zeroSet_composite_iff_isMinOn`), minimax saddle-point models (`isAFBFStandingSplitting_minimaxCaseA`, `isAFBFStandingSplitting_minimaxCaseB`), and convex QCQP (`isAFBFStandingSplitting_qcqp`, `isMinOn_qcqp_of_mem_zeroSet`) |
| Section 3 (`Example 3`: constrained pseudo-convex, quadratic & linear fractional programs) | `ExamplesFractional.lean` | Pseudo-convex VI/optimality equivalence, `quadFracObj`, `linFracObj`, `rankTwoSymOp` reduction, Discrepancy 1 counterexample (`linFracPaperModA_counterexample`), repaired linear-fractional and exact quadratic-fractional generalized Lipschitz bounds |
| Subsection 4.1 (AFBF Algorithm & Hilbert step inequalities) | `Defs.lean`, `StepAnalysis.lean` | `afbfForward`, `afbfBackward`, `afbfExtragrad`, `afbfShadow`, `afbfStep`, `afbfResidual`, `afbfIter`, `afbfAdaptiveGamma`, Pythagorean identity, Fejér descent, demiclosedness zero identification |
| Subsection 4.2 (`Stepsize Choice 1`, `Remark 3`, `Lemma 1`, QCQP & fractional roots) | `StepsizeChoice1Roots.lean`, `StepsizeChoice1.lean` | Unique positive root `stepsize1Root`, `IsStepsizeChoice1`, `Lemma 1` step inequality and sharp $\gamma_k \le \eta$ bound (+ `stepsize1_boundary_eta_counterexample`), closed-form QCQP quartic root `afbfBarGamma1_qcqp_eq`, fractional cubic reduction `afbfBarGamma1_quadFrac_iff_cubic` |
| Subsection 4.2.1 (`Theorem 1`, `Definition 5`, `Remark 4` weak Minty, `Theorem 2`) | `StepsizeChoice1.lean` | Fejér monotonicity, square-summability, strong convergence `afbfStepsize1_convergence`, weak Minty convergence `afbfStepsize1_weakMinty_convergence` (+ Discrepancy 3 counterexamples), and `Theorem 2` $\mathcal{O}(1/\sqrt{k})$ sublinear rate `afbfStepsize1_sublinear_rate` |
| Subsection 4.2.2 & Appendix (`Definition 6`, `Examples 4–5`, `Theorem 3`, `Remark 5`, Appendix Lemma) | `UniformPseudoMonotone.lean` | Appendix recurrence `sublinear_recurrence_bound`, uniformly convex subdifferential & radial unit-ball witnesses, Discrepancy 4 counterexamples, repaired linear ($q \in [1, 2]$) and sublinear ($q > 2$) convergence rates, and star-power monotonicity rates |
| Subsection 4.3 (`Stepsize Choice 2`, `Theorem 4`) | `StepsizeChoice2Roots.lean`, `StepsizeChoice2.lean` | Unique positive roots `stepsize2Root1`, `stepsize2Root2`, `IsStepsizeChoice2`, `Theorem 4` iteration complexity `afbfStepsize2_iteration_complexity`, `afbfStepsize2_iteration_complexity_of_ne`, `stepsize2_zero_iterations_boundary_counterexample`, and explicit $\gamma_{\min}(\epsilon) \ge C_{\mathrm{scale}} \epsilon^{(2 - \mu)/\mu}$ / $\mathcal{O}(\epsilon^{-4/\mu})$ scaling |
| Sections 3, 4 & 6 (Concrete optimization applications) | `Applications.lean` | End-to-end convergence and $\mathcal{O}(\epsilon^{-2/\nu})$ complexity corollaries for composite, minimax, QCQP, and fractional programming |
