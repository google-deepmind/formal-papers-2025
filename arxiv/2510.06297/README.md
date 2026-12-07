# Consciousness As Entropy Reduction (Short Version) (`arXiv:2510.06297v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, theorem, and dynamical
constructions in Yifeng Chen and J. W. Sanders, *Consciousness As Entropy Reduction (Short
Version)* (`arXiv:2510.06297v1`).

## Source & Attribution

- **Title**: *Consciousness As Entropy Reduction (Short Version)*
- **Author(s)**: Yifeng Chen, J. W. Sanders
- **Copyright**: Copyright © 2025 Yifeng Chen, J. W. Sanders (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.06297 (`arXiv:2510.06297v1`); arXiv q-bio.NC, math.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live inside `namespace Papers.arxiv_2510_06297` and are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms or conjecture
hypotheses.

The formalization covers the entire compiled mathematical model in Section 2 of `arXiv:2510.06297v1`
(`main.tex`, lines 1–275 and bibliography; draft material wrapped in
`\hide{...}` via `\newcommand{\hide}[1]{}` at `main.tex:29` produces no compiled output). Finite
probability distributions over single-channel patterns and $n$-channel scenarios (`Fin n → P`) are
modeled on Mathlib's canonical `Convexity.StdSimplex ℝ Ω` carrier, with explicit bridges to `PMF Ω`,
`Set.extremePoints`, `PaperLib.InformationTheory.Entropy.Finite.RealShannon.simplexShannonEntropyBits`,
and `PaperLib.InformationTheory.Entropy.Shannon.pmfShannonEntropyReal`. Statement clarifications
and verified repairs for the compiled preprint are documented under `## Formalization Notes` below.

## Module Map

- `Papers/arxiv_2510_06297.lean`: top-level umbrella module re-exporting all ten paper submodules.
- `Papers/arxiv_2510_06297/Defs.lean`: scenario subset probabilities (`subsetProb`), simplex
  constructor (`mkSimplex`), determined distributions (`IsDetermined`), `toPMF`, product and
  multi-channel unintegrated distributions (`prodDist`, `channelProd`, `productDist`,
  `IsUnintegrated`, `channelMarginal`), linear tracking (`trackDist`), Definitions 1–4
  (`refusalEntropy`, `shannonEntropy`, `weightedEntropy`, `shannonWeights`, `s2cEntropy`), and
  `activeSupport`.
- `Papers/arxiv_2510_06297/Distributions.lean`: subset probability bounds, `Set.extremePoints`
  equivalence for determined distributions (`isDetermined_iff_mem_extremePoints`), product and
  marginal identities (`channelMarginal_productDist`, `isUnintegrated_fin_one`), general S2C
  entropy (`s2cEntropyGeneral`), scenario counting (`card_scenarios`), and worked `ExamplePattern`
  distributions (`visionDist`, `feelDist`, `correlatedVisionFeel`, `correlatedVisionFeel2`).
- `Papers/arxiv_2510_06297/Modification.lean`: zero-sum active-support normalization
  (`normalizeOn`), feasible affine simplex steps (`stepSimplex`, `maxStepFraction`), recursive
  simplex modification (`modifyDist`, `modifyDist_eq_step`), entropy gradients
  (`weightedEntropyGrad`, `s2cGrad`), discrete S2C trajectories (`s2cIter`, `s2cTiebreakIter`),
  and conscious scenario readouts (`s2cChoice`, `s2cTiebreakChoice`).
- `Papers/arxiv_2510_06297/Entropy.lean`: first and second derivatives, strict monotonicity, and
  strict concavity of refusal entropy; binary Shannon identities and constrained/unconstrained
  derivatives; Proposition 1 (`shannonEntropy_prodDist`, `shannonEntropy_channelProd`,
  `shannonEntropy_productDist`); concavity and extreme-point minimization of weighted general
  entropy (`concaveOn_weightedEntropy`, `exists_single_le_weightedEntropy`); and Proposition 2
  (`weightedEntropy_eq_shannonEntropy_add_logb_exp`, `weightedEntropy_shannonWeights`).
- `Papers/arxiv_2510_06297/EntropyExamples.lean`: worked two-channel Shannon entropy values,
  correlation inequality (`shannonEntropy_correlatedVisionFeel_lt`), three-decimal enclosures, and
  the prohibited-subset rule example (`houseLeadsToBigProhibited`).
- `Papers/arxiv_2510_06297/GradientDescent.lean`: coordinate partial derivatives of weighted general
  entropy (`hasDerivAt_weightedEntropy_coord`), two-state normalized Shannon gradients, concave
  descent inequalities for arbitrary negative step speed $\rho < 0$ (`s2cEntropy_modifyDist_le`),
  finite-step active-face reduction (`exists_card_activeSupport_lt`), and Theorem 1 repairs
  (`s2cIter_terminates_of_nonstationary`, `s2cTiebreakIter_terminates`).
- `Papers/arxiv_2510_06297/GradientDescentExamples.lean`: zero-support counterexamples
  (`def5_zero_support_stuck`, `zeroSupport_barycenter_fin3_eq_empty`), noise existence and joint
  non-degenerate termination witnesses (`exists_zero_sum_nonzero_injective_noise`,
  `exists_nondegenerate_s2c_termination_witness`), two-state analytical convergence
  (`s2cIter_fin2_converges_single_one`, `s2cIter_fin2_converges_single_zero`), unstable balanced
  equilibrium (`s2cIter_fin2_barycenter_stationary`), and interior stationary counterexamples
  (`exists_stationary_nonDetermined_s2cIter`).
- `Papers/arxiv_2510_06297/Feedback.lean`: primitive CER convex tracking and finite-step S2C
  conscious limit convergence (`primitiveSubconscious`, `primitiveConscious`,
  `primitiveConscious_s2cTiebreakIter_converges`, `primitiveConsciousLiteral_s2cIter_converges`),
  Definition 6 (`channelFeedback`, defining identities, uniqueness, and $q = \mathtt{void}$
  counterexamples), Definition 7 (`c2sFeedback`, `c2sFeedback_productDist`,
  `isUnintegrated_c2sFeedback`), and marginal reconciliation of convex mixtures
  (`channelMarginal_trackDist`, `c2sFeedback_trackDist_productDist`,
  `not_isUnintegrated_trackDist_example`).
- `Papers/arxiv_2510_06297/HigherOrder.lean`: Higher-Order CER dynamics (`higherOrderCERStep`,
  `higherOrderCER`, `higherOrderCERLiteralStep`, `higherOrderCERLiteral`), all-time
  unintegratedness and finite-step S2C convergence (`isUnintegrated_higherOrderCER`,
  `higherOrderCER_s2cTiebreakIter_converges`, `isUnintegrated_higherOrderCERLiteral`,
  `higherOrderCERLiteral_s2cIter_converges`), and single-step pair-support readout helpers.
- `Papers/arxiv_2510_06297/HigherOrderExamples.lean`: fixed-point refutations for circular readout
  under standing noise hypotheses (`no_fixedPoint_s2cTiebreakChoice_c2sFeedback`,
  `no_fixedPoint_s2cChoice_c2sFeedback`) and the multi-step two-channel worked trajectory
  (`exampleHigherOrderNoise_spec`, `exampleHigherOrderTrajectory_invariants`,
  `exampleHigherOrderTrajectory_steps`).

## Source-to-Lean Correspondence

| Compiled Source Item | Lean Declaration(s) (`Papers.arxiv_2510_06297`) |
| :--- | :--- |
| Subsections 2.1–2.2 (`main.tex:110-128`): subset probabilities, determined and unintegrated distributions | `subsetProb`, `IsDetermined`, `isDetermined_iff_exists_single`, `isDetermined_iff_mem_extremePoints`, `prodDist`, `channelProd`, `productDist`, `IsUnintegrated`, `IsDetermined.isUnintegrated`, `channelMarginal` |
| Definition 1 & calculus (`main.tex:132-136`): Refusal Entropy $R(a) = a \log_2(e/a)$ | `refusalEntropy`, `hasDerivAt_refusalEntropy`, `deriv_refusalEntropy`, `deriv2_refusalEntropy`, `strictMonoOn_refusalEntropy_Icc`, `strictConcaveOn_refusalEntropy_Icc`, `binary_shannon_eq_refusalEntropy`, `deriv_constrained_binary_shannon` |
| Definition 2 (`main.tex:141-143`): Shannon's Entropy $\mathbf{H}(x)$ | `shannonEntropy`, `shannonEntropy_eq_sum_mul_logb`, `shannonEntropy_eq_simplexShannonEntropyBits`, `shannonEntropy_eq_pmfShannonEntropyReal`, `shannonEntropy_eq_zero_iff` |
| Proposition 1 & worked examples (`main.tex:145-150`): $\mathbf{H}(x \times y) = \mathbf{H}(x) + \mathbf{H}(y)$ | `shannonEntropy_prodDist`, `shannonEntropy_channelProd`, `shannonEntropy_productDist`, `shannonEntropy_visionDist`, `shannonEntropy_correlatedVisionFeel_lt`, `shannonEntropy_feelDist_bounds`, `shannonEntropy_correlatedVisionFeel_bounds` |
| Definition 3 (`main.tex:158-160`): Weighted General Entropy $\mathbf{E}_w(x)$ | `weightedEntropy`, `concaveOn_weightedEntropy`, `exists_single_le_weightedEntropy`, `houseLeadsToBigProhibited` |
| Proposition 2 (`main.tex:166-167`): $\mathbf{E}_w(x) = \mathbf{H}(x) + \log_2 e$ for singleton weights | `weightedEntropy_eq_shannonEntropy_add_logb_exp`, `weightedEntropy_shannonWeights` |
| Definition 4 (`main.tex:169-173`): S2C Interface $\mathbf{SC}_{w,\varepsilon}(x)$ | `s2cEntropy`, `s2cEntropyGeneral`, `concaveOn_s2cEntropy`, `exists_zero_sum_nonzero_injective_noise` |
| Theorem 1 (`main.tex:190-192`): S2C Gradient Descent termination | `s2cIter_terminates_of_nonstationary`, `s2cIter_eventually_eq_s2cChoice`, `s2cTiebreakIter_terminates`, `s2cTiebreakIter_eventually_eq_s2cTiebreakChoice`, `s2cIter_fin2_converges_single_one`, `s2cIter_fin2_converges_single_zero` |
| Definition 5 & simulation (`main.tex:200-217`): normalization $y \ast S$, modification $x \pm y$, discrete iteration | `normalizeOn`, `modifyDist`, `activeSupport_modifyDist_subset`, `modifyDist_eq_step`, `s2cIter`, `s2cTiebreakIter` |
| Subsection 2.7 (`main.tex:219-225`): Primitive CER tracking & conscious readout | `trackDist`, `primitiveSubconscious`, `primitiveConscious`, `primitiveConscious_s2cTiebreakIter_converges`, `primitiveConsciousLiteral_s2cIter_converges` |
| Definition 6 (`main.tex:238-242`): Channel Feedback $\mathit{cs}_\beta(x, p, q)$ | `channelFeedback`, `subsetProb_channelFeedback_void_pair`, `subsetProb_channelFeedback_void_of_ne`, `subsetProb_channelFeedback_current_of_eq`, `channelFeedback_unique` |
| Definition 7 & Higher-Order CER (`main.tex:244-252`): C2S Feedback $\mathit{CS}_\beta(x, r, s)$ and state evolution | `c2sFeedback`, `c2sFeedback_productDist`, `isUnintegrated_c2sFeedback`, `c2sFeedback_trackDist_productDist`, `higherOrderCER`, `isUnintegrated_higherOrderCER`, `higherOrderCER_s2cTiebreakIter_converges`, `higherOrderCERLiteral_s2cIter_converges`, `exampleHigherOrderTrajectory_invariants` |

## Formalization Notes

Each note below records a compiled statement discrepancy in `arXiv:2510.06297v1`
(`main.tex`), the verified counterexample under the paper's standing
assumptions, and the proved repair in `namespace Papers.arxiv_2510_06297`.

1. **Concavity vs. convexity and binary partial derivatives (`main.tex:135`, `main.tex:193`, `arXiv:2510.06297v1`)**:
   - *Source text*: `main.tex:135` describes refusal entropy $R(a) = a \log_2(e/a)$ as satisfying
     "monotonicity, convexity" despite computing $R''(a) = -(\log_2 e)/a \le 0$, and `main.tex:193`
     likewise refers to "convexity of the weighted general entropy". In addition, `main.tex:135`
     writes $\partial H(a,b)/\partial a = R'(a)$ and $\partial H(a,b)/\partial b = R'(b)$ for
     $H(a,b) = a \log_2(1/a) + b \log_2(1/b)$.
   - *Counterexamples and repairs (`Entropy.lean`)*: `not_convexOn_refusalEntropy_Icc` and
     `not_convexOn_weightedEntropy_shannonWeights` show that $R$ and $\mathbf{E}_w$ are not convex;
     `strictConcaveOn_refusalEntropy_Ici`, `strictConcaveOn_refusalEntropy_Icc`,
     `concaveOn_weightedEntropy`, and `concaveOn_s2cEntropy` prove their concavity (which forces
     global minima onto determined extreme points in `exists_single_le_weightedEntropy`). For the
     binary partial derivatives, `deriv_binary_shannon_left` and
     `deriv_binary_shannon_left_ne_deriv_refusalEntropy` show the unconstrained partial derivative of
     $u \log_2(1/u) + b \log_2(1/b)$ is $R'(a) - \log_2 e$, whereas
     `deriv_binary_refusal_shannon_left` and `deriv_binary_refusal_shannon_right` hold for
     $R(a) + R(b) - \log_2 e$ and both agree on the constrained derivative
     `deriv_constrained_binary_shannon` along $b = 1 - a$.

2. **Scenario count exponent order (`main.tex:177`, `arXiv:2510.06297v1`)**:
   - *Source text*: `main.tex:177` states *"with $n$ channels and $m$ patterns, the number is $n^m$."*
   - *Verification (`Distributions.lean`)*: The space $P^n$ of $n$-channel scenarios over an
     $m$-element pattern set $P$ has cardinality $m^n$ (`card_scenarios`), verified on $n = 2$
     channels and $m = 5$ patterns in `card_scenarios_fin2_examplePattern` ($5^2 = 25 \neq 2^5$).

3. **Stationary interior equilibria in Theorem 1 — S2C Gradient Descent (`main.tex:190-192`, `main.tex:210-216`, `arXiv:2510.06297v1`)**:
   - *Source text*: Theorem 1 states *"The gradient descent of a non-zero general entropy always
     terminates in one of the determined distributions"*, with fixed perturbation $\varepsilon$ in
     $\mathbf{SC}_{w,\varepsilon}(x) = \mathbf{E}_w(x) + \varepsilon(x)$ (`main.tex:170-173`,
     `main.tex:210-215`).
   - *Counterexample and repairs (`GradientDescent.lean`, `GradientDescentExamples.lean`)*:
     `exists_stationary_nonDetermined_s2cIter` constructs, for any fixed zero-sum nonzero linear
     perturbation $\varepsilon = (\delta, -\delta)$ ($\delta \in (0, 1/4)$) and `shannonWeights`, a
     strictly positive initial distribution whose `s2cIter` trajectory stays at an interior
     stationary point for all $\rho < 0$ and all $k \in \mathbb{N}$ (similarly
     `s2cIter_fin2_barycenter_stationary` at $\varepsilon = 0$). Under nonstationarity on
     multi-element active faces, `s2cIter_terminates_of_nonstationary` proves finite-step
     termination; moreover, formalizing the symmetry-breaking role of $\varepsilon$ described at
     `main.tex:173-174`, `s2cTiebreakIter_terminates` proves unconditional finite-step termination
     for every $w \ge 0$, every injective $\varepsilon$, every $\rho < 0$, and every initial $x$.

4. **Active-support condition in Definition 5 (`main.tex:202-206`, `arXiv:2510.06297v1`)**:
   - *Source text*: Definition 5 prints *"where the subset $S$ satisfies $x_{\{r\}} = 0$ iff
     $r \in S$"*, whereas the preceding paragraph (`main.tex:200`) specifies *"those scenarios with
     non-zero probabilities"*.
   - *Counterexample and repair (`GradientDescentExamples.lean`, `Modification.lean`)*:
     `zeroSupport_barycenter_fin3_eq_empty` shows the zero-weight set is empty on interior
     distributions, and `def5_zero_support_stuck` shows that on `visionDist` normalizing over the
     zero-weight set freezes all active coordinates and forces $a \le 0$. Using
     $S = \mathrm{activeSupport}(x) = \{r \mid x_r > 0\}$ yields `modifyDist` with monotone support
     shrinking (`activeSupport_modifyDist_subset`) and Definition 5's exact recursive equation
     (`modifyDist_eq_step`).

5. **Boundary case $q = \mathtt{void}$ in Definition 6 — Channel Feedback (`main.tex:238-242`, `arXiv:2510.06297v1`)**:
   - *Source text*: Definition 6 specifies $\mathit{cs}_\beta(x, p, q)_{\{\mathtt{void}, q\}} =
     x_{\{\mathtt{void}, q\}}$, $\mathit{cs}_\beta(x, p, q)_{\{\mathtt{void}\}} = 0$ if $q \neq p$,
     and $\mathit{cs}_\beta(x, p, q)_{\{q\}} = \beta x_{\{q\}}$ if $q = p$ ($\beta < 1$).
   - *Counterexamples and repair (`Feedback.lean`)*: When $q = \mathtt{void} \in P$ and
     $x_{\{\mathtt{void}\}} > 0$, $\{\mathtt{void}, q\} = \{\mathtt{void}\}$ makes these equations
     inconsistent (`no_channelFeedback_at_void_of_ne`, `no_channelFeedback_at_void_of_eq`,
     `no_literal_channelFeedback_at_void`, `no_channelFeedback_example_void_house`). Setting
     `channelFeedback` to the identity when $q = \mathtt{void}$ preserves mass on $\{\mathtt{void}, q\}$
     for all $p, q$ (`subsetProb_channelFeedback_void_pair`) and uniquely satisfies all defining
     equations for every non-void $q \neq \mathtt{void}$ (`channelFeedback_unique`).

6. **Multi-channel convex tracking and evaluation order in Higher-Order CER (`main.tex:244-252`, `arXiv:2510.06297v1`)**:
   - *Source text*: `main.tex:249-251` prints $y[t] = \lambda v[t-1] + (1 - \lambda) x[t-1]$,
     $r[t] = \mathit{SC}_{w,\varepsilon,\rho}(x[t])$, and
     $x[t] = \mathit{CS}_\beta(y[t], r[t-1], r[t])$, while Definition 7 states $\mathit{CS}_\beta$
     on unintegrated products.
   - *Counterexamples and repairs (`Feedback.lean`, `HigherOrder.lean`, `HigherOrderExamples.lean`)*:
     `not_isUnintegrated_trackDist_example` shows that a nontrivial convex mixture of two
     unintegrated multi-channel distributions need not be unintegrated, and
     `no_fixedPoint_s2cTiebreakChoice_c2sFeedback` / `no_fixedPoint_s2cChoice_c2sFeedback` show
     that the simultaneous circular fixed-point equation for $(r[t], x[t])$ need not have any
     solution even under all standing parameter and noise hypotheses. Defining `c2sFeedback` via
     `channelMarginal` agrees identically with Definition 7 on unintegrated products
     (`c2sFeedback_productDist`) and reconciles channelwise convex mixtures
     (`c2sFeedback_trackDist_productDist`); evaluating $r[t] = \mathit{SC}(y[t])$ before
     $x[t] = \mathit{CS}_\beta(y[t], r[t-1], r[t])$ (matching `main.tex:234, 247`) makes
     `higherOrderCER` and `higherOrderCERLiteral` well-defined, preserves `IsUnintegrated` at all
     steps (`isUnintegrated_higherOrderCER`), and guarantees finite-step S2C convergence
     (`higherOrderCER_s2cTiebreakIter_converges`).
