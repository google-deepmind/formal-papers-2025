# Smart Surrogate Losses for Contextual Stochastic Linear Optimization with Robust Constraints

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2505.22881v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to the compiled LaTeX source of `arXiv:2505.22881v1` (*Smart Surrogate
Losses for Contextual Stochastic Linear Optimization with Robust Constraints* by Hyungki Im,
Wyame Benslimane, and Paul Grigas). Every main-text result in Sections 2 and 3 (Proposition 2.2,
Theorem 2.4, Proposition 3.1, Lemma 3.3, and the Appendix A propositions Proposition A.1 and
Proposition A.2) holds as stated under the paper's standing assumptions. In Appendix B and Appendix C.1, we record minor statement discrepancies where secondary-citation
hypotheses or regularity conditions are left implicit or an inequality direction in descriptive
prose is transposed relative to the plotted equation.

---

### 1. Appendix B, Theorem B.1 (`arXiv-supp.tex:80-85`) and Proposition B.4 (`arXiv-supp.tex:108-114`)

- **Compiled source location (`arXiv:2505.22881v1`)**: `arXiv-supp.tex`, lines 80–85,
  Theorem B.1 (citing Bartlett and Mendelson, *Rademacher and Gaussian Complexities: Risk Bounds
  and Structural Results*, JMLR 3:463–482, 2002) and lines 108–114, Proposition B.4.
- **Note**:
  In `arXiv-supp.tex:75-78`, $\Omega_S(\mathcal{C})$ is defined as
  $\sup_{\mathbf{c} \in \mathcal{C}} (\max_{\mathbf{w} \in S} \mathbf{c}^\top \mathbf{w})$, which
  upper-bounds positive inner products without stating that the induced decision cost
  $\mathrm{cost}(f(\mathbf{x}), \mathbf{c}; \mathcal{U}(\mathbf{x}))$ is nonnegative (it may be
  negative if $S$ and $\mathcal{C}$ allow $\mathbf{c}^\top \mathbf{w} < 0$, increasing the range
  oscillation beyond $\Omega_S(\mathcal{C})$). Applying McDiarmid's bounded-differences
  concentration inequality as in Bartlett and Mendelson (2002) requires the distributions
  $\mathcal{D}$ (and $\tilde{\mathcal{D}}$) to be supported on $X \times \mathcal{C}$
  ($\mathcal{D}((X \times \mathcal{C})^c) = 0$, $\tilde{\mathcal{D}}((X \times \mathcal{C})^c) = 0$) with induced costs in
  $[0, \Omega_S(\mathcal{C})]$ on $X \times \mathcal{C}$ (and $\Omega_S(\mathcal{C}) \ge 0$),
  together with measurability and pointwise separability (`HasCountablePointwiseDense`) of the
  induced cost class for measurability of empirical suprema over uncountable $\mathcal{F}$.
- **Lean theorems**:
  - `Papers.arxiv_2505_22881.bartlett_cost_generalization_bound`
    (`Papers/arxiv_2505_22881/GeneralizationBounds.lean`) and
    `Papers.arxiv_2505_22881.reweighted_cost_generalization_bound_pointwise`,
    `Papers.arxiv_2505_22881.reweighted_cost_generalization_bound_uniform`
    (`Papers/arxiv_2505_22881/ReweightedGeneralization.lean`), making explicit the
    $X \times \mathcal{C}$ support, $[0, \Omega_S(\mathcal{C})]$ range bound, measurability,
    and pointwise separability hypotheses.

---

### 2. Appendix B, Proposition B.2 (`arXiv-supp.tex:87-94`)

- **Compiled source location (`arXiv:2505.22881v1`)**: `arXiv-supp.tex`, lines 87–94,
  Proposition B.2 (labeled `prop:linear` in the source, citing Corollary 3 of El Balghiti,
  Elmachtoub, Grigas, and Tewari, *Generalization Bounds in the Predict-then-Optimize Framework*,
  Math. Oper. Res. 48(4):2043–2065, 2023).
- **Note**:
  Proposition B.2 writes that for the linear hypothesis class
  $\mathcal{F}_{\mathrm{lin}} := \{\mathbf{x} \mapsto \mathbf{B}\mathbf{x} \mid \mathbf{B} \in \mathbb{R}^{d \times p}\}$
  and the collection of context-dependent feasible sets
  $\mathbb{S} := \{\mathcal{S}(\mathbf{x}) : \mathbf{x} \in \mathcal{X}\}$ with radius bound
  $\rho(\mathbb{S}) := \max_{\mathcal{S} \in \mathbb{S}} \max_{\mathbf{w} \in \mathcal{S}} \|\mathbf{w}\|_2$,
  $$\mathfrak{R}_{\mathrm{cost}}^n(\mathcal{F}_{\mathrm{lin}}) \le
    2 d \Omega_S(\mathcal{C}) \sqrt{\frac{2 p \log(2 n \rho(\mathbb{S}) d)}{n}} + O\left(\frac{1}{n}\right).$$
  Two hypotheses from El Balghiti et al. (2023) Corollary 3 are omitted in the printed statement:
  1. The logarithm argument requires $2 n \rho(\mathbb{S}) d \ge 1$; when $0 < 2 n \rho(\mathbb{S}) d < 1$
     (for instance $d = 1$, $n = 1$, and $S = \overline{B}(0, 1/4)$ so $\rho(\mathbb{S}) = 1/4$),
     $\log(2 n \rho(\mathbb{S}) d) = -\log 2 < 0$ while $\mathfrak{R}_{\mathrm{cost}}^1(\mathcal{F}_{\mathrm{lin}}) = 1/4 > 0$.
  2. In El Balghiti et al. (2023) Corollary 3, the feasible region is assumed strongly convex
     (`IsStronglyConvexSet R_sc` in the sense of Vial 1982, yielding the normal-cone Lipschitz bound
     $\|\mathbf{w}_1 - \mathbf{w}_2\| \le 2 R_{\mathrm{sc}} \|\mathbf{v}_1 - \mathbf{v}_2\|$ for unit
     optimizers), together with bounded $\mathcal{C}$, support condition
     $\mathcal{D}((X \times \mathcal{C})^c) = 0$, nonempty compact feasible sets $\mathcal{S}(\mathbf{x})$
     for $\mathbf{x} \in X$, oracle validity `IsValidOracle S h wStar`, and
     $|\langle \mathbf{c}, \mathbf{w} \rangle| \le \Omega_S(\mathcal{C})$ on $\mathcal{C} \times S$.
     When $\mathcal{S}(\mathbf{x})$ has a flat boundary face and
     $w^*(\hat{\mathbf{c}}, \mathcal{U}(\mathbf{x})) \in W^*(\hat{\mathbf{c}}, \mathcal{U}(\mathbf{x}))$
     is an arbitrary valid optimal-solution selection oracle across context-dependent uncertainty
     sets $\mathcal{U}(\mathbf{x})$, the induced cost class can shatter arbitrary finite samples of
     distinct contexts and maintain a constant Rademacher complexity
     $\mathfrak{R}_{\mathrm{cost}}^n(\mathcal{F}_{\mathrm{lin}}) = 4/5 > 0$ for all $n \ge 1$.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2505_22881.counterexample_prop_linear_unconstrained`
    (`Papers/arxiv_2505_22881/GeneralizationBounds.lean`): on $p = d = m = l = 1$ with compact
    convex $S = \overline{B}(0, 1/4)$ (nonempty interior), $\mathcal{C} = \{e_0\}$, and
    $w^* = \mathrm{optimalOracle}\,S\,0$, proves $\Omega_S(\mathcal{C}) = \rho(\mathbb{S}) = 1/4$,
    $2 n \rho(\mathbb{S}) d = 1/2 < 1$, $\log(2 n \rho(\mathbb{S}) d) < 0$, and
    $\mathfrak{R}_{\mathrm{cost}}^1(\mathcal{F}_{\mathrm{lin}}) = 1/4$.
  - `Papers.arxiv_2505_22881.counterexample_prop_linear_context_shattering`
    (`Papers/arxiv_2505_22881/GeneralizationBounds.lean`): on $p = 1, d = 2, m = 1, l = 1$ with
    $S = \overline{B}(0, 1) \subseteq \mathbb{R}^2$, affine constraint $h(\mathbf{w}; \mathbf{a})_0 = \langle e_0, \mathbf{w} \rangle + 3/5$
    (so every $\mathcal{S}(\mathcal{U}(\mathbf{x}))$ is compact, convex, and has nonempty
    interior), $\Omega_S(\mathcal{C}) = \rho(\mathbb{S}) = 1$, $\mathcal{D}((X \times \mathcal{C})^c) = 0$,
    and a valid optimal-solution oracle `IsValidOracle S h wStar`, proves
    $\mathfrak{R}_{\mathrm{cost}}^n(\mathcal{F}_{\mathrm{lin}}) = 4/5$ for all $n \ge 1$.
- **Amended Lean theorem**:
  - `Papers.arxiv_2505_22881.costRademacherComplexity_linear_le`
    (`Papers/arxiv_2505_22881/GeneralizationBounds.lean`, using covering helpers in
    `Papers/arxiv_2505_22881/LinearCoveringHelpers.lean`): derives the finite
    $(C_0 / n)$-covering net of cardinality $\le (2 n \rho(\mathbb{S}) d)^{4 d^2 p}$ directly from
    linearity (`linearHypothesisClass p d`), Sauer–Shelah halfspace sign-pattern counting, zero-set
    subspace counting, a $(1/n)$-net on $S^{d-1}$, and Vial's strong-convexity Lipschitz bound
    under `IsStronglyConvexSet R_sc`, and concludes via Massart's finite-class lemma that there
    exists $C_0 \ge 0$ (independent of $n$) satisfying Proposition B.2 whenever
    $2 n \rho(\mathbb{S}) d \ge 1$.

---

### 3. Appendix B, Lemma B.3 (`arXiv-supp.tex:99-105`) and Proposition B.4 (`arXiv-supp.tex:108-114`)

- **Compiled source location (`arXiv:2505.22881v1`)**: `arXiv-supp.tex`, lines 99–105, Lemma B.3
  (labeled `lem:kmm` in the source, citing Lemma 4 of Huang, Gretton, Borgwardt, Schölkopf, and
  Smola, *Correcting Sample Selection Bias by Unlabeled Data*, NIPS 2006) and lines 108–114,
  Proposition B.4.
- **Note**:
  Lemma B.3 states that for an arbitrary hypothesis class $\mathcal{F}$ and $\beta(\mathbf{x}) \in [0, B]$,
  with probability at least $1 - \delta$ over $n$ i.i.d. samples from $\mathcal{D}$ and $\tilde{\mathcal{D}}$,
  for all $f \in \mathcal{F}$,
  $$|\hat{\mathcal{R}}_{\mathcal{D}}^n(f) - \hat{\mathcal{R}}_{\beta\tilde{\mathcal{D}}}^n(f)| \le
    \left(1 + \sqrt{2 \log(2 / \delta)}\right) \Omega_S(\mathcal{C}) \sqrt{\frac{B^2 + 1}{n}}.$$
  In Huang et al. (2006) Lemma 4, this bound is derived for the Hilbert-space mean discrepancy of a
  fixed feature map $\Phi$ in an RKHS unit ball (or for a single fixed function $f$) under unbiased
  reweighting. When stated uniformly over an arbitrary hypothesis class $\mathcal{F}$ without
  complexity control on $\mathcal{F}$ (such as Rademacher complexity terms under $\mathcal{D}$ and
  $\beta\tilde{\mathcal{D}}$), the uniform supremum
  $\sup_{f \in \mathcal{F}} |\hat{\mathcal{R}}_{\mathcal{D}}^n(f) - \hat{\mathcal{R}}_{\beta\tilde{\mathcal{D}}}^n(f)|$
  need not decay as $O(n^{-1/2})$ even when covariate-shift unbiasedness holds for every
  $f \in \mathcal{F}$.
- **Compiling Lean counterexample**:
  - `Papers.arxiv_2505_22881.counterexample_lem_kmm_uniform_unrestricted`
    (`Papers/arxiv_2505_22881/ReweightedGeneralization.lean`): on $p = d = m = l = 1$ with
    $S = \overline{B}(\frac{1}{2}e_0, \frac{1}{2})$, $\mathcal{C} = \{e_0\}$,
    $\Omega_S(\mathcal{C}) = 1$, $B = 1$, $\beta \equiv 1$, $\tilde{\mathcal{D}} = \mathcal{D}$
    with atomless context marginal $\mathrm{Uniform}(0, 1)$, $\mathcal{U}(\mathbf{x}) = \mathrm{univ}$,
    and $w^* = \mathrm{optimalOracle}\,S\,0$, proves covariate-shift unbiasedness for every
    $f : \mathbb{R}^1 \to \mathbb{R}^1$, yet for $\mathcal{F} = \mathrm{Set.univ}$ and every
    $n \ge 1$, almost every sample pair admits a measurable $f \in \mathcal{F}$ with costs in
    $[0, 1]$ almost surely and
    $|\hat{\mathcal{R}}_{\mathcal{D}}^n(f) - \hat{\mathcal{R}}_{\beta\tilde{\mathcal{D}}}^n(f)| = 1$,
    so at $n = 32, \delta = 1/2$ the printed right-hand side is $< 1$ while the uniform event has
    probability $0 < 1 - \delta$.
- **Amended Lean theorems**:
  - `Papers.arxiv_2505_22881.empirical_reweighted_diff_le_pointwise` and
    `Papers.arxiv_2505_22881.reweighted_cost_generalization_bound_pointwise`
    (`Papers/arxiv_2505_22881/ReweightedGeneralization.lean`): prove the exact right-hand side of
    Lemma B.3 and Proposition B.4 for any fixed predictor $f \in \mathcal{F}$ under unbiased
    importance reweighting on $X \times \mathcal{C}$-supported distributions with costs bounded by
    $\Omega_S(\mathcal{C})$ (in $[0, \Omega_S(\mathcal{C})]$ for Proposition B.4) on $X \times \mathcal{C}$.
  - `Papers.arxiv_2505_22881.empirical_reweighted_diff_le_uniform` and
    `Papers.arxiv_2505_22881.reweighted_cost_generalization_bound_uniform`
    (`Papers/arxiv_2505_22881/ReweightedGeneralization.lean`): prove the uniform-over-$\mathcal{F}$
    analogues of Lemma B.3 and Proposition B.4 for any pointwise-separable hypothesis class
    $\mathcal{F}$ on $X \times \mathcal{C}$-supported distributions with costs bounded by
    $\Omega_S(\mathcal{C})$ (in $[0, \Omega_S(\mathcal{C})]$ for Proposition B.4) on $X \times \mathcal{C}$
    by including the Rademacher complexity terms of $\mathcal{F}$ under $\mathcal{D}$ and
    $\beta\tilde{\mathcal{D}}$.

---

### 4. Appendix C.1, Toy Example Region Inequalities (`arXiv-supp.tex:170-182`)

- **Compiled source location (`arXiv:2505.22881v1`)**: `arXiv-supp.tex`, lines 170–182
  (Section C.1.1, companion to Figure 1(a) `Images/CostCurves.png`).
- **Formalization note**:
  Line 171 defines the two conditional expectation curves on $[-1, 1]$ as
  $\mathbb{E}[c_1 \mid x] = -4x^2 + 4$ and $\mathbb{E}[c_2 \mid x] = \frac{1}{8}(x + 1)^2 + 2.75$,
  which intersect at $\bar{x}_1 = \frac{-1 - \sqrt{298}}{33} \approx -0.553$ and
  $\bar{x}_2 = \frac{-1 + \sqrt{298}}{33} \approx 0.493$. As plotted in Figure 1(a)
  (`Images/CostCurves.png`) and noted on line 181 ("even though the true optimal choice is item 2"
  in region $A$), the downward-opening parabola $\mathbb{E}[c_1 \mid x]$ satisfies
  $\mathbb{E}[c_1 \mid x] < \mathbb{E}[c_2 \mid x]$ on the outer regions $A = [-1, \bar{x}_1)$ and
  $C = (\bar{x}_2, 1]$, and $\mathbb{E}[c_2 \mid x] < \mathbb{E}[c_1 \mid x]$ on the middle region
  $B = (\bar{x}_1, \bar{x}_2)$ (the prose sentence on line 179 transposes the strict inequality
  signs between $c_1$ and $c_2$).
- **Lean theorems**:
  - `Papers.arxiv_2505_22881.toyMeanC1_eq_toyMeanC2_iff`,
    `Papers.arxiv_2505_22881.toyMeanC2_lt_toyMeanC1_of_mem_Ioo`,
    `Papers.arxiv_2505_22881.toyMeanC1_lt_toyMeanC2_of_lt_toyXBar1`, and
    `Papers.arxiv_2505_22881.toyMeanC1_lt_toyMeanC2_of_toyXBar2_lt`
    (`Papers/arxiv_2505_22881/CostAndSurrogate.lean`).

## Source & Attribution

- **Title**: *Smart Surrogate Losses for Contextual Stochastic Linear Optimization with Robust Constraints*
- **Author(s)**: Hyungki Im, Wyame Benslimane, Paul Grigas
- **Copyright**: Copyright © 2025 Hyungki Im, Wyame Benslimane, Paul Grigas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.22881 (`arXiv:2505.22881v1`); arXiv cs.LG / math.OC / stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, propositions, lemmas, and theorems across the main paper
and appendices of `arXiv:2505.22881v1`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) without external axiom extensions:

- **Contextual chance-constrained and robust linear optimization (Section 2)**:
  Formalized on `EuclideanSpace ℝ (Fin d)` with constraint parameters in
  `EuclideanSpace ℝ (Fin m)`, constraint maps valued in `Fin l → ℝ`, and contexts in
  `EuclideanSpace ℝ (Fin p)`. Covers compactness and convexity of the robust feasible region
  $\mathcal{S}(\hat{\mathcal{U}})$, linearity of conditional expectation in the objective, and both
  marginal and conditional robust-to-chance feasibility guarantees (Remark 2.1).
- **Cost metrics, convex surrogate $\mathrm{cost}_+$, and SPO-RC / SPO-RC+ losses (Sections 2.1 & 2.3)**:
  Covers existence of optimal solutions on compact feasible regions, true-cost optimality,
  Proposition 2.2 (surrogate upper bound $\mathrm{cost} \le \mathrm{cost}_+$, explicit subgradient
  $2(w^*(\mathbf{c}, \hat{\mathcal{U}}) - w^*(2\hat{\mathbf{c}} - \mathbf{c}, \hat{\mathcal{U}}))$,
  and convexity of $\mathrm{cost}_+$), nonnegativity and $\Delta_S(\mathcal{C})$ upper bound of the
  SPO-RC loss, surrogate upper bound $\ell_{\mathrm{SPO\text{-}RC}} \le \ell_{\mathrm{SPO\text{-}RC+}}$
  when $\mathbf{a} \in \hat{\mathcal{U}}$, and convexity of $\ell_{\mathrm{SPO\text{-}RC+}}$.
- **Fisher consistency (Section 2.2 & Appendix A.1)**:
  Covers Proposition A.1 (`prop:spo5`), Assumption 2.3 (`assm:fisher`), Proposition A.2
  (`prop:spo6`, strict uniqueness of $\bar{\mathbf{c}} = \mathbb{E}[\mathbf{c} \mid \mathbf{x}_0]$
  as the minimizer of $R_{\mathrm{cost}_+}$), Theorem 2.4 (`thm:fisher`, pointwise and population
  Fisher consistency of $\mathrm{cost}_+$ and $\ell_{\mathrm{SPO\text{-}RC+}}$ with $\mathrm{cost}$
  and $\ell_{\mathrm{SPO\text{-}RC}}$), and a concrete 2D intended-domain inhabitation witness.
- **Split conformal prediction, data truncation, and importance reweighting (Sections 3.1 & 3.2, Appendix A.2)**:
  Covers Proposition 3.1 (`thm:conformal`, finite-sample marginal coverage $\ge 1 - \alpha$ of
  split conformal uncertainty sets without tie-breaking assumptions), Assumption 3.2 (`assm:cond`),
  Lemma 3.3 (`lem:cond`, invariance of the conditional cost distribution under truncation on
  $\mathbf{a} \in \mathcal{U}(\mathbf{x})$), the covariate-shift importance reweighting identity
  $\mathbb{E}_{\mathcal{D}}[\mathrm{cost}] = \mathbb{E}_{\tilde{\mathcal{D}}}[\beta(\mathbf{x})\mathrm{cost}]$,
  and existence of optimal weights for the Kernel Mean Matching quadratic program (`eqn:kmm`) and
  Algorithm 1 (`alg:sporc`).
- **Applications and robust counterpart reformulations (Section 4 & Appendix C)**:
  Covers the `NormSPORCTest` evaluation metric, exact second-order cone program (SOCP) and linear
  program (LP) dual-norm reformulations for the $\ell_2$-conformal fractional knapsack,
  $\ell_1$-conformal fractional knapsack, and $\ell_2$-conformal alloy production covering
  problems, and the exact intersection points and region ordering of the two-item conditional
  expectation curves in Appendix C.1.
- **Generalization bounds (Appendix B)**:
  Covers Theorem B.1 (`thm:bartlett`), Proposition B.2 (`prop:linear`), Lemma B.3 (`lem:kmm`), and
  Proposition B.4, along with counterexamples and amended statements for the secondary-citation
  hypotheses omitted in Appendix B (documented in `## Formalization Notes`).

## Section-to-Module Mapping

| Paper Section / Appendix | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2, Section 2.1, Section 2.3, Section 4, Appendix C | `Papers.arxiv_2505_22881.CostAndSurrogate` | `robustFeasibleSet`, `contextFeasibleSet`, `conditional_chance_feasible_of_robust`, `marginal_chance_feasible_of_robust`, `optimalSolutionSet`, `IsValidOracle`, `optimalOracle`, `costMetric`, `costPlusMetric`, `costMetric_le_costPlusMetric`, `costPlusMetric_subgradient`, `convexOn_costPlusMetric`, `sporcLoss`, `sporcPlusLoss`, `sporcLoss_nonneg`, `sporcLoss_le_sporcPlusLoss_of_mem`, `knapsack_l2_robust_iff_socp`, `knapsack_l1_robust_iff_lp`, `alloy_l2_robust_iff_socp`, `toyMeanC1_eq_toyMeanC2_iff` |
| Section 2.2, Appendix A.1 | `Papers.arxiv_2505_22881.FisherConsistency` | `condCostRisk`, `condCostPlusRisk`, `popCostRisk`, `popCostPlusRisk`, `condMeanPredictor`, `optimalSolutionSet_subset_of_forall_oracle_isMin_condCostRisk`, `isMin_condCostRisk_of_subsingleton_subset`, `SatisfiesPointwiseFisherAssumption`, `SatisfiesFisherAssumption`, `isUniqueMin_condCostPlusRisk_condMeanCost`, `fisher_consistency_pointwise`, `fisher_consistency_population`, `reweighted_truncated_fisher_consistency`, `exists_nontrivial_fisher_instance_fin2` |
| Section 3.1, Section 3.2, Appendix A.2 | `Papers.arxiv_2505_22881.ConformalAndReweighting` | `conformalScore`, `conformalRank`, `empiricalOrderStat`, `conformalQuantile`, `conformalUncertaintySet`, `split_conformal_marginal_coverage_rank`, `split_conformal_marginal_coverage`, `truncated_cond_cost_marginal_eq`, `covariate_shift_reweighting_integral_eq`, `kmmKernelMatrix`, `kmmKappaVector`, `kmmObjective`, `kmmFeasibleSet`, `exists_isMinOn_kmmObjective`, `truncatedIndexFinset`, `reweightedTruncatedEmpiricalObj` |
| Appendix B (Proposition B.2 covering helpers) | `Papers.arxiv_2505_22881.LinearCoveringHelpers` | `card_range_linear_posSet_le`, `card_range_zeroSet_le`, `exists_unitSphere_net`, `clm_inner_eq_sum`, `empiricalRademacherComplexity_le_of_finite_cover` |
| Appendix B (Theorem B.1 & Proposition B.2) | `Papers.arxiv_2505_22881.GeneralizationBounds` | `inducedCostFn`, `inducedCostClass`, `populationCostRisk`, `empiricalCostRisk`, `reweightedEmpiricalCostRisk`, `costRademacherComplexity`, `omegaBound`, `feasibleSetFamily`, `feasibleRadiusBound`, `linearHypothesisClass`, `IsStronglyConvexSet`, `isStronglyConvexSet_closedBall`, `bartlett_cost_generalization_bound`, `costRademacherComplexity_linear_le`, `counterexample_prop_linear_unconstrained`, `counterexample_prop_linear_context_shattering` |
| Appendix B (Lemma B.3 & Proposition B.4) | `Papers.arxiv_2505_22881.ReweightedGeneralization` | `empirical_reweighted_diff_le_pointwise`, `empirical_reweighted_diff_le_uniform`, `counterexample_lem_kmm_uniform_unrestricted`, `reweighted_cost_generalization_bound_pointwise`, `reweighted_cost_generalization_bound_uniform` |
