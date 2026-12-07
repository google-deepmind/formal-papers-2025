# A Constrained Multi-Fidelity Bayesian Optimization Method

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, closed-form Gaussian acquisition functions,
multi-fidelity cokriging surrogates, algorithmic invariants, and analytical benchmark problems of
`arXiv:2510.10984v1` (`arXiv:2510.10984`, submitted 2025-10-13).

## Formalization Notes

The notes below record two minor notational discrepancies encountered while formalizing the
preprint of Jingyi Wang, Nai-Yuan Chiang, Tucker Hartland, J. Luc Peterson, Jerome Solberg,
and Cosmin G. Petra, *"A Constrained Multi-Fidelity Bayesian Optimization Method"*
(`arXiv:2510.10984v1` / `arXiv:2510.10984`, submitted 2025-10-13), together with their Lean
counterexamples and amended statements in `Papers.arxiv_2510_10984.AcquisitionCalculus`.

### 1. Selection of the Best Observed Merit Value (`argmax` vs. `argmin`)

- **Source location**: Section 2.4, Eq. (12), accompanying discussion, and Algorithm 1 Step 2.
- **Observation**: The constrained optimization problem (Section 1) minimizes $f(x)$ subject to
  $c(x) \ge 0$, and Section 2.4 defines the exact penalty merit function
  $\varphi_t(x) := f(x) + \alpha_t \sum_{j=1}^m c_j^+(x)$ with $\alpha_t > 0$ and nonnegative
  constraint violations $c_j^+(x) = \max\{-c_j(x), 0\} \ge 0$, with observed sample merit values
  $\psi_i(t) = y_i + \alpha_t \sum_{j=1}^m c_j^+(x_i)$. Eq. (12) and Step 2 of Algorithm 1 write
  $t^+ = \arg\max_{i=1,\dots,t} \psi_t(x_i)$ while referring to $\psi_t^+ = \psi_t(x_{t^+})$ as the
  "current best merit function value" and noting that increasing $\alpha_t$ by $c_\alpha > 1$
  whenever $x_{t^+}$ is infeasible eventually makes $\alpha$ large enough to enforce the
  constraint. Because violations add a positive penalty to a minimization objective, $\arg\max$
  selects the largest (most heavily penalized) merit value rather than the smallest (best) merit
  value: whenever the sample set contains both a feasible minimizer and an infeasible point with
  higher objective, $\arg\max$ selects the infeasible sample for every $\alpha_t > 0$ and causes
  $\alpha_t$ to grow geometrically without bound.
- **Lean counterexample**: `Papers.arxiv_2510_10984.argmax_observedMerit_selects_infeasible_and_diverges`
  in `Papers/arxiv_2510_10984/AcquisitionCalculus.lean` exhibits a one-dimensional constrained
  minimization problem on $C = [-1, 1] \subset \mathbb{R}^1$ ($f(x) = \|x\|^2$, $c_1(x) = x_1$)
  with noiseless samples $x^{(0)} = 0 \in C$ (the feasible global minimizer) and
  $x^{(1)} = -1 \in C$ (infeasible), showing that for every $\alpha > 0$ and $c_\alpha > 1$,
  $\psi_0(\alpha) = 0 < 1 + \alpha = \psi_1(\alpha)$, so the unique maximizer of `observedMerit` is
  the infeasible index $1$ and iterating `penaltyUpdate` yields $c_\alpha^n \alpha_0$ for all
  $n \in \mathbb{N}$.
- **Formalized statement**: The closed-form Expected Merit Improvement expectation identity
  `Papers.arxiv_2510_10984.integral_meritImprovement_of_hasLaw` holds for any chosen reference
  sample index $t^+$, and when $t^+$ minimizes `observedMerit` (`argmin`),
  `Papers.arxiv_2510_10984.isFeasible_of_observedMerit_min_gt_threshold` and
  `Papers.arxiv_2510_10984.penaltyUpdate_stabilizes_finitely` prove that whenever at least one
  observed sample is feasible, every minimizer of $\psi_i(\alpha)$ is feasible above an explicit
  finite threshold $\alpha^*$ and Algorithm 1 reaches feasibility and stabilizes in finitely many
  steps.

### 2. Summation Over Multiple Constraints in Expected Merit UCB (Eqs. (17), (18), and (20))

- **Source location**: Section 2.6, Eqs. (17), (18), and (20).
- **Observation**: For $\varphi_t(x) = f(x) + \alpha_t \sum_{j=1}^m c_j^+(x)$, Eq. (17) writes
  $\mathbb{E}_t[\varphi_t(x)] + \sqrt{\beta_{t+1}}\sqrt{\mathbb{V}_t[\varphi_t(x)]} = \mu_t^f(x) + \alpha_t \mathbb{E}_t[c_j^+(x)] + \sqrt{\beta_{t+1}}\sqrt{\mathbb{V}_t[\varphi_t(x)]}$
  (and Eqs. (18) and (20) likewise write $\alpha_t \mathbb{E}_t[c_j^+(x)]$ with unbound index $j$
  while including $\sum_{j=1}^m$ on the accompanying standard-deviation terms). For $m = 1$ the
  expressions coincide, whereas for $m \ge 2$ linearity of expectation gives
  $\alpha_t \sum_{j=1}^m \mathbb{E}_t[c_j^+(x)]$; since $\mathbb{E}_t[c_j^+(x)] > 0$ for every
  nondegenerate Gaussian predictive distribution ($\sigma_t^{c_j}(x) > 0$), omitting
  $\sum_{j=1}^m$ strictly undercounts the expected merit for any single index $j_0 \in \{1, \dots, m\}$.
- **Lean counterexample**: `Papers.arxiv_2510_10984.cucb_single_term_ne_merit_ucb_two_constraints`
  in `Papers/arxiv_2510_10984/AcquisitionCalculus.lean` constructs mutually independent standard
  Gaussian random variables $(F, C_1, C_2)$ for $m = 2$, $\alpha_t = 1$, $\beta_{t+1} = 1$, proving
  that for every single index $j_0 \in \mathrm{Fin}\,2$, the single-term expression is strictly
  smaller than (and hence unequal to) $\mathbb{E}[\varphi_t] + \sqrt{\beta_{t+1}}\sqrt{\mathbb{V}[\varphi_t]}$.
- **Formalized statement**: Restoring $\alpha_t \sum_{j=1}^m \mathbb{E}_t[c_j^+(x)]$ in
  `Papers.arxiv_2510_10984.cucbVarianceForm`, `Papers.arxiv_2510_10984.cucb`, and
  `Papers.arxiv_2510_10984.cucbMin` yields exact reduction to the single-term formula at $m = 1$
  (`Papers.arxiv_2510_10984.cucb_fin_one`) and establishes the three-stage upper-bound chain
  Eq. (17) $\le$ Eq. (18) $\le$ Eq. (20) for all $m \in \mathbb{N}$
  (`Papers.arxiv_2510_10984.cucb_inequality_chain`).

## Source & Attribution

- **Title**: *A Constrained Multi-Fidelity Bayesian Optimization Method*
- **Author(s)**: Jingyi Wang, Nai-Yuan Chiang, Tucker Hartland, J. Luc Peterson, Jerome Solberg, Cosmin G. Petra
- **Copyright**: Copyright © 2025 Jingyi Wang, Nai-Yuan Chiang, Tucker Hartland, J. Luc Peterson, Jerome Solberg, Cosmin G. Petra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.10984 (`arXiv:2510.10984v1` / `arXiv:2510.10984`, submitted 2025-10-13); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2510_10984/` are defined in `namespace Papers.arxiv_2510_10984`
and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
custom axioms and zero imported megatheorems.

- **Formalized under standard Lean axioms**:
  - Zero-mean Gaussian process conditioning under homoscedastic Gaussian noise (Section 2.1),
    Schur-complement positive-semidefinite kernel preservation, exact identification with regular
    conditional multivariate Gaussian distributions, and global positive semidefiniteness and
    continuity of the squared exponential covariance kernel (Section 2.1) on
    `EuclideanSpace ℝ (Fin n)`.
  - Constrained optimization (Section 1), exact $\ell_1$ penalty merit functions (Section 2.4),
    and measure-theoretic expectation and variance derivations for Expected Improvement
    (Section 2.2), Upper Confidence Bound (Section 2.2), Probability of Feasibility and Expected
    Constrained Improvement (Section 2.3), Expected Merit Improvement (Section 2.4), Algorithm 1
    adaptive penalty updates, Additive Expected Constrained Improvement (Section 2.5), and the
    Constrained Upper Confidence Bound moment and variance hierarchy (Section 2.6, Eqs. (17)–(20)).
  - Autoregressive $L$-level multi-fidelity Gaussian process hierarchies (Section 3) on
    `ProbabilityTheory.IsGaussianProcess`, variational GP posterior variance monotonicity under
    sample augmentation, two-fidelity nested-design cokriging block diagonalization and
    mean/variance decoupling, and Algorithm 2 minimum-merit penalty updates (`bestMeritIndex`),
    penalty stabilization, sample-set nesting, domain membership, sample-count, and
    feasibility-free trajectory guarantees.
  - Analytical benchmark formulations (Section 4.1, Table 1, and Appendix A): exact global minimum
    $5 / (4\pi)$ (within $10^{-6}$ of $0.397887$) and constrained uniqueness at $(-\pi, 12.275)$ for
    Branin Examples 1–4 together with low-fidelity feasibility/infeasibility separation; exact
    global minimum $0$ and uniqueness at $(1, 1)$ plus strict feasible-region inclusion for 2D
    Rosenbrock Examples 5–6; 6D Hartmann objectives, first-order Taylor tangency of the
    low-fidelity exponential surrogate at $\nu = -4$, and high-/low-fidelity feasibility of $x^*$
    for Examples 7–8; ICF constraint reformulation and high-current wedge joint affine
    design-polytope convexity, compactness, preload schedules, and 22-to-11 element-segment
    contact-pressure averaging (Section 4.3); and end-to-end intended-domain non-vacuity starting
    from strictly infeasible initial samples.
- **Computational experiments outside formal scope**:
  - Empirical Python/MATLAB optimization trajectories and quartile statistics over repeated random
    Latin-hypercube runs (Section 4 figures).
  - The external archived HYDRA radiation-hydrodynamics simulation database in Section 4.2.
  - The numerical 3D finite-element mortar contact mechanics solver and Ipopt sensitivity-based
    optimization run in Section 4.3.

## Section-to-Module Mapping

| Paper section | Source reference | Lean module |
|:--- |:--- |:--- |
| §1 Introduction (problem statement) | Section 1 | `Papers.arxiv_2510_10984.AcquisitionCalculus` |
| §2.1 Gaussian process & SE kernel | Section 2.1 | `Papers.arxiv_2510_10984.GaussianProcess` |
| §§2.2–2.6 EI, UCB, ECI, EMI, Penalty Update, AECI, CUCB | Sections 2.2–2.6, Algorithm 1, Eqs. (12), (17)–(20) | `Papers.arxiv_2510_10984.AcquisitionCalculus` |
| §3 Multi-fidelity GPs, cokriging & CMFBO algorithm | Section 3, Algorithm 2 | `Papers.arxiv_2510_10984.MultiFidelity` |
| §4 & Appendix A Synthetic examples 1–8, ICF & wedge formulations | Section 4 (Table 1) & Appendix A | `Papers.arxiv_2510_10984.Benchmarks` |
