# Formalization of `arXiv:2503.04315v1`: Statistically Robust WDRO

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, concentration inequalities, generalization and
robustness certificates, game-theoretic equilibria, strong duality theorems, and classification
reformulation in Shuang Liu, Yihan Wang, Yifan Zhu, Yibo Miao, and Xiao-Shan Gao, *Provable
Robust Overfitting Mitigation in Wasserstein Distributionally Robust Optimization*
(`arXiv:2503.04315v1`, ICLR 2025).

## Formalization Notes

The notes below record verified statement discrepancies identified during the formalization of
Shuang Liu, Yihan Wang, Yifan Zhu, Yibo Miao, and Xiao-Shan Gao, *Provable Robust Overfitting
Mitigation in Wasserstein Distributionally Robust Optimization* (`arXiv:2503.04315v1`, ICLR 2025).
Each item below cites the exact compiled location in `main.tex`
(`arXiv:2503.04315v1`), documents a compiling Lean 4 counterexample on canonical carriers in
`Papers/arxiv_2503_04315/ErrataCounterexamples.lean`, and specifies the amended theorem formalized
in this repository.

### 1. Simplex Covering Factor in the Finite-Sample Concentration and Generalization Bounds

- **Compiled source location (`arXiv:2503.04315v1`)**: `main.tex`,
  Theorem 3 (, lines 299–307), Theorem 5 (,
  lines 347–356), Lemma 17 (, lines 1101–1134), and Theorem 18
  (, lines 1215–1222).
- **Note**: Lemma 17 and Theorems 3, 5, and 18 state the lower bound
  $$1 - e^{-\gamma n}\left(\frac{4}{\delta}\right)^{m(\mathcal{Z}, \delta)}, \qquad
    \delta = \left(\frac{\varepsilon}{\mathrm{diam}(\mathcal{Z}) + 1}\right)^p
    \quad \text{(or } \delta = \left(\frac{\sigma}{\mathrm{diam}(\mathcal{Z}) + 1}\right)^p\text{)},$$
  where $m(\mathcal{Z}, \delta)$ denotes the internal $\delta$-covering number of $\mathcal{Z}$.
  In the proof of Lemma 17 (`main.tex:1126`), the Sanov covering argument over a finite
  partition of $\mathcal{Z}$ into $m(\mathcal{Z}, \delta)$ cells of radius $\delta$ bounds the
  internal $\delta$-covering number $m_{\mathrm{LP}}(\mathcal{P}(\mathcal{Z}), \delta)$ of the
  space of Borel probability measures in the Lévy–Prokhorov metric by
  $(4 / \delta)^{m(\mathcal{Z}, \delta)}$. However, discretizing the $(m - 1)$-dimensional
  probability simplex $\Delta_{m-1} \subset [0, 1]^m$ so that cellwise $\ell_1$ approximation
  errors sum to at most $\delta$ requires grid spacing $\delta / m$ per coordinate (yielding
  $(4 m / \delta)^m$ simplex grid points), together with a partition-projection slack factor
  because points inside a cell of radius $\delta / 2$ lie within distance $\delta$ of one another.
  Even when $m(\mathcal{Z}, \delta) = 1$, projecting onto a single point only controls
  Lévy–Prokhorov distance by $\mathrm{diam}(\mathcal{Z})$, which can equal $2\delta > \delta$.
- **Compiling counterexample (`Papers/arxiv_2503_04315/ErrataCounterexamples.lean`)**:
  Let $\mathcal{Z} = [0, 1 / 4]^{100}$ (`Err1Space`) equipped with the $\ell_\infty$ product
  metric, and let $\mathcal{D}$ (`err1TrueDist`) be the uniform probability distribution on the
  $2^{100}$ Boolean corners $\{0, 1 / 4\}^{100}$, which have pairwise $\ell_\infty$-distance
  $1 / 4$. Taking $p = 1$, $\varepsilon = 5 / 32$, $\gamma = 1 / 100$, and $n = 1000$ gives
  $\mathrm{diam}(\mathcal{Z}) = 1 / 4$ (`err1_diam_eq`), $\delta = 1 / 8$ (`err1_delta_eq`),
  internal covering number $m(\mathcal{Z}, 1 / 8) = 1$ (`err1_coveringNumber_eq_one`, centered at
  $(1 / 8, \dots, 1 / 8)$), and a claimed right-hand side $1 - 32 e^{-10} > 31 / 32$
  (`err1_claimed_rhs_gt`). On the other hand, every $1000$-point empirical measure $\mathcal{D}_n$
  is supported on at most $1000$ corners; every distribution within $W_1$-distance $11 / 64$ of
  $\mathcal{D}_n$ assigns probability at least $3 / 14$ to the $(7 / 32)$-thickening of those
  corners, whereas $\mathcal{D}$ assigns that thickening probability at most $1000 \cdot 2^{-100}$.
  By Pinsker's inequality, no distribution in the $W_1$-ball lies within KL divergence $1 / 100$ of
  $\mathcal{D}$. Hence the event of Lemma 17 (`err1_lemma17_counterexample`) and the uniform
  certificates of Theorems 3, 5, and 18 (`err1_thm3_counterexample`, `err1_thm5_counterexample`
  with $\varepsilon_{\mathrm{adv}} = 1 / 64$ and $\sigma = 5 / 32$, and
  `err1_thm18_counterexample` with $\mathcal{D}_{\mathrm{test}} = \mathcal{D}$) hold with
  probability $0$.
- **Amended formalization (`Papers/arxiv_2503_04315/SanovGeneralization.lean`)**:
  Replacing $(4 / \delta)^{m(\mathcal{Z}, \delta)}$ with $(8 / \delta)^{m(\mathcal{Z}, \delta / 2)}$
  restores validity for all nonempty compact Borel metric spaces $\mathcal{Z}$, all $p \ge 1$, all
  $\varepsilon, \sigma, \gamma > 0$, and all $n \ge 1$.

### 2. Attainment of the Learner's Minimum and Nash Equilibrium Without Compactness of $\Theta$

- **Compiled source location (`arXiv:2503.04315v1`)**: `main.tex`,
  Theorem 11 (, lines 435–442, and Appendix A.4, lines 1354–1376).
- **Note**: Theorem 11 assumes Assumption 8, convexity of $\Theta$, and
  convexity of $L(\theta, z)$ in $\theta$, and writes
  $$\min_{\theta \in \Theta} \max_{\mathcal{D}' \in \mathcal{U}(\mathcal{D}_n)}
    \mathbb{E}_{\mathcal{D}'}[L(\theta, z)] =
    \max_{\mathcal{D}' \in \mathcal{U}(\mathcal{D}_n)} \min_{\theta \in \Theta}
    \mathbb{E}_{\mathcal{D}'}[L(\theta, z)],$$
  concluding in the surrounding text (`main.tex:433, 444`) that a zero-sum Nash equilibrium exists.
  Without compactness (or coercivity) of $\Theta$, Sion's minimax theorem equates
  $\inf_{\theta \in \Theta} \max_{\mathcal{D}' \in \mathcal{U}(\mathcal{D}_n)}$ and
  $\max_{\mathcal{D}' \in \mathcal{U}(\mathcal{D}_n)} \inf_{\theta \in \Theta}$ (with the
  adversary's outer maximum attained), whereas the learner's infimum over $\Theta$ need not be
  attained and a zero-sum Nash equilibrium need not exist.
- **Compiling counterexample (`Papers/arxiv_2503_04315/ErrataCounterexamples.lean`)**:
  On the compact singleton data space $\mathcal{Z} = [0, 0] \subseteq \mathbb{R}$ with
  $\Theta = \mathbb{R}$ and $L(\theta, z) = e^{-\theta}$ (`err2Loss`), Assumption 8 and convexity
  in $\theta$ hold (`err2_lossAssumption`), yet $\mathcal{L}_{0, 1}(\theta, \delta_0) = e^{-\theta}$
  attains no minimum on $\mathbb{R}$ (`err2_not_exists_min_srWdroLoss`) and no zero-sum Nash
  equilibrium exists (`err2_not_exists_nash`).
- **Amended formalization (`Papers/arxiv_2503_04315/GameEquilibria.lean`)**:
  `minimax_theorem` formalizes the noncompact–compact Sion minimax equality with $\inf_{\theta \in
  \Theta_0}$ and adversary attainment $\mathcal{D}^* \in \mathcal{U}(\mathcal{D}_0)$, while
  `nash_equilibrium_exists` establishes attainment of the learner's minimum and existence of a
  zero-sum Nash equilibrium when $\Theta_0$ is additionally compact.

### 3. Measure of Integration on the Left-Hand Side of the KL Dual Lemma

- **Compiled source location (`arXiv:2503.04315v1`)**: `main.tex`,
  Lemma 21 (, lines 1418–1425).
- **Note**: Lemma 21 (citing Van Parys, Mohajerin Esfahani, and Kuhn, *Management Science*
  67(6), 2021) is typeset with $\mathbb{E}_{\mathcal{D}'}[L(\theta, z)]$ on the left-hand side:
  $$\sup_{\mathcal{Q} \in \mathcal{P}(\mathcal{Z}),\, \mathrm{KL}(\mathcal{D}', \mathcal{Q}) \le \gamma}
    \mathbb{E}_{\mathcal{D}'}[L(\theta, z)] =
    \inf_{\beta \ge 0,\, \eta \ge \max_{\xi \in \mathcal{Z}} L(\theta, \xi)}
    \left\{\int \beta \log\left(\frac{\beta}{\eta - L(\theta, \xi)}\right)\, \mathrm{d}\mathcal{D}'(\xi)
    + (\gamma - 1)\beta + \eta\right\}.$$
  Because $\mathcal{D}'$ is fixed in the supremum, the literal left-hand side is constant in
  $\mathcal{Q}$ and equals $\mathbb{E}_{\mathcal{D}'}[L(\theta, z)]$, whereas the intended dual
  identity (matching Van Parys–Esfahani–Kuhn 2021 and line 1396 of `main.tex`) maximizes
  $\mathbb{E}_{\mathcal{Q}}[L(\theta, z)]$ over $\mathcal{Q}$ satisfying
  $\mathrm{KL}(\mathcal{D}', \mathcal{Q}) \le \gamma$.
- **Compiling counterexample (`Papers/arxiv_2503_04315/ErrataCounterexamples.lean`)**:
  On $\mathcal{Z} = \mathrm{Bool}$ with $\mathcal{D}' = \delta_{\mathrm{false}}$ (`err3D'`),
  $L(\mathrm{true}) = 1$, $L(\mathrm{false}) = 0$ (`err3Loss`), and $\gamma = \log 2 > 0$
  (`err3Gamma`), the literal left-hand side evaluates to $0$ (`err3_literal_lhs_eq_zero`), while
  the dual infimum on the right-hand side evaluates to $1 / 2$ (`err3_rhs_eq_half`), yielding
  inequality (`err3_literal_kl_dual_ne`).
- **Amended formalization (`Papers/arxiv_2503_04315/KLDuality.lean`)**:
  `kl_dual_eq` formalizes the corrected Donsker–Varadhan / Van Parys–Esfahani–Kuhn dual
  identity with $\sup_{\mathcal{Q} \in \mathrm{klBall}\ \gamma\ \mathcal{D}'}
  \mathbb{E}_{\mathcal{Q}}[f(z)]$ on the left-hand side.

## Source & Attribution

- **Title**: *Provable Robust Overfitting Mitigation in Wasserstein Distributionally Robust Optimization*
- **Author(s)**: Shuang Liu, Yihan Wang, Yifan Zhu, Yibo Miao, Xiao-Shan Gao
- **Copyright**: Copyright © 2025 Shuang Liu, Yihan Wang, Yifan Zhu, Yibo Miao, Xiao-Shan Gao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.04315 (`arXiv:2503.04315v1`); ICLR 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Built directly over `MeasureTheory.ProbabilityMeasure`,
  `TauCeti.wassersteinEDist`, `InformationTheory.klDiv`, `MeasureTheory.levyProkhorovEDist`,
  `MeasureTheory.etvDist` / `tvDist`, `Metric.coveringNumber`,
  `TauCeti.Probability.empiricalMeasureOfFintype`, `TauCeti.transportCost`,
  `GameTheory.IsSaddlePointOn` / `IsNashEquilibriumOn`, Sion's minimax theorem
  (`Optimization.iSup_iInf_eq_iInf_iSup_of_quasiconvexOn_quasiconcaveOn`), and measurable argmax
  selection (`MeasureTheory.exists_measurable_mem_argmaxCorrespondence_of_upperSemicontinuous`).
- **Formalization notes and repairs**: Three compiled statement discrepancies identified in
  `arXiv:2503.04315v1` are disproved with explicit compiling counterexamples on canonical carriers
  in `Papers/arxiv_2503_04315/ErrataCounterexamples.lean` and documented with their repaired
  statements in `## Formalization Notes`:
  1. Simplex covering factor $(4 / \delta)^{m(\mathcal{Z}, \delta)}$ vs. repaired
     $(8 / \delta)^{m(\mathcal{Z}, \delta / 2)}$ in Lemma 17 (`lemma-ldp`) and Theorems 3, 5,
     and 18 (`thm: gen`, `thm: robusness`, `thm: robust-shift`).
  2. Attainment of the learner's minimum and existence of a zero-sum Nash equilibrium in Theorem 11
     (`thm: minimax`) when $\Theta$ is not assumed compact.
  3. Left-hand side integration measure typo ($\mathbb{E}_{\mathcal{D}'}$ vs.
     $\mathbb{E}_{\mathcal{Q}}$) in Appendix A.5 Lemma 21 (`lemma:KL-dual`).
- **Formalization boundary**: Empirical training experiments on CIFAR-10 / CIFAR-100 with ResNet-18
  (Section 6 and Appendix A.6) and the iterative SGD / PGD training procedure in Algorithm 1 beyond
  the classification sample-shift metric, UDR temperature-scaled cost, and finite-sample
  KL-reweighted inner problem (`eq: approximate loss`) are outside the mathematical theorem scope.

## Module Map

All Lean 4 declarations reside inside `namespace Papers.arxiv_2503_04315`:

- `Papers/arxiv_2503_04315.lean` — Umbrella import module re-exporting all submodules.
- `Papers/arxiv_2503_04315/Defs.lean` — Ambiguity sets (`wassersteinBall`, `klBall`, `ambiguitySet`),
  statistically robust losses (`srWdroLoss`, `srWdroELoss`), adversarial losses (`advLoss`,
  `advELoss`), discrepancy functionals (`paperLPEDist`, `paperTVEDist`, `lpShiftDiscrepancy`),
  `LossAssumption`, equilibrium predicates (`IsStackelbergEquilibriumOn`,
  `IsZeroSumNashEquilibriumOn`), dual objectives (`klDualObj`, `srWdroDualInner`, `srWdroDualObj`),
  and Section 5 classification definitions (`sampleShiftDist`, `tempScaledDist`,
  `empiricalKlApproxLoss`).
- `Papers/arxiv_2503_04315/Discrepancies.lean` — Equivalence of `paperLPEDist` and `paperTVEDist`
  with Mathlib Lévy–Prokhorov and total variation distances, coupling characterization of vanishing
  $\mathrm{LP}_\varepsilon$ discrepancy, Propositions 15 (`prop: metric`) and 16 (`prop: wp-KL`),
  and outer Wasserstein ball containment of `ambiguitySet`.
- `Papers/arxiv_2503_04315/GameEquilibria.lean` — Proposition 9 (`prop: compact`), Theorem 10
  (`thm-st`), Theorem 11 (`thm: minimax` and zero-sum Nash equilibrium on compact convex $\Theta$),
  and a concrete quadratic witness `example_lossAssumption_quadratic` jointly inhabiting
  `LossAssumption` and all equilibrium hypotheses.
- `Papers/arxiv_2503_04315/KLDuality.lean` — Repaired KL DRO strong duality (Appendix A.5 Lemma 21,
  `lemma:KL-dual`).
- `Papers/arxiv_2503_04315/WDRODuality.lean` — $p$-Wasserstein DRO strong duality (Appendix A.5
  Lemma 22, `lemma:wdro-dual`) via Sion's minimax theorem on weak-$*$ compact couplings and
  measurable argmax selection.
- `Papers/arxiv_2503_04315/StrongDuality.lean` — Nested Wasserstein–KL supremum identity and
  Proposition 12 (`prop: strong-dual`) for SR-WDRO strong duality.
- `Papers/arxiv_2503_04315/ClassificationReformulation.lean` — Section 5 sample-shift metric
  (`sampleShiftPseudoMetricSpace`, `sampleShiftMetricSpace`), UDR temperature-scaled cost
  properties, and finite-sample KL dual reformulations for `empiricalKlApproxLoss`.
- `Papers/arxiv_2503_04315/SanovGeneralization.lean` — Simplex covering bounds in the
  Lévy–Prokhorov metric, convex-ball Sanov inequality via Donsker–Varadhan duality and Sion minimax,
  amended Lemma 17 (`lemma-ldp`), Theorem 3 (`thm: gen`), KL–LP shift swap lemma, Theorem 18
  (`thm: robust-shift`), and Theorem 5 (`thm: robusness`).
- `Papers/arxiv_2503_04315/ErrataCounterexamples.lean` — Explicit counterexamples on canonical
  carriers for Formalization notes 1–3.
- `## Formalization Notes` — Detailed documentation of verified formalization notes and their
  formalized repairs.
