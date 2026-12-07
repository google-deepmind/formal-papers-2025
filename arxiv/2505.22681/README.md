# General Contractions in New Type Perturbed Metric Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bekir Danış, *"General contractions in new type perturbed metric spaces"*
([`arXiv:2505.22681v1`](https://arxiv.org/abs/2505.22681), `math.GM`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All citations below refer to compiled source lines in `tex.tex`
(`arXiv:2505.22681v1`, submitted 2025-05-22) by Bekir Danış.

---

### 1. Continuity Hypothesis in Theorem 2.2 (`tex.tex:103-105`, Proof `tex.tex:134-145`)

- **Source location**: Section 2, Theorem 2.2 (`tex.tex:103-105`) and proof lines `tex.tex:134-145`
  of `arXiv:2505.22681v1`.
- **Statement and proof-step discrepancy**: Theorem 2.2 asserts that if $(X, D, P)$ is a complete
  new type perturbed metric space (with exact metric $d(x, y) = D(x, y) / P(x, y)$ and
  $P(x, y) \ge c > 0$) and $T : X \to X$ is a new type perturbed Kannan mapping satisfying
  $$D(Tx, Ty) \le \alpha [D(x, Tx) + D(y, Ty)] \qquad (0 \le \alpha < 1 / 2),$$
  then $T$ admits a unique fixed point.
  - The Picard step estimates $D(x_n, x_{n+1}) \le \beta^n D(x_0, T x_0)$ with
    $\beta = \alpha / (1 - \alpha) \in [0, 1)$, Cauchyness of $\{x_n\}$ in $(X, d)$, existence of an
    exact-metric limit $x^* = \lim_{n \to \infty} x_n$, and uniqueness of fixed points all hold
    without additional hypotheses.
  - However, in the existence argument (`tex.tex:136-140`), passing to the limit as $n \to \infty$
    in
    $$D(T x_n, T x^*) \le \alpha [D(x_n, x_{n+1}) + D(x^*, T x^*)]$$
    to obtain $D(x^*, T x^*) \le \alpha D(x^*, T x^*)$ implicitly assumes
    $\lim_{n \to \infty} D(T x_n, T x^*) = D(x^*, T x^*)$. Since $T x_n = x_{n+1} \to x^*$ holds in
    the exact metric $d = D / P$ rather than with respect to $D$, this limit need not coincide
    with $D(x^*, T x^*)$ when $x \mapsto D(x, T x^*)$ is discontinuous in $(X, d)$.
  - **Counterexample**: Let $X = [0, 1]$ equipped with the standard Euclidean metric
    $d(x, y) = |x - y|$ (compact, hence complete), let $S = \{4^{-n} : n \in \mathbb{N}\}$, and
    define $T : [0, 1] \to [0, 1]$ by $T(4^{-n}) = 4^{-(n+1)}$, $T(x) = 1 / 16$ for
    $x \notin S$ with $x \ge 1 / 8$, and $T(x) = 1 / 4$ for $x \notin S$ with $x < 1 / 8$. Define
    $P : [0, 1] \times [0, 1] \to [1, \infty)$ by $P(4^{-n}, 4^{-(n+1)}) = (4 / 3)^{n+1}$,
    $P(x, Tx) = 48$ for $x \notin S$, and $P(x, y) = 1$ otherwise, and set
    $D(x, y) = P(x, y) |x - y|$. Then $P \ge 1$, $D / P = d$ makes $([0, 1], D, P)$ a complete
    new type perturbed metric space, and $T$ satisfies the new type perturbed Kannan condition
    with $\alpha = 1 / 3 \in [0, 1 / 2)$ (since $D(4^{-n}, 4^{-(n+1)}) = 3^{-n}$ and
    $D(x, Tx) \ge 3$ for $x \notin S$), yet $T$ has no fixed point in $[0, 1]$.
- **Lean counterexample**:
  - `Papers.arxiv_2505_22681.theorem2_2_false_without_continuity`
    (`Papers/arxiv_2505_22681/Errata.lean`)
- **Sharp repaired Lean theorems**:
  - `Papers.arxiv_2505_22681.newTypePerturbedKannan_existsUnique_fixedPoint` (assuming
    $d$-continuity of $x \mapsto D(x, y)$ for each $y \in X$) and
    `Papers.arxiv_2505_22681.newTypePerturbedKannan_existsUnique_fixedPoint_of_continuous_perturbation`
    (assuming $d$-continuity of $x \mapsto P(x, y)$ for each $y \in X$) in
    `Papers/arxiv_2505_22681/MainResults.lean`.

## Source & Attribution

- **Title**: *General contractions in new type perturbed metric spaces*
- **Author(s)**: Bekir Danış
- **Copyright**: Copyright © 2025 Bekir Danış (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.22681 (`arXiv:2505.22681v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.
- **Primary TeX source**: `tex.tex`

## Scope and Main Results

All definitions, preliminary theorems, and main results of `arXiv:2505.22681v1` are formalized
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). As detailed in
`## Formalization Notes`, Theorem 2.2 in the preprint omits a continuity hypothesis on
$x \mapsto D(x, y)$ (or $x \mapsto P(x, y)$) with respect to the exact metric $d = D / P$; we prove
the amended theorem under $d$-continuity of $D(\cdot, y)$ (and its corollary under $d$-continuity
of $P(\cdot, y)$), alongside an explicit counterexample showing that the unmodified statement fails
without continuity:

- **Perturbed and New Type Perturbed Metric Spaces
  (`Papers.arxiv_2505_22681.IsPerturbedMetric`,
  `Papers.arxiv_2505_22681.IsNewTypePerturbedMetric`)**: Definition 1.1
  ($d(x, y) = D(x, y) - P(x, y)$) and Definition 1.2 ($P(x, y) \ge c > 0$ and
  $d(x, y) = D(x, y) / P(x, y)$), together with induced exact `MetricSpace` structures and
  constructions from an existing metric space (`IsNewTypePerturbedMetric.ofMetricSpace`).
- **Exact-Metric Topological Notions (`Papers.arxiv_2505_22681.IsNewTypePerturbedConvergent`,
  `IsNewTypePerturbedCauchy`, `IsNewTypePerturbedComplete`, `IsNewTypePerturbedContinuous`)**:
  Definition 1.3(a)–(d) characterizing sequential convergence, Cauchyness, completeness, and
  continuity in $(X, d)$.
- **Preliminary Fixed Point Theorems
  (`Papers.arxiv_2505_22681.newTypePerturbedBanach_existsUnique_fixedPoint`,
  `Papers.arxiv_2505_22681.kannan_existsUnique_fixedPoint`)**: Theorem 1.4 (Banach's contraction
  principle for $d$-continuous contractions in complete new type perturbed metric spaces) and
  Theorem 1.5 (Kannan's classical fixed point theorem in nonempty complete metric spaces, derived
  as the unit-perturbation specialization $P \equiv 1$).
- **Picard Bounds and Unconditional Uniqueness
  (`Papers.arxiv_2505_22681.IsNewTypePerturbedKannan.iterate_bound`,
  `picard_dist_succ_bound`, `picard_dist_add_bound`, `picard_isNewTypePerturbedCauchy`,
  `exists_picard_limit`, `fixedPoint_unique`)**: geometric Picard bounds
  $D(x_n, x_{n+1}) \le (\alpha / (1 - \alpha))^n D(x_0, T x_0)$, Cauchyness and existence of an
  exact-metric Picard limit $x^*$, and unconditional uniqueness of fixed points for any new type
  perturbed Kannan mapping with $\alpha \in [0, 1 / 2)$.
- **Amended Theorem 2.2 and Corollaries
  (`Papers.arxiv_2505_22681.newTypePerturbedKannan_existsUnique_fixedPoint`,
  `newTypePerturbedKannan_existsUnique_fixedPoint_of_continuous_perturbation`)**: existence and
  uniqueness of a fixed point in a complete new type perturbed metric space when $x \mapsto D(x, y)$
  (or $x \mapsto P(x, y)$) is continuous with respect to $d = D / P$ for every $y \in X$.
- **Concrete Instantiation and Counterexample
  (`Papers.arxiv_2505_22681.exampleKannanMap_existsUnique_fixedPoint`,
  `Papers.arxiv_2505_22681.theorem2_2_false_without_continuity`)**: non-constant-perturbation
  witness on $\mathbb{R}$ with $P(x, y) = 1 + |x| + |y|$ and a discontinuous Kannan self-map,
  together with a complete new type perturbed metric space on $[0, 1]$ exhibiting a fixed-point-free
  new type perturbed Kannan mapping when $D(\cdot, y)$ is discontinuous in $d$.

## Module Map

| Source section (`tex.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1, Definitions 1.1–1.3; Section 2, Definition 2.1 (lines 47–74, 97–101) | `Papers/arxiv_2505_22681/Defs.lean` | `IsPerturbedMetric`, `IsNewTypePerturbedMetric`, `IsNewTypePerturbedConvergent`, `IsNewTypePerturbedCauchy`, `IsNewTypePerturbedComplete`, `IsNewTypePerturbedContinuous`, `IsNewTypePerturbedKannan`, `step_bound`, `iterate_bound` |
| Section 1, Theorems 1.4–1.5 (lines 78–91) | `Papers/arxiv_2505_22681/Preliminaries.lean` | `newTypePerturbedBanach_existsUnique_fixedPoint`, `kannan_existsUnique_fixedPoint` |
| Section 2, Theorem 2.2 repaired & example (lines 103–152) | `Papers/arxiv_2505_22681/MainResults.lean` | `picard_dist_succ_bound`, `picard_dist_add_bound`, `picard_isNewTypePerturbedCauchy`, `exists_picard_limit`, `fixedPoint_unique`, `newTypePerturbedKannan_existsUnique_fixedPoint`, `newTypePerturbedKannan_existsUnique_fixedPoint_of_continuous_perturbation`, `exampleKannanMap_existsUnique_fixedPoint` |
| Section 2, Theorem 2.2 counterexample (lines 103–145) | `Papers/arxiv_2505_22681/Errata.lean` | `CounterexampleSpace`, `counterexampleMap`, `counterexamplePerturbation`, `counterexamplePerturbedDist`, `theorem2_2_false_without_continuity` |
| Root export | `Papers/arxiv_2505_22681.lean` | Exports all four submodules |
