# Lean 4 Formalization: *The friendship paradox for trees* (`arXiv:2505.21774`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The friendship paradox for trees*
- **Author(s)**: Rajat Subhra Hazra, Frank den Hollander, Nelly Litvak, Azadeh Parvaneh
- **Copyright**: Copyright © 2025–2026 Rajat Subhra Hazra, Frank den Hollander, Nelly Litvak, Azadeh Parvaneh (retained under CC BY 4.0; arXiv preprint 2025, published in *Electronic Journal of Probability* 2026).
- **Source**: https://arxiv.org/abs/2505.21774 (`arXiv:2505.21774v1`, 2025); DOI: https://doi.org/10.1214/26-ejp1575 (*Electronic Journal of Probability*, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This formalization covers all definitions, lemmas, theorems, examples, and mathematical remarks in
Sections 1–3 of `FP-trees.tex` (with repaired statements and
compiling counterexamples where source claims required refinement; see
[Formalization Notes](#formalization-notes)). Narrative background (Section 1.1), open problems (Section 1.4), and
illustrative numerical plots (Figures 1 and 2) contain no theorem statements to formalize.

All declarations hold strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero custom axioms.

---

## Module Architecture

### Reusable Branching-Process Modules (`PaperLib/`)

- `PaperLib.Probability.BranchingProcess.KestenStigum`
  (`PaperLib/Probability/BranchingProcess/KestenStigum.lean`):
  Full $L \log L$ Kesten–Stigum theorem for `ProbabilityTheory.gwMartingale μ` under
  `IsProbabilityMeasure μ`, `1 < offspringMean μ`, and `Integrable (fun k ↦ (k : ℝ) * Real.log k) μ`,
  including `integral_gwMartingaleLimit_eq_one_of_llogl`, $L^1$ convergence
  `tendsto_eLpNorm_one_gwMartingaleLimit_of_llogl`, survival probability identification
  `gwTreeMeasure_real_gwMartingaleLimit_pos_of_llogl`, and `ae_pos_gwMartingaleLimit_of_llogl` when
  `μ {0} = 0`.
- `PaperLib.Probability.BranchingProcess.SubtreeSLLN`
  (`PaperLib/Probability/BranchingProcess/SubtreeSLLN.lean`):
  Exponential growth rates `ae_tendsto_ulamHarrisGenSize_div_pow_of_llogl` and
  `ae_tendsto_ulamHarrisBallSize_div_pow_of_llogl`, together with strong laws of large numbers along
  generations (`ae_tendsto_genShiftSum_div_genSize_of_llogl`) and balls
  (`ae_tendsto_ballShiftSum_div_ballSize_of_llogl`) for integrable functionals of shifted
  subtrees `ulamHarrisShift v ω`.

### Paper Modules (`Papers.arxiv_2505_21774`)

- [Papers/arxiv_2505_21774.lean](Papers/arxiv_2505_21774/): Umbrella module publicly exporting all
  five paper modules below.
- [Papers/arxiv_2505_21774/Defs.lean](Papers/arxiv_2505_21774/Defs.lean): Vertex type alphabet `VertexType` ($S = \{-, 0, +\}$), `signType`,
  finite-graph `friendshipBias`, `vertexType`, `typeCount`, `IsSignificantTree`,
  `IsStrictlySignificantTree`, `IsBranchingPoint`, infinite Ulam–Harris tree statistics
  `gwDegree`, `gwVertexBias`, `gwVertexType`, `ballTypeCount`, `ballEdgeTypeCount`,
  `IsInfiniteTreeSignificant`, `IsInfiniteTreeStrictlySignificant`, `SatisfiesOffspringCond`,
  `vertexTypeDensity`, `parentTypeDensity`, `edgeTypeCorrelation`, `childPosProb`, and
  `MonotonePositiveCriterion`.
- [Papers/arxiv_2505_21774/FiniteTrees.lean](Papers/arxiv_2505_21774/FiniteTrees.lean): Isomorphism transfer, leaves (`leaf_isPositive_of_three_le_card`),
  path classification (`pathGraph_vertexType_*`, `pathGraph_posCount_sub_negCount`,
  `tree_of_degree_le_two_posCount_sub_negCount`), `6`-vertex double-star counterexample to the
  source branching bound (`thm_finiteTrees_source_counterexample`), repaired sharp branching lower
  bounds (`branchingTree_posCount_sub_negCount_ge`, `branchingTree_posCount_sub_negCount_ge_max`),
  and universal significance (`finiteTree_isSignificant`).
- [Papers/arxiv_2505_21774/InfiniteTreeDensities.lean](Papers/arxiv_2505_21774/InfiniteTreeDensities.lean): Limiting vertex-type densities
  (`ballTypeCount_div_ulamHarrisBallSize_tendsto`, `sum_vertexTypeDensity`), limiting directed
  edge-type correlations (`ballEdgeTypeCount_div_ulamHarrisBallSize_tendsto`), joint product-measure
  forms (`edgeTypeCorrelation_eq_prod_measure`), and left/right marginals
  (`sum_left_edgeTypeCorrelation`, `sum_right_edgeTypeCorrelation`).
- [Papers/arxiv_2505_21774/NegativeCorrelation.lean](Papers/arxiv_2505_21774/NegativeCorrelation.lean): Tail-conditioning monotonicity
  (`condChildPosProbGt_antitoneOn`, `condMargChildPosProbGt_antitoneOn`), off-support
  counterexample (`lemma_aux_b_counterexample`), repaired stochastic dominance
  (`condTailProbGivenChildPos_le`), negative correlation theorem
  (`edgeTypeCorrelation_pos_pos_le_of_monotone`), and joint non-vacuity witness
  (`exists_monotonePositiveCriterion_witness`).
- [Papers/arxiv_2505_21774/Examples.lean](Papers/arxiv_2505_21774/Examples.lean): Concrete two-point (`twoPointMeasure`) and three-point
  (`threePointMeasure`) offspring distributions, Example 1.5(a)–(b) densities, significance regimes,
  and boundary disproofs, and Example 1.9(a)–(c) correlation proofs and rational counterexample.

---

## Correspondence to `FP-trees.tex`

| Source item (`FP-trees.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Definition 1.1 | `IsSignificantTree`, `IsStrictlySignificantTree` | Faithful |
| Theorem 1.2(a) (Equation (1.1)) | `thm_finiteTrees_source_counterexample`, `branchingTree_posCount_sub_negCount_ge`, `branchingTree_posCount_sub_negCount_ge_max`, `isStrictlySignificantTree_of_exists_isBranchingPoint`, `finiteTree_isSignificant` | Repaired sharp bound + counterexample ([Formalization Notes](#formalization-notes)) |
| Theorem 1.2(b) | `pathGraph_posCount_sub_negCount`, `tree_of_degree_le_two_posCount_sub_negCount` | Faithful |
| Definition 1.3 | `IsInfiniteTreeSignificant`, `IsInfiniteTreeStrictlySignificant` | Faithful |
| Theorem 1.4 | `ballTypeCount_div_ulamHarrisBallSize_tendsto`, `sum_vertexTypeDensity` | Faithful |
| Example 1.5 (and Section 3.2) | `example_1_5_a_*`, `example_1_5_b_*` | Repaired polynomials & boundaries ([Formalization Notes](#formalization-notes)) |
| Theorem 1.6 | `ballEdgeTypeCount_div_ulamHarrisBallSize_tendsto` | Faithful |
| Remark 1.7 & Marginals (Equation (1.3)) | `edgeTypeCorrelation_eq_prod_measure`, `sum_left_edgeTypeCorrelation`, `sum_right_edgeTypeCorrelation` | Faithful |
| Theorem 1.8 | `edgeTypeCorrelation_pos_pos_le_of_monotone`, `exists_monotonePositiveCriterion_witness` | Faithful |
| Example 1.9(a)–(b) (and Section 3.4) | `example_1_10_a_formulas`, `example_1_10_a`, `example_1_10_b_formulas`, `example_1_10_b` | Conclusions faithful; intermediate formulas repaired ([Formalization Notes](#formalization-notes)) |
| Example 1.9(c) (and Section 3.4) | `example_1_10_c_counterexample`, `example_1_10_c_witness` | Counterexample (`f^{++} < f̃^+ f^+`; [Formalization Notes](#formalization-notes)) |
| Lemma 2.1 | `leaf_isPositive_of_three_le_card` | Faithful |
| Lemma 2.2 | `pathGraph_vertexType_le_two`, `pathGraph_vertexType_three`, `pathGraph_vertexType_four_le`, `posCount_pathGraph`, `negCount_pathGraph`, `neutralCount_pathGraph` | Faithful |
| Definition 2.3 | `IsBranchingPoint` | Faithful |
| Lemma 3.1(a) (Equations (3.8)–(3.9)) | `condChildPosProbGt_antitoneOn`, `condMargChildPosProbGt_antitoneOn` | Faithful |
| Lemma 3.1(b) (Equation (3.10)) | `lemma_aux_b_counterexample`, `condTailProbGivenChildPos_le` | Repaired support hypothesis + counterexample ([Formalization Notes](#formalization-notes)) |

## Formalization Notes

These notes record mathematical statement and intermediate-formula discrepancies observed while
formalizing Rajat Subhra Hazra, Frank den Hollander, Nelly Litvak, and Azadeh Parvaneh, *"The
friendship paradox for trees"* (`arXiv:2505.21774v1`, 2025; `DOI: 10.1214/26-ejp1575`,
*Electron. J. Probab.* 2026) from `FP-trees.tex`. Each discrepancy below is accompanied by a
compiling Lean 4 counterexample or exact calculation and a proved sharp repair inside
`namespace Papers.arxiv_2505_21774` under standard Lean axioms.

---

### 1. Finite-Tree Branching Lower Bound (Theorem 1.2(a))

- **Source location**: `FP-trees.tex:228-232`, lines 664–667, lines
  767–768 (Theorem 1.2, Equation (1.1)).
- **Source claim**: For any finite tree $\mathcal{T}_n$ containing at least one branching vertex
  ($d_u \ge 3$),
  $$N_n^+ - N_n^- \ge 1 + \sum_{u \in V(\mathcal{T}_n)} (d_u - 2)\,\mathbbm{1}_{\{d_u \ge 3\}}.$$
- **Counterexample (`thm_finiteTrees_source_counterexample`)**: Consider the $6$-vertex double-star
  tree `doubleStarGraph : SimpleGraph (Fin 6)` with edges $0 \sim 1$, $0 \sim 2$, $0 \sim 3$,
  $3 \sim 4$, $3 \sim 5$ (`Papers/arxiv_2505_21774/FiniteTrees.lean`). Vertices $0$ and $3$ both
  have degree $3$ and neighbor-degree sum $1 + 1 + 3 = 5 < 3^2$, so both are negative; the four
  leaves $1, 2, 4, 5$ are positive (`posCount_doubleStarGraph`, `negCount_doubleStarGraph`). Thus
  $$N_6^+ - N_6^- = 4 - 2 = 2 < 3 = 1 + (3 - 2) + (3 - 2).$$
  In Step $j > 2$, Case 1 (`FP-trees.tex:664-667`), when a leaf $u$ of $\mathcal{T}_{n_{j-1}}$
  turns from positive into negative in $\mathcal{T}_{n_j}$, $N_{n_j}^+ - N_{n_j}^-$ decreases by
  $1$ from the lost positive vertex and by $1$ from the new negative vertex, so the net increment is
  at least $d_u - 3$ rather than $d_u - 2$.
- **Repaired bounds**:
  - `branchingTree_posCount_sub_negCount_ge`: for every finite tree $G$ with at least one branching
    point,
    $$2 + \sum_{u \in V(G)} (d_u - 3)\,\mathbbm{1}_{\{d_u \ge 3\}} \le N_n^+ - N_n^-.$$
    Equality holds on `doubleStarGraph` (`isStrictlySignificantTree_doubleStarGraph_sharp`).
  - `branchingTree_posCount_sub_negCount_ge_max`: for any branching point $r$ of $G$,
    $1 + (d_r - 2) \le N_n^+ - N_n^-$.
  - Universal finite-tree significance (`finiteTree_isSignificant`) and strict significance when a
    branching point exists (`isStrictlySignificantTree_of_exists_isBranchingPoint`) remain valid.

---

### 2. Boundary Behavior and Three-Point Formula in Example 1.5

- **Source location**: `FP-trees.tex:316-324`, lines 907–983
  (Example 1.5, Section 3.2).
- **(a) Boundary $q = 1/2$ in Example 1.5(a) (`FP-trees.tex:320, 939`)**:
  - **Source claim**: For $p_1 = q \in (0, 1)$, $p_a = 1 - q$ ($a \in \mathbb{N} \setminus \{1\}$),
    and $q \ge 1/2$ with $a$ large enough, the Galton–Watson tree is $\mathbb{P}$-a.s. significant.
  - **Counterexample (`example_1_5_a_endpoint_erratum`)**: By `example_1_5_a_densities`, at $q = 1/2$
    the exact density gap is
    $$f^+ - f^- = \frac{1}{\mu}\left(\frac{a}{2^{a+2}} - \frac{1}{8}\right).$$
    Equality $f^+ = f^- = 5/12$ holds at $a = 2$ (`example_1_5_a_two_eq`), whereas for **every**
    $a \ge 3$, $a < 2^{a-1}$ implies $f^+ - f^- < 0$ (for example, $f^+ - f^- = -1/64$ at $a = 3$),
    so the tree is $\mathbb{P}$-a.s. insignificant (`¬ IsInfiniteTreeSignificant`).
  - **Repair (`example_1_5_a_strict_of_gt`, `example_1_5_a_insig_of_lt`)**: For all sufficiently large
    $a$, the tree is $\mathbb{P}$-a.s. strictly significant when $q > 1/2$ and $\mathbb{P}$-a.s.
    insignificant when $q < 1/2$.
- **(b) Intermediate $\tilde{p}_2$ expression and boundary $q + \hat{q} = 1/2$ in Example 1.5(b)
  (`FP-trees.tex:321, 942-983`)**:
  - **Coefficient discrepancy (`example_1_5_b_densities`, `example_1_5_b_source_poly_ne`)**: For
    $p_1 = q$, $p_2 = \hat{q}$, $p_a = 1 - q - \hat{q}$ ($a \ge 5$, note L321 writes
    $a \in \mathbb{N} \setminus \{1,2\}$ while the proof at L942 requires $a \ge 5$),
    `FP-trees.tex:953, 955-956, 970, 972` wrote $2q/\mu$ instead of $\tilde{p}_2 = 2\hat{q}/\mu$,
    yielding $3q^3\hat{q} + 6q^2\hat{q}^2 + q\hat{q}^3$ instead of the exact numerator polynomial
    $q^3\hat{q} + 4q^2\hat{q}^2 + 5q\hat{q}^3$ in $\mathbb{P}(v \text{ is negative} \mid X_v = 2)$,
    $f^+$, and $f^-$ (for instance at $(q, \hat{q}, a) = (1/4, 1/8, 5)$, where the exact value is
    $f^+ = 1367/3712$).
  - **Boundary counterexample (`example_1_5_b_endpoint_erratum_quarter`,
    `example_1_5_b_endpoint_erratum`)**: When $q + \hat{q} = 1/2$ with $q, \hat{q} > 0$,
    $$f^+ - f^- = \frac{1}{\mu}\left(a\,(1/2)^{a+2} -
      \big(q^3 + 2\hat{q}^4 + 2q^3\hat{q} + 8q^2\hat{q}^2 + 10q\hat{q}^3\big)\right) < 0$$
    for all sufficiently large $a$, so the tree is $\mathbb{P}$-a.s. insignificant. For
    $q = \hat{q} = 1/4$, this holds for **every** $a \ge 5$ (at $a = 5$, $f^+ = 25/52$,
    $f^0 = 1/52$, $f^- = 1/2$). Significance for all sufficiently large $a$ holds on $q + \hat{q} > 1/2$
    (`example_1_5_b_strict_of_gt`).

---

### 3. Support Condition in Lemma 3.1(b)

- **Source location**: `FP-trees.tex:1090-1096`, lines 1117–1133
  (Lemma 3.1, Equation (3.10)). (Note also the typographic label `(a)` on both items at
  lines 1079 and 1090.)
- **Source claim**: Under Equation (1.4) (`MonotonePositiveCriterion μ`), for **any**
  non-negative discrete random variable $Y$ independent of $(\tilde{X}, (X_i))$,
  $$\mathbb{P}(Y > k) \ge \mathbb{P}\big(Y > k \mid \tilde{X} + S_Y - Y(Y+1) > 0\big),
  \qquad k \in \mathbb{N}_0.$$
- **Counterexample (`lemma_aux_b_counterexample`)**: Take
  $\mu = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_{10}$ and
  $\nu = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_2$ with $k = 1$ (`Papers/arxiv_2505_21774/NegativeCorrelation.lean`).
  Then $\mu$ satisfies `SatisfiesOffspringCond μ` and `MonotonePositiveCriterion μ` (since
  $\mathrm{supp}(\mu) = \{1, 10\}$ and `childPosProb μ tk 10 = 0 ≤ childPosProb μ tk 1` for
  $\tilde{k} \in \{1, 10\}$), and $\nu$ is an independent probability measure with
  $\nu((1, \infty)) = 1/2$. However, `margChildPosProb μ 1 = 21/22 < 43/44 = margChildPosProb μ 2`,
  giving `condTailProbGivenChildPos μ ν 1 = 43/85 > 1/2 = ν.real (Set.Ioi 1)`. Because
  Equation (1.4) only constrains $k \mapsto \mathbb{P}(\tilde{k} + S_k - k(k+1) > 0)$ on
  $\mathrm{supp}(\mu)$, the step at `FP-trees.tex:1126-1131` fails when $Y$ places mass outside
  $\{0\} \cup \mathrm{supp}(\mu)$.
- **Repair (`condTailProbGivenChildPos_le`)**: The inequality holds whenever
  $\mathrm{supp}(\nu) \subseteq \{0\} \cup \mathrm{supp}(\mu)$
  (`∀ y : ℕ, 0 < ν {y} → y = 0 ∨ 0 < μ {y}`). Because Theorem 1.8 applies Lemma 3.1(b) to
  $Y = \tilde{X}$ (whose law `natSizeBias μ` is supported inside $\mathrm{supp}(\mu)$), the proof
  of `edgeTypeCorrelation_pos_pos_le_of_monotone` holds unconditionally under the hypotheses of
  Theorem 1.8.

---

### 4. Inclusion–Exclusion Formulas and Reversed Inequality in Example 1.9

- **Source location**: `FP-trees.tex:447-459`, lines 1188–1274
  (Example 1.9, Section 3.4). (The Lean declarations in `Papers/arxiv_2505_21774/Examples.lean`
  retain the identifier prefix `example_1_10_*` for API stability, and correspond to Example 1.9
  in `FP-trees.tex`.)
- **Intermediate inclusion–exclusion formulas in Example 1.9(a)–(b)**:
  - At `FP-trees.tex:1204, 1206` (part (a)), $\mathbb{P}(\tilde{X} + S_1 > 2) = 1 - \tilde{p}_1 p_1 =
    \tilde{p}_a + p_a - \tilde{p}_a p_a$ was written as $\tilde{p}_a + p_a$.
  - At `FP-trees.tex:1218-1228` (part (b)), $1 - (1 - p_a)^2 = 2p_a - p_a^2$,
    $1 - (1 - \tilde{p}_a)(1 - p_a) = \tilde{p}_a + p_a - \tilde{p}_a p_a$, and
    $1 - \tilde{p}_1 p_1$ were written without subtracting the overlap terms ($2p_a$,
    $\tilde{p}_a + p_a$, and $2 - \tilde{p}_1 - p_1$).
  - Despite these display discrepancies, the target inequalities $f^{++} < \tilde{f}^+ f^+$ in parts
    (a) and (b) are **true** and are proved from the exact formulas in `example_1_10_a_formulas`,
    `example_1_10_a`, `example_1_10_b_formulas`, and `example_1_10_b`
    (`Papers/arxiv_2505_21774/Examples.lean`).
- **Reversed inequality in Example 1.9(c) (`FP-trees.tex:456, 1246-1274`)**:
  - **Source claim**: For $p_1 = 1/100$, $p_2 = 5/100$, $p_3 = 94/100$ ($\tilde{p}_1 = 1/293$,
    $\tilde{p}_2 = 10/293$, $\tilde{p}_3 = 282/293$), the source reports $f^{++} \approx 0.0034 >
    0.0028 \approx \tilde{f}^+ f^+$ and concludes $f^{++} > \tilde{f}^+ f^+$.
  - **Discrepancy in the derivation**: At `FP-trees.tex:1257`, the third term
    $\tilde{p}_2 p_1 \tilde{p}_3 p_3$ was mistakenly written as $\tilde{p}_2 p_2 \tilde{p}_3 p_3$
    (inflating that summand by a factor of $5$), and at `FP-trees.tex:1266, 1270` the first factor
    $\mathbb{P}(\tilde{X} + S_1 > 2) = 1 - \tilde{p}_1 p_1$ was written as $2 - \tilde{p}_1 - p_1$.
  - **Exact counterexample (`example_1_10_c_counterexample`, `example_1_10_c_witness`)**:
    Evaluating `edgeTypeCorrelation μ .pos .pos`, `parentTypeDensity μ .pos`, and
    `vertexTypeDensity μ .pos` on `threePointMeasure (1/100) (5/100) 3` gives the exact rationals
    $$f^{++} = \frac{45850361}{21462250000} \approx 0.0021363, \quad
      \tilde{f}^+ = \frac{804121}{21462250}, \quad
      f^+ = \frac{1754737}{29300000}, \quad
      \tilde{f}^+ f^+ = \frac{1411020871177}{628843925000000} \approx 0.0022438,$$
    so in fact $f^{++} < \tilde{f}^+ f^+$ (negative correlation).
