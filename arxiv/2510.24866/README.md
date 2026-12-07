# Covariance of Scattering Amplitudes from Counting Carefully (Lean 4 Formalization)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the combinatorics of tree-level Feynman diagrams, refined multivariate
Ward counting, all-orders covariance of on-shell amputated connected amplitudes under nonlinear
field redefinitions, and covariant Feynman rules.

## Source & Attribution

- **Title**: *Covariance of Scattering Amplitudes from Counting Carefully*
- **Author(s)**: Mohammad Alminawi
- **Copyright**: Copyright © 2026 Mohammad Alminawi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.24866 (`arXiv:2510.24866v3`); arXiv hep-th (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Verification status**: Every theorem in `Papers/arxiv_2510_24866.lean` and its imported leaf
  modules is proved with zero `sorry`s strictly under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with no external megatheorems or unproven hypotheses.
- **Namespace isolation**: All paper-specific types, definitions, lemmas, and theorems reside in
  `namespace Papers.arxiv_2510_24866`.
- **Coverage of `arXiv:2510.24866v3`**: Formalizes Sections 2, 3.1–3.4, and 4.1–4.2 of
  `counting.tex`, including Tables 1–4 and the mathematical
  constructions in Figures 1–7.
  - All-orders algebraic covariance (`amputatedAmplitude_eq_covariantTensorSum`,
    `covariantAmplitudeB_eq_amputatedAmplitude`) is proved over any commutative $\mathbb{Q}$-algebra
    $R$ and specialized to arbitrary $C^\infty$ field redefinitions $\psi : \mathbb{R} \to \mathbb{R}$
    (`amputatedAmplitude_comp_eq_covariantTensorSum`).
  - The multi-index tensor-contraction law with arbitrary internal field dimension $d$ and
    $J \in GL_d(R)$ is proved explicitly for the six-point amplitude formula
    (`sixPointCovariantAmplitude_gl_covariant`, matching `counting.tex:1244-1278`) and matched at
    $d = 1$ to `covariantTensorSum` (`amputatedAmplitude_six_eq_sixPointCovariantAmplitude_scalar`).
  - Future loop-order extensions discussed informally in Section 5 ("Conclusion and Outlook") are
    not claimed as proved theorems in the source paper and are outside the formalization scope.
- **Formalization adjustments**: See [Formalization Notes](#formalization-notes) for printed-formula
  adjustments and minor typographical notes in `counting.tex`
  (`arXiv:2510.24866v3`), together with compiling Lean witnesses.

## Shared `PaperLib` Carriers and Extracted Library Modules

The formalization states its definitions and theorems on existing canonical carriers from `Mathlib`,
`TauCeti`, and `PaperLib` (including `Nat.Partition`, `SimpleGraph.IsTree`,
`SimpleGraph.IsLeaf`, `Combinatorics.incompleteBellPoly`, `Nat.stirlingSecondAssoc2`,
`PowerSeries.implicitTreeSeries`, `Matrix.GeneralLinearGroup`, and `ContDiff`), and uses two
reusable paper-independent modules in `PaperLib`:

- [`PaperLib/Combinatorics/Enumerative/BellComposition.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/BellComposition.lean):
  bijection between `OrderedFinpartition` and unordered finite set partitions, set-partition
  expansions and recurrences for `Combinatorics.incompleteBellPoly`, $2$-associated Stirling link
  when $x_1 = 0$, general derivation / partial-derivative / analytic chain rules, and the formal
  power series and 1D `ContDiff` Faà di Bruno composition formulas.
- [`PaperLib/Combinatorics/Enumerative/WardPolynomial.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/WardPolynomial.lean):
  Ward numbers `Nat.wardNumber`, total Ward numbers `Nat.totalWardNumber`, multivariate Ward
  polynomials `Combinatorics.wardPoly`, multinomial expansion, binomial convolution recurrence,
  low-degree table evaluations, and the Ward exponential generating series `PowerSeries.wardGenSeries`.

## Section-to-Module Map

| Source Section / Content | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Sec. 3.1 (Integer partitions, `counting.tex:336-433`) | [`Partitions.lean`](Papers/arxiv_2510_24866/Partitions.lean) | `restrictedPartitions`, `restrictedPartitionCount_eq_exactPartCount`, `exactPartCount_sub_two_eq`, `restrictedPartitionCount_sixPoint_eq` |
| Sec. 3.2, Fig. 4–5 (Series-reduced trees, gluing) | [`TreeGraphs.lean`](Papers/arxiv_2510_24866/TreeGraphs.lean) | `IsSeriesReduced`, `TreeFeynmanGraph`, `card_edgeFinset`, `card_internalEdges`, `glueTreeFeynmanGraph`, `starGraphFeynman`, `star3` |
| Sec. 2, 3.2–3.3, Fig. 1–3, 5, 7 (Concrete graphs, $\|\mathrm{Aut}\|$) | [`ConcreteDiagrams.lean`](Papers/arxiv_2510_24866/ConcreteDiagrams.lean) | `diagramAutGroup`, `star4`, `cubicPair4`, `star53`, `star44`, `snowflake6`, `caterpillar6`, `isEmpty_iso_snowflake6_caterpillar6`, `card_aut_*` |
| Sec. 2, 3.3 (Relabeling, rigidity, Orbit–Stabilizer) | [`TreeSymmetry.lean`](Papers/arxiv_2510_24866/TreeSymmetry.lean) | `relabelInternal`, `eq_id_of_aut_fix_leaves`, `LeafLabeledDiagram`, `diagramAutStabilizerEquiv`, `card_orbit_leafLabeledDiagram`, `card_orbit_*` |
| Sec. 3.3, Fig. 6, Tables 1–2 (Ward numbers, homogeneous valence) | [`TreeCounting.lean`](Papers/arxiv_2510_24866/TreeCounting.lean) | `card_treeFeynmanGraph_eq`, `card_leafLabeledDiagram_eq_wardNumber`, `table1_leafLabeledDiagram_totals`, `table2_leafLabeledDiagram_entries`, `homogeneousInsertCount`, `wardPoly_single_valence`, `card_homogeneous_three_leafLabeledDiagram` |
| Sec. 2 & 4 (1PI rules, `aPhys`, `refinedCountingCoeff`, generating reduction) | [`DiagramExpansion.lean`](Papers/arxiv_2510_24866/DiagramExpansion.lean) | `transformed1PI`, `transformed1PI_four_of_vac`, `iteratedDeriv_comp_eq_transformed1PI`, `aPhys`, `tildeA`, `bCoeff`, `refinedCountingCoeff`, `amputatedAmplitude`, `fPoly`, `gPoly`, `amputatedAmplitude_eq_unsimplifiedTensorSum` |
| Sec. 3.4, `counting.tex:896-964`, Table 4 (Combinatorial bridge) | [`RefinedCountingBridge.lean`](Papers/arxiv_2510_24866/RefinedCountingBridge.lean) | `treeVertexWeight`, `diagramWeight`, `refinedCountingCoeff_eq_sum_leafLabeledDiagram`, `refinedCountingCoeff_eq_sum_orbits`, `refinedCountingCoeff_sym_eq_wardPoly`, `refinedCountingCoeff_table4`, `wardPoly_sum_eq_coeff_wardGenSeries`, `refinedCountingCoeff_six_four_eq_orbits` |
| Sec. 4.1, `counting.tex:1085-1145` (Linear limit & derivative split) | [`CovarianceLinear.lean`](Papers/arxiv_2510_24866/CovarianceLinear.lean) | `covariantTensorSum`, `covariantTensorSum_eq_sum_wardPoly`, `amputatedAmplitude_of_linear`, `zPoly`, `pderiv_tildeA_evalZero`, `pderiv_amputatedAmplitude_eq_firstDerivSum_add_secondDerivSum` |
| Sec. 4.1, `counting.tex:1114-1181` (First-order cancellation) | [`CovarianceFirstOrder.lean`](Papers/arxiv_2510_24866/CovarianceFirstOrder.lean) | `firstSumREqI`, `firstSumRGtI`, `firstSum_r_eq_i_evalZero`, `secondSum_evalZero`, `combinedFirstAndSecond_evalZero`, `bellRecurrence_cancellation`, `pderiv_amputatedAmplitude_evalZero` |
| Sec. 4.1 (All-orders covariance, algebraic & smooth) | [`CovarianceAllOrders.lean`](Papers/arxiv_2510_24866/CovarianceAllOrders.lean) | `polySeriesToDouble`, `shiftOnePlusY`, `evalOne`, `evalY`, `amputatedAmplitude_eq_linear`, `amputatedAmplitude_eq_z1_pow_mul`, `amputatedAmplitude_comp_eq_linear`, `amputatedAmplitude_comp_chain` |
| Sec. 4.2, `counting.tex:1183-1242` (Covariant rules & closed formulas) | [`CovariantRules.lean`](Papers/arxiv_2510_24866/CovariantRules.lean) | `tildeC`, `covariantAmplitudeB`, `covariantClosedFormula`, `covariantRefinedFormula`, `covariantAmplitudeB_eq_covariantTensorSum` |
| Sec. 4.2, `counting.tex:1244-1278` (Multi-index $GL_d$ contraction) | [`SixPointCovariantBase.lean`](Papers/arxiv_2510_24866/SixPointCovariantBase.lean), [`SixPointCovariant.lean`](Papers/arxiv_2510_24866/SixPointCovariant.lean) | `glTransformTensor`, `glTransformProp`, `sixPointCovariantAmplitude`, `sixPointCovariantAmplitude_gl_covariant` |
| Sec. 4.2 & Section 4 witnesses | [`CovariantRulesAndExamples.lean`](Papers/arxiv_2510_24866/CovariantRulesAndExamples.lean) | `sixPointCovariantAmplitude_scalar_eq`, `table1_totalWardNumber_values`, `exists_sixPoint_gl2_witness` |
| Sec. 3.3 & 4.1–4.2 synthesis, $r \ge 3$ homogeneous counting & witnesses | [`CovariantAmplitudeSummary.lean`](Papers/arxiv_2510_24866/CovariantAmplitudeSummary.lean) | `amputatedAmplitude_eq_covariantTensorSum`, `covariantAmplitudeB_eq_amputatedAmplitude`, `amputatedAmplitude_six_eq_sixPointCovariantAmplitude_scalar`, `amputatedAmplitude_comp_eq_covariantTensorSum`, `wardPoly_pow_pred`, `card_homogeneous_leafLabeledDiagram`, `card_homogeneous_four_leafLabeledDiagram_values` |
| Umbrella re-export | [`../arxiv-2510.24866.lean`](Papers/arxiv_2510_24866/) | Exports all 15 modules |

## Formalization Notes

All references below refer to the compiled LaTeX source `counting.tex`
of Mohammad Alminawi, *Covariance of Scattering Amplitudes from Counting Carefully*,
`arXiv:2510.24866v3` (`CC BY 4.0`). All main theorems of the paper—including the Ward-number and
refined diagram counts (Tables 1–4; `\label{Refined Counting Function}` at `counting.tex:937-940`
with contact term $a_{n, 0} x^{n-2}$, positively verified in `table1_totalWardNumber_values`,
`table1_leafLabeledDiagram_totals`, and `refinedCountingCoeff_table4`), the all-orders covariance
theorem (`counting.tex:1085-1088`), the covariant Feynman rules theorem (`counting.tex:1227-1229`),
and the six-point $GL_d$-covariant formula (`counting.tex:1244-1278`)—hold unconditionally in Lean 4.
Section 1 documents intermediate algebraic and index slips in `counting.tex` (`arXiv:2510.24866v3`)
whose adjusted forms are proved in Lean together with compiling witnesses (note that the Lean
witness names `exists_erratum_eq*_counterexample` retain the historical equation tags from the
initial formalization). Section 2 documents minor prose, ellipsis, and summation-range printing
notes handled transparently in the Lean statements.

### 1. Algebraic and Index Adjustments in Intermediate Equations

#### 1.1 On-Shell Subtraction Shift on $a_{i+2, l}$ (`counting.tex:1004-1006`)

- **Printed intermediate equation**: `counting.tex:1004-1006` evaluates $a_{i+2, l}$ with subtraction
  term $-(i + 1 - l)\,\Gamma^{(2)} z_1 z_{i+1}$ and concludes $a_{i+2, l} = \tilde{a}_{i+1} + l b_{i+1} z_1$.
- **Adjustment**: Applying the on-shell vertex rule (`counting.tex:998`) at vertex valence $n = i + 2$
  gives subtraction term $-(i + 2 - l)\,\Gamma^{(2)} z_1 z_{i+1}$. Together with the definition of
  $\tilde{a}_{i+1}$ (`counting.tex:1009`, which subtracts $(i + 1)\,\Gamma^{(2)} z_1 z_{i+1}$), this
  yields $a_{i+2, l} = \tilde{a}_{i+1} + (l - 1) b_{i+1} z_1$ (in particular, a vertex with $l = 1$
  off-shell leg equals $\tilde{a}_{i+1}$).
- **Lean witness**: `exists_erratum_eq991_counterexample`
  ([`CovariantRulesAndExamples.lean`](Papers/arxiv_2510_24866/CovariantRulesAndExamples.lean)).
- **Formalized statement**: `aPhys_add_two_eq`
  ([`DiagramExpansion.lean`](Papers/arxiv_2510_24866/DiagramExpansion.lean)).

#### 1.2 Contact Term $b$-Index and Derivative Order (`counting.tex:1024, 1037`)

- **Printed intermediate equations**: Both `\label{Sum over all diagrams before simplification}`
  (`counting.tex:1024`) and its simplified form (`counting.tex:1037`) print the contact term as
  $(\tilde{a}_{n-1} - b_{n-2} z_1)$, and `counting.tex:1024` prints the $y$-derivative as
  $\partial^{2k-2} / \partial y^{2k-4}$.
- **Adjustment**: `counting.tex:1017-1019` establishes that the contact vertex $a_{n, 0}$ equals
  $\tilde{a}_{n-1} - b_{n-1} z_1$ rather than $\tilde{a}_{n-1} - b_{n-2} z_1$, and the
  $y$-derivative order is $\partial^{2k-2} / \partial y^{2k-2}$ (as written at `counting.tex:1037`).
- **Lean witness**: `exists_erratum_eq1024_counterexample`
  ([`CovariantAmplitudeSummary.lean`](Papers/arxiv_2510_24866/CovariantAmplitudeSummary.lean)).
- **Formalized statements**: `unsimplifiedTensorTerm_one`, `refinedCountingCoeff_aPhys_eq_y_form`,
  and `amputatedAmplitude_eq_unsimplifiedTensorSum`
  ([`DiagramExpansion.lean`](Papers/arxiv_2510_24866/DiagramExpansion.lean)).

#### 1.3 Differentiated Tensor Sum Prefactor, Binomial Index, and Inner Sum (`counting.tex:1110`)

- **Printed intermediate equation**: Differentiating `\label{Unsimplified Tensor Equation}`
  (`counting.tex:1079-1082`) with respect to $z_i$ at $z_2, z_3, \dots = 0$,
  `\label{Differentiation by z_i}` (`counting.tex:1110`) writes prefactor $(-1)^{k-1} / z_1^{2k-2}$,
  inner binomial $\binom{k-3}{j}$, and inner sum $\sum_{m=0}^n \binom{n}{m}$.
- **Adjustment**: Comparing directly with `counting.tex:1079-1082` and `counting.tex:1115`, the
  expression carries the propagator factor $(\Gamma^{(2)})^{k-1}$ in the denominator,
  $\binom{k-2}{j}$ in place of $\binom{k-3}{j}$, and $\sum_{m=0}^{n-2} \binom{n-2}{m}$ in place of
  $\sum_{m=0}^n \binom{n}{m}$.
- **Lean witness**: `exists_erratum_eq1098_counterexample`
  ([`CovariantAmplitudeSummary.lean`](Papers/arxiv_2510_24866/CovariantAmplitudeSummary.lean)).
- **Formalized statement**: `pderiv_amputatedAmplitude_eq_firstDerivSum_add_secondDerivSum`
  ([`CovarianceLinear.lean`](Papers/arxiv_2510_24866/CovarianceLinear.lean)).

#### 1.4 Linear Subtraction in $\partial \tilde{a}_r / \partial z_i$ (`counting.tex:1120`)

- **Printed intermediate equation**: `counting.tex:1120` writes
  $\partial \tilde{a}_r / \partial z_i = \sum_{l=1}^{r+1} \binom{r+1}{i} \Gamma^{(l)} B_{r-i+1, l-1}(z_1, \dots)$
  for $r \ge i$.
- **Adjustment**: By `counting.tex:1009` (with $i + 1 \mapsto r$), $\tilde{a}_r$ includes the linear
  subtraction $-r\,\Gamma^{(2)} z_1 z_r$, whose derivative with respect to $z_i$ ($i \ge 2$)
  contributes $-r\,\Gamma^{(2)} z_1 \delta_{r, i}$. At $r = i$, this yields
  $\binom{i+1}{i}\Gamma^{(2)} z_1 - i\,\Gamma^{(2)} z_1 = \Gamma^{(2)} z_1$ (matching
  `counting.tex:1124`).
- **Lean witness**: `exists_erratum_eq1108_counterexample`
  ([`CovariantRulesAndExamples.lean`](Papers/arxiv_2510_24866/CovariantRulesAndExamples.lean)).
- **Formalized statement**: `pderiv_tildeA_evalZero`
  ([`CovarianceLinear.lean`](Papers/arxiv_2510_24866/CovarianceLinear.lean)).

#### 1.5 Propagator Exponent After Canceling $\Gamma^{(2)}$ (`counting.tex:1133`)

- **Printed intermediate equation**: `\label{First sum first term}` (`counting.tex:1133`) prints
  the $r = i$ part of the first derivative sum with denominator $(\Gamma^{(2)})^k$.
- **Adjustment**: In `counting.tex:1124`, the vertex derivative contributes a numerator factor of
  $\Gamma^{(2)}$ against the propagator denominator $(\Gamma^{(2)})^{k-1}$, canceling to
  $(\Gamma^{(2)})^{-(k-2)}$ for $k \ge 2$ (and leaving numerator factor $\Gamma^{(2)}$ at $k = 1$),
  matching `counting.tex:1153` after shifting $k - 1 \mapsto k$.
- **Lean witness**: `exists_erratum_eq1121_counterexample`
  ([`CovariantAmplitudeSummary.lean`](Papers/arxiv_2510_24866/CovariantAmplitudeSummary.lean)).
- **Formalized statement**: `firstSum_r_eq_i_evalZero`
  ([`CovarianceFirstOrder.lean`](Papers/arxiv_2510_24866/CovarianceFirstOrder.lean)).

#### 1.6 Coefficient $k - 1$ vs. $k$ in the Combined Derivative Sum (`counting.tex:1153-1154`)

- **Printed intermediate equation**: After shifting $k - 1 \mapsto k$ when combining
  `counting.tex:1133` and `\label{second sum}` (`counting.tex:1148`), `counting.tex:1154` prints
  coefficient $k \binom{n+k-2}{i-1}$.
- **Adjustment**: Under $k_{\text{old}} = k + 1$, the factor $(k_{\text{old}} - 2)$ from
  `counting.tex:1148` becomes $(k - 1)$, giving coefficient $(k - 1)\binom{n+k-2}{i-1}$. Combining
  this with $\binom{n+k-1}{i} = \binom{n+k-2}{i} + \binom{n+k-2}{i-1}$ from `counting.tex:1153`
  produces $1 + (k - 1) = k$ multiplying $\binom{n+k-2}{i-1}$, matching the Bell recurrence
  `counting.tex:1162` to produce `counting.tex:1166-1168`.
- **Lean witness**: `exists_erratum_eq1142_counterexample`
  ([`CovariantRulesAndExamples.lean`](Papers/arxiv_2510_24866/CovariantRulesAndExamples.lean)).
- **Formalized statements**: `combinedFirstAndSecond_evalZero` and
  `combinedFirstAndSecond_eq_bellRecurrence`
  ([`CovarianceFirstOrder.lean`](Papers/arxiv_2510_24866/CovarianceFirstOrder.lean)).

#### 1.7 Index Shift on $\tilde{c}$ in $\mathcal{B}_n$ (`counting.tex:1194, 1199, 1207`)

- **Printed intermediate equations**: `\label{Sum over all diagrams tensor like}`
  (`counting.tex:1194`) prints contact term $\tilde{c}_{n-1}$ and internal vertex weights
  $\tilde{c}_{i+1}$ inside $\sum_{i=1}^{n-k-1} \frac{x^i \tilde{c}_{i+1}}{(i+1)!}$;
  `counting.tex:1199` changes the contact term to $\tilde{c}_n$ while `counting.tex:1199, 1207`
  still print $\tilde{c}_{i+1}$.
- **Adjustment**: With $\tilde{c}_m = \Gamma^{(m)} z_1^m$ defined at `counting.tex:1189`, an
  $m$-point vertex carries index $m$. Hence the $n$-point contact term is $\tilde{c}_n$ and the
  $(i + 2)$-point vertex at $x^i / (i + 1)!$ carries $\tilde{c}_{i+2}$ (yielding Bell polynomial
  arguments $\tilde{c}_3/2, \tilde{c}_4/3, \dots$ matching $\Gamma^{(3)}/2, \Gamma^{(4)}/3, \dots$
  at `counting.tex:1227`).
- **Lean witness**: `exists_erratum_eq1182_counterexample`
  ([`CovariantAmplitudeSummary.lean`](Papers/arxiv_2510_24866/CovariantAmplitudeSummary.lean)).
- **Formalized statements**: `covariantAmplitudeB`, `covariantAmplitudeB_eq_covariantTensorSum`
  ([`CovariantRules.lean`](Papers/arxiv_2510_24866/CovariantRules.lean)), and
  `covariantAmplitudeB_eq_amputatedAmplitude`
  ([`CovariantAmplitudeSummary.lean`](Papers/arxiv_2510_24866/CovariantAmplitudeSummary.lean)).

#### 1.8 Factorial Prefactor $(k + 1)!$ vs. $k!$ (`counting.tex:1219`)

- **Printed intermediate equation**: The right-hand side of `counting.tex:1219` prints prefactor
  $(k + 1)!$ multiplying $(1 + y)^{n+k-2} B_{n-2, k}(\dots)$.
- **Adjustment**: Since $H(x, y) = h(x, y)^k$ satisfies $H^{(k)}(0) = k!$, applying Bell
  homogeneity to extract $(1 + y)^{n+k-2}$ preserves the prefactor $k!$ (as printed on the left
  of `counting.tex:1219` and used at `counting.tex:1223`).
- **Lean witness**: `exists_erratum_eq1207_counterexample`
  ([`CovariantRulesAndExamples.lean`](Papers/arxiv_2510_24866/CovariantRulesAndExamples.lean)).
- **Formalized statements**: `coeff_hPoly_pow_of_le` and `refinedCountingCoeff_tildeC_eq_bell`
  ([`CovariantRules.lean`](Papers/arxiv_2510_24866/CovariantRules.lean)).

#### 1.9 Overall $z_1^n$ Jacobian Scaling in $\mathcal{B}_n$ (`counting.tex:1227`)

- **Printed intermediate equation**: `counting.tex:1227` retains the $z_1^{-(2k-2)}$ denominator
  after replacing $\tilde{c}_m = \Gamma^{(m)} z_1^m$ by $z_1$-free $\Gamma^{(m)}$ inside
  $B_{n-2, k}$.
- **Adjustment**: Substituting $\tilde{c}_m = \Gamma^{(m)} z_1^m$ into
  $B_{n-2, k}(\tilde{c}_3/2, \dots)$ extracts $z_1^{(n-2) + 2k}$ by Bell homogeneity, which
  combines with $z_1^{-(2k-2)}$ from the $k - 1$ propagators to yield the overall covariant
  Jacobian factor $z_1^n$ matching `\label{Tensor Equation Final Result}` (`counting.tex:1086`).
- **Lean witness**: `exists_erratum_eq1215_counterexample`
  ([`CovariantRulesAndExamples.lean`](Papers/arxiv_2510_24866/CovariantRulesAndExamples.lean)).
- **Formalized statements**: `covariantAmplitudeB_eq_covariantTensorSum`
  ([`CovariantRules.lean`](Papers/arxiv_2510_24866/CovariantRules.lean)) and
  `covariantAmplitudeB_eq_amputatedAmplitude`
  ([`CovariantAmplitudeSummary.lean`](Papers/arxiv_2510_24866/CovariantAmplitudeSummary.lean)).

#### 1.10 Upper Vertex Index in Closed Formula $B_{n-2, k}$ (`counting.tex:1235, 1241`)

- **Printed equations**: `counting.tex:1235` writes the final argument of $B_{n-2, k}$ as
  $\frac{1}{n-k}\mathcal{R}_{n-k-2}$, and `counting.tex:1241` lists arguments up to
  $\mathcal{R}_{n-k}$.
- **Adjustment**: For $B_{n-2, k}(x_1, \dots, x_{n-k-1})$ with $x_m = \frac{1}{m+1}\mathcal{R}_{m+2}$,
  the largest active vertex at $m = n - k - 1$ has $m + 2 = n - k + 1$ legs, i.e.,
  $\frac{1}{n-k}\mathcal{R}_{n-k+1}$ (for example, at $n = 6, k = 2$, $B_{4, 2}$ uses
  $\mathcal{R}_5$ in the $15\,\mathcal{R}_3 \mathcal{R}_5$ channel, whereas $n - k - 2 = 2$ would
  omit $\mathcal{R}_3, \mathcal{R}_4, \mathcal{R}_5$).
- **Lean witness**: `exists_erratum_eq1223_counterexample`
  ([`CovariantRulesAndExamples.lean`](Papers/arxiv_2510_24866/CovariantRulesAndExamples.lean)).
- **Formalized statements**: `covariantClosedFormula` and `covariantRefinedFormula`
  ([`CovariantRules.lean`](Papers/arxiv_2510_24866/CovariantRules.lean)).

### 2. Minor Prose, Ellipsis, and Summation-Range Printing Notes

Several minor typographical slips in `counting.tex` (`arXiv:2510.24866v3`) do not affect the
surrounding equations or intended mathematics and are handled transparently in the Lean
formalization:

- **Prose $z_1$ exponent (`counting.tex:1092`)**: The prose immediately before `counting.tex:1095`
  mentions extracting "the coefficient of $z_1^{n+2}$", while the surrounding displayed equations
  (`counting.tex:1086, 1103`) already carry the exact covariant factor $z_1^n$ (verified by
  `amputatedAmplitude_of_linear` and witness `exists_erratum_eq1080_counterexample`).
- **Generating functionals for $W_{n-2, k}$ (`counting.tex:919, 924`)**: Both equations keep an
  inner $\sum_{k=1}^{n-2}$ on the right-hand side while $k$ is fixed on the left-hand side, and
  `counting.tex:919` places $t$ inside $\prod_{j=1}^k$. Formalized individually for fixed $k$ via
  `PowerSeries.coeff_inv_factorial_smul_wardGenSeries_pow`
  ([`WardPolynomial.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/WardPolynomial.lean)) and as
  a sum over $k \in \{1, \dots, n - 2\}$ via `wardPoly_sum_eq_coeff_wardGenSeries`
  ([`RefinedCountingBridge.lean`](Papers/arxiv_2510_24866/RefinedCountingBridge.lean)).
- **Small-$x$ expansion of $g(x, y)$ (`counting.tex:1047-1049, 1063`)**: The prose at
  `counting.tex:1049` says "the sum starts at $i = 0$" where `counting.tex:1047` starts at $i = 1$
  (making the $x \to 0$ limit vanish), and `counting.tex:1063` writes $z_{i+1}$ and $z_{m+1}$
  in place of $b_{i+1}$ and $b_{m+1}$ when restating $g(x, y)$ before restoring
  $b_{m+1}(1 + y)^m$ on the right (matching `counting.tex:1033`). Formalized with the exact
  `gSeries` ([`DiagramExpansion.lean`](Papers/arxiv_2510_24866/DiagramExpansion.lean)).
- **Bell ellipsis (`counting.tex:1095`)**: The ellipsis inside $B_{n+1, r}(z_1, \dots, z_{n+2})$
  prints upper argument $z_{n+2}$ rather than $z_{n-r+2}$; formalized via `tildeA_of_linear`
  ([`DiagramExpansion.lean`](Papers/arxiv_2510_24866/DiagramExpansion.lean)).
- **Intermediate propagator exponent (`counting.tex:1116`)**: Prints denominator
  $(\delta^2 \Gamma / \delta \psi^2)^k$ instead of $(\delta^2 \Gamma / \delta \psi^2)^{k-1}$
  (which is restored in the split sum at `counting.tex:1124-1125`); formalized in
  `evalZero_firstDerivSum_eq` ([`CovarianceFirstOrder.lean`](Papers/arxiv_2510_24866/CovarianceFirstOrder.lean)).
- **Summation limit in `\label{Coefficients to cancel 1}` (`counting.tex:1139`)**: Prints upper
  limit $n - i - k + 2$, which at $k = 1$ includes $r = n - i, n - i + 1$ where the first Bell
  index $n + k - i - r - 2$ would be negative; the sharp upper limit is $n - i - k$, matching
  `firstSum_r_gt_i_evalZero` and `bellRecurrence_cancellation`
  ([`CovarianceFirstOrder.lean`](Papers/arxiv_2510_24866/CovarianceFirstOrder.lean)).
- **Summation limit at `counting.tex:1153`**: Prints upper limit $n - 2$ rather than $n - 3$ (the
  $k = n - 2$ term vanishes for all $i \ge 2$ because $n + k - i - 1 = 2n - i - 3 < 2k = 2n - 4$ and
  the first Bell argument vanishes); formalized with upper limit $n - 3$ in
  `combinedFirstAndSecond_evalZero` ([`CovarianceFirstOrder.lean`](Papers/arxiv_2510_24866/CovarianceFirstOrder.lean)).
- **Summation limit in `\label{Coefficients to cancel 2}` (`counting.tex:1167`)**: Prints upper
  limit $n - k - 1$ rather than $n - i - 1$ (as `counting.tex:1171` itself notes, all extra terms
  vanish because $k - 2 < k - 1$); formalized with upper limit $n - i - 1$ in
  `combinedFirstAndSecond_eq_bellRecurrence` and `bellRecurrence_cancellation`
  ([`CovarianceFirstOrder.lean`](Papers/arxiv_2510_24866/CovarianceFirstOrder.lean)).
