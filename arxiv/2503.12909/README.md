# Formalization of *Topological Indices in Trees With Degree Sequence $\mathscr{D}$* (`arXiv:2503.12909`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of **Jasem Hamoud and Duaa Abdullah**,
*Topological Indices in Trees With Degree Sequence $\mathscr{D}$* (arXiv metadata title:
*Topological Indices With Degree Sequence $\mathscr{D}$ of Tree*), `arXiv:2503.12909`
(2025-12-13 source).

## Scope

- **Canonical carriers**: Statements are formulated directly on shared `Mathlib` and `PaperLib`
  graph carriers: `SimpleGraph V`, `SimpleGraph.IsTree`, `SimpleGraph.IsCaterpillar`,
  `SimpleGraph.caterpillarGraph`, `SimpleGraph.doubleStar`, `SimpleGraph.starGraph`,
  `SimpleGraph.pathGraph`, `completeBipartiteGraph`, `SimpleGraph.albertsonIrregularity`,
  `SimpleGraph.sigmaIrregularity`, `SimpleGraph.firstZagrebIndex`, `SimpleGraph.secondZagrebIndex`,
  `SimpleGraph.forgottenIndex`, `SimpleGraph.adjSpectralRadius`, and `SimpleGraph.averageDegree`.
- **Clarifications & repairs**:
  - In the power-mean degree-sequence equivalence (`main.tex` L106–112), the unspecified constant
    $c > 0$ in $\bigl(\sum_{i=1}^n d_i^{1/p}\bigr)^p \ge c \sum_{i=1}^n d_i^p$ is made explicit as
    $c = (n - 1)^{-(p - 1)}$ (`rpow_sum_rpow_le_iff_inv_mul_le`).
  - Several compiled formulas in `arXiv:2503.12909` contain algebraic sign/coefficient typos,
    out-of-range summation indices, or conflate spine-order-dependent values with permutation
    extrema over a fixed spine-degree multiset. In each case, we formalize both a refutation on a
    genuine tree or caterpillar satisfying all standing hypotheses and the sharp repaired theorem
    across all spine permutations `Equiv.Perm (Fin r)`; see [Formalization Notes](#formalization-notes).

## Module Map

All declarations reside in `namespace Papers.arxiv_2503_12909` and are re-exported by
`Papers/arxiv_2503_12909.lean`:

| Module | Source Coverage | Summary |
| :--- | :--- | :--- |
| `Basic.lean` | Sec. 2 (L92, L106–118, L139–143) | Spine-degree caterpillar parameterization (`spineLeafCount`, `caterpillarOfSpineDeg`, `IsValidSpineDeg`), classwise irregularity extrema (`irrMax`, `irrMin`, `sigmaMax`, `sigmaMin`), power-mean degree inequalities, and Erdős–Gallai necessity. |
| `SpecialFamilies.lean` | Sec. 2 (L152–174) | $\sigma(K_{m,n})$, forgotten/second-Zagreb identity $\sigma(G) = F(G) - 2M_2(G)$ and even-integer parity, double-star $\sigma(S_{r,k})$, and Collatz–Sinogowitz / Hofmeister–Bell spectral irregularity bounds and odd/even `sSup` equalities. |
| `TreeIrregularity.lean` | Sec. 2 (L168–187) | Sharp tree Albertson bound $(n - 1)(n - 2)$ and star characterization, literal `\label{proe1}` counterexamples on $S_4, S_5$, and sharp tree $\sigma$-irregularity star/path extrema and missing-exponent counterexample. |
| `SigmaPerturbations.lean` | Sec. 2 (`\label{le2.1}` infrastructure) | Canonical pineapple/split graph witness for $1 \le p \le n - 3$, integer $\sigma$-irregularity `sigmaZ` and marginal functionals `fZ`/`QZ`, edge addition/deletion formulas, and Move A / Move Del inequalities. |
| `SigmaSwitching.lean` | Sec. 2 (`\label{le2.1}` switching) | Single-leaf shift (`leafShift`, Move B), degree-preserving 2-switch (`twoSwitchGraph`), ordered-dart identity, and bulk leaf relocation (`bulkShiftGraph`). |
| `SupportVertexDegree.lean` | Sec. 2 (`\label{le2.1}` structure) | Non-bridge lemma, universal adjacency of an `fZ`-maximal maximum-degree vertex to all non-leaves, and degree $\ge 3$ bound for leaf-neighbors in $\sigma$-extremal connected graphs. |
| `MaximalSigmaLeaves.lean` | Sec. 2 (`\label{le2.1}`, L145–147) | Yang and Deng's theorem: every connected $n$-vertex graph with $p$ leaves ($1 \le p \le n - 3$) maximizing $\sigma(G)$ satisfies $\Delta(G) = n - 1$, plus non-vacuity witness on `Fin n`. |
| `CaterpillarAlbertsonFormula.lean` | Sec. 2–3 | Exact Albertson index of caterpillars in leaf-count and spine-degree coordinates, and universal minimization by monotone/antitone spine orderings over `Equiv.Perm (Fin r)`. |
| `AlternatingSpine.lean` | Sec. 2 (`\label{hy.1}`, L120–122) | Construction of `alternatingSpinePerm` and proof that it maximizes $\mathrm{irr}(caterpillarOfSpineDeg (d \circ \pi))$ over all $\pi \in S_r$ for every $r \ge 3$. |
| `CaterpillarAlbertsonExtrema.lean` | Abstract L53, Sec. 2–3 (`\label{three.c}`, `\label{le.alb4}`–`\label{mainthm}`) | Order-$4$ tree inequality $\mathrm{irr}(T) < 2\sqrt{\Delta M_1(T)} + \delta$, genuine-carrier counterexamples, and sharp repaired Albertson extrema for $r = 3, 4, 5, 6$ and general $r \ge 3$. |
| `CaterpillarSigmaFormula.lean` | Sec. 2–3 (Prop. L123–132) | Exact caterpillar $\sigma$-irregularity formula, permutation-invariant / bilinear path separation (`sigmaPermInvariant`, `sigmaPathBilinear`), and uniform caterpillars $\sigma(C(n,m))$. |
| `PipeOrganSigma.lean` | Sec. 3 ($\sigma_{\min}$ theory) | Nonnegative monotone-increment cone-basis representation and proof that `pipeOrganPerm` universally minimizes $\sigma(caterpillarOfSpineDeg (d \circ \pi))$ over all $\pi \in S_r$ ($r \ge 2$). |
| `CaterpillarSigmaMax.lean` | Sec. 3 ($\sigma_{\max}$ for $r = 3..6$) | Cone lower-bound inequalities and proof that `sigmaMaxPerm3`..`sigmaMaxPerm6` maximize $\sigma(caterpillarOfSpineDeg (d \circ \pi))$ over $S_r$ for $r = 3, 4, 5, 6$. |
| `CaterpillarSigmaExtrema.lean` | Sec. 3 (`\label{le.segma3}`–`\label{hy.sigma6}`) | Explicit monotone, unit-step, minimum, and maximum $\sigma$-formulas, sharp two-sided bounds, and counterexamples for $r = 3, 4, 5, 6$. |

## Source & Attribution

- **Title**: *Topological Indices With Degree Sequence $\mathscr{D}$ of Tree* (compiled `main.tex`
  title: *Topological Indices in Trees With Degree Sequence $\mathscr{D}$*)
- **Author(s)**: Jasem Hamoud, Duaa Abdullah
- **Copyright**: Copyright © 2025 Jasem Hamoud, Duaa Abdullah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.12909 (`arXiv:2503.12909v3`, 2025-12-13 source); arXiv
  math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### Mathematical Errata for `arXiv:2503.12909`

This document records mathematical discrepancies identified in the compiled LaTeX source
`main.tex` of Jasem Hamoud and Duaa Abdullah, *Topological Indices
in Trees With Degree Sequence $\mathscr{D}$* (`arXiv:2503.12909`, 2025-12-13 e-print). Every item
listed below concerns a compiled mathematical statement that does not hold as written under the
paper's standing assumptions, and is accompanied in `Papers.arxiv_2503_12909` by both a formal
counterexample on a genuine tree or caterpillar carrier and the repaired theorem proved under
standard Lean axioms.

---

### 1. Section 2 (Preliminaries)

### 1.1 Proposition 2.1 (`\label{three.c}`, `main.tex` L95–105) — Product vs. Sum in $\mathrm{irr}_{\max}$
- **Compiled statement**: For a $3$-spine caterpillar with $d_1 \ge d_2 \ge d_3$, line L100 writes
  $\mathrm{irr}_{\max} = (d_1 - 1)^2 + (d_2 - 1)^2 + (d_3 - 1)(d_3 - 2)(d_1 - d_3)(d_2 - d_3)$,
  multiplying $(d_3 - 1)(d_3 - 2)$, $(d_1 - d_3)$, and $(d_2 - d_3)$ instead of adding them.
- **Counterexample & repair** (`CaterpillarAlbertsonExtrema.lean`):
  - Counterexample (`albertsonIrregularity_caterpillar_fin_three_max_product_counterexample`): for
    $d = (3, 3, 2)$ (where $(d_3 - 1)(d_3 - 2) = 0$), the compiled product formula gives $8$,
    strictly less than the true maximum Albertson irregularity $10$ over all permutations of $d$
    (attained by $d \circ \mathrm{alternatingSpinePerm}\,3$).
  - Repaired formula (`albertsonIrregularity_caterpillar_fin_three_max`):
    $\mathrm{irr}_{\max} = (d_1 - 1)^2 + (d_2 - 1)^2 + (d_3 - 1)(d_3 - 2) + (d_1 - d_3) + (d_2 - d_3)$.

### 1.2 Proposition 2.3 (`main.tex` L123–132) — Uniform Caterpillar $\sigma(C(n, m))$ for $n \ge 3$
- **Compiled statement**: Gives $\sigma(C(n, m)) = 2m^3$ if $n = 2$ and $\sigma(C(n, m)) = 2m^3 + m - 2$
  if $n \ge 2$ (overlapping at $n = 2$). For $n \ge 3$ spine vertices each carrying $m$ pendant
  leaves, each of the $n - 2$ interior spine vertices has degree $m + 2$ (contributing $m(m + 1)^2$
  from its $m$ leaves) and each of the two spine-endpoint edges between degree $m + 1$ and degree
  $m + 2$ contributes $1^2 = 1$.
- **Counterexample & repair** (`CaterpillarSigmaFormula.lean`):
  - Counterexample (`sigmaIrregularity_caterpillarGraph_const_three_one_counterexample`): on
    $C(3, 1)$ ($r = 3$, $m = 1$), $\sigma(C(3, 1)) = 8 \ne 2(1)^3 + 1 - 2 = 1$.
  - Repaired formula (`sigmaIrregularity_caterpillarGraph_const_of_three_le`,
    `sigmaIrregularity_uniform_caterpillar`): for $n \ge 3$,
    $\sigma(C(n, m)) = 2m^3 + (n - 2)m(m + 1)^2 + 2$.

### 1.3 Proposition 2.5 (`\label{proe1}`, `main.tex` L168–174) — Notation Collision Between $\mathrm{irr}(G)$ and Spectral Irregularity $\lambda_1(G) - \bar{d}(G)$
- **Compiled statement**: Introduces $\lambda(G)$ (largest adjacency eigenvalue) and $\bar{d}(G)$
  (mean vertex degree) in the hypotheses, but writes $\max\{\mathrm{irr}(G) : G \in \mathscr{G}(n)\}$
  on the left-hand side equal to $\frac{n}{4} - \frac{1}{2}$ ($n$ even) and
  $\frac{n}{4} - \frac{1}{2} + \frac{1}{4n}$ ($n$ odd), whereas $\mathrm{irr}(G)$ is defined at
  L75 as the Albertson index $\sum_{uv \in E(G)} |d_u - d_v|$.
- **Counterexamples & spectral theorems** (`TreeIrregularity.lean`, `SpecialFamilies.lean`):
  - Literal Albertson refutations (`starGraph_fin_four_albertson_gt_even`,
    `starGraph_fin_five_albertson_gt_odd`): $\mathrm{irr}(S_4) = 6 > \frac{4}{4} - \frac{1}{2} = \frac{1}{2}$
    and $\mathrm{irr}(S_5) = 12 > \frac{5}{4} - \frac{1}{2} + \frac{1}{20} = \frac{4}{5}$.
  - Exact Hofmeister–Bell spectral irregularity theorems (`sSup_adjSpectralRadius_sub_averageDegree_even`,
    `sSup_adjSpectralRadius_sub_averageDegree_odd`): over all simple graphs $G$ on $n \ge 2$
    vertices, $\max_G (\lambda_1(G) - \bar{d}(G))$ equals $\frac{n}{4} - \frac{1}{2}$ for even $n$
    and $\frac{n}{4} - \frac{1}{2} + \frac{1}{4n}$ for odd $n$.

### 1.4 Lemma 2.8 (`\label{lem2}`, `main.tex` L180–187) — Missing Square in $\sigma_{\max}(\mathcal{T}_n)$
- **Compiled statement**: Line L183 writes $\sigma_{\max}(\mathcal{T}) = (n - 1)(n - 2)$ for trees
  on $n \ge 3$ vertices (and line L187 writes $\sigma_{\max}(T) = n - 2$). Each of the $n - 1$
  edges of the star $S_n$ has squared degree difference $(n - 1 - 1)^2 = (n - 2)^2$.
- **Counterexample & repair** (`TreeIrregularity.lean`):
  - Counterexample (`starGraph_fin_four_sigma_ne_linear`): on $S_4$ ($n = 4$),
    $\sigma(S_4) = 12 \ne (4 - 1)(4 - 2) = 6$.
  - Repaired theorems (`IsTree.sigmaIrregularity_le`, `IsTree.sigmaIrregularity_eq_max_iff`,
    `sigmaMax_isTree_fin`, `sigmaMin_isTree_fin_two`, `sigmaMin_isTree_fin_of_three_le`): every
    tree on $n \ge 2$ vertices satisfies $\sigma(T) \le (n - 1)(n - 2)^2$; for $n \ge 3$,
    $\sigma_{\max}(\mathcal{T}_n) = (n - 1)(n - 2)^2$ (attained if and only if $T$ is a star),
    $\sigma_{\min}(\mathcal{T}_2) = 0$, and $\sigma_{\min}(\mathcal{T}_n) = 2$ for $n \ge 3$
    (attained by paths $P_n$).

---

### 2. Section 3.1 (Albertson Index on Caterpillar Degree Sequences)

### 2.1 Abstract (`main.tex` L51–54) and Lemma 3.1 (`\label{four.c}`, `main.tex` L245–250) — Order-$4$ First-Zagreb Formula
- **Compiled statement**: Claims that for a tree $T$ of order $4$ (or $4$-spine caterpillar) with
  $d_1 \ge d_2 \ge d_3 \ge d_4$,
  $\mathrm{irr}(T) = M_1(T)^2 - 2\sqrt{M_1(T)} + \sum_{i=1}^4 |x_i - x_{i+1}| - (d_2 + d_3) - 1$.
  Note that the proof of Lemma 3.1 (L313–316) actually derives the $4$-spine caterpillar extremal
  polynomials rather than L248.
- **Counterexamples & repair** (`CaterpillarAlbertsonExtrema.lean`):
  - Counterexamples (`albertsonIrregularity_pathGraph_four_ne_zagreb_formula`,
    `albertsonIrregularity_caterpillar_four_ne_zagreb_formula`): on $P_4$ ($M_1(P_4) = 10$,
    $\mathrm{irr}(P_4) = 2$, sorted degrees $(2, 2, 1, 1)$ with $d_2 + d_3 = 2 + 1 = 3$),
    $100 - 2\sqrt{10} + s - 3 - 1 > 80 \ne 2$ for every $s \ge 0$; the analogous discrepancy holds
    on the $4$-spine caterpillar with $d = (2, 2, 2, 2)$.
  - Repaired theorems (`albertsonIrregularity_caterpillar_fin_four_max`,
    `albertsonIrregularity_caterpillar_fin_four_min`): prove the exact $\mathrm{irr}_{\max}$ and
    $\mathrm{irr}_{\min}$ formulas over `Equiv.Perm (Fin 4)` matching L313–316.

### 2.2 Lemma 3.2 (`\label{le.alb4}`, `main.tex` L321–329) — Linear Signs, Constant Term, and Out-of-Range Index
- **Compiled statement**: For $d_4 \ge d_3 \ge d_2 \ge d_1$, writes $+ d_3 + d_4 - 6$ in
  $\mathrm{irr}_{\max}$ and $+ d_1 + d_2 - 6$ in $\mathrm{irr}_{\min}$ (expanding $(d - 1)(d - 2)$
  as $d^2 + d - 2$ instead of $d^2 - 3d + 2$), and sums $\sum_{i=1}^3 |d_i - d_{i+2}|$ (referencing
  $d_5$ on a $4$-tuple).
- **Counterexample & repair** (`CaterpillarAlbertsonExtrema.lean`):
  - Counterexample (`albertsonIrregularity_le_alb4_counterexample`): for $d = (2, 2, 2, 2)$ and any
    nonnegative convention `rem ≥ 0` for the out-of-range $i = 3$ term, the true value is $2$ while
    L325–326 give $14 + \mathrm{rem} \ne 2$.
  - Repaired theorems (`albertsonIrregularity_le_alb4_repaired_max`,
    `albertsonIrregularity_le_alb4_repaired_min`): for $2 \le d_1 \le d_2 \le d_3 \le d_4$, prove
    $\mathrm{irr}_{\max} = \sum_{i=1}^4 (d_i - 1)^2 + d_4 + d_3 - d_2 - 3d_1 + 2$ and
    $\mathrm{irr}_{\min} = \sum_{i=1}^4 (d_i - 1)^2 + d_4 - d_3 - d_2 - d_1 + 2$ across all
    `Equiv.Perm (Fin 4)`.

### 2.3 Lemma 3.3 (`\label{five.c}`, `main.tex` L330–339) — Endpoint Double-Counting and Out-of-Range Term
- **Compiled statement**: Includes $i = 1$ and $i = r$ ($r \in \{5, 6\}$) inside
  $\sum_{i=1}^r (d_i - 1)(d_i - 2)$ in addition to $(d_1 - 1)^2 + (d_r - 1)^2$, and writes
  $\sum_{i=1}^r |d_i - d_{i+1}|$ instead of $\sum_{i=1}^{r-1} |d_i - d_{i+1}|$.
- **Counterexamples & repair** (`CaterpillarAlbertsonExtrema.lean`):
  - Counterexamples (`albertsonIrregularity_five_c_counterexample_five`,
    `albertsonIrregularity_five_c_counterexample_six`): on $d = (3, 3, 3, 3, 3)$ ($r = 5$) and
    $d = (3, 3, 3, 3, 3, 3)$ ($r = 6$), true irregularities are $14$ and $16$ whereas L333 and L337
    yield $18 + \mathrm{rem}$ and $20 + \mathrm{rem}$ for every $\mathrm{rem} \ge 0$.
  - Repaired theorems (`albertsonIrregularity_five_c_repaired_five`,
    `albertsonIrregularity_five_c_repaired_six`): sum $(d_i - 1)(d_i - 2)$ strictly over interior
    indices $2 \le i \le r - 1$ and $|d_i - d_{i+1}|$ over $1 \le i \le r - 1$.

### 2.4 Lemma 3.4 (`\label{le.alb5}`, `main.tex` L340–420) — Factor $(d_i + 2)(d_i - 1)$ and Incomplete Case Comparison
- **Compiled statement**: Expands interior leaf terms as $(d_i + 2)(d_i - 1)$ instead of
  $(d_i - 1)(d_i - 2)$ and endpoint leaf terms as $d^2 - 1$ instead of $(d - 1)^2$, omits $i = 1$
  in $\sum_{i=2}^{n-1} |d_i - d_{i+1}|$, and in the proof conclusion (L414–417) compares only $9$
  of the $5! = 120$ permutations, missing the alternating spine order $(d_2, d_4, d_1, d_5, d_3)$.
- **Counterexample & repair** (`CaterpillarAlbertsonExtrema.lean`):
  - Counterexample (`albertsonIrregularity_le_alb5_counterexample`): for $d = (2, 2, 2, 2, 2)$,
    $\mathrm{irr} = 2$ while L343 (as well as L415–416) gives $18$.
  - Repaired theorems (`albertsonIrregularity_le_alb5_repaired_max`,
    `albertsonIrregularity_le_alb5_repaired_min`): establish the sharp maximum (attained by
    `alternatingSpinePerm 5`) and minimum (attained by monotone spine order) over all $120$
    permutations.

### 2.5 Lemma 3.5 (`\label{le.alb6}`, `main.tex` L421–429) and Theorem 3.6 (`\label{mainthm}`, `main.tex` L432–459) — Interior Factor $(d_i + 2)(d_i - 1)$ and Spine-Order Dependence
- **Compiled statement**: Both Lemma 3.5 and Theorem 3.6 carry over $(d_i + 2)(d_i - 1)$ and
  $(d_1^2 - 1) + (d_n^2 - 1)$ (plus $-2n - 2$ at L435 vs. $-2(n - 2) - 2 = -2n + 2$ at L444), and
  Theorem 3.6 states a single formula depending only on the sorted tuple rather than specifying
  monotone spine order (while Lemma 3.5 places the monotone order at $\mathrm{irr}_{\max}$).
- **Counterexamples & repair** (`CaterpillarAlbertsonExtrema.lean`):
  - Counterexamples (`albertsonIrregularity_le_alb6_counterexample`,
    `albertsonIrregularity_mainthm_counterexample_const`,
    `albertsonIrregularity_mainthm_counterexample_strictMono`): refute L425–426 and L435 on genuine
    constant and strictly increasing spine-degree tuples.
  - Repaired theorems (`albertsonIrregularity_le_alb6_repaired_max`,
    `albertsonIrregularity_le_alb6_repaired_min`, `albertsonIrregularity_mainthm_repaired`,
    `albertsonIrregularity_mainthm_repaired_min`): give exact monotone/minimum and alternating
    maximum formulas for $r = 6$ and all $r \ge 2$.

---

### 3. Section 3.2 ($\sigma$-Index on Caterpillar Degree Sequences)

### 3.1 Lemma 3.7 (`\label{le.segma3}`, `main.tex` L464–472) — Missing Interior Leaf Term and $(d_i + 1)(d_i - 1)^2$
- **Compiled statement**: Writes $n \le 3$ (a $3$-spine caterpillar has at least $3$ vertices),
  uses $(d_i + 1)(d_i - 1)^2$ instead of $(d_i - 1)^3$ at spine endpoints, and omits the interior
  spine vertex leaf term $(d_m - 2)(d_m - 1)^2$.
- **Counterexample & repair** (`CaterpillarSigmaExtrema.lean`):
  - Counterexample (`sigmaIrregularity_le_segma3_counterexample`): for $d = (2, 2, 2)$, every
    permutation has $\sigma = 2$, whereas both L468 and L469 evaluate to $6$.
  - Repaired theorems (`sigmaIrregularity_r3_min_eq`, `sigmaIrregularity_r3_max_eq`,
    `sigmaIrregularity_r3_bounds`).

### 3.2 Lemma 3.8 (`\label{le.sigma2}`, `main.tex` L476–484) — Factors $(d_i + 1)(d_i - 1)^2$, $(d_i + 2)(d_i - 1)^2$, and Out-of-Range Sum
- **Compiled statement**: Replaces $(d_i - 1)^3$ and $(d_i - 2)(d_i - 1)^2$ with $(d_i + 1)(d_i - 1)^2$
  and $(d_i + 2)(d_i - 1)^2$, swaps endpoint/interior assignments in $\sigma_{\max}$, and writes
  $\sum_{i=1}^4 (d_i - d_{i+2})^2$ on a $4$-tuple.
- **Counterexample & repair** (`CaterpillarSigmaExtrema.lean`):
  - Counterexample (`sigmaIrregularity_le_sigma2_counterexample`): refutes L480–481 on
    $d = (2, 2, 2, 2)$ ($\sigma = 2$) under both zero-padded out-of-range indexing (giving $22 \ne 2$)
    and truncated indexing $i \in \{1, 2\}$ (giving $14 \ne 2$).
  - Repaired theorems (`sigmaIrregularity_r4_min_eq`, `sigmaIrregularity_r4_max_eq`,
    `sigmaIrregularity_r4_bounds`).

### 3.3 Hypothesize 2 (`\label{hy.sigma5}`, `main.tex` L486–575) and Hypothesize 3 (`\label{hy.sigma6}`, `main.tex` L578–659) — Unit-Step Substitution and Extrema Polynomials
- **Compiled statement**: In `hy.sigma5` ($r = 5$) and `hy.sigma6` ($r = 6$, where L579 also has the
  typo $\mathscr{D} = (d_1, \dots, d_5)$), the proof assumes the unit-step relation $d_i = d_{i-1} + 1$
  to rewrite $(d_i - 2)(d_i - 1)^2 = d_{i-2} d_{i-1}^2$, shifts indices (`(d_4)^3` in L489 instead
  of $(d_5 - 1)^3$; missing $\sum_{i=1}^5 (d_i - d_{i+1})^2$ in L581), and treats spine-order-dependent
  values as functions of the sorted multiset alone.
- **Counterexamples & repair** (`CaterpillarSigmaExtrema.lean`):
  - Counterexamples (`sigmaIrregularity_hy_sigma5_counterexample`,
    `sigmaIrregularity_hy_sigma6_counterexample`): refute L489 and L581 on genuine spine-degree
    tuples (including unit-step tuples $d = (2, 3, 4, 5, 6)$ and $d = (2, 3, 4, 5, 6, 7)$).
  - Repaired theorems (`sigmaIrregularity_r5_monotone_eq`, `sigmaIrregularity_r5_unit_step_eq`,
    `sigmaIrregularity_r5_min_eq`, `sigmaIrregularity_r5_max_eq`, `sigmaIrregularity_r5_bounds`,
    `sigmaIrregularity_r6_monotone_eq`, `sigmaIrregularity_r6_unit_step_eq`,
    `sigmaIrregularity_r6_min_eq`, `sigmaIrregularity_r6_max_eq`, `sigmaIrregularity_r6_bounds`):
    prove exact identity-order, unit-step, pipe-organ minimum, and cone-basis maximum formulas over
    all $5! = 120$ and $6! = 720$ spine permutations.

### 3.4 Theorem 3.9 (`\label{thm.sigma.hy}`, `main.tex` L660–665) — Upper Summation Limit $n$ vs. $n - 1$
- **Compiled statement**: Line L661 refers to $\sigma(T)$ in prose as "Albertson index" and line
  L663 writes $\sum_{i=1}^n (d_i - d_{i+1})^2$, which includes an extra $i = n$ term referencing
  $d_{n+1}$ beyond the $n - 1$ spine edges.
- **Counterexample & repair** (`CaterpillarSigmaFormula.lean`):
  - Counterexample (`sigmaIrregularity_caterpillarOfSpineDeg_erratum_upper_limit`): under
    zero-padded indexing ($d_{n+1} = 0$) on the valid non-increasing spine-degree sequence
    $d = (3, 2, 2)$, L663 evaluates to $14$, strictly exceeding $\sigma(T) = 10$.
  - Repaired theorem (`sigmaIrregularity_caterpillarOfSpineDeg`): proves
    $\sigma(T) = (d_1 - 1)^3 + (d_n - 1)^3 + \sum_{i=1}^{n-1} (d_i - d_{i+1})^2 + \sum_{i=2}^{n-1} (d_i - 1)^2 (d_i - 2)$.
