# Maximum Percolation Time on the $q$-ary Hypercube (`arXiv:2503.00990`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Fengxing Zhu, *Maximum Percolation Time on the q-ary Hypercube*
(`arXiv:2503.00990`), determining the exact maximum percolation time $M_q(n)$ for $2$-neighbor
bootstrap percolation on the $n$-dimensional $q$-ary Hamming hypercube $Q_{n, q}$ for all
$q \ge 3$ and $n \ge 0$.

## Formalization Notes

The notes below record verified discrepancies between compiled statements or intermediate proof claims
in Fengxing Zhu, *Maximum Percolation Time on the q-ary Hypercube* (`arXiv:2503.00990`, source
file `main.tex`) and the exact statements formalized in Lean 4.
Every item below is accompanied by a compiling counterexample on canonical `HammingSubcube` /
`uniformHammingGraph` carriers satisfying all standing assumptions of the paper, together with a
sharp amended statement under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
None of these items affect the validity of Theorem 1 or Theorem 2.

### 1. Time $t = 2$ Inclusion in Lemma `ST3` (`main.tex:430`)

- **Source location**: `main.tex`, Lemma `ST3`,
  line 430.
- **Note**: Line 430 writes $A_t \supset \{[0]^{k+l}\ast\ast\} \cup \cdots$ for all
  $t \ge 2$, whereas line 426 states $A_3 \supset \{[0]^{k+l}\ast\ast\}$. For $t = 2$,
  $[0]^{k+l}\ast\ast$ is not contained in $A_2$ when $q \ge 3$: vertices $[0]^{k+l}cd$ with
  $c \notin \{0, a\}$ and $d \notin \{0, b\}$ only have two infected neighbors once
  $[0]^{k+l}c0, [0]^{k+l}cb, [0]^{k+l}0d, [0]^{k+l}ad$ enter at step $t = 2$, so they enter at
  step $t = 3$.
- **Compiling counterexample**:
  `Papers.arxiv_2503_00990.not_all_lastTwo_mem_two` in [`SpreadUpper.lean`](Papers/arxiv_2503_00990/SpreadUpper.lean)
  establishes for $k = 0, l = 0, q = 3, a = 1, b = 1$ ($a, b \ne 0$) that
  `![2, 2] ∉ (uniformHammingGraph 2 3).neighborBootstrapSet 2 A₀ 2`.
- **Formalization**:
  `mem_neighborBootstrapSet_prefix_middleTwo_two` handles $t = 2$ for the four partial faces
  $[0]^{k+l}0\ast, [0]^{k+l}a\ast, [0]^{k+l}\ast 0, [0]^{k+l}\ast b$,
  `mem_neighborBootstrapSet_prefix_middleTwo_of_prefix_zero` proves $[0]^{k+l}\ast\ast \subseteq A_t$
  for all $t \ge 3$, and `mem_neighborBootstrapSet_prefix_middleTwo` establishes all seven
  weight-bounded families `(431)–(443)` for all $t \ge 2$.

### 2. Positive Subcube-Infection Clause of `claim:subset I` (`main.tex:692–710`)

- **Source location**: `main.tex`, Claim `\label{claim:subset I}`,
  lines 692–710.
- **Note**: For $q \ge 4$ and $1 \le k \le n - 1$, the first sentence asserts that
  "every $k$ dimensional cube in $[\ast]^{n-1} 2$ will be fully infected at time
  $M_q(n - 3) + n + k$." This positive assertion fails whenever $k < n - 1$: a $k$-dimensional
  subcube in $[\ast]^{n-1} 2$ can avoid all early-infected coordinates by fixing an outside
  coordinate to $3 \notin \{0, 1, 2\}$, leaving vertices satisfying Condition($k$) uninfected past
  time $M_q(n - 3) + n + k$.
- **Compiling counterexample**:
  `Papers.arxiv_2503_00990.claim_subset_I_pos_counterexample` in [`LowerBound.lean`](Papers/arxiv_2503_00990/LowerBound.lean)
  verifies for $n = 3, q = 4, k = 1$ and $A' = \{000, 110, 222\}$ (with $M_4(0) = 0$) that the
  $1$-dimensional subcube `⟨![none, some 3, some 2]⟩` in $[\ast]^2 2$ has vertex `![3, 3, 2]` not
  infected in `(uniformHammingGraph 3 4).neighborBootstrapSet 2 A' 4`.
- **Formalization**:
  Only the negative infection assertions of `claim:subset I` are needed for `(686)` (`eq:T(Qn)`) and
  Theorem 2. `not_mem_neighborBootstrapSet_caseTwoSeed_two_last`,
  `not_mem_neighborBootstrapSet_caseTwoSeed_ne_last`,
  `not_subcube_subset_neighborBootstrapSet_caseTwoSeed_two_last`, and
  `not_subcube_subset_neighborBootstrapSet_caseTwoSeed_ne_last` in [`LowerBound.lean`](Papers/arxiv_2503_00990/LowerBound.lean)
  prove both the Condition($k$) vertex exclusions and the non-containment of every $k$-dimensional
  subcube in $[\ast]^{n-1} 2$ (at time $\le M_q(n - 3) + n + k - 1$) and $[\ast]^{n-1} l$,
  $l \notin \{0, 2\}$ (at time $\le M_q(n - 3) + n + k$), yielding
  `maxNeighborPercolationTime_caseTwo_lower_ge_four`.

### 3. Intermediate $n - 1$ Infection Step in Case 5 ($q = 3$) of Theorem 2 (`main.tex:857`)

- **Source location**: `main.tex`, proof of Theorem 2, Case 5
  ($q = 3$), line 857.
- **Note**: Line 857 states that once $Q_{i_{t-2}}$ and $Q_{m_{t-2}}$ are fully infected,
  after at most $n - 1$ additional steps every vertex $x \in Q_{i_{t-1}}$ satisfying
  $1 \le \|x\|^{kl0} \le n - 3$ ($k \notin \{0, i\}$, $l \notin \{0, j\}$) is infected. When the
  number of common free coordinates is $p = 0$ (or small relative to $n - 3$), by `(443)` of
  Lemma `ST3` and `(560)` of Lemma `ST6`, a vertex with $\|x\|^{kl0} = n - 3$ requires $n$
  additional steps rather than $n - 1$.
- **Compiling counterexample**:
  `Papers.arxiv_2503_00990.case5_step857_counterexample` in [`UpperBound.lean`](Papers/arxiv_2503_00990/UpperBound.lean)
  verifies for $n = 4, q = 3$, $c_1 = [\ast][0][0][0]$ ($\dim = 1 = i_{t-2} \le n - 3$), and
  $c_2 = [0][1][1][0]$ ($\dim = 0 = m_{t-2} < n - 3$, $p = 0$, $d(c_1, c_2) = 2$) that the
  vertex `x = ![2, 2, 2, 0]` satisfies $\|x\|^{220} = 1 \le 4 - 3$, $2 \notin \{0, 1\}$, yet
  `x ∉ (uniformHammingGraph 4 3).neighborBootstrapSet 2 (c₁.vertFinset ∪ c₂.vertFinset) 3`
  ($3 = n - 1$).
- **Formalization**:
  Theorem 2's bound $M_3(n) \le M_3(n - 3) + 2n - 1$ remains unconditionally true. Equations
  `(433)–(441)` of Lemma `ST3` already ensure that after $n - 1$ steps every vertex of
  $[\ast]^{n-1} 0$ except possibly those whose $(i_{t-2}/m_{t-2})$-conflict coordinates equal
  $(k, l)$ is infected, and after $n$ steps all of $[\ast]^{n-1} 0$ is infected. Using any initial
  seed $y \in A \setminus [\ast]^{n-1} 0$, `neighborBootstrapSet_eq_univ_of_codimOne_avoiding_pair`
  in [`UpperBound.lean`](Papers/arxiv_2503_00990/UpperBound.lean) shows that a $1$-dimensional subcube outside
  $[\ast]^{n-1} 0$ is infected after $n$ steps and reaches full infection in $n - 1$ further steps,
  proving `maxNeighborPercolationTime_upper_three`.

### 4. Neighbor $z \notin A_t$ Proof Claim in Lemma `ST5` (`main.tex:523`)

- **Source location**: `main.tex`, proof of Lemma `ST5`, line 523.
- **Note**: In the first induction (proved for $0 \le t \le k + l - 1$ and all $j \ne 0$),
  when $\sum_{r=1}^k \mathbb{I}_{\{x_r \ne 0\}} = 1$, line 521 defines the neighbor
  $z = [0]^k x_{k+1}\cdots x_{n-1} j$, and line 523 claims "if $z$ exists then $z \notin A_t$."
  When $j = i$ (the target index of Part 1), this claim fails for every $t \ge 0$ because
  $z \in T = [0]^k [\ast]^l i \subseteq A_0 \subseteq A_t$.
- **Compiling counterexample**:
  `Papers.arxiv_2503_00990.st5_step523_counterexample` in [`SpreadLower.lean`](Papers/arxiv_2503_00990/SpreadLower.lean)
  verifies for $k = 1, l = 1, q = 3, i = j = 1, t = 0$ that $x = [1, 1, 1]$ satisfies
  $\|x\|_1^1 = 2 \ge t + 2$ and has prefix weight $1$, while its neighbor $z = [0, 1, 1]$ lies in
  `(uniformHammingGraph (1 + 1 + 1) 3).neighborBootstrapSet 2 A₀ 0`.
- **Formalization**:
  The statement of Lemma `ST5` (`not_mem_neighborBootstrapSet_prefix_middleOne` in
  [`SpreadLower.lean`](Papers/arxiv_2503_00990/SpreadLower.lean)) remains unconditionally valid. In the $j = i$ case with
  prefix weight $1$, either $[k, k + l)$ has no nonzero coordinate (contradicting
  $\|x\|_k^i \ge t + 2$), or it has a nonzero coordinate and the last-coordinate neighbor
  $y = x_1\cdots x_{n-1} 0$ fails to lie in $A_t$ by the same block-swap symmetry (`swapOneIso`),
  leaving at most $z$ among all neighbors of $x$ in $A_t$.

## Source & Attribution

- **Title**: *Maximum Percolation Time on the q-ary Hypercube*
- **Author(s)**: Fengxing Zhu
- **Copyright**: Copyright © 2025 Fengxing Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.00990 (`arXiv:2503.00990v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, claims, and main theorems of
`main.tex` (19 core items: 2 theorems, 14 lemmas, 3 claims, plus
monotonicity of $M_q(n)$ and small-dimension base cases) are formalized and proved completely with
zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
no additional axioms or open-conjecture hypotheses.

Four minor statement/intermediate-claim discrepancies in `main.tex`
(concerning the $t = 2$ inclusion in Lemma `ST3`, the `z ∉ A_t` step in Lemma `ST5` at line 523,
the positive subcube-infection clause of `claim:subset I`, and the $n - 1$ intermediate step in
Case 5 for $q = 3$) are documented with verified Lean counterexamples and adjusted formulations in
`## Formalization Notes`; none affect Theorems 1 or 2.

## Canonical Shared Infrastructure

The formalization is built directly on shared Hamming-graph and bootstrap-percolation modules in
`PaperLib`:

- `SimpleGraph.uniformHammingGraph`, `SimpleGraph.hammingGraph`, `SimpleGraph.hammingGraphCongr`
  (`PaperLib.Combinatorics.SimpleGraph.HammingGraph`)
- `SimpleGraph.neighborBootstrapStep`, `SimpleGraph.neighborBootstrapSet`,
  `SimpleGraph.IsNeighborPercolating`
  (`PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Defs`)
- `SimpleGraph.IsNeighborClosed`, `SimpleGraph.neighborBootstrapTime`,
  `SimpleGraph.neighborBootstrapClosure`, `SimpleGraph.maxNeighborPercolationTime`
  (`PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.NeighborTime`)
- `SimpleGraph.HammingSubcube` (`verts`, `vertFinset`, `dim`, `subcubeDist`, `congr`,
  `vertEmbedding`, `neighborBootstrapStep_two_vertFinset`, `not_isNeighborPercolating_vertFinset`)
  (`PaperLib.Combinatorics.SimpleGraph.HammingSubcube`)

## Module Map

| Module | Contents | Source (`main.tex`) |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2503_00990/Defs.lean) | `IsInternallySpanned`, monotonicity `M_q(n) ≤ M_q(n + 1)`, coordinate-block weights, canonical subcubes | Sec. 2 (326), Sec. 3 (345–381) |
| [`SubcubeClosure.lean`](Papers/arxiv_2503_00990/SubcubeClosure.lean) | Subcube closure, join closure `⟨Q^x ∪ Q^y⟩ = Q^{x ∨ y}`, closed-set characterization, `\|S\| ≥ l/2 + 1`, internally spanned cubes, nested sequence | Lemmas `closed`, `S`, `Q^x Q^y`, `The only subsets`, `internally spanned`, `nested sequence`, Claim `A be a subset` |
| [`SpreadUpper.lean`](Papers/arxiv_2503_00990/SpreadUpper.lean) | Upper infection-spread bounds and `ST3` $t = 2$ counterexample | Lemmas `ST1`, `ST2`, `ST3` |
| [`SpreadLower.lean`](Papers/arxiv_2503_00990/SpreadLower.lean) | Lower infection-spread barriers across block/suffix regimes | Lemmas `ST4`, `ST5`, `ST6` |
| [`SpreadSummary.lean`](Papers/arxiv_2503_00990/SpreadSummary.lean) | Product-cube `liftPow` reductions, boundary $k = 0$ lower bounds, exact join infection time `T(Q^x ∪ Q^y)` | Lemma `summary` |
| [`LowerBound.lean`](Papers/arxiv_2503_00990/LowerBound.lean) | Base values (`n = 0, 1`), `M_q(2) ≥ 3`, Case 1 and Case 2 lower bounds, `claim:subset I` counterexample and adjusted formulation | Sec. 3 (647–765), `claim:subset I` |
| [`UpperBound.lean`](Papers/arxiv_2503_00990/UpperBound.lean) | Minimal percolating sets, `M_q(2) ≤ 3`, codimension-`1` avoiding-pair lemma, Case 5 step `857` counterexample, Cases 1–5 upper bounds | Sec. 3 (768–909) |
| [`MainTheorem.lean`](Papers/arxiv_2503_00990/MainTheorem.lean) | `max`-recurrences, Claim 3, Theorem 2 (`ℕ` and `ℤ`), Theorem 1 (`ℕ` and `ℚ` closed forms), explicit disjointness/rational corollaries of Lemma `The only subsets`, and non-degenerate witnesses | Claim 3, Theorem 2, Theorem 1 |

## Key Formalized Results

All declarations below live in `namespace Papers.arxiv_2503_00990`:

- **Theorem 1** (`maxNeighborPercolationTime_uniformHammingGraph_eq`,
  `maxNeighborPercolationTime_uniformHammingGraph_eq_rat`):
  For $q \ge 3$, $M_q(0) = 0$, $M_q(1) = 1$, $M_q(2) = 3$, and for $n \ge 3$:
  - $q = 3$: $M_3(n) = \frac{n^2 + 2n}{3}$ when $n \equiv 0, 1 \pmod 3$ and
    $\frac{n^2 + 2n + 1}{3}$ when $n \equiv 2 \pmod 3$.
  - $q \ge 4$: $M_q(n) = \frac{n^2 + 3n}{3}$ when $n \equiv 0 \pmod 3$ and
    $\frac{n^2 + 3n - 1}{3}$ when $n \equiv 1, 2 \pmod 3$.
- **Theorem 2** (`maxNeighborPercolationTime_uniformHammingGraph_recurrence`,
  `maxNeighborPercolationTime_uniformHammingGraph_recurrence_sub`):
  For $n \ge 3$, $M_3(n) - M_3(n - 3) = 2n - 1$ and $M_q(n) - M_q(n - 3) = 2n$ ($q \ge 4$).
- **Claim 3** (`recurrence_three_of_max`, `recurrence_ge_four_of_max`):
  Reduction of the two-term `max`-recurrence to the step-$3$ recurrence.
- **Lemma `summary`** (`neighborBootstrapTime_union_subcube_eq`):
  Exact infection time $T_{Q_{n, q}}(Q^x \cup Q^y) = m - p + d(x, y) - 1$ for $q \ge 3$ and
  subcubes $x, y$ with $\dim(x), \dim(y) < m = \dim(x \vee y)$, $d(x, y) \le 2$, and $p$ common
  free coordinates.
