# arXiv:2506.23499v1 — Unbounded Knapsack Problem and Double Partitions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system, proved under standard Lean axioms) of
Boris Y. Rubinstein, *Unbounded knapsack problem and double partitions* (`arXiv:2506.23499v1`;
compiled source `KnapsackV1.tex`,
lines 48–610 before `\end{document}`).

## Formalization Notes

Six compiled-source statement discrepancies in `arXiv:2506.23499v1` are documented with exact
locations, compiling counterexamples, and amended statements in `## Formalization Notes`.

This file records statement discrepancies observed while formalizing the compiled text of
Boris Y. Rubinstein, *"Unbounded knapsack problem and double partitions"* (`arXiv:2506.23499v1`,
`KnapsackV1.tex`,
lines 48–610 before `\end{document}`). All citations refer specifically to `arXiv:2506.23499v1`.

Each entry gives:
1. the exact compiled source location in `arXiv:2506.23499v1`;
2. the mathematical discrepancy under the paper's own standing assumptions;
3. the compiling Lean 4 counterexample on genuine UKP instances satisfying all standing assumptions
   (`Papers/arxiv_2506_23499/ExamplesAndErrata.lean`);
4. the sharp amended theorem(s) (`Papers/arxiv_2506_23499/KnapsackDoublePartition.lean` and
   `Papers/arxiv_2506_23499/IntervalAnalysis.lean`).

---

## Source & Attribution

- **Title**: Unbounded knapsack problem and double partitions
- **Author**: Boris Y. Rubinstein
- **Copyright**: Copyright © 2025 Boris Y. Rubinstein (retained under the Creative Commons license
  below)
- **Source**: <https://arxiv.org/abs/2506.23499> (`arXiv:2506.23499v1`, submitted 2025-06-30;
  compiled TeX source lines 48–610 of `KnapsackV1.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original paper and its adapted contents are provided without
  warranties of any kind; see Section 5 (Disclaimer of Warranties and Limitation of Liability) of
  CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>.
- **Modifications / Adaptation Notice**: The Lean 4 formalization files
  ([`Papers/arxiv_2506_23499.lean`](Papers/arxiv_2506_23499/), `Papers/arxiv_2506_23499/*.lean`,
  and the supporting partition and Cayley-reduction library under
  `PaperLib/Combinatorics/VectorPartition/`) as well as `README.md` are an
  AI-generated formalization adapted from `arXiv:2506.23499v1`, translating and verifying the
  mathematical statements and proofs in Lean 4 and documenting six statement discrepancies found
  during formalization. No endorsement by or affiliation with the original author or copyright holder
  is implied.

## Scope

- **Compiled-source coverage**: Covers every formalizable definition, equation, proposition, and
  concrete example in Sections 1–3 and Figure 1 of `KnapsackV1.tex` (`arXiv:2506.23499v1`, lines
  48–610). Post-`\end{document}` draft material (lines 614–676) and `%`-commented draft lines in
  `KnapsackV1.tex` are outside the compiled paper and are not formalized.
- **Canonical mathematical objects**: Scalar and vector partition counts are defined directly over
  `ι →₀ ℕ` solution fibers (`Nat.card` / `Finset.weightedFinsuppAntidiag`), generating functions are
  proven in `PowerSeries R`, `MvPowerSeries κ R`, and `HahnSeries ℤ R` (with partial fractions in
  `HahnSeries ℤ ℂ`), Sylvester waves and Bernoulli expansions are realized on `Polynomial ℚ` and
  `Polynomial.bernoulliBasis`, and the unbounded knapsack problem is stated over `Fin m → ℕ` and
  its `Fin (m + 1)` slack augmentation. All paper-specific declarations live in
  `namespace Papers.arxiv_2506_23499`.

## Module Overview

### Reusable Partition & Cayley-Reduction Theory (`PaperLib/Combinatorics/VectorPartition/`)

Imported directly as leaf modules:

| Module | Content |
|:--- |:--- |
| [`ScalarPartition.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/VectorPartition/ScalarPartition.lean) | Unsigned and signed scalar partition counts `scalarPartitionCount` and `signedScalarPartitionCount`, bijection with `Finset.weightedFinsuppAntidiag`, single-generator deletion recurrence, `PowerSeries` generating function, `PowerSeries.signedGeomSeries`, and exact sign-and-shift evaluation via `HahnSeries ℤ R`. |
| [`SylvesterWave.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/VectorPartition/SylvesterWave.lean) | Cyclotomic denominator factorization over `ℚ[X]`, Sylvester partial-fraction numerators and waves `sylvesterWave`, global quasi-polynomiality of period $\mathrm{lcm}(\mathrm{DivSupp}(d))$, and explicit `Polynomial.bernoulliBasis` expansion. |
| [`VectorPartition.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/VectorPartition/VectorPartition.lean) | Multivariate vector partition counts `vectorPartitionCount` for arbitrary finite index sets (`ι`, `κ`) and generating-series inversion in `MvPowerSeries κ R`. |
| [`CayleyReduction.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/VectorPartition/CayleyReduction.lean) | Double partition counts `doublePartitionCount`, Cayley elimination weights and targets (`cayleyTarget`, `cayleyElimWeights`, `cayleyTerm`), unconditional proof of Cayley's reduction identity `doublePartitionCount_eq_sum_cayleyTerm`, and hypothesis-sharpness counterexamples. |

### Paper Formalization (`Papers/arxiv_2506_23499/`)

Exported by [`Papers/arxiv_2506_23499.lean`](Papers/arxiv_2506_23499/) in
`namespace Papers.arxiv_2506_23499`:

| Module | Source Section | Content |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2506_23499/Defs.lean) | Sections 1–3 | Core UKP and Cayley-interval definitions (`ukpWeights`, `ukpValues`, `ukpMatrix`, `ukpRatio`, `ukpOptValue`, `ukpCol`, `ukpNormal`, `ukpTarget`, `ukpElimWeights`, `ukpCayleyTerm`, `ukpBound`, `ukpInterval`, `ukpTailShift`, `ukpPartialSum`) and their `_def`/`@[simp]` evaluation lemmas. |
| [`KnapsackDoublePartition.lean`](Papers/arxiv_2506_23499/KnapsackDoublePartition.lean) | Sections 1–2 | Scalar and vector generating functions, Sylvester waves, UKP-to-double-partition reduction, characterization of $M(W)$ via `doublePartitionCount > 0`, elimination equation, Cayley reduction `ukp_cayleyReduction`, Laurent-series negative-exponent transformation, and Bernoulli quasi-polynomiality. |
| [`IntervalAnalysis.lean`](Papers/arxiv_2506_23499/IntervalAnalysis.lean) | Section 3 (3.1–3.2) | Monotonicity of floor thresholds `ukpBound`, sign tables for $d_{j,i}$ and $l_j$, vanishing above $v_m$, alternating evaluations for $W_m, W_{m-1}, W_{m-2}$, disjoint union decomposition of $[0, v_m]$, descending-search correctness `ukpOptValue_eq_of_descending_search`, and sound pruning conditions for $I_{m-1}$ and $I_{m-2}$. |
| [`ExamplesAndErrata.lean`](Papers/arxiv_2506_23499/ExamplesAndErrata.lean) | Figure 1 & Formalization notes | Intended-domain verification of the Figure 1 instance (`fig1W = ![4, 7, 5]`, `fig1V = ![1, 3, 3]`) across the red (`W = 5`), green (`W = 16, V = 6`), and blue (`W = 16, V = 1`) chambers, plus compiling Lean counterexamples for all six statement discrepancies. |

## 1. Cross product $\mathbf{n}_j \times \mathbf{c}_j$ in `\eqref{n_j}` (Section 2, line 341)

1. **Source location (`arXiv:2506.23499v1`)**: `KnapsackV1.tex`, Section 2,
   line 341 (`\eqref{n_j}`).
2. **Discrepancy explanation**: For the column $\mathbf{c}_j = (w_j, v_j)^T$ and its orthogonal
   vector $\mathbf{n}_j = (v_j, -w_j)^T$ defined on line 337, `\eqref{n_j}` states both
   $\mathbf{n}_j \cdot \mathbf{c}_j = 0$ and $\mathbf{n}_j \times \mathbf{c}_j = 1$. In fact,
   $\mathbf{n}_j \times \mathbf{c}_j = v_j^2 + w_j^2$ (or $-(v_j^2 + w_j^2)$ under the opposite
   sign convention), which equals $1$ only when $(w_j, v_j) = (1, 0)$ (the slack column $\mathbf{c}_0$)
   and satisfies $v_j^2 + w_j^2 \ge 2$ for every positive-weight, positive-value item $j \ge 1$.
   Separately, coprimality $\gcd(w_j, v_j) = 1$ yields a *different* Bézout partner vector
   $\mathbf{b}_j \in \mathbb{Z}^2$ with $\mathbf{b}_j \times \mathbf{c}_j = 1$.
3. **Compiling Lean counterexample** (`ExamplesAndErrata.lean`):
   - `Papers.arxiv_2506_23499.erratum_normal_cross_product_ne_one`: on the Figure 1 instance (`fig1W =
     ![4, 7, 5]`, `fig1V = ![1, 3, 3]`, satisfying `hw`, `hv`, `hcop`, `hratio`) at $j = 1$
     ($\mathbf{c}_1 = (4, 1)$, $\mathbf{n}_1 = (1, -4)$), the cross product is $17 \neq 1$, while a
     unit-determinant Bézout partner exists.
4. **Amended statements** (`KnapsackDoublePartition.lean`):
   - `Papers.arxiv_2506_23499.ukpNormal_cross_ukpCol`
   - `Papers.arxiv_2506_23499.ukpCol_exists_bezout`.

---

## 2. Non-strict bounds on $l_j$ and $W_j$ on $0 < V \le v_j$ (Section 3.1, lines 443–444, 458)

1. **Source location (`arXiv:2506.23499v1`)**: `KnapsackV1.tex`, Section 3.1, lines 443–444
   (analysis of $W_m$) and line 458 (analysis of $W_{m-2}$; see also line 447 for $W_{m-1}$ and
   line 464 for the count of nonzero summands).
2. **Discrepancy explanation**:
   - Line 443 states $l_m > 0$ for $0 < V \le v_m$, whereas at an integral slope equality
     $V = v_m = W v_m / w_m$ one gets $l_m = 0$ (as lines 414–415 already note for $\gamma_j = V/W$).
   - Lines 443–444 conclude that $W_m(\mathbf{s})$ is positive on $0 < V \le v_m$, and line 458
     concludes that $W_{m-2}(\mathbf{s})$ is nonzero on $0 < V \le v_{m-2}$. In fact, even when
     $l_m > 0$, the Frobenius coin-problem count $W(l_m, |\mathbf{d}_m|)$ can still vanish when
     $l_m$ is not representable by $|\mathbf{d}_m|$ (or, for $W_{m-2}$, when the shifted argument
     $l_{m-2} + d_{m-2,m-1} + d_{m-2,m}$ is negative). Thus $W_m \ge 0$ and $W_{m-2} \ge 0$, not
     strictly positive/nonzero.
3. **Compiling Lean counterexample** (`ExamplesAndErrata.lean`):
   - `Papers.arxiv_2506_23499.erratum_term_positivity_and_strict_target`: on Figure 1 (`fig1W`, `fig1V`),
     (a) at $(W, V) = (5, 3)$, $0 < V \le v_3 = 3$ and $l_3 = 0$;
     (b) at $(W, V) = (2, 1)$, $0 < V \le v_3 = 1$ and $l_3 = 1 > 0$, yet $W_3(2, 1) = 0$;
     (c) at $(W, V) = (4, 1)$, $0 < V \le v_1 = 1$, yet $W_1(4, 1) = 0$.
4. **Amended statements** (`IntervalAnalysis.lean`):
   - `Papers.arxiv_2506_23499.ukpTarget_nonneg_iff_le_ukpBound`
   - `Papers.arxiv_2506_23499.ukpCayleyTerm_last_eq` ($0 \le W_m$)
   - `Papers.arxiv_2506_23499.ukpCayleyTerm_sub_two_eq` ($0 \le W_{m-2}$).

---

## 3. Negative-weight shift in the formula for $W_{m-2}(\mathbf{s})$ (Section 3.1, line 456)

1. **Source location (`arXiv:2506.23499v1`)**: `KnapsackV1.tex`, Section 3.1, unnumbered display
   at line 456.
2. **Discrepancy explanation**: Line 456 writes
   $$W_{m-2}(\mathbf{s}) = W(l_{m-2} + d_{m-1,m} + d_{m-2,m-1},\; |\mathbf{d}_{m-2}|).$$
   By `\eqref{scalar_evaluate}` (line 394) applied to row $j = m - 2$, the negative entries of
   $\mathbf{d}_{m-2}$ are $d_{m-2,m-1}$ and $d_{m-2,m}$ (both from row $m - 2$), not $d_{m-1,m}$.
   The exact shift in row $m - 2$ is $d_{m-2,m-1} + d_{m-2,m}$.
3. **Compiling Lean counterexample** (`ExamplesAndErrata.lean`):
   - `Papers.arxiv_2506_23499.erratum_term_m_sub_two_shift`: on Figure 1 at $(W, V) = (15, 1)$
     ($0 < 1 \le v_1 = 3$), the true shifted argument is $l_1 + d_{1,2} + d_{1,3} = 11 - 5 - 7
     = -1$, giving $W_1(15, 1) = 0$, whereas the expression at line 456 evaluates at
     $11 - 6 - 5 = 0$, returning $1 \neq 0$.
4. **Amended statement** (`IntervalAnalysis.lean`):
   - `Papers.arxiv_2506_23499.ukpCayleyTerm_sub_two_eq`.

---

## 4. Search interval lower endpoint $V = 0$ and possibly empty subintervals $I_j$ (Section 3.1, line 420; Section 3.2, lines 470–471)

1. **Source location (`arXiv:2506.23499v1`)**: `KnapsackV1.tex`, Section 3.1 line 420 (and Figure 1
   caption line 432) and Section 3.2 lines 470–471.
2. **Discrepancy explanation**:
   - Lines 420 and 470 restrict the candidate range to $I = [1, v_m]$ ($0 < V \le v_m$). However,
     when $W < \min_i w_i$ (or whenever no positive-value item fits within $W$, in particular when
     $v_m = \lfloor W \gamma_m \rfloor = 0$), the interval $[1, v_m]$ is empty while the optimal
     value is $M(W) = 0$ (witnessed by the all-slack solution $x_0 = W$). The complete candidate
     range is $[0, v_m] = \{0\} \cup \bigcup_{j=1}^m I_j$.
   - Lines 470–471 decompose $[1, v_m]$ into $I_j = [v_{j-1} + 1, v_j]$, which may be empty
     whenever $v_{j-1} = v_j$.
3. **Compiling Lean counterexample** (`ExamplesAndErrata.lean`):
   - `Papers.arxiv_2506_23499.erratum_interval_start_and_nonempty`: on Figure 1,
     (a) at $W = 1$, $v_3 = 0$, so `Finset.Icc 1 v_3 = ∅` while $M(1) = 0$ and
     `doublePartitionCount` at $(W, V) = (1, 0)$ is strictly positive;
     (b) at $W = 2$, $v_3 = 1$ (so $[1, v_3]$ is nonempty), yet $I_1 = [1, 0] = \emptyset$ and
     $I_2 = [1, 0] = \emptyset$.
4. **Amended statements** (`IntervalAnalysis.lean`):
   - `Papers.arxiv_2506_23499.ukpOptValue_le_ukpBound_last`
   - `Papers.arxiv_2506_23499.ukpInterval_insert_zero_biUnion_eq`
   - `Papers.arxiv_2506_23499.ukpOptValue_eq_search`
   - `Papers.arxiv_2506_23499.ukpOptValue_eq_of_descending_search`.

---

## 5. Frozen index $j$ inside the partial sum `\eqref{Wpartial}` (Section 3.2, line 476)

1. **Source location (`arXiv:2506.23499v1`)**: `KnapsackV1.tex`, Section 3.2, line 476
   (`\eqref{Wpartial}`).
2. **Discrepancy explanation**: Equation `\eqref{Wpartial}` writes
   $$\sum_{k=j}^m W_k(\mathbf{s}) = \sum_{k=j}^m (-1)^{m-k} W\Bigl(l_j + \sum_{n=j}^{m-1} d_{n,n+1},\; |\mathbf{d}_j|\Bigr),$$
   freezing the index at $j$ (rather than the summation index $k$) in $l_j$, in $|\mathbf{d}_j|$,
   and in the shift $\sum_{n=j}^{m-1} d_{n,n+1}$ (which also takes superdiagonal entries $d_{n,n+1}$
   instead of row-$k$ tail entries $\sum_{i=k+1}^m d_{k,i}$). Each summand $W_k(\mathbf{s})$ must
   use its own row $k$: $l_k + \sum_{i=k+1}^m d_{k,i}$ and $|\mathbf{d}_k|$.
3. **Compiling Lean counterexample** (`ExamplesAndErrata.lean`):
   - `Papers.arxiv_2506_23499.erratum_partial_sum_frozen_index`: on Figure 1 at $(W, V) = (5, 1) \in I_1$,
     the double partition count is $1$ (witnessed by $x = (1, 1, 0, 0)$), whereas the frozen-$j$
     right-hand side of `\eqref{Wpartial}` evaluates to $0 \neq 1$.
4. **Amended statements** (`IntervalAnalysis.lean`):
   - `Papers.arxiv_2506_23499.ukp_partial_sum_of_ukpBound_lt`
   - `Papers.arxiv_2506_23499.ukp_partial_sum_mem_interval`.

---

## 6. Pruning condition in $I_{m-2}$ when $W_m + W_{m-1} < 0$ (Section 3.2, lines 496–497)

1. **Source location (`arXiv:2506.23499v1`)**: `KnapsackV1.tex`, Section 3.2, lines 496–497.
2. **Discrepancy explanation**: Lines 496–497 state: *"In the subinterval $I_{m-2}$ we first find
   the sum $W_m(\mathbf{s}) + W_{m-1}(\mathbf{s})$ and only when it is zero we move on to compute
   $W_{m-2}(\mathbf{s})$."* Because $W_m \ge 0$ and $W_{m-1} \le 0$, their sum $W_m + W_{m-1}$ can
   be strictly negative; since $W_{m-2} \ge 0$, a positive value of $W_{m-2}$ can cancel a negative
   $W_m + W_{m-1}$ so that $W_m + W_{m-1} + W_{m-2} = 0$ even though $W_m + W_{m-1} \neq 0$. Thus
   one may omit $W_{m-2}$ and accept $V$ only when $0 < W_m + W_{m-1}$, not merely when
   $W_m + W_{m-1} \neq 0$.
3. **Compiling Lean counterexample** (`ExamplesAndErrata.lean`):
   - `Papers.arxiv_2506_23499.erratum_subinterval_m_sub_two_pruning`:
     (a) on the coprime, strictly ratio-ordered UKP instance `erratum6W = ![7, 3, 6]`,
     `erratum6V = ![4, 2, 5]` at $(W, V) = (5, 1)$ (where all subintervals $I_1 = [1, 2]$,
     $I_2 = [3, 3]$, $I_3 = [4, 4]$ are nonempty and $1 \in I_1$), $W_3 + W_2 = 2 - 3 = -1 \neq 0$,
     yet $W_1 = 1$ cancels it so `doublePartitionCount = 0`;
     (b) on Figure 1 at $(W, V) = (16, 1)$ ($I_1 = [1, 4]$, $I_2 = [5, 6]$, $I_3 = [7, 9]$,
     $1 \in I_1$), $W_3 + W_2 = 10 - 10 = 0$ and $W_1 = 1$ gives `doublePartitionCount = 1`.
4. **Amended statement** (`IntervalAnalysis.lean`):
   - `Papers.arxiv_2506_23499.ukp_I_sub_two_accept_of_pos`.
