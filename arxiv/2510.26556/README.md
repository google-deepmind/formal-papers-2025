# Formalization of *On the number of non-degenerate canalizing Boolean functions*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Claus Kadelka, *"On the number of non-degenerate canalizing Boolean
functions"* (`arXiv:2510.26556v1`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the number of non-degenerate canalizing Boolean functions*
- **Author(s)**: Claus Kadelka
- **Copyright**: Copyright © 2025 Claus Kadelka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.26556 (`arXiv:2510.26556v1`); arXiv cs.DM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, theorem, corollary, remark, and concrete example compiled in
`main.tex` (`arXiv:2510.26556v1`) is formalized and proved under
standard Lean axioms:

- **Essential variables, non-degeneracy, and canalization (Section 2)**:
  - Essential variables (`def:essential`), non-degenerate and degenerate Boolean functions
    (`def:degenerate`), canalizing Boolean functions (`def:canalizing`), and $k$-canalizing
    Boolean functions with canalizing depth $k$ and core subfunction $g$ (`def:k_canalizing`,
    Equation `eq:kcanalizing`), proved equivalent to the general finite-hypercube definitions in
    `PaperLib.Combinatorics.BooleanFunction.{EssentialVariables,Canalizing,CanalizingLayers}`.
  - First canalizing layer characterization (`rem:layer_output`), showing that $M_1$ consists of
    all canalizing variables and all variables in the same layer share the same canalized output.
  - Existence and uniqueness of the extended monomial representation
    $f(x_1,\dots,x_n) = M_1(M_2(\cdots(M_{r-1}(M_r p_C + 1) + 1)\cdots)+1)+q$ for every
    $f \not\equiv 0$ (`thm:he`, Equation `eq:matts_theorem`), including the exceptional cases (i)
    and (ii), layer-size sum equal to canalizing depth, disjoint variable partition, and Example 2.7
    ($f(x_1, x_2, x_3, x_4) = x_1 \vee \bar{x}_2 \vee (x_3 \oplus x_4)$).
- **Stratified enumeration and prevalence bias (Section 3)**:
  - Exact counting functions $N(n)$, $N(n,m)$, $N(n,m,k)$, $C(n,k)$, $C(n,k,r)$, and $N(n,m,k,r)$
    (`def:n` and Section 3 layer stratification).
  - Four partition identities relating $N(n)$, $N(n,m)$, $C(n,k)$, and $N(n,m,k)$ (`lemma1`).
  - Binomial and inclusion-exclusion formulas for $N(n,m)$ and $N(n,n)$ (`rem:N_m`, OEIS A000371)
    with exact values for $n \in \{0, 1, 2, 3, 4\}$.
  - Recursive enumeration theorem for $N(n,m,k)$ (`thm:main`) and recursive corollary for
    $N(n,m,k,r)$ (`cor:main`).
  - Exact small-$n$ values of $C(n,k)$ (Remark 3.2 and `numDepthBooleanFuns_n4`,
    `numDepthBooleanFuns_n5`) and $N(n,m,k)$ for $n \in \{1, 2, 3, 4, 5\}$ (Example 3.6 and
    first-layer recurrence), non-existence of depth $n - 1$ among non-degenerate functions
    ($N(n,n,n-1) = 0$) and layer count bounds $1 \le r \le n - 1$ for nested canalizing
    functions (Remark 3.7), and prevalence and $\log_2$-fold-change comparisons
    $P_{\text{canalizing}}(n)$, $P_{\text{NCF}}(n)$, $\tilde{P}_{\text{canalizing}}(n)$,
    $\tilde{P}_{\text{NCF}}(n)$, and $\Delta_*(n)$ including the bias reversal across
    $n \in \{1, 2\}$ and $n \in \{3, 4, 5\}$ (Remark 3.8).

## Formalization Notes

- **Domain guards in Remark 3.7 (`1 ≤ n` and `2 ≤ n`)**:
  - In `numEssentialDepthBooleanFuns_self_sub_one_eq_zero`, the hypothesis `1 ≤ n` is explicitly
    required because in natural-number arithmetic $0 - 1 = 0$ and
    $N(0, 0, 0) = 2 \ne 0$ (`numEssentialDepthBooleanFuns_zero_sub_one`).
  - In `numCanalizingLayers_bounds_of_nested`, the hypothesis `2 ≤ n` is explicitly required
    because constant functions on $n = 0$ variables are nested canalizing with $r = 0$ layers,
    while single-variable functions on $n = 1$ variable (such as $f(x_1) = x_1$) are nested
    canalizing with $r = 1 > n - 1 = 0$ layers (`numCanalizingLayers_nested_n0_n1`).
- **Strict inequality guard in Remark 3.8 (`1 ≤ n`)**:
  - Remark 3.8 states $\tilde{P}_{\text{NCF}}(n) < P_{\text{NCF}}(n)$ "for all $n$" on the
    implicit domain $n \ge 1$ of non-empty variable sets. At $n = 0$, $N(0, 0) = 2 = N(0)$ and
    $\tilde{P}_{\text{NCF}}(0) = P_{\text{NCF}}(0) = 1$ (`naivePrevalenceNCF_zero_eq_prevalenceNCF_zero`).
    The formalization proves the strict inequality for all `1 ≤ n`
    (`naivePrevalenceNCF_lt_prevalenceNCF`) and the non-strict inequality
    $\tilde{P}_{\text{NCF}}(n) \le P_{\text{NCF}}(n)$ for all $n \ge 0$
    (`naivePrevalenceNCF_le_prevalenceNCF`).
- **Exact bias reversal for $n \in \{1, 2\}$ vs. $n \in \{3, 4, 5\}$ (Remark 3.8)**:
  - Because $2^{2^5} = 2^{32}$ exceeds direct truth-table enumeration,
    `numDepthBooleanFuns_rec_of_pos` establishes the exact first-layer recurrence for $C(n, k)$
    from `PaperLib.Combinatorics.BooleanFunction.CanalizingLayers`, yielding exact counts for
    $n \in \{4, 5\}$ and proving `canalizingPrevalence_bias_reversal` across all five values
    $n \in \{1, 2, 3, 4, 5\}$.

## Module Map

- [`Papers/arxiv_2510_26556/Definitions.lean`](Papers/arxiv_2510_26556/Definitions.lean) — Definitions 2.1–2.4, 3.1, and 3.9,
  equivalences with `PaperLib.Combinatorics.BooleanFunction`, and prevalence / $\log_2$-fold-change
  definitions.
- [`Papers/arxiv_2510_26556/Enumeration.lean`](Papers/arxiv_2510_26556/Enumeration.lean) — Lemma 3.3 (`lemma1`), Remark 3.4
  (`rem:N_m`) and inclusion-exclusion values, Theorem 3.5 (`thm:main`), and Corollary 3.10
  (`cor:main`).
- [`Papers/arxiv_2510_26556/DepthRecurrence.lean`](Papers/arxiv_2510_26556/DepthRecurrence.lean) — Exact first-layer
  recurrence for $C(n, k)$ (`numDepthBooleanFuns_rec_of_pos`, `numDepthBooleanFuns_zero_eq_sub`).
- [`Papers/arxiv_2510_26556/Prevalence.lean`](Papers/arxiv_2510_26556/Prevalence.lean) — Remark 3.2, Example 3.6, Remark 3.7,
  and Remark 3.8 exact counts ($n \le 5$), boundary witnesses, and prevalence / $\log_2$-fold-change
  theorems.
- [`Papers/arxiv_2510_26556/ExtendedMonomial.lean`](Papers/arxiv_2510_26556/ExtendedMonomial.lean) — Extended monomial
  layers, validity predicate, Remark 2.6 (`rem:layer_output`), and structural base/lifting lemmas.
- [`Papers/arxiv_2510_26556/ExtendedMonomialPeeling.lean`](Papers/arxiv_2510_26556/ExtendedMonomialPeeling.lean) — Inductive
  first-layer peeling and subcube reduction for extended monomial representations.
- [`Papers/arxiv_2510_26556/ExtendedMonomialForm.lean`](Papers/arxiv_2510_26556/ExtendedMonomialForm.lean) — Theorem 2.5
  (`thm:he`, Equation `eq:matts_theorem`), variable-partition and depth identities, and Example 2.7.

Reusable universe-polymorphic Boolean-function theory extracted into `PaperLib`:

- [`PaperLib/Combinatorics/BooleanFunction/EssentialVariables.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/BooleanFunction/EssentialVariables.lean)
- [`PaperLib/Combinatorics/BooleanFunction/Canalizing.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/BooleanFunction/Canalizing.lean)
- [`PaperLib/Combinatorics/BooleanFunction/CanalizingLayers.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/BooleanFunction/CanalizingLayers.lean)
