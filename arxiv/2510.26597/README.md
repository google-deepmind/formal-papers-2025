# Bijections Between Smirnov Words and Hamiltonian Cycles in Complete Multipartite Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of El-Mehdi Mehiri, *Bijections Between Smirnov Words and Hamiltonian Cycles in
Complete Multipartite Graphs* (`arXiv:2510.26597v2`).

## Formalization Notes

Source: El-Mehdi Mehiri, *Bijections Between Smirnov Words and Hamiltonian Cycles in Complete
Multipartite Graphs*, `arXiv:2510.26597v2` (`main.tex`).

The notes below record four statement discrepancies in `arXiv:2510.26597v2` together with their
compiling Lean 4 counterexamples and sharp amended formulations inside
`namespace Papers.arxiv_2510_26597`.

---

### 1. Post-first vs. total multiplicity convention and `a_i = 0` range in Theorem 1

- **Compiled location**: Section 3, Definition 3 (`main.tex`, lines 216–223) vs. Theorem 1
  (`\label{th:closed}`, Eq. `\label{eq:closedFm}`, lines 357–372).
- **Note**:
  1. Definition 3 defines `F_m(a_1, \dots, a_m; s \to r)` so that `a_i` counts the occurrences of
     color `i` *after* the first letter (giving total word length `1 + \sum_{i=1}^m a_i`), which is
     used in Lemma 1. Theorem 1 instead writes total word
     length `m n = \sum_{i=1}^m a_i` and adjusted counts
     `a_i' := a_i - \mathbf{1}_{\{i=s\}} - \mathbf{1}_{\{i=r\}}`, matching the *total-count*
     convention `F(n_1, \dots, n_m; s \to r)` used later in Section 6.1
     (`\label{eq:IE-nonuniform}`, lines 665–688).
  2. Under that total-count convention, Theorem 1 assumes only `a_1, \dots, a_m \ge 0` (rather than
     `a_i \ge 1` as in Section 6.1). When some non-endpoint color `i \notin \{s, r\}` has `a_i = 0`,
     its upper summation limit in Eq. `\label{eq:closedFm}` is `a_i - 1 = -1`, so under the standard
     empty-sum convention `\sum_{k_i=0}^{-1} (\cdots) = 0` the literal multi-sum vanishes even when
     valid endpoint-constrained Smirnov words exist.
- **Lean counterexample & adjusted formulations** (`Papers/arxiv_2510_26597/AdmissibleWords.lean`,
  `Papers/arxiv_2510_26597/ColorWordEnumeration.lean`):
  - Both multiplicity conventions are formalized alongside their exact bijection:
    `Papers.arxiv_2510_26597.fAfter` (post-first counts) and
    `Papers.arxiv_2510_26597.fTotal` (total counts), bridged by
    `Papers.arxiv_2510_26597.fAfter_eq_fTotal` and `Papers.arxiv_2510_26597.fTotal_eq_fAfter`.
  - `Papers.arxiv_2510_26597.th_closed_zero_count_counterexample` exhibits `m = 3`, `n = 2`,
    `a = ![3, 3, 0]`, `s = 0`, `r = 1`, verifying `2 ≤ 3`, `\sum_i a_i = 3 \cdot 2 = 6`, and
    `a_i' \ge 0` for all `i`, while `fTotal a 0 1 = 1` (the alternating word `010101`) whereas the
    literal `0 \le k_i \le a_i - 1` multi-sum has empty index set at `i = 2` and evaluates to `0`.
  - `Papers.arxiv_2510_26597.fTotal_eq_closed_sum` and
    `Papers.arxiv_2510_26597.fTotal_eq_closed_sum_mul` prove the exact inclusion-exclusion formula
    for `a_i \ge 1` (`m \ge 2`), and `Papers.arxiv_2510_26597.fTotal_eq_closed_sum_active` extends
    it to all `a_i \ge 0` (`s \ne r` or at least two active colors) by clamping empty upper ranges
    to `max 1 (a i)`.

---

### 2. Boundary condition `N \ge 3` for cycle division in Corollary 1, Theorem 3, and Corollary 3

- **Compiled location**: Section 4, Corollary 1 (`\label{cor:Hm}`, Eq. `\label{eq:Hm}`, lines
  469–493); Section 6.1, Theorem 3 (`\label{th:K-nonuniform}`, Eq. `\label{eq:H-nonuniform}`, lines
  697–722); Section 6.2, Corollary 3 (`\label{cor:directed}`, lines 745–765).
- **Note**: Dividing the count of distinct-part Hamiltonian directed paths by `2 N`
  (undirected cycles) or `N` (directed cycles), where `N = \sum_{i=1}^m n_i` (or `N = m n`), relies
  on every closed pair of endpoints forming a simple cycle of length `N \ge 3`. In the sole two-vertex
  multipartite case `K_{1,1}` (`m = 2`, `n_1 = n_2 = 1`, `N = 2`), `S_2(1) = S(1,1) = 2` and
  `W_2(1) = 2`, yet `K_{1,1} \cong K_2` is a single edge and has `0` undirected or directed
  Hamiltonian cycles (as reflected in Table 2 of `main.tex`, line 529, which records `H_2(1) = 0`),
  whereas `\frac{(1!)^2}{2 \cdot 2 \cdot 1} S_2(1) = \frac{1}{2}` and
  `\frac{1! \, 1!}{2} S(1,1) = 1`.
- **Lean counterexamples & adjusted formulations** (`Papers/arxiv_2510_26597/HamiltonianBijection.lean`):
  - `Papers.arxiv_2510_26597.cor_Hm_two_one_counterexample` proves `H 2 1 = 0` and
    `(H 2 1 : ℚ) ≠ ((1 : ℕ).factorial : ℚ) ^ 2 / (2 * 2 * 1) * (S 2 1 : ℚ)`.
  - `Papers.arxiv_2510_26597.cor_directed_two_one_counterexample` proves `HDir 2 1 = 0` and
    `(HDir 2 1 : ℚ) ≠ ((1 : ℕ).factorial * (1 : ℕ).factorial : ℚ) / 2 * (SNonuniform ![1, 1] : ℚ)`.
  - `Papers.arxiv_2510_26597.H_eq_W_div`,
    `Papers.arxiv_2510_26597.H_eq_S_mul_factorial_pow_div`,
    `Papers.arxiv_2510_26597.HNonuniform_eq_div`, and
    `Papers.arxiv_2510_26597.HDirNonuniform_eq_div` prove the exact identities for all
    `3 ≤ N` (as well as the degenerate `m ≤ 1` range where both sides vanish), while
    `Papers.arxiv_2510_26597.HDirNonuniform_eq_two_mul_HNonuniform` (`H^\rightarrow = 2 H`) holds
    unconditionally for all `m` and `n_i`.

---

### 3. Digit-block transposition at `(m, n) = (5, 5)` in Table 2

- **Compiled location**: Section 4, Table 2 (`\label{tab:first_values_H}`, `main.tex`, line 532).
- **Note**: For `m = 5` and `n = 5`, Table 1 (`main.tex`, line 513) gives the exact
  color-word count `S_5(5) = 6633577962720`. Substituting into Corollary 1 gives
  `H_5(5) = \frac{(120)^5}{50} \cdot 6633577962720 = 3301292943239086080000`, whereas Table 2 prints
  `2390860800330129294300` (a typographical transposition of the two blocks `3301292943` and
  `2390860800`, dropping the trailing `00`). All other 29 entries of Table 2 and all 35 entries of
  Table 1 match their exact values.
- **Lean verification** (`Papers/arxiv_2510_26597/Asymptotics.lean`):
  - `Papers.arxiv_2510_26597.table_two_five_five_counterexample` proves
    `H 5 5 = 3301292943239086080000 ∧ H 5 5 ≠ 2390860800330129294300`.
  - `Papers.arxiv_2510_26597.table_two_values` verifies all 30 exact entries for `1 ≤ m ≤ 5` and
    `1 ≤ n ≤ 6`.

---

### 4. Multinomial-conditioning prefactor in Proposition 2

- **Compiled location**: Section 5, Proposition 2 (`\label{prop:asymptotic-estimate}`, Eqs.
  `\label{eq:AsymptoticSm}` and `\label{eq:AsymptoticHm}`, `main.tex`, lines 553–587).
- **Note**: Proposition 2 writes (`q_m = 1 - 1/m`, fixed `m \ge 3`, `n \to \infty`)
  `S_m(n) \approx m(m-1) \frac{(mn)!}{(n!)^m} q_m^{mn-1}` and
  `H_m(n) \approx \frac{(m-1)(mn)!}{2n} q_m^{mn-1}` via a heuristic treating consecutive adjacency
  indicators and endpoint colors as asymptotically independent under fixed balanced letter counts.
  Conditioning on exact balanced multiplicities `(n, \dots, n)` and distinct endpoints introduces a
  nontrivial Gaussian saddle-point prefactor
  \[
    c_m \;=\; \frac{1}{m^2}\left(\frac{m}{m-2}\right)^{(m-1)/2} \in (0, 1)
  \]
  (for instance `c_3 = \frac{1}{3}`, `c_4 = \frac{\sqrt{2}}{8}`, `c_5 = \frac{1}{9}`). Thus the
  unscaled expressions in Eqs. `\label{eq:AsymptoticSm}`–`\label{eq:AsymptoticHm}` capture the exact
  order of growth `\Theta(\cdot)` as `n \to \infty`, so Corollary 2 (`\label{cor:log-asymptotic}`,
  where `\log c_m` is absorbed into `O(1)`) and the successive-ratio formulas for `R_m(n)` (where
  `c_m` cancels between `n + 1` and `n`) hold as stated, whereas sharp `1 + o(1)` asymptotic
  equivalence requires multiplying by `c_m`.
- **Lean counterexamples & adjusted formulations** (`Papers/arxiv_2510_26597/SaddlePoint.lean`,
  `Papers/arxiv_2510_26597/Asymptotics.lean`):
  - `Papers.arxiv_2510_26597.tendsto_S_div_prop2HeuristicS` and
    `Papers.arxiv_2510_26597.tendsto_H_div_prop2HeuristicH` prove from the Laguerre-Laplace
    saddle-point limit that for every `m \ge 3`, the ratios of `S_m(n)` and `H_m(n)` to the unscaled
    Proposition 2 expressions converge to `smirnovAsymptoticConst m = c_m`.
  - `Papers.arxiv_2510_26597.smirnovAsymptoticConst_pos` and
    `Papers.arxiv_2510_26597.smirnovAsymptoticConst_lt_one` prove `0 < c_m < 1` for all `m \ge 3`,
    and `Papers.arxiv_2510_26597.not_S_isEquivalent_prop2HeuristicS` /
    `Papers.arxiv_2510_26597.not_H_isEquivalent_prop2HeuristicH` disprove unscaled `~[Filter.atTop]`
    equivalence.
  - `Papers.arxiv_2510_26597.S_isEquivalent_asymptotic` and
    `Papers.arxiv_2510_26597.H_isEquivalent_asymptotic` prove the sharp `1 + o(1)` asymptotic
    equivalences with prefactor `c_m`, while `Papers.arxiv_2510_26597.S_isTheta_prop2HeuristicS`
    and `Papers.arxiv_2510_26597.H_isTheta_prop2HeuristicH` establish exact `=Θ[Filter.atTop]`
    order-of-magnitude equivalence for the unscaled formulas.

## Source & Attribution

- **Title**: *Bijections Between Smirnov Words and Hamiltonian Cycles in Complete Multipartite Graphs*
- **Author(s)**: El-Mehdi Mehiri
- **Copyright**: Copyright © 2026 El-Mehdi Mehiri (`© E.-M.Mehiri 2026`, retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.26597 (`arXiv:2510.26597v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, remarks, and numerical
tables of `arXiv:2510.26597v2` are formalized inside `namespace Papers.arxiv_2510_26597` and
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero external megatheorems or conditional hypotheses. Four minor statement and table
discrepancies in `arXiv:2510.26597v2` (the `a_i = 0` summation limit in Theorem 1, the `N \ge 3`
cycle-length threshold in Corollary 1 / Theorem 3 / Corollary 3, a transposed digit block at
`(5, 5)` in Table 2, and the constant prefactor `c_m = \frac{1}{m^2}(\frac{m}{m-2})^{(m-1)/2}` in
Proposition 2) are documented with compiling counterexamples and adjusted formulations in
`## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2510_26597.lean` | Top-level umbrella re-exporting all modules of the formalization. |
| `Papers/arxiv_2510_26597/AdmissibleWords.lean` | Section 2, Definition 3, and Section 6.1 word and color-word carriers (`IsSmirnov`, `HasDistinctEndpoints`, `AdmissibleWord`, `AdmissibleWordNonuniform`, `CircularSmirnovWord`, `AfterColorWord`, `EndpointColorWord`) and Proposition 1 (`W_eq_S_mul_factorial_pow`, `WNonuniform_eq_SNonuniform_mul_prod_factorial`). |
| `Papers/arxiv_2510_26597/GeneratingSeries.lean` | Rational and integer-scaled Laguerre/Smirnov block polynomials (`lagP`, `lagQ`, `lagR`, `lagFactor`, `intLagP`, `intLagQ`), the Laplace polynomial functional (`laplaceFunctional`), computable list evaluation (`listLaplaceEval`), real Laplace integral bridge, and 1D Fourier integral representations with Möbius circle bounds. |
| `Papers/arxiv_2510_26597/ColorWordEnumeration.lean` | Section 3 and Table 1: Lemma 1 recurrence (`fAfter_zero`, `fAfter_step`, `fAfterInt_zero`, `fAfterInt_step`), Lemma 2 endpoint symmetry (`fBal_eq_of_ne`, `S_eq_mul_fBal`), Laguerre-Laplace polynomial identification (`fTotal_eq_laplaceFunctional`, `S_eq_laplaceFunctional`), Theorem 1 and Section 6.1 closed inclusion-exclusion sums (`fTotal_eq_closed_sum`, `fTotal_eq_closed_sum_mul`, `fTotal_eq_closed_sum_active`, `th_closed_zero_count_counterexample`), and all 35 exact values of Table 1 (`table_one_values`). |
| `Papers/arxiv_2510_26597/HamiltonianBijection.lean` | Sections 4 and 6: Hamiltonian path and directed/undirected Hamiltonian cycle carriers on Mathlib's `SimpleGraph.completeMultipartiteGraph` and `SimpleGraph.completeEquipartiteGraph` (with bridges to `SimpleGraph.Walk.IsHamiltonian` and `SimpleGraph.Walk.IsHamiltonianCycle`), Theorem 2 (`admissibleWordEquivHamiltonianPath`, `admissibleWordNonuniformEquivHamiltonianPath`), Corollary 1 (`H_eq_W_div`, `H_eq_S_mul_factorial_pow_div`), Theorem 3 (`HNonuniform_eq_div`), Remark 1 (`H_tripartite_eq` for `K_{p,q,r}` answering Knuth's Monthly Problem 12561), Corollary 3 (`HDirNonuniform_eq_div`, `HDirNonuniform_eq_two_mul_HNonuniform`), and `K_{1,1}` boundary counterexamples. |
| `Papers/arxiv_2510_26597/SaddlePointBounds.lean` | Analytic contour estimates for the Laguerre-Laplace integral: Jordan quadratic circle decay (`re_mobiusCircle_le_sub_sq`), `1 / \sqrt{t}` Gaussian circle bounds, continuous-saddle dominating envelope (`abs_normalizedIntegrand_le_exp`), and exponential outer-tail decay (`tendsto_outer_tail_zero`). |
| `Papers/arxiv_2510_26597/SaddlePoint.lean` | Rescaled 1D Fourier Gaussian limits (`tendsto_normLagP`, `tendsto_normLagQ`) via `fourierIntegral_gaussian` and dominated convergence, central-window integration, and the exact saddle-point limit (`tendsto_asymptoticScale_mul_laplaceIntegral`, `tendsto_asymptoticScale_mul_laplaceFunctional`) for fixed `m \ge 3`. |
| `Papers/arxiv_2510_26597/Asymptotics.lean` | Table 2 (`table_two_values`, `table_two_five_five_counterexample`), constructive positivity (`S_pos`, `H_pos` for all `m \ge 3, n \ge 1`), Proposition 2 sharp asymptotic equivalences and `\Theta`-bounds (`S_isEquivalent_asymptotic`, `H_isEquivalent_asymptotic`, `S_isTheta_prop2HeuristicS`, `H_isTheta_prop2HeuristicH`, `not_S_isEquivalent_prop2HeuristicS`, `not_H_isEquivalent_prop2HeuristicH`), Corollary 2 logarithmic expansions (`log_H_sub_stirlingBase_isBigO_one`, `log_H_sub_mainTerm_isBigO_log`, `log_H_sub_mul_log_isTheta`), and successive-ratio equivalences (`successiveRatio_isEquivalent_factorial`, `successiveRatio_isEquivalent_prod`). |
