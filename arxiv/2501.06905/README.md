# Counting Records in a Random, Non-Uniform, Permutation (`arXiv:2501.06905v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Boris Pittel's paper
*Counting records in a random, non-uniform, permutation*, proven under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

All line numbers and theorem/equation numbers below refer strictly to the compiled text of
`main.tex` (`arXiv:2501.06905v1`, through `\end{document}` on line
452). Notice that in the Lean formalization, `Fin n` positions and values are $0$-based
(`0, ..., n - 1`), whereas the paper uses $1$-based indexing (`1, ..., n`).

1. **Endpoint equality characterization in Theorem 2.2 (`main.tex` lines 312–317,
   391–392)**
   - *Discrepancy*: Theorem 2.2 states that for every $p \in [0, 1]$,
     $\max_{\bar X} \mathbb{E}[\lambda_m(X)] \le \sum_{j \in [n]} \frac{1 - (1 - p)^j}{j}$,
     with equality if and only if $\bar X = (1, 2, \dots, n)$. At both endpoints $p = 0$ and
     $p = 1$, equality holds for every permutation $\bar X$ (including $\bar X \ne \mathrm{id}$
     whenever $n \ge 2$): when $p = 0$ no elements are marked ($\mathbb{E}[\lambda_m(X)] = 0$),
     and when $p = 1$ all elements are marked and uniformly permuted
     ($\mathbb{E}[\lambda_m(X)] = H_n$).
   - *Counterexample*: `Papers.arxiv_2501_06905.expectedMarkedRecords_zero`,
     `Papers.arxiv_2501_06905.expectedMarkedRecords_one`, and
     `Papers.arxiv_2501_06905.erratum1_thm2_endpoint_counterexample`
     (`Papers/arxiv_2501_06905/Errata.lean`),
     which exhibits the $n = 2$ transposition $\bar X = (2, 1)$ (`Equiv.swap 0 1 ≠ 1`) attaining
     equality at both $p = 0$ and $p = 1$.
   - *Amended statement*: `Papers.arxiv_2501_06905.expectedMarkedRecords_eq_sum_iff`
     (`Papers/arxiv_2501_06905/MarkedUpper.lean`) proves the iff characterization
     $\mathbb{E}[\lambda_m(X(\bar X))] = \sum_{j=1}^n (1 - (1 - p)^j)/j \iff \bar X = \mathrm{id}$
     under the interior hypothesis $0 < p < 1$, while `expectedMarkedRecords_zero` and
     `expectedMarkedRecords_one` establish universal equality at $p \in \{0, 1\}$.

2. **Exact probability and intermediate upper bound for unmarked records (equations (2.2),
   (2.4), and (2.5), `main.tex` lines 120–208)**
   - *Discrepancy*: In the counting derivation for $A_k$, line 120 writes $k_1 + k_2 = k - 1$ for
     the number of marked elements landing strictly to the left of position $k$, effectively
     replacing the random count $r = m_{1,1} + n_{1,2}$ of marked positions left of $k$ by the
     deterministic count $k - 1$ of all positions left of $k$. (The $n_{1,1} - m_{1,1}$ unmarked
     elements in $N_{1,1}$ stay to the left of position $k$ and do not participate in the random
     permutation of marked slots.) Consequently, equations (2.2) (lines 139–142), (2.4)
     (lines 180–191), and the resulting bound (2.5) (lines 203–207) can underestimate
     the true probability $\mathbb{P}(A_k)$.
   - *Counterexample*: `Papers.arxiv_2501_06905.erratum2_new1_086_069_counterexample`
     (`Papers/arxiv_2501_06905/Errata.lean`), with $n = 4$, $\bar X = (1, 2, 3, 4)$ (`1`),
     $0$-based position $k = 1$ ($1$-based position $2$), and $p = 1/2$:
     - True probability (`probReal_unmarkedRecordEvent_fin4_id_one_half`): $19 / 48$.
     - Equations (2.2) and (2.4) (`pittelNew1RHS_fin4_id_one_half`,
       `pittel086RHS_fin4_id_one_half`): $7 / 48 \ne 19 / 48$.
     - Equation (2.5) (`pittel069Bound_fin4_id_one_half`): $11 / 48 < 19 / 48$.
   - *Amended statement*: `Papers.arxiv_2501_06905.probReal_unmarkedRecordEvent_eq`
     (`Papers/arxiv_2501_06905/ErrataIdentities.lean`) gives the exact fiber-sum formula for
     $\mathbb{P}(A_k)$ tracking $m_{1,1}$ explicitly; Theorem 2.1 itself
     (`Papers.arxiv_2501_06905.expectedUnmarkedRecords_le` in `UnmarkedUpper.lean`) is proved
     directly via uniform permutation avoidance and multiplicative Chernoff bounds.

3. **Exact probability for a marked value at a given position (equation (2.8), `main.tex`
   lines 337–381)**
   - *Discrepancy*: The derivation of equation (2.8) makes the same substitution of $k - 1$ for
     the number of marked positions strictly to the left of $k$ (and treats the intermediate upper
     bound obtained after dropping the $\bar x_k \ne \ell$ marking constraint on lines 343–345 as
     an equality on lines 367 and 373). As a result, equation (2.8) (lines 367–370) and the
     single-$k$ integral bound on lines 377–380 can fall below the true probability
     $\mathbb{P}(B_{\ell, k})$.
   - *Counterexample*: `Papers.arxiv_2501_06905.erratum3_new2_counterexample`
     (`Papers/arxiv_2501_06905/Errata.lean`), with $n = 2$, $\bar X = (1, 2)$ (`1`), $0$-based
     $\ell = 1, k = 1$ ($1$-based $\ell = 2, k = 2$), and $p = 1/2$:
     - True probability (`probReal_markedValueRecordAtEvent_fin2_id_one_half`): $3 / 8$.
     - Equation (2.8) (`pittelNew2RHS_fin2_id_one_half`): $1 / 8 < 3 / 8$.
   - *Amended statement*: `Papers.arxiv_2501_06905.probReal_markedValueRecordAtEvent_eq`
     (`Papers/arxiv_2501_06905/ErrataIdentities.lean`) proves the exact formula for
     $\mathbb{P}(B_{\ell, k})$. The summed bound for $\mathbb{P}(B_\ell)$ on lines 388–390 remains
     valid and is proved directly in `MarkedUpper.lean` via `firstAmongLargerEvent`.

4. **Sign typo and quadratic Taylor bound for $H(\eta)$ (`main.tex` lines 244–267)**
   - *Discrepancy*: Line 244 prints $H(\eta) = (k - 1)\log \eta - (n - k)\log(1 - \eta)$ with a
     minus sign instead of $(k - 1)\log \eta + (n - k)\log(1 - \eta)$ (the expression matching
     $e^{H(\eta)} = \eta^{k-1}(1 - \eta)^{n-k}$ and the derivatives $H''$, $H'''$ on lines
     246–247). Furthermore, on line 256 for $\eta > \bar\eta = \frac{k - 1}{n - 1}$, the
     third-derivative remainder $\frac{1}{6}H'''(\tilde\eta)(\eta - \bar\eta)^3$ is bounded using
     $\tilde\eta^{-2}$ in place of $\tilde\eta^{-3}$, dropping a factor of $\tilde\eta^{-1}$ and
     causing the quadratic bound on line 259,
     $H(\eta) \le H(\bar\eta) - \frac{(n - 1)^3}{6(k - 1)(n - k)}(\eta - \bar\eta)^2$,
     to fail even under $p^{-1/2}\sqrt{n} \le k \le k_2$.
   - *Counterexample*: `Papers.arxiv_2501_06905.erratum4_H_sign_typo` and
     `Papers.arxiv_2501_06905.erratum4_H_taylor_counterexample` (`Papers/arxiv_2501_06905/Errata.lean`),
     witnessing the sign discrepancy at $(n, k, \eta) = (64, 2, 1/2)$ and the failure of the line
     259 bound at $n = 512$, $1$-based $k = 27$, $\bar\eta = 26 / 511$, $\eta = 1/2$, and
     $p = 3/4$ (where $p^{-1/2}\sqrt{n} \le k \le (1 - \varepsilon)(n - 1)p$ holds).
   - *Amended statement*: `Papers.arxiv_2501_06905.beta_integral_unit` and
     `Papers.arxiv_2501_06905.beta_integral_le_inv_mul_choose` (`Papers/arxiv_2501_06905/Errata.lean`)
     prove the target Beta integral bound $\int_0^p \eta^{k-1}(1 - \eta)^{n-k}\,d\eta \le
     \bigl(n\binom{n-1}{k-1}\bigr)^{-1}$ directly by monotonicity on $[0, 1]$ and integration by
     parts for all $1 \le k \le n$ and $p \in [0, 1]$, bypassing the Taylor estimate.

## Source & Attribution

- **Title**: Counting records in a random, non-uniform, permutation
- **Author**: Boris Pittel (Department of Mathematics, Ohio State University)
- **Copyright**: Copyright © 2025 Boris Pittel (retained under CC BY 4.0)
- **Source**: [arXiv:2501.06905v1](https://arxiv.org/abs/2501.06905) (`arXiv:2501.06905`,
  version `v1`, 2025-01-12; staged TeX source `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is
  without warranties of any kind (see Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2501_06905.lean`
  and `Papers/arxiv_2501_06905/**`), together with `README.md`, is an
  AI-generated formalization adapted from the source preprint. Mathematical definitions,
  statements, and proofs were translated into Lean 4, and four discrepancies observed during
  formalization are documented with repaired statements and counterexamples in
  `## Formalization Notes`. No endorsement by or affiliation with the original author or
  copyright holder is implied.

## Mathematical Scope & Verification Status

- **Axioms**: Strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Compiled TeX scope**: Covers all formalizable definitions, theorems, corollaries, and
  asymptotic estimates in the compiled document of `main.tex`
  (`arXiv:2501.06905v1`, Abstract and Sections 1–2, lines 68–452 strictly before `\end{document}`).
  Uncompiled draft notes placed after `\end{document}` and `%`-commented lines are excluded.
- **Formalization highlights**:
  - **Theorem 2.1** (`UnmarkedUpper.lean`) is proved with an explicit uniform constant
    ($\mathbb{E}[\lambda_u(X)] \le 53(1 - p)\sqrt{n/p}$ for all $n \ge 1$ and $p \in (0, 1]$)
    via a uniform permutation avoiding bound and multiplicative Chernoff concentration, avoiding
    the intermediate proof discrepancies in equations (2.2)–(2.5) and the $H(\eta)$
    Taylor bound.
  - **Theorem 2.2** (`MarkedUpper.lean`) is proved via the relaxed event `firstAmongLargerEvent`,
    establishing $\max_{\bar X}\mathbb{E}[\lambda_m(X)] = \sum_{j=1}^n (1 - (1-p)^j)/j$ for all
    $p \in [0, 1]$ and the sharp equality characterization $\bar X = \mathrm{id}$ for $0 < p < 1$
    (noting the endpoint equality for all $\bar X$ when $p \in \{0, 1\}$ in `## Formalization Notes`).
  - **Corollary 2.3 and Exact Order** (`MarkedUpper.lean`, `LowerAndExactOrder.lean`) prove
    $\sum_{j=1}^n (1 - (1-p)^j)/j \le \log(npe^2)$ for $np \ge 1$, the $O((1-p)\sqrt{n/p})$
    upper bound, the $\Omega((1-p)\sqrt{n/p})$ lower bound and divergence on the
    Banderier–Beier–Mehlhorn permutation, the combined $\Theta((1-p)\sqrt{n/p})$ exact-order
    theorem, and concrete intended-domain instantiations ($p_n = 1/2$ and
    $p_n = \min(1, n^{-1/3})$).

## Section-to-Module Mapping

| Source Location (`arXiv:2501.06905v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 setup & events (lines 89, 100–118, 320–336) | `Papers/arxiv_2501_06905/Model.lean` | `MarkedPerm`, `markedPermMeasure`, `markedPermApply`, `IsLTRMax`, `recordCount`, `unmarkedRecordCount`, `markedRecordCount`, `expectedRecords`, `maxExpectedRecords`, `quadN₁₁`–`quadN₂₂`, `card_quadN₁₁_add_card_quadN₂₁` |
| Theorem 2.1 (lines 90–93) | `Papers/arxiv_2501_06905/UnmarkedUpper.lean` | `card_perm_avoiding_div_factorial_le_exp`, `expectedUnmarkedRecords_le`, `maxExpectedUnmarkedRecords_le`, `maxExpectedUnmarkedRecords_isBigO_of_eventually_ge`, `theorem1_maxExpectedUnmarkedRecords_isBigO` |
| Theorem 2.2 & Corollary 2.3 (lines 312–317, 388–411) | `Papers/arxiv_2501_06905/MarkedUpper.lean` | `uniformMeasure_real_inv_min`, `firstAmongLargerEvent`, `probReal_firstAmongLargerEvent`, `expectedMarkedRecords_le_sum`, `maxExpectedMarkedRecords_eq_sum`, `expectedMarkedRecords_eq_sum_iff`, `sum_one_sub_pow_div_le_log`, `corollary1_maxExpectedRecords_isBigO` |
| Abstract & BMB lower / exact order (lines 73, 80–83, 413–421) | `Papers/arxiv_2501_06905/LowerAndExactOrder.lean` | `bmbShift`, `bmbPerm`, `expectedUnmarkedRecords_bmbPerm_ge`, `expectedRecords_bmbPerm_ge`, `maxExpectedRecords_ge`, `isBigO_bmbPerm_of_isLittleO`, `isBigO_maxExpectedRecords_of_isLittleO`, `maxExpectedRecords_isTheta_of_tendsto`, `exactOrder_maxExpectedRecords_isTheta`, `halfProbSeq_isTheta`, `invCbrtProbSeq_isTheta` |
| Repaired exact probabilities (equations (2.2) and (2.8)) | `Papers/arxiv_2501_06905/ErrataIdentities.lean` | `mem_quadN₁₁_iff`–`mem_quadN₂₂_iff`, `probReal_unmarkedRecordEvent_eq`, `probReal_markedValueRecordAtEvent_eq` |
| Discrepancy witnesses & Beta repair (lines 120–267, 312–381) | `Papers/arxiv_2501_06905/Errata.lean` | `expectedMarkedRecords_zero`, `expectedMarkedRecords_one`, `erratum1_thm2_endpoint_counterexample`, `erratum2_new1_086_069_counterexample`, `erratum3_new2_counterexample`, `erratum4_H_sign_typo`, `erratum4_H_taylor_counterexample`, `beta_integral_unit`, `beta_integral_le_inv_mul_choose` |
| Top-level umbrella | `Papers/arxiv_2501_06905.lean` | Re-exports all six submodules above |
