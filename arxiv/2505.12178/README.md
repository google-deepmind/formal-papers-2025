# Elementary Symmetric Polynomials Under the Fixed Point Measure

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ayush Khaitan, Ishan Mata, and Bhargav Narayanan, *Elementary symmetric polynomials under the fixed point measure* (`arXiv:2505.12178`).

## Formalization Notes

The notes below record discrepancies observed while formalizing `fixed_point_measures.tex` (`arXiv:2505.12178`, 2025-05-18).

### 1. Section 2: Pairing step for odd $n$ at $k = \lfloor n/2 \rfloor$ (lines 323–329)

- **Source location**: `fixed_point_measures.tex`, Section 2, lines 323–329 (in 1-based indexing $x_1 \le \dots \le x_n$).
- **Note**: After handling $k = n - 2$ via pairing $F_{n-2}(x_{n-1}) + F_{n-2}(x_1)$, the text states that for any $\lfloor n/2 \rfloor \le k \le n - 2$ with $x_k < x_{k+1} = \dots = x_n$, one may pair $F_k(x_j)$ with $F_k(x_{n-j})$ for each $k + 1 \le j \le n - 1$ to obtain
  \[
    S_k(\mathbf{x}) \ge \sum_{i \ne k, n} F_{n-2}(x_i) \ge \sum_{j = k+1}^{n-1} \bigl(F_k(x_j) + F_k(x_{n-j})\bigr) > 0.
  \]
  Two issues appear in this argument:
  1. When $n = 2\ell + 1$ is odd and $k = \ell = \lfloor n/2 \rfloor$, there are $\ell$ indices $j \in \{\ell + 1, \dots, 2\ell\}$ in the paired sum, while there are only $\ell - 1$ indices $i \in \{1, \dots, \ell - 1\}$ below $k$. In particular, at $j = \ell + 1$, the paired index $n - j = \ell = k$ is excluded from both $S_k(\mathbf{x})$ and $\sum_{i \ne k, n} F_k(x_i)$. Because $F_k(x_k) > 0$, the claimed inequality $\sum_{i \ne k, n} F_k(x_i) \ge \sum_{j = k+1}^{n-1} (F_k(x_j) + F_k(x_{n-j}))$ fails.
  2. In the displayed inequality on line 327, $F_{n-2}(x_i)$ is a minor subscript typo for $F_k(x_i)$.
- **Counterexample in Lean**: `Papers.arxiv_2505_12178.counterexample_pairing_odd_half` (`Papers/arxiv_2505_12178/MonotoneFlow.lean`) constructs $n = 5$ ($\ell = 2$), 1-based $k = 2$ (0-indexed `k = 1`), and $\mathbf{x} = (1/4, 1/4, 1, 1, 1) \in \mathrm{interior}(\mathfrak{C}_5)$, satisfying all standing assumptions ($0 < x_1 \le \dots \le x_5$, $x_2 < x_3 = x_4 = x_5 \ge 1$), where
  \[
    \sum_{i \ne 2, 5} F_2(x_i) = \frac{7}{2} < 5 = \sum_{j=3}^{4} \bigl(F_2(x_j) + F_2(x_{5-j})\bigr).
  \]
- **Formalization**: The target conclusion $S_k(\mathbf{x}) > 0$ remains true in all cases:
  - The pairing proof holds verbatim for $\lceil n/2 \rceil \le k \le n - 2$ (i.e., $\lfloor n/2 \rfloor \le k \le n - 2$ when $n$ is even, and $\lfloor n/2 \rfloor + 1 \le k \le n - 2$ when $n$ is odd), proved in `Papers.arxiv_2505_12178.flowFactor_pos_of_pairing`.
  - For the remaining odd-$n$ case $k = \ell = \lfloor n/2 \rfloor$, extending the odd-$n$ auxiliary function $g(y, t)$ (`Papers.arxiv_2505_12178.oddFlowFn`) from $1 \le t \le \ell - 1$ to $0 \le t \le \ell - 1$ (including $t = 0$, corresponding to $k = \ell$) yields $S_\ell(\mathbf{x}) \ge g(y, 0) > 0$ (`Papers.arxiv_2505_12178.oddFlowFn_le_flowFactor` and `Papers.arxiv_2505_12178.oddFlowFn_pos`). Thus Theorem 1.1 holds unconditionally without modification.

## Source & Attribution

- **Title**: *Elementary symmetric polynomials under the fixed point measure*
- **Author(s)**: Ayush Khaitan, Ishan Mata, Bhargav Narayanan
- **Copyright**: Copyright © 2025 Ayush Khaitan, Ishan Mata, Bhargav Narayanan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.12178 (`arXiv:2505.12178v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalizable definitions, reformulations, intermediate lemmas, and theorems in Sections 1–2 of `fixed_point_measures.tex` (`arXiv:2505.12178`, 2025-05-18) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only, with zero `sorry`s, zero external pillar axioms, and zero open-conjecture hypotheses.

Concretely, for any $n \ge 2$ and $\mathbf{a} = (a_0, \dots, a_{n-1}) \in \mathbb{R}_{\ge 0}^n$, the formalization proves:

\[
  \frac{1}{n!} \sum_{\pi \in S_n} \prod_{i \in \mathrm{fix}(\pi)} a_i \ge
  \frac{1}{\binom{n}{2}} \sum_{S \in \binom{[n]}{2}} \left(\prod_{i \in S} a_i\right)^{1/2},
\]

along with the equality characterization $a_i = 1$ for all $i$ when $n \ge 3$, the rencontre-number reformulation $\sum_{k=0}^n d(n, k) s_k(\mathbf{a}) \ge s_2(\sqrt{\mathbf{a}})$, the matrix permanent lower bound $\mathrm{per}(M(\mathbf{a})) / n! \ge s_2(\sqrt{\mathbf{a}})$, the equal-entries convexity case, and the full monotone-flow proof for $n \ge 4$ together with the ad hoc proofs for $n = 2$ and $n = 3$ (via degree-$3$ Schur's inequality).

Informal historical/survey remarks in Section 1 (Newton's and Maclaurin's inequalities, Muirhead semiring non-membership, and non-existence of polynomial sum-of-squares certificates) and open questions in Section 3 are background commentary rather than formal theorem claims in the paper.

## Module Organization

All modules reside under `namespace Papers.arxiv_2505_12178` and are re-exported by `Papers/arxiv_2505_12178.lean`:

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2505_12178/Defs.lean` | Section 1; Section 2 (`lem:compact`, derangement bounds) | `elemSymm`, `normElemSymm`, `fixedPointExpectation`, `sqrtPairExpectation`, `diffFn`, `diagOnesMatrix`, `compactDomain`, `fixedPointExpectation_eq_sum_rencontre_normElemSymm`, `fixedPointExpectation_eq_permanent_div_factorial`, `fixedPointExpectation_const_ge`, `factorial_div_three_le_numDerangements`, `isCompact_compactDomain` |
| `Papers/arxiv_2505_12178/SmallN.lean` | Section 1 ($n=2,3$ formulas); Section 2 (lines 416–443) | `diffFn_two_nonneg`, `diffFn_two_eq_zero_iff`, `exists_diffFn_two_eq_zero_ne_ones`, `schur_deg_three`, `diffFn_three_nonneg`, `diffFn_three_eq_zero_iff` |
| `Papers/arxiv_2505_12178/CalculusAndBounds.lean` | Section 2 (`lem:compact`, boundary exclusion, `all>1`, `all<1`) | `hasFDerivAt_diffFn`, `fderiv_diffFn_apply_stdBasis`, `fderiv_diffFn_ones`, `fderiv_diffFn_ne_zero_of_one_lt`, `fderiv_diffFn_ne_zero_of_mem_Ioo`, `five_sixth_le_diffFn_of_six_mul_le`, `not_isMinOn_compactDomain_of_mem_frontier`, `exists_interior_critical_isMinOn` |
| `Papers/arxiv_2505_12178/MonotoneFlow.lean` | Section 2 (`1equal`, pairing, even/odd flow lemmas, $n \ge 4$ completion) | `diffOp`, `flowFactor`, `diffOp_diffFn_eq`, `flowTerm`, `flowFactor_last_pos`, `flowFactor_pos_of_pairing`, `counterexample_pairing_odd_half`, `evenFlowFn_pos`, `oddFlowFn_pos`, `eq_ones_of_fderiv_diffFn_eq_zero`, `diffFn_nonneg_of_four_le`, `diffFn_eq_zero_iff_of_four_le` |
| `Papers/arxiv_2505_12178/MainTheorem.lean` | Section 1; Section 2 conclusion | `diffFn_nonneg`, `diffFn_eq_zero_iff`, `fixedPointExpectation_ge_sqrtPairExpectation`, `fixedPointExpectation_eq_sqrtPairExpectation_iff`, `main_inequality_uniform_measure`, `main_inequality_uniform_measure_eq_iff`, `rencontre_normElemSymm_ge`, `sqrtPairExpectation_le_permanent_div_factorial`, `witness_n2_eq_ne_one`, `witness_n3_strict`, `witness_n4_strict` |
