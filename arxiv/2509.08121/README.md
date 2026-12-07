# An Algorithmic Upper Bound for Permanents via a Permanental Schur Inequality (`arXiv:2509.08121v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *An Algorithmic Upper Bound for Permanents via a Permanental Schur Inequality* by Aditi Laddha and Madhusudhan Reddy Pittu (`arXiv:2509.08121v1`). All declarations reside in `namespace Papers.arxiv_2509_08121` and are exported via `Papers/arxiv-2509.08121.lean`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Aditi Laddha and Madhusudhan Reddy Pittu, *"An Algorithmic Upper Bound for Permanents via a Permanental Schur Inequality"* (`arXiv:2509.08121v1`, `main.tex`), together with concrete Lean 4 counterexamples on intended-domain matrices and the corresponding amended statements proved under standard Lean axioms.

---

### 1. Strict vs. Inclusive Upper Summation Limit in Expanded Recurrences and Recursive Bounds

- **Compiled source locations (`arXiv:2509.08121v1`)**:
  - Theorem 1.6 (`main.tex:98–107`, line 101; restated at `main.tex:734`)
  - Expanded Permanent Process recurrences (Section 4.2, `main.tex:659, 666, 677`)
  - Theorem 4.3 and its recursive inequality (`main.tex:680–688`, line 685)
  - Corollary 4.4 (`main.tex:706–712`)
  - Section 4.3 `A`-to-`B` recurrence (`main.tex:724–726`, line 725)
- **Note**:
  In Algorithm 1 (`main.tex:66–69`), iteration $s$ updates entry $(i, j)$ only when $i, j \ge s + 1$, i.e., $s \le \min(i, j) - 1$ (matching the prose observation *"since $s < \min(i, j)$"* at `main.tex:668` and the Appendix equation at `main.tex:1075`, which sums up to $j - 1$). In the displayed formulas listed above, however, the upper summation limit is written inclusively as $\sum_{s=1}^{\min(t, j)}$ or $\sum_{s=1}^{\min(i, j)}$, including the $s = \min(i, j)$ term.
- **Concrete counterexamples (`Papers/arxiv-2509.08121/RecursiveBounds.lean`)**:
  1. `Papers.arxiv_2509_08121.permProcess_expanded_literal_counterexample`: On the strictly positive $2 \times 2$ all-ones matrix $J_2 = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$, the Permanent Process produces $(J_2^{(2)})_{2,2} = 2$, whereas the inclusive sum at $(2, 2)$ over $1 \le s \le \min(2, 2)$ evaluates to $1 + \frac{1 \cdot 1}{1} + \frac{2 \cdot 2}{2} = 4 \neq 2$.
  2. `Papers.arxiv_2509_08121.recursion_literal_unsatisfiable`: For every $n \ge 1$ and any real matrices $A, B \in \mathbb{R}^{n \times n}$ with $a_{1,1} > 0$, the inclusive $(1, 1)$ condition $a_{1,1} + \frac{b_{1,1}^2}{a_{1,1}} \le b_{1,1}$ in Theorem 4.3 (`main.tex:685`) and Section 4.3 (`main.tex:725`) rearranges to $(b_{1,1} - \tfrac{1}{2} a_{1,1})^2 + \tfrac{3}{4} a_{1,1}^2 \le 0$, which has no real solution $b_{1,1}$.
  3. `Papers.arxiv_2509_08121.application_literal_counterexample`: On the $2 \times 2$ identity matrix $I_2$ (non-negative with positive diagonal), the inclusive $(1, 1)$ hypothesis of Theorem 1.6 (`main.tex:101`) reduces to $\frac{(1 + \varepsilon)^2}{\varepsilon} \le 1$, which fails for every $\varepsilon > 0$.
- **Amended statements**:
  Replacing the inclusive upper limit by the strict upper limit $s < \min(i, j)$ (`Finset.Iio (min i j)` on `Fin n`, and $s < \min(t, \min(i, j))$ after $t$ steps) yields `permProcessIter_eq_add_sum`, `permProcessIter_min_eq_add_sum`, `permProcess_apply_eq_add_sum`, `permProcess_le_of_recursion`, `permProcess_le_of_recursion_eq`, `permanent_le_prod_diag_of_recursion`, `permanent_le_prod_diag_of_recursion_eq`, `solveRecursiveMatrix_apply`, and `permanent_le_one_add_eps_pow_prod_diag` (with joint intended-domain witness `expMatrix_two_three_application_witness`).

---

### 2. Final Power-of-Two Coefficient and Equality Sign in the Exponential-Decay Example

- **Compiled source locations (`arXiv:2509.08121v1`)**:
  - Claim 4.5 (`main.tex:771–776`, line 774) and the Permanent Process display immediately following it (`main.tex:779–781`, line 780).
- **Note**:
  For $(A_n)_{i,j} = c_n^{-|i-j|}$ ($c_n > 1$), Claim 4.5 (`main.tex:774`) writes the final term inside the parenthesized sum as $2^{\min(i,j)-1} c_n^{-2\min(i,j)+2}$, and `main.tex:780` writes
  $$\mathrm{per}(A_n) = \prod_{i=1}^n a_{i,i}^{(i)} \le \left(1 + c_n^{-2} + 2 c_n^{-4} + \dots + 2^{n-1} c_n^{-2n+2}\right)^n.$$
  As shown in the Appendix calculation (`main.tex:1095`), the exact factor multiplying $(A_n)_{i,j}$ is $1 + \sum_{\ell=1}^{\min(i,j)-1} 2^{\ell-1} c_n^{-2\ell}$, whose final coefficient for $\min(i, j) \ge 2$ is $2^{\min(i,j)-2}$ rather than $2^{\min(i,j)-1}$ (and the sum is empty when $\min(i, j) = 1$). In addition, Theorem 1.5 gives the inequality $\mathrm{per}(A_n) \le \prod_{i=1}^n a_{i,i}^{(i)}$ rather than equality for $n \ge 3$.
- **Concrete counterexamples (`Papers/arxiv-2509.08121/RecursiveBounds.lean`)**:
  `Papers.arxiv_2509_08121.expMatrix_claim_literal_counterexample`: For $c = 2 > 1$,
  1. at $n = 2$ and $(i, j) = (2, 2)$, $(A_2^{(2)})_{2,2} = \frac{5}{4}$, whereas $1 + 2^{2-1} \cdot 2^{-2(2)+2} = \frac{3}{2}$;
  2. at $n = 3$, $\mathrm{per}(A_3) = \frac{27}{16}$, whereas $\prod_{i=1}^3 (A_3^{(3)})_{i,i} = 1 \cdot \frac{5}{4} \cdot \frac{11}{8} = \frac{55}{32} \neq \frac{27}{16}$.
- **Amended statements**:
  `Papers.arxiv_2509_08121.expMatrix_permProcess_apply`, `expMatrix_permanent_le_prod_diag`, and `expMatrix_permanent_le_pow` prove the exact formula $(A_n^{(n)})_{i,j} = (A_n)_{i,j} \cdot \bigl(1 + \sum_{\ell=0}^{\min(i,j)-1} 2^\ell c^{-2(\ell+1)}\bigr)$ (for 0-indexed `i, j : Fin n`) together with $\mathrm{per}(A_n) \le \prod_{i=1}^n (A_n^{(n)})_{i,i} \le \bigl(1 + \sum_{\ell=0}^{n-2} 2^\ell c^{-2(\ell+1)}\bigr)^n$.

---

### 3. Parameter Threshold $c_n > \sqrt{2}$ in the Geometric-Series Bound for `expMatrix`

- **Compiled source locations (`arXiv:2509.08121v1`)**:
  - Section 4.4 (`main.tex:766` and `main.tex:782–785`).
- **Note**:
  Section 4.4 introduces the exponential-decay family under the assumption $c_n > 1$ (`main.tex:766`) and then states (`main.tex:782–785`) that $1 + \sum_{\ell=1}^{n-1} 2^{\ell-1} c_n^{-2\ell} < 1 + \frac{1}{c_n^2 - 2}$ and hence $\mathrm{per}(A_n) < \bigl(1 + \frac{1}{c_n^2 - 2}\bigr)^n$. Because the geometric series $\sum_{\ell=1}^{n-1} 2^{\ell-1} c_n^{-2\ell} = c_n^{-2} \sum_{k=0}^{n-2} (2 / c_n^2)^k$ has ratio $2 / c_n^2$, the closed-form upper bound $\frac{1}{c_n^2 - 2}$ requires $c_n > \sqrt{2}$ (and strict inequality after raising to the $n$-th power requires $n \ge 1$).
- **Concrete counterexample (`Papers/arxiv-2509.08121/RecursiveBounds.lean`)**:
  `Papers.arxiv_2509_08121.expMatrix_bound_literal_counterexample`: At $n = 2$ and $c_2 = \frac{6}{5} > 1$, $\mathrm{per}(A_2) = \frac{61}{36}$, whereas $\bigl(1 + \frac{1}{(6/5)^2 - 2}\bigr)^2 = \frac{121}{196} < \frac{61}{36}$.
- **Amended statements**:
  `Papers.arxiv_2509_08121.expMatrix_permanent_lt_of_sqrt_two_lt` proves $\mathrm{per}(A_n) < \bigl(1 + \frac{1}{c^2 - 2}\bigr)^n$ for all $n \ge 1$ and $c > \sqrt{2}$, and `expMatrix_permanent_lt_exp_one` deduces $\mathrm{per}(A_n) < e$ whenever $n \ge 1$, $c > 0$, and $c^2 \ge n + 2$.

## Source & Attribution

- **Title**: *An Algorithmic Upper Bound for Permanents via a Permanental Schur Inequality*
- **Author(s)**: Aditi Laddha, Madhusudhan Reddy Pittu
- **Copyright**: Copyright © 2025 Aditi Laddha, Madhusudhan Reddy Pittu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.08121 (`arXiv:2509.08121v1`); arXiv cs.DM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every mathematical definition, algorithm, observation, claim, lemma, theorem, and corollary in `arXiv:2509.08121v1` (`main.tex`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or unproved hypotheses.

- **Canonical carriers**: Matrices, permanents, determinants, positive semidefinite matrices, permanental adjugates, bordered determinant minors, full cyclic permutations, and multilinear tensor inner products are stated directly on `Matrix`, `Matrix.permanent`, `Matrix.det`, `Matrix.PosSemidef`, `Matrix.permAdj`, `Matrix.det_borderedMinor`, `Equiv.Perm.IsFullCycle`, and `PiTensorProduct.piTensorBilin`.
- **Standing positivity conventions**: Where expressions divide by matrix permanents, Gaussian elimination leading principal minors, or Permanent Process diagonal pivots (in the non-negative matrix setting), nonzero denominators or strictly positive diagonal entries (`∀ i, 0 < A i i`) are stated explicitly. In the positive semidefinite setting, `permanent_fromBlocks_psd_le`, `permProcess_step_invariant_posSemidef_mul`, and `permanent_le_prod_diag_permProcess_posSemidef` hold unconditionally for all real positive semidefinite matrices (handling zero diagonal pivots via positive semidefinite row/column vanishing).
- **Statement discrepancies**: Three display-level discrepancies in Sections 1 and 4 (`main.tex:101, 659–725, 774–785` — inclusive vs. strict summation upper limit `s < min(i, j)`, a factor-of-$2$ exponent and equality sign in the exponential-decay example, and the geometric-series convergence threshold $c_n > \sqrt{2}$) are documented with compiling intended-domain counterexamples and sharp amended theorems in `## Formalization Notes`.
- **Section 5 numerical stability**: `Papers.arxiv_2509_08121.NumericalStability` (`permProcessIter_apply_le_boundFn`, `permProcess_apply_le_boundFn`, Theorem 5.2) formalizes the real entry-magnitude upper bound $a_{i,j}^{(t)} \le B(n, 1, t) = n!\,M^{n+1}(M+1)^{t-1}$, which motivates the paper's informal representation-size / bit-length prose (`main.tex:93, 794`).

## Module Guide & Source Mapping

| Module | Paper Sections & Labels (`arXiv:2509.08121v1`) | Principal Lean Declarations (`Papers.arxiv_2509_08121`) |
|:--- |:--- |:--- |
| `Papers/arxiv-2509.08121/Preliminaries.lean` | Sec. 2.2–2.4 & App. A (`thm:Gaussian-determinant`, `cor:Gauss_elim-invar`, `thm:schur_formula`, `lem:psd-perm`, `lem:schur-determinant`) | `gaussElimStep`, `gaussElimIter`, `gaussElim`, `gaussElimIter_eq_det_ratio`, `det_eq_prod_diag_gaussElim`, `det_fromBlocks_schur`, `permanent_transpose_mul_eq_norm_sq`, `permanent_nonneg_of_posSemidef`, `permanent_pos_of_posSemidef_diag_pos`, `det_two_border_mul_det` |
| `Papers/arxiv-2509.08121/PermanentalInverse.lean` | Sec. 3.1 & 3.3 (`sec:perm-inv`, `claim:perm-inverse-basic`, `obs:rank-1-perm-update`) | `permInv`, `permInv_mul_diag`, `mul_permInv_diag`, `one_le_permInv_mul`, `one_le_mul_permInv`, `one_le_permanent_permInv_mul`, `permInv_witness_fin_two`, `permanent_rankOneBorder_eq_cleared`, `permanent_rankOneBorder_eq` |
| `Papers/arxiv-2509.08121/RowUncrossing.lean` | Sec. 3.3 (`lem:row-uncrossing-perm`, `eqn:row-uncrossing-perm`, `lem:permanent-uncrossing`, `eqn:ineq-1`) | `rowUncrossing_permanent_le`, `rowUncrossing_permanent_le_pos`, `permanent_two_border_mul_le` |
| `Papers/arxiv-2509.08121/PermanentalSchur.lean` | Sec. 1, 3.2, 3.3 (`thm:permanent-inequality`, `eqn:perm-inv-prop`, `thm:inverse-property-perm`, `eqn:perm-perm-inv-prod`, `lem:perm-ineq-2`, `eqn:ineq-2`) | `permanent_fromBlocks_le`, `permanent_fromBlocks_finOne_eq`, `permanent_fromBlocks_le_witness`, `permanent_mul_ge_mul_permanent`, `permanent_complSubmatrix_div_le_permInv_submatrix`, `one_le_permanent_permInv_mul_permanent`, `permanent_oneBorder_div_le`, `permanent_fin_succ_nonneg_le` |
| `Papers/arxiv-2509.08121/PsdPermanent.lean` | Sec. 4.1 (`lem:psd-ineq`) | `permanent_fromBlocks_psd_le`, `permanent_fromBlocks_psd_div_le`, `permanent_fromBlocks_psd_le_witness`, `permanent_fromBlocks_psd_le_singular_witness`, `permanent_fromBlocks_topLeft_psd_le`, `permanent_fin_succ_psd_le`, `posSemidef_schur_step` |
| `Papers/arxiv-2509.08121/PermanentProcess.lean` | Sec. 1 & 4 (`alg:perm-process`, `eqn:perm-process`, `thm:perm_process-invar`, `thm:perm-process-invar`) | `permProcessStep`, `permProcessIter`, `permProcess`, `permProcessTail`, `permProcessIter_submatrix_col_equiv`, `permProcess_step_invariant_nonneg`, `permProcess_step_invariant_posSemidef`, `permanent_le_prod_diag_permProcess_nonneg`, `permanent_le_prod_diag_permProcess_posSemidef`, `permanent_process_posSemidef_zero_pivot_witness`, `permanent_process_posSemidef_witness` |
| `Papers/arxiv-2509.08121/RecursiveBounds.lean` | Sec. 1 & 4.2–4.4, App. A (`thm:application`, `thm:perm-upperbound-recursion`, `cor: permanent-diag-prod-ub`, `eqn:a-to-b`, `claim:exp-matrix`) | `permProcessIter_eq_add_sum`, `permProcess_apply_eq_add_sum`, `permProcess_le_of_recursion`, `permanent_le_prod_diag_of_recursion`, `solveRecursiveMatrix`, `permanent_le_one_add_eps_pow_prod_diag`, `expMatrix`, `expMatrix_permProcess_apply`, `expMatrix_permanent_lt_of_sqrt_two_lt`, `expMatrix_permanent_lt_exp_one`, `expMatrix_prod_row_sums_sqrt_ge`, `tendsto_expMatrix_prod_row_sums_const_sqrt_atTop` |
| `Papers/arxiv-2509.08121/FullCycles.lean`, `CycleDecomposition.lean`, `CycleCovers.lean` | Sec. 5.1 (`lem:cycles_bound` combinatorial cycle-cover expansion) | `cycleSum`, `IsCycleCover`, `permFinsetEquivCycleCover`, `alphaPivotCoeff`, `betaPivotCoeff`, `cycleSum_schurCleared_eq_sum_alpha`, `permanent_schurCleared_eq_sum_beta`, `alphaPivotCoeff_le_beta_bound`, `cycleSum_schurRatio_le` |
| `Papers/arxiv-2509.08121/NumericalStability.lean` | Sec. 5 (`thm:boundedness`, `obs:perm_ratio_bound`, `lem:cycles_bound`; real entry-magnitude bound) | `gammaFn`, `gFn`, `boundFn`, `boundFn_add_succ`, `permanent_submatrix_insert_div_le_gammaFn`, `cycleSum_permProcessIter_div_le_boundFn_gen`, `cycleSum_permProcessIter_div_le_boundFn`, `permProcessIter_apply_le_boundFn`, `permProcess_apply_le_boundFn`, `permProcess_apply_le_boundFn_witness` |
