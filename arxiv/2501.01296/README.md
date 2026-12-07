# Formalization of `arxiv-2501.01296`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source paper: Sameer Chavan and Shailesh Trivedi, *Wold-type decomposition for left-invertible weighted shifts on a rootless directed tree* (`arXiv:2501.01296`, DOI `10.4064/sm250201-5-12`, Studia Mathematica, compiled source `Wold-rootless.tex`).

The following minor local discrepancies were identified in the compiled LaTeX source. In every case, the discrepancy is local and repairable; all downstream propositions, theorems, corollaries, and examples in the paper hold unconditionally.

### 1. Lemma 2.1(iv) (`preparatory`, `Wold-rootless.tex:442`)

- **Compiled statement**: $\mathsf{par}(A(v, n)) = A(\mathsf{par}(v), n - 1)$ for all integers $n \ge 1$ and $v \in V$.
- **Counterexample**: At $n = 1$, $A(v, 1) = \mathsf{Chi}(\mathsf{par}(v)) \setminus \{v\}$ is empty whenever $\mathsf{par}(v)$ has only one child (i.e., $|\mathsf{Chi}(\mathsf{par}(v))| = 1$), so $\mathsf{par}(A(v, 1)) = \emptyset \neq \{\mathsf{par}(v)\} = A(\mathsf{par}(v), 0)$. In particular, this fails on the rootless directed tree $\mathbb{Z}$ (`intTree`) at $v = 0$.
- **Disproof theorem**: `Papers.arxiv_2501_01296.lemma_preparatory_iv_counterexample` (`TreeGraph.lean`), proved under standard Lean axioms.
- **Formalization**: The equality $\mathsf{par}(A(v, n)) = A(\mathsf{par}(v), n - 1)$ holds for all $n \ge 2$ (`RootlessDirectedTree.par_image_annulus_of_two_le`); for $n = 1$, $\mathsf{par}(A(v, 1)) \subseteq A(\mathsf{par}(v), 0)$ (`RootlessDirectedTree.par_image_annulus_one_subset`), with equality if and only if $A(v, 1)$ is nonempty (`RootlessDirectedTree.par_image_annulus_one_eq_iff`). Downstream proofs (Theorem 3.1 and Lemma 4.2) only require the $n \ge 2$ equality and handle $n = 1$ separately.

### 2. Lemma 2.1(v) (`preparatory`, `Wold-rootless.tex:443`)

- **Compiled statement**: If $w \in A(v, n)$ for some $n \in \mathbb{N}$, then $A(w, j) \subseteq A(v, n)$ for all integers $j = 0, \ldots, n$.
- **Counterexample**: When $n \ge 1$ and $j = n$, we have $v \in A(w, n)$ (since $\mathsf{par}^{\langle n \rangle}(v) = \mathsf{par}^{\langle n \rangle}(w)$ and $\mathsf{par}^{\langle n - 1 \rangle}(v) \neq \mathsf{par}^{\langle n - 1 \rangle}(w)$), whereas $v \notin A(v, n)$. Concretely, on $\mathcal{T}_{2, \infty}$ (Example 2.3) with $v = (1, 1)$ and $w = (1, 2) \in A(v, 1)$, we have $v \in A(w, 1) \setminus A(v, 1)$.
- **Disproof theorem**: `Papers.arxiv_2501_01296.lemma_preparatory_v_counterexample` (`TreeGraph.lean`), proved under standard Lean axioms.
- **Formalization**: $A(w, j) \subseteq A(v, n)$ holds for all $0 \le j < n$ (`RootlessDirectedTree.annulus_subset_of_mem_annulus_lt`) and for $n = j = 0$ (`RootlessDirectedTree.annulus_subset_of_mem_annulus_zero`); for all $0 \le j \le n$, $A(w, j) \subseteq \mathsf{Chi}^{\langle n \rangle}(\mathsf{par}^{\langle n \rangle}(v)) = \bigsqcup_{i = 0}^n A(v, i)$ (`RootlessDirectedTree.annulus_subset_chiIter_of_mem_annulus`). Proposition 2.4 (`alpha_lt_top_iff_of_sameGen`) holds unconditionally by bounding the $j = n_0$ sum over $\bigsqcup_{i = 0}^{n_0} A(v, i)$.

### 3. Section 5 prose description of $A(v_m, n)$ and proof display for $\alpha_{\boldsymbol{\lambda}'}((0, 0))$ (`Wold-rootless.tex:997-998`, `Wold-rootless.tex:1092-1094`)

- **Compiled prose (`Wold-rootless.tex:997-998`)**: Writes $\mathsf{Chi}^{\langle n \rangle}(\mathsf{par}^{\langle n \rangle}(v_m)) = \{(j, m - j) : 0 \le j \le n\}$ and $A(v_m, n) = \{(n, m - n)\}$ for $v_m = (0, m)$ in $\mathcal{T}_{qb}$. With $\mathsf{par}(0, m) = (0, m + 1)$, the actual sets are $\{(j, m + j) : 0 \le j \le n\}$ and $A((0, m), n) = \{(n, m + n)\}$ (matching Figure 2 and the proof of Proposition 5.1 at `Wold-rootless.tex:1073`).
  - **Disproof and exact formula**: `Papers.arxiv_2501_01296.qbTree_annulus_sign_counterexample` and `qbTree_annulus_zero` (`QuasiBrownianTree.lean`), proved under standard Lean axioms.
- **Proof display (`Wold-rootless.tex:1092-1094`)**: In the proof of Proposition 5.1, the displayed series writes $\alpha_{\boldsymbol{\lambda}'}((0, 0)) = \sum_{n=1}^\infty 1 / p_{n+1}(n - 1)$. The right-hand side equals $\alpha_{\boldsymbol{\lambda}'}((0, 1)) - 1$ (omitting the $n = 0$ term equal to $1$ and shifting the basepoint from $(0, 0)$ to $(0, 1)$). At $(0, 0)$, the $n = 0$ and $n = 1$ summands are both $1$, while for $n \ge 2$ the summand is $4 / p_n(n - 1)$ because $\lambda'_{(0, 0)} = \lambda'_{(1, 1)} = 1/2$.
  - **Disproof and verified resolution**: The literal displayed identity is disproved at $a_m = b_m = 1$ in `Papers.arxiv_2501_01296.qbWeights_cauchyDual_alpha_zero_ne_displayed` (with the exact $n = 1, 2$ summands at $(0, 0)$ verified in `qbWeights_cauchyDual_alpha_zero_terms`), and both $\alpha_{\boldsymbol{\lambda}'}((0, 1)) < \infty$ (`qbWeights_cauchyDual_alpha_lt_top`) and $\alpha_{\boldsymbol{\lambda}'}((0, 0)) < \infty$ (`qbWeights_cauchyDual_alpha_zero_lt_top`) hold in `QuasiBrownianTree.lean`. Proposition 5.1 and Example 5.2 hold without modification.

## Source & Attribution

- **Title**: *Wold-type decomposition for left-invertible weighted shifts on a rootless directed tree*
- **Author(s)**: Sameer Chavan, Shailesh Trivedi
- **Copyright**: Copyright © 2026 Sameer Chavan, Shailesh Trivedi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.01296 (`arXiv:2501.01296v1`); DOI: https://doi.org/10.4064/sm250201-5-12; Studia Mathematica
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization proves every numbered theorem, proposition, lemma, corollary, and concrete example in the compiled source `Wold-rootless.tex`, including the Appendix and the non-$3$-concavity observation of Section 5, entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations reside in `namespace Papers.arxiv_2501_01296` and are exported via `Papers/arxiv_2501_01296.lean`.

Two brief prose remarks that cite external model theorems without proof (Remark 1.4 on reproducing kernel Hilbert space / operator-valued weighted shift models, and the closing sentence after the Appendix proof citing Luo–Gu–Richter and Richter on the rank of $T^* T - I$ for $3$-isometries) are literature context rather than numbered claims of the paper. Three minor local discrepancies in Lemma 2.1(iv)–(v) and Section 5 prose/display formulas are documented with formal counterexamples and adjusted formulations in `## Formalization Notes`; all downstream results hold unconditionally.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2501_01296.lean` | Top-level umbrella exporting all submodules |
| `Papers/arxiv_2501_01296/Defs.lean` | Core Hilbert-space operator predicates, `RootlessDirectedTree`, generations, annuli, bilateral paths, `L2`, `weightProd`, `alpha`, `IsWeightedShift`, `IsBalanced`, `cauchyDualWeights` |
| `Papers/arxiv_2501_01296/OperatorBasics.lean` | Lemma 4.3, left-invertibility and Cauchy dual API, Shimorin's wandering-subspace duality and reducing hyper-range theorem, spectral bound for $m$-concave operators |
| `Papers/arxiv_2501_01296/TreeGraph.lean` | Section 2: Lemma 2.1 (with adjusted formulations and counterexamples), Remark 2.2, Example 2.3 ($\mathcal{T}_{k, \infty}$), Proposition 2.4, and `intTree` ($\mathbb{Z}$) |
| `Papers/arxiv_2501_01296/WeightedShift.lean` | Boundedness criterion, weighted shift constructor, powers, adjoints, diagonal $S^{*n} S^n$, left-invertibility, Cauchy dual weighted shift, diagonal $m$-expansion and $m$-concavity tests |
| `Papers/arxiv_2501_01296/HyperRange.lean` | Section 3: Theorem 3.1, Lemma 3.2, Remark 3.3, Corollary 3.4 |
| `Papers/arxiv_2501_01296/Appendix.lean` | Appendix: weak sequential compactness, Lemma A.2, Lemma A.3, Theorem A.1, and Theorem 1.1 |
| `Papers/arxiv_2501_01296/WoldDecomposition.lean` | Section 4: Lemma 4.2, Lemma 4.4, Theorem 4.1, Theorem 1.3, and Corollary 4.5 |
| `Papers/arxiv_2501_01296/QuasiBrownianTree.lean` | Section 5 tree $\mathcal{T}_{qb}$, quadratic polynomial weights, norm formulas `(5.8)`–`(5.13)`, $3$-expansiveness, and $\alpha$-series divergence/convergence estimates |
| `Papers/arxiv_2501_01296/Examples.lean` | Section 5: Proposition 5.1, non-$3$-concavity, Example 5.2 (general family and $p_m(n) = 1 + n + n^2$), and non-degenerate witnesses for Theorem 1.3 and Corollary 4.5 |

## Correspondence with the Source Paper

| Paper item (`Wold-rootless.tex`) | Lean declaration (`Papers.arxiv_2501_01296.*`) | Module |
|---|---|---|
| Theorem 1.1 (`dichotomy-new-coro`, L301–305) | `theorem_dichotomy_new_coro` | `Appendix.lean` |
| Theorem 1.3 (`Wold-type-thm`, L395–402) | `theorem_wold_type_decomposition`, `theorem_wold_type_decomposition_exists_path` | `WoldDecomposition.lean` |
| Lemma 2.1(i)–(iii) (`preparatory`, L422–441) | `RootlessDirectedTree.generation_eq_iUnion_annulus`, `pairwise_disjoint_annulus`, `univ_eq_iUnion_generation_bilateralPath`, `pairwise_disjoint_generation_bilateralPath`, `chi_annulus_par` | `TreeGraph.lean` |
| Lemma 2.1(iv) (`preparatory`, L442; see `## Formalization Notes`) | `RootlessDirectedTree.par_image_annulus_of_two_le`, `par_image_annulus_one_subset`, `par_image_annulus_one_eq_iff`, `lemma_preparatory_iv_counterexample` | `TreeGraph.lean` |
| Lemma 2.1(v) (`preparatory`, L443; see `## Formalization Notes`) | `RootlessDirectedTree.annulus_subset_of_mem_annulus_lt`, `annulus_subset_of_mem_annulus_zero`, `annulus_subset_chiIter_of_mem_annulus`, `lemma_preparatory_v_counterexample` | `TreeGraph.lean` |
| Remark 2.2 (`remark-alpha-finite`, L464–467) | `alpha_lt_top_of_finite_generation` | `TreeGraph.lean` |
| Example 2.3 ($\mathcal{T}_{k, \infty}$, L468–484) | `treeKInfty`, `treeKInfty_generation_finite`, `treeKInfty_alpha_lt_top` | `TreeGraph.lean` |
| Proposition 2.4 (`generation-invariance`, L487–490) | `alpha_lt_top_iff_of_sameGen` | `TreeGraph.lean` |
| Theorem 3.1 (`hyper-range-tree`, L551–577) | `hyperRangeVec`, `pairwise_isOrtho_span_hyperRangeVec`, `hasSum_hyperrange_expansion`, `hyperrange_eq_iSup_span_hyperRangeVec`, `apply_hyperRangeVec` | `HyperRange.lean` |
| Lemma 3.2 (`hyper-range`, L590–604) | `range_pow_eq_setOf_const_on_chiIter`, `hyperrange_eq_setOf_const_on_chiIter` | `HyperRange.lean` |
| Remark 3.3 (`new-rem`, L686–700) | `alpha_lt_top_forall_bilateralPath`, `hyperrange_eq_of_two_bilateralPaths` | `HyperRange.lean` |
| Corollary 3.4 (`dicho-coro`, L703–711) | `isAnalytic_iff_alpha_eq_top`, `not_finiteDimensional_hyperrange_iff_alpha_lt_top`, `hyperrange_dichotomy` | `HyperRange.lean` |
| Theorem 4.1 (`balanced-reducing`, L736–741) | `isReducing_hyperrange_iff_isBalanced`, `wold_decomposition_of_isBalanced` | `WoldDecomposition.lean` |
| Lemma 4.2 (`computational`, L743–759) | `adjoint_computational_apply`, `adjoint_computational_hasSum` | `WoldDecomposition.lean` |
| Lemma 4.3 (`general-fact`, L783–786) | `orthogonal_eq_sup_inf_of_le`, `isOrtho_orthogonal_inf_orthogonal` | `OperatorBasics.lean` |
| Lemma 4.4 (`balanced-Wold`, L794–803) | `IsBalanced.norm_pow_basisVec_eq`, `isOrtho_map_pow_ker_adjoint`, `map_pow_ker_adjoint_eq_range_inf_orth`, `iSup_map_pow_ker_adjoint_eq_orth_range` | `WoldDecomposition.lean` |
| Corollary 4.5 (L918–920) | `isometry_of_isNormIncreasing_isMConcave_of_finite_generation` | `WoldDecomposition.lean` |
| Proposition 5.1 (`prop-exam`, L1006–1021) | `proposition_qb_analytic_no_wold` | `Examples.lean` |
| Section 5 non-$3$-concavity remark (L1112) | `qbShift_not_isMConcave_three` | `Examples.lean` |
| Example 5.2 (`Exam-ce`, L1113–1184) | `example_three_expansion_no_wold`, `example_concrete_three_expansion_no_wold`, `exists_analytic_normIncreasing_three_expansion_no_wold` | `Examples.lean` |
| Theorem A.1 (`dichotomy-new`, L1566–1569) | `exists_weylSequence_of_mem_approximatePointSpectrum_cauchyDual` | `Appendix.lean` |
| Lemma A.2 (`app-NF`, L1572–1574) | `tendsto_adjoint_sub_of_contraction` | `Appendix.lean` |
| Lemma A.3 (`lemma-ap-p`, L1588–1594) | `exists_weaklyNull_subseq_of_notMem_pointSpectrum` | `Appendix.lean` |
