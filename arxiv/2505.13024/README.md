# Formalization of `arXiv:2505.13024`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Paper**: *The minimum number of distinct eigenvalues of a threshold graph is at most $4$*
**Authors**: L. Emilio Allem, Carlos Hoppen, João Lazzarin, Lucas Siviero Sibemberg, and Fernando Colman Tura
**Source**: `main.tex` (`arXiv:2505.13024v1`)
**Umbrella module**: `Papers/arxiv-2505.13024.lean` (`Papers.arxiv_2505_13024`)

## Formalization Notes

### 1. Omitted Hypothesis $\lambda \neq 0$ in Lemma 5.1(2)

1. **Source location**: `main.tex`, Section 5, Lemma 5.1, part (2) (lines 1151–1185).
2. **Mathematical counterexample**: The informal prose immediately preceding Lemma 5.1 sets
   $\lambda \neq 0$ (line 1138), and Lemma 6.1 (line 1721) explicitly assumes
   *"Let $\lambda$ be a nonzero real number"*, but the formal statement of Lemma 5.1 omits
   $\lambda \neq 0$. Take $r = 2$, $i = 1$, and $\lambda = 0$. All stated hypotheses of
   Lemma 5.1(2) hold: $r = 2 > 1$, $i = 1 \in \{1, \dots, r - 1\}$, and the hypothesis on
   unprocessed edge-weights $\epsilon^{(1)}_{\ell, j}$ for $1 < \ell < j \leq 2$ ($j$ even) holds
   vacuously because no such pair $(\ell, j)$ exists. However, Lemma 5.1(2) asserts the existence of
   **nonzero** edge-weights $\epsilon^{(1)}_{\ell, j}$ for all $\ell \leq 1$ and even $j > \ell$
   (hence $\epsilon^{(1)}_{1, 2} \neq 0$, as also required by Definition 3.1 for
   $T_1(p^{(1)}, \epsilon^{(1)})$ on the single-edge threshold graph $0^1 1^1 \cong K_2$), whereas
   item (iii) at $k = 1$ ($k + 1 = 2 \equiv 2 \pmod 4$, so $q = 2 \in \{0, 2\}$)
   forces $\epsilon^{(1)}_{1, 2} = (q - 1)\lambda = (2 - 1) \cdot 0 = 0$, a contradiction.
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2505_13024.not_exists_reductionSeq_at_lam_zero` in
     `Papers/arxiv_2505_13024/ReductionSequence.lean`: refutes the simultaneous satisfaction of
     symmetric-pattern membership `unitThresholdMatrix false (fourEigenUnitWeight 0) ε₁ ∈
     (thresholdSeqGraph ...).symmPattern ℝ` and item (iii) at $k = 0$ (`r = 2`, $\lambda = 0$).
   - `Papers.arxiv_2505_13024.erratum_reductionSeq_at_lam_zero` in
     `Papers/arxiv_2505_13024/ReductionSequence.lean`: certifies that all remaining hypotheses of
     Lemma 5.1(2) hold at $r = 2$, $m = 1$, $\lambda = 0$ while the existential conclusion of
     Lemma 5.1(2) is false.
4. **Sharp amended theorem**:
   - `Papers.arxiv_2505_13024.exists_reductionSeq_of_one_lt` and
     `Papers.arxiv_2505_13024.exists_full_reductionSeq` in
     `Papers/arxiv_2505_13024/ReductionSequence.lean` add the sharp hypothesis `hlam : lam ≠ 0`.

### Minor Typographic Note (No Hypothesis Change Required)

* In Corollary 4.3 (lines 339, 341, 370, 372) and Section 6 (line 1855),
  the summation subscripts over bag indices write $1 \leq i \leq n$ in place of $1 \leq i \leq r$
  (where $r$ is the number of bags and $a_i$ is indexed by $1 \leq i \leq r$). In Lean, bag sizes
  have domain `a : Fin r → ℕ`, so `Papers.arxiv_2505_13024.fourEigenZeroIsoCount` and
  `Papers.arxiv_2505_13024.fourEigenLambdaIsoCount` sum directly over `i : Fin r`.

## Source & Attribution

- **Title**: *The minimum number of distinct eigenvalues of a threshold graph is at most $4$*
- **Author(s)**: Luiz Emilio Allem, Carlos Hoppen, João Lazzarin, Lucas Siviero Sibemberg, Fernando Colman Tura
- **Copyright**: Copyright © 2025 Luiz Emilio Allem, Carlos Hoppen, João Lazzarin, Lucas Siviero Sibemberg, Fernando Colman Tura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.13024 (`arXiv:2505.13024`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Four-Layer Architecture & Module Map

### Layer 3 (`PaperLib/`) Reusable Foundations
- `PaperLib.Combinatorics.SimpleGraph.DistinctEigenvalues`: defines the minimum number of
  distinct eigenvalues `SimpleGraph.minDistinctEigenvalues` ($q(G)$) over `G.symmPattern ℝ`,
  establishes operator/matrix/characteristic-polynomial root bridges, extremal characterizations
  ($q(G) = 1 \iff G = \bot$, $q(K_n) = 2$ for $n \ge 2$, $q(P_n) = n$), and disjoint-union /
  `sigmaGraph` common-spectrum bounds.
- `PaperLib.Combinatorics.SimpleGraph.ThresholdDecomposition`: proves the 5-way Chvátal–Hammer
  characterization (`SimpleGraph.tfae_isThresholdGraph`) linking `SimpleGraph.IsThresholdGraph`,
  $\{P_4, C_4, 2K_2\}$-freeness, extreme vertices in induced subgraphs, creation-sequence graphs
  (`SimpleGraph.thresholdSeqGraph`), and positive-bag alternating threshold graphs
  (`SimpleGraph.thresholdBagGraph`), together with exact connectedness criteria.
- `PaperLib.LinearAlgebra.Matrix.EquitablePartition`: develops equitable partitions, symmetrized
  quotient matrices (`Matrix.symmetrizedEquitableQuotient`), and shifted block-equitable
  characteristic polynomial / root-multiset factorizations (`Matrix.shiftedBlockEquitableMatrix`).

### Layer 4 (`Papers/arxiv_2505_13024/`) Paper Modules
- `Papers/arxiv_2505_13024/SpectralReduction.lean`:
  - **Section 3 (Weighted Threshold Graphs)**: weighted simple graph matrices
    (`Papers.arxiv_2505_13024.weightedMatrix`), uniform and unit-bag weighted threshold matrices
    (`Papers.arxiv_2505_13024.uniformThresholdMatrix`, `Papers.arxiv_2505_13024.unitThresholdMatrix`),
    and pattern characterizations.
  - **Section 4 (Spectral Reduction)**: bag-collapse spectral reduction Theorem 4.1
    (`Papers.arxiv_2505_13024.charpoly_uniformThresholdMatrix_eq_reducedThresholdMatrix`,
    `Papers.arxiv_2505_13024.roots_charpoly_uniformThresholdMatrix_eq_reducedThresholdMatrix`,
    `Papers.arxiv_2505_13024.spectrum_uniformThresholdMatrix_eq_reducedThresholdMatrix`), mod-$4$
    specialization Corollary 4.3 (`Papers.arxiv_2505_13024.roots_charpoly_fourEigenUniformThresholdMatrix`,
    `Papers.arxiv_2505_13024.spectrum_fourEigenUniformThresholdMatrix_subset`), single-step
    leaf-relocation Lemma 4.4 (`Papers.arxiv_2505_13024.charpoly_unitThresholdMatrix_step`,
    `Papers.arxiv_2505_13024.roots_charpoly_unitThresholdMatrix_step`,
    `Papers.arxiv_2505_13024.spectrum_unitThresholdMatrix_step`), and the $9$-vertex $0^2 1^3 0^2 1^2$
    benchmark (`Papers.arxiv_2505_13024.exists_mem_symmPattern_thresholdBagGraph_fourBag_benchmark`).
- `Papers/arxiv_2505_13024/ReductionSequence.lean`:
  - **Section 5 (Proof of Theorem 1.1)**: Lemma 5.1 part (1) ($r = 1$),
    the 4-point formalization note disproof at $\lambda = 0$
    (`Papers.arxiv_2505_13024.not_exists_reductionSeq_at_lam_zero`,
    `Papers.arxiv_2505_13024.erratum_reductionSeq_at_lam_zero`), the sharp repaired part (2)
    (`Papers.arxiv_2505_13024.exists_reductionSeq_of_one_lt`,
    `Papers.arxiv_2505_13024.exists_full_reductionSeq`,
    `Papers.arxiv_2505_13024.fullReductionInterWeight`), and the terminal singleton weight remark
    (line 1190, `Papers.arxiv_2505_13024.reductionSeqVertexWeight_fullReduction_terminal`).
  - **Section 6 (Explicit Edge-Weight Formulas)**: Lemma 6.1 parts (a) and (b)
    (`Papers.arxiv_2505_13024.reductionSeqInterWeight_fullReduction_sub_eq`,
    `Papers.arxiv_2505_13024.fullReductionInterWeight_eq_div_sqrt_two_pow`) plus general sequence
    uniqueness and a $6$-bag partial/full reduction benchmark
    (`Papers.arxiv_2505_13024.exists_reductionSeq_sixBag_benchmark`).
- `Papers/arxiv_2505_13024/AlgorithmSpectrum.lean`:
  - **Section 6, Algorithm 1 & Multiplicity Lists** (lines 1855–1861):
    `Papers.arxiv_2505_13024.algUnitInterWeight`, `Papers.arxiv_2505_13024.algInterWeight`,
    `Papers.arxiv_2505_13024.algThresholdMatrix`,
    `Papers.arxiv_2505_13024.algThresholdMatrix_mem_symmPattern`, unified and mod-$4$
    case-(a)–(d) root-multiset theorems (`Papers.arxiv_2505_13024.roots_charpoly_algThresholdMatrix`,
    `Papers.arxiv_2505_13024.roots_charpoly_algThresholdMatrix_mul_four`, `_add_one`, `_add_two`,
    `_add_three`), and exact algebraic multiplicities for $\lambda \neq 0$.
  - **Section 4, Examples 4.2 & 4.5**:
    `Papers.arxiv_2505_13024.algUnitInterWeight_six_edges`,
    `Papers.arxiv_2505_13024.roots_charpoly_algUnitThresholdMatrix_six`, and
    `Papers.arxiv_2505_13024.roots_charpoly_algThresholdMatrix_six`.
  - **Section 1, Main Results**: Theorem 1.1
    (`Papers.arxiv_2505_13024.IsThresholdGraph.exists_mem_symmPattern_spectrum_subset`,
    `Papers.arxiv_2505_13024.IsThresholdGraph.minDistinctEigenvalues_le_four`), the common-spectrum
    disjoint-union equality (`Papers.arxiv_2505_13024.exists_mem_symmPattern_sigmaGraph_spectrum_eq`,
    `Papers.arxiv_2505_13024.minDistinctEigenvalues_sigmaGraph_eq_sup`), and Corollary 1.2 in
    indexed, binary, and connected-component forms
    (`Papers.arxiv_2505_13024.minDistinctEigenvalues_sigmaGraph_le_four`,
    `Papers.arxiv_2505_13024.IsThresholdGraph.minDistinctEigenvalues_sum_le_four`,
    `Papers.arxiv_2505_13024.minDistinctEigenvalues_le_four_of_component_isThresholdGraph`).
  - **Section 7, Final Remarks — Property C**: component supremum bounds and
    unconditional Property C for $2K_2$-free and threshold graphs
    (`Papers.arxiv_2505_13024.IsThresholdGraph.minDistinctEigenvalues_eq_sup_component`,
    `Papers.arxiv_2505_13024.minDistinctEigenvalues_sigmaGraph_eq_four_of_sup_eq_four`,
    `Papers.arxiv_2505_13024.minDistinctEigenvalues_sigmaGraph_eq_sup_of_eq_one`), together with
    $12$-vertex connected and $8$-vertex disconnected non-threshold benchmarks.
