# Formalization of `arXiv:2511.21751v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohsen Soltanifar, *A Classification of Elements of Sequence Space $Seq(\mathbb{R})$* (`arXiv:2511.21751v2`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies between prose statements in `preprintarticle.tex` (`arXiv:2511.21751v2`) and the underlying mathematical facts were identified during formalization and resolved with explicit counterexamples and amended statements:

1. **Lemma 3.7: Injectivity of the continuous weighted coding map $\Phi$ (`preprintarticle.tex:636-668`, Section 3.2.1)**
   - **Compiled statement**: Lemma 3.7 defines $\sigma(x) = \frac{1}{2}\bigl(1 + \frac{x}{1+|x|}\bigr) \in (0, 1)$, weights $w_n = 2^{-2^n}$ ($n \ge 1$) satisfying $w_n > \sum_{k > n} w_k$, and $\Phi(a) = \sum_{n=1}^\infty w_n \sigma(a_n) \in (0, 1)$, claiming that $\Phi : Seq(\mathbb{R}) \to (0, 1)$ is injective.
   - **Note**: Because $\sigma$ takes arbitrary real values in $(0, 1)$ rather than discrete binary digits $\{0, 1\}$, distinct sequences can yield the same weighted sum. Specifically, taking $a = (0, 0, \dots)$ and $b = (b_0, -1, -1, \dots)$ where $\sigma(b_0) = \frac{1}{2} + \sum_{k=2}^\infty 2^{-2^k} \in (\frac{1}{2}, \frac{3}{4})$ gives $a \neq b$ with $\Phi(a) = \Phi(b)$.
   - **Formalization**:
     - Disproof of injectivity of $\Phi$: `Papers.arxiv_2511_21751.codingMap_not_injective` in `Papers/arxiv_2511_21751/MacroConnectivity.lean`.
     - Constructive repair: `Papers.arxiv_2511_21751.repairedCodingMap` interleaves canonical binary digits of $\sigma(a_n)$ along `Nat.unpair` with base-$4$ weights $\frac{1}{4} + \sum_{k=0}^\infty 4^{-(k+1)} d_{\pi(k)_2}(\sigma(a_{\pi(k)_1})) \in (0, 1)$, proved injective in `Papers.arxiv_2511_21751.repairedCodingMap_injective` and used to instantiate every constructive injection $T_X$ and $T_{Y, X}$ of Theorem 3.8 in `macroMap` and `macroBlockInj`.

2. **Theorem 3.14: Microscale connectivity between distinct blocks (`preprintarticle.tex:832-834`, Section 3.2.2)**
   - **Compiled statement**: The statement of Theorem 3.14 reads: *"Then any two distinct blocks $X, Y \in \{A, B, C, D, E, F, G\}$ are connected at microscale level."*
   - **Note**: As the proof immediately following (`preprintarticle.tex:836-1057`) and the microscale adjacency matrix $V$ (`preprintarticle.tex:1044-1056`) demonstrate, only $28$ of the $42$ ordered pairs of distinct blocks are microscale-connected: $G$ has no outgoing edges ($G \nrightarrow X$ for all $X \neq G$, because $0 \in G$ satisfies $0 \odot c = 0 \in G$ for every connector $c$), and none of $A, B, C, D, G$ connects to $E$ or $F$ (because each contains a sequence with infinitely many zeros).
   - **Formalization**:
     - Explicit counterexamples to the unqualified wording: `Papers.arxiv_2511_21751.thm3_10_counterexample_G_A` ($G \nrightarrow A$) and `Papers.arxiv_2511_21751.thm3_10_counterexample_B_F` ($B \nrightarrow F$) in `Papers/arxiv_2511_21751/MicroConnectivity.lean`.
     - Sharp equivalence matching the microscale adjacency matrix $V$: `Papers.arxiv_2511_21751.thm3_10_microBlockConn_iff` proving $\mathrm{MicroBlockConn}(X, Y) \iff V_{X,Y} = 1$ for all distinct $X \neq Y$.

## Source & Attribution

- **Title**: *A Classification of Elements of Sequence Space $Seq(\mathbb{R})$*
- **Author(s)**: Mohsen Soltanifar
- **Copyright**: Copyright © 2025 Mohsen Soltanifar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.21751 (`arXiv:2511.21751v2`); DOI: https://doi.org/10.22052/mir.2026.259151.1595; Mathematics Interdisciplinary Research, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, lemma, proposition, theorem, corollary, matrix identity, and similarity metric in `preprintarticle.tex` (`arXiv:2511.21751v2`) is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two statements whose compiled prose phrasing overclaims what is proved in the text—Lemma 3.7 on the injectivity of the continuous weighted coding map $\Phi$ (`preprintarticle.tex:636-668`) and the unqualified wording of Theorem 3.14 (`preprintarticle.tex:832-834`)—are accompanied by explicit counterexamples (`codingMap_not_injective`, `thm3_10_counterexample_G_A`, `thm3_10_counterexample_B_F`) and constructive/sharp replacements (`repairedCodingMap_injective`, `thm3_10_microBlockConn_iff`); see `## Formalization Notes`.

## Module Overview

- `Papers/arxiv_2511_21751.lean`: top-level umbrella re-exporting all modules in `namespace Papers.arxiv_2511_21751`.
- `Papers/arxiv_2511_21751/Basic.lean`: `SeqR` (`ℕ → ℝ`), tail infima and suprema, extended-real limit profile $(L_1(a), L_2(a))$, monotonicity and limit properties (`prop2_3_*`), shift invariance (`cor2_4_*`), convergence and cluster-point criteria (`thm2_4_*`), extremal examples (`rema2_5_*`), Hamel dimension $\mathfrak{c}$ (`hamel_dim_seqR`), Schauder basis predicate (`IsSchauderBasis`), and Hadamard product behavior (`lem2_1_infinitely_many_zeros`, `lem2_2_hadamard_patterns`).
- `Papers/arxiv_2511_21751/Partition.lean`: asymptotic equivalence $\mathcal{R}_{\mathrm{asymp}}$ (`AsympRel`, `asympRel_equivalence`), seven-block partition $A$–$G$ (`Block`, `blockSet`, `classify`, `thm3_2_pairwise_disjoint`, `thm3_2_iUnion_eq_univ`), explicit closed-form block representatives (`repA`–`repG`, `blockRep_mem_blockSet`), and continuum cardinality $\mathfrak{c}$ of every block (`thm3_2_card_eq_continuum`).
- `Papers/arxiv_2511_21751/SubspaceClassification.lean`: linear subspace structure and Hamel dimension $\mathfrak{c}$ of $G = c$ (`convergentSubspace`, `cor3_3_G_rank`), non-subspace property of $A$–$F$ (`cor3_3_not_subspace`), bounded-sequence characterization $B \cup G = \ell^\infty$ (`mem_B_union_G_iff_bounded`), block-union containment (`lem3_4_block_subset_union`), and classification of block-union subspaces (`thm3_5_block_union_subspace_iff`).
- `Papers/arxiv_2511_21751/MacroConnectivity.lean`: continuous coding map $\Phi$ and non-injectivity counterexample for Lemma 3.7 (`codingMap_not_injective`), constructive binary-interleaved coding injection $\widetilde{\Phi}$ (`repairedCodingMap_injective`), explicit injections $T_X$ and $T_{Y, X}$ for Theorem 3.8 (`macroMap`, `macroBlockInj`), macroscale adjacency matrix $U$ with $42$ edges (`macroMatrix`, `macroMatrix_sum_eq`), and equinumerosity of all seven blocks (`rema3_6_card_eq`).
- `Papers/arxiv_2511_21751/MicroConnectivity.lean`: Hadamard-product sequence and block connectivity (`MicroSeqConn`, `rema3_8_asympRel_imp_microSeqConn`, `MicroBlockConn`), microscale adjacency matrix $V$ with $28$ edges (`microMatrix`, `microMatrix_sum_eq`), global attractor property of $G$ (`microBlockConn_to_G`, `not_microBlockConn_from_G`), counterexamples and sharp characterization of microscale block connectivity for Theorem 3.14 (`thm3_10_counterexample_G_A`, `thm3_10_counterexample_B_F`, `thm3_10_microBlockConn_iff`), subgraph inclusion $E(V) \subseteq E(U)$ (`micro_le_macro`), and contingency counts and similarity metrics (`n11`–`n00`, `coverageUV`, `consistencyUV`, `jaccardSimUV`, `hammingSimUV`).
- `## Formalization Notes`: statement discrepancies, counterexamples, and amended formulations.
