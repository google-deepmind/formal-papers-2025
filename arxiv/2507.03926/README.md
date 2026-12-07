# A Quotient-Lifting Approach to the Hamiltonicity of the Cylindrical 5-Puzzle Graph (`arXiv:2507.03926v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Taizo Sadahiro's paper *"A quotient-lifting approach to the Hamiltonicity of the cylindrical 5-puzzle graph"* (`arXiv:2507.03926v3`, submitted 2025-11-13; compiled TeX source `hamiltonrevise.tex`). All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms or unproved conjecture hypotheses.

## Source & Attribution

- **Title**: *A quotient-lifting approach to the Hamiltonicity of the cylindrical 5-puzzle graph*
- **Author(s)**: Taizo Sadahiro
- **Copyright**: Copyright © 2025 Taizo Sadahiro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.03926 (`arXiv:2507.03926v3`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope and Carriers

Every compiled definition, lemma, theorem, remark, table, and diagram-illustrated construction in `hamiltonrevise.tex` is formalized inside `namespace Papers.arxiv_2507_03926` on shared `Mathlib` and `PaperLib` carriers:

- **Sliding-block puzzle state graph** (`PaperLib.Combinatorics.SlidingPuzzle.Basic`): `puzGraph Γ blank` is defined on configurations `V ≃ T` via `SimpleGraph.IsSlidingStep`, with reachability `SimpleGraph.SlidingReachable`.
- **Undirected and directed Cayley graphs** (`Mathlib.Combinatorics.SimpleGraph.Cayley`, `PaperLib.Combinatorics.Digraph.Cayley`): `SimpleGraph.mulCayley` and `Digraph.cayley`, linked to `puzGraph cylindricalGrid2x3 0` via the explicit graph isomorphism `puzGraphIsoMulCayley` and digraph isomorphism `puzGraphToDigraphIsoCayley`.
- **Hamiltonian walks, cycles, regularity, and bipartiteness** (`Mathlib.Combinatorics.SimpleGraph.Hamiltonian`, `Mathlib.Combinatorics.SimpleGraph.Bipartite`, `Mathlib.Combinatorics.SimpleGraph.Finite`): `SimpleGraph.Walk.IsHamiltonian`, `SimpleGraph.Walk.IsHamiltonianCycle`, `SimpleGraph.IsHamiltonian`, `SimpleGraph.IsBipartite`, and `SimpleGraph.IsRegularOfDegree`.
- **Left-quotient covering projections** (`Mathlib.GroupTheory.GroupAction.Defs`): right-coset spaces `RightCoset K = Quotient (MulAction.orbitRel K H)` and quotient Cayley graphs `quotientMulCayley` / `quotientDigraphCayley`.

## Formalization Notes

1. **Section 5 (`hamiltonrevise.tex:654-656`, `arXiv:2507.03926v3`) and Table 3 (`\label{tab:s5hamilton}`, `hamiltonrevise.tex:664`): lift of the second cycle of $K_0 \backslash X$ to $X$.**
   The source text states that two of the four Hamiltonian cycles of $K_0 \backslash X$ lift to $2$-cycle covers of $X$ and the rest lift to $6$-cycle covers, and Table 3 lists the second representative word $\mathtt{VLVLVLVRVLVL \; VRVRVRVLVRVR}$ (`table3Row2`) as lifting to a $2$-cycle cover of $X$. In `PuzzleGroup` ($G = S_5 \times \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$), the second half of `table3Row2` is the $\mathtt{L} \leftrightarrow \mathtt{R}$ reflection of the first half, so the word contains $6$ $\mathtt{L}$s, $6$ $\mathtt{R}$s, and $12$ $\mathtt{V}$s. Its $(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z})$-displacement therefore vanishes, giving monodromy $((1,4,2,5,3), 0, 0) \in K_0$ of exact order $5$ rather than $15$ (`Papers.arxiv_2507_03926.puzzleToTuple_wordProd_table3Row2`, `Papers.arxiv_2507_03926.wordProd_table3Row2_pow_five`, `Papers.arxiv_2507_03926.orderOf_wordProd_table3Row2`). Because rotation, reversal, and $\mathtt{L} \leftrightarrow \mathtt{R}$ reflection preserve $\#\mathtt{V} \equiv 0 \pmod{2}$ and $2 \cdot \#\mathtt{L} + \#\mathtt{R} \equiv 0 \pmod{3}$, every word in the `WordSymEquiv` symmetry class of `table3Row2` that closes in $K_0 \backslash X$ has monodromy satisfying $g^5 = 1$ (`Papers.arxiv_2507_03926.wordSymEquiv_table3Row2_pow_five_eq_one`). Consequently, the $15$-fold repetition of `table3Row2` is not a simple cycle (`Papers.arxiv_2507_03926.not_isCycle_table3Row2_replicate15`), no two simple cycles lifted from words in its symmetry class can cover all $720$ configurations (`Papers.arxiv_2507_03926.table3Row2_no_two_cycle_lift_cover`, `Papers.arxiv_2507_03926.table3Row2_no_two_cycle_lift_cover_puzGraph`), and its sharp lift is a vertex-disjoint $6$-cycle cover of $X$ by six simple cycles of length $120$ (`Papers.arxiv_2507_03926.table3Row2_six_cycle_cover`, `Papers.arxiv_2507_03926.table3Row2_six_cycle_cover_puzGraph`). Thus **one** Hamiltonian cycle of $K_0 \backslash X$ (`table3Row1`) lifts to a $2$-cycle cover of $X$ (`Papers.arxiv_2507_03926.table3Row1_two_cycle_cover`, `Papers.arxiv_2507_03926.table3Row1_two_cycle_cover_puzGraph`) and **three** (`table3Row2`, `table3Row3`, `table3Row4`) lift to $6$-cycle covers.

2. **Section 4, proof of Theorem 1 (`\label{thm:path}`, `hamiltonrevise.tex:421-424` and `hamiltonrevise.tex:472`, `arXiv:2507.03926v3`): intermediate arithmetic and label slips.**
   Theorem 1 itself holds verbatim and is proved without modification (`Papers.arxiv_2507_03926.thm_path_puzGraph`, `Papers.arxiv_2507_03926.thm_path_mulCayley`, `Papers.arxiv_2507_03926.thm_path_digraph`). Inside the proof prose:
   - At `hamiltonrevise.tex:421-424`, since $\hat{\mathtt{L}} = (\mathtt{L}, 0, 2)$ and $\hat{\mathtt{R}} = (\mathtt{R}, 0, 1)$, and $ss'$ has $5$ $\mathtt{L}$s and $7$ $\mathtt{R}$s, the $\mathbb{Z}/3\mathbb{Z}$-components of $\phi_G(\widehat{ss'})$ and $\phi_G(\hat{w}) = \phi_G(\widehat{ss'})^5$ are $5 \times 2 + 7 \times 1 \equiv 2 \pmod{3}$ and $5 \times 2 \equiv 1 \pmod{3}$ (rather than $1$ and $2 \pmod{3}$); both are units of order $3$, as proved in `Papers.arxiv_2507_03926.wordProd_wordSS'Gens` and `Papers.arxiv_2507_03926.wordProd_wordWGens`.
   - At `hamiltonrevise.tex:472`, $\hat{\mathtt{L}}^2 = (12453, 0, 1)$ equals $(\rho_1, 0, 1)$ in Table 1 (`\label{tab:24}`, `hamiltonrevise.tex:302`) rather than $(g_1, 0, 1)$ ($g_1 = 45312$). The splicing identity $\hat{\mathtt{L}}^2 \hat{\mathtt{V}} = a_1 \phi_G(\widehat{ss'})^{11}$ used in `HamiltonPath.lean` holds directly.

## Module Map

| File | Contents |
| :--- | :--- |
| `Papers/arxiv_2507_03926.lean` | Top-level umbrella module exporting all submodules |
| `Papers/arxiv_2507_03926/Defs.lean` | Sections 1–3 & Figure 1: `puzGraph`, `cylindricalGrid2x3`, `not_isBipartite_cylindricalGrid2x3`, `PuzzleGroup`, `posEquivG`, `puzGraphIsoMulCayley`, `puzGraphToDigraphIsoCayley`, `isRegularOfDegree_puzGraph_cylindricalGrid2x3` |
| `Papers/arxiv_2507_03926/HamiltonS5.lean` | Section 4, Lemma 1 & Table 1: `wordS`, `wordS'`, `wordW`, `g24Perm`, `orderOf_g24Perm`, `orbitRep24`, `lemma_hamS5`, `isHamiltonian_mulCayley_genSetS5`, `closure_genSetS5_eq_top`, `lemma_hamS5_digraph` |
| `Papers/arxiv_2507_03926/HamiltonPath.lean` | Section 4, Theorem 1: `wordT`, `wordT'`, `wordV`, `wordD`, disjoint $360$-cycles `cycleC0Walk` and `cycleC1Walk`, and $719$-step Hamiltonian path `thm_path_puzGraph`, `thm_path_mulCayley`, `thm_path_digraph` |
| `Papers/arxiv_2507_03926/HamiltonCycle.lean` | Section 4, Theorem 2 & Table 2: $48$-move word `wordC`, $720$-move word `wordC15`, `g48Gen`, `orderOf_g48Gen`, `orbitRep48`, `thm_cycle_puzGraph`, `isHamiltonian_puzGraph_cylindricalGrid2x3`, `forall_slidingReachable_cylindricalGrid2x3`, `not_hamiltonian_in_S5_of_wordC` |
| `Papers/arxiv_2507_03926/QuotientLifting.lean` | Section 5 general theory: `RightCoset`, `quotientMulCayley`, `quotientDigraphCayley`, `cycleCover_of_monodromy_order`, `disjoint_cycleCover_of_not_orbit`, `isHamiltonianCycle_lift_of_monodromy_generates` |
| `Papers/arxiv_2507_03926/QuotientSubgroups.lean` | Section 5 subgroups $K_0, K_1$, Figure 2 & Remark 1: `subK0` ($24$ cosets), `subK1` ($48$ cosets), `quotientK1_wordC_hamiltonianCycle`, `orderOf_monodromyK1`, `fig_QLM_single_cycle_lift` |
| `Papers/arxiv_2507_03926/QuotientCycles.lean` | Section 5 word symmetries & Table 3 cycles: `rotateWord`, `reverseWord`, `reflectWord`, `WordSymEquiv`, `wordSymSignature`, `table3Rows_pairwise_not_wordSymEquiv`, `k0Idx_bijective`, `table3Row1_hamiltonianCycle_quotientK0`..`table3Row4_hamiltonianCycle_quotientK0` |
| `Papers/arxiv_2507_03926/QuotientClassification.lean` | Section 5 & Table 3 uniqueness: `quotientK0_hamiltonianCycle_word_classification` and `quotientK0_isHamiltonianCycle_classification` |
| `Papers/arxiv_2507_03926/QuotientCycleLifts.lean` | Section 5 $S_5$ five-fold repetitions (`fivefold_hamiltonianCycle_S5_of_quotientK0_cycle`, `table3Row1_fivefold_hamiltonianCycle_S5`..`table3Row4_fivefold_hamiltonianCycle_S5`), `IsVertexDisjointCycleCover`, and $2$-cycle cover lift `table3Row1_two_cycle_cover` / `table3Row1_two_cycle_cover_puzGraph` |
| `Papers/arxiv_2507_03926/QuotientSixCycleCovers.lean` | Section 5 & Table 3 row 2 repair: `orderOf_wordProd_table3Row2`, `wordSymEquiv_table3Row2_pow_five_eq_one`, `not_isCycle_table3Row2_replicate15`, `table3Row2_no_two_cycle_lift_cover`, and $6$-cycle cover lifts `table3Row2_six_cycle_cover`..`table3Row4_six_cycle_cover` |
