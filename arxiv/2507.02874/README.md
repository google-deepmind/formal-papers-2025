# Extending Hridaya Kolam to Even-Ordered Dot Patterns and Their Applications

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Suvra Kanti Chakraborty and Atanu Manna, *Extending Hridaya Kolam to Even-Ordered Dot Patterns and Their Applications* (`arXiv:2507.02874v1`).

## Source & Attribution

- **Title**: *Extending Hridaya Kolam to Even-Ordered Dot Patterns and Their Applications*
- **Author(s)**: Suvra Kanti Chakraborty, Atanu Manna
- **Copyright**: Copyright © 2025 Suvra Kanti Chakraborty, Atanu Manna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.02874 (`arXiv:2507.02874v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, algebraic and combinatorial claims, examples, table enumerations, graph-theoretic Eulerian/Hamiltonian circuit theorems, and geometric coordinate/arc constructions in `arXiv:2507.02874v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Modular Generator Sequences (`ModularSequence.lean`)**: defines $a_0 = m$ and $a_k = (k \cdot n) \bmod m$ for $k \ge 1$ (`modularSeq`), proves that $k \mapsto a_k$ is a bijection from `Fin m` onto $\{1, \dots, m\}$ whenever $m > 0$ and $\gcd(m, n) = 1$ (`modularSeqEquiv`, `generatorList_perm_range'`), verifies the $(m, n) = (5, 8)$ example and Remark 1 (`example_m5_n8`, `remark_traditional_m5_n8`), and verifies all closed cyclic sequences in Table 1 (`table1_m2` through `table1_m12`).
2. **Radial-Arm Matrix (`KolamMatrix.lean`)**: defines the $m \times n$ matrix populated row-wise by repeating the generator sequence $n$ times (`kolamMatrix`), proves the row-advance recurrence (`kolamMatrix_succ_row`), establishes that every arm (column) is a bijection onto $\{1, \dots, m\}$ (`kolamMatrixColEquiv`) and all $m \cdot n$ matrix entries are distinct dot positions (`kolamMatrixEntryEquiv`), and verifies Examples 1 and 2 (`example1_m4_n3`, `example2_m4_n5`).
3. **Directed Eulerian & Hamiltonian Circuit (`EulerianWalk.lean`)**: models the $(m, n)$ dot configuration as a directed graph (`kolamDigraph`), proves every vertex has in-degree $1$ and out-degree $1$ (`kolamDigraph_balanced`), constructs the closed walk of length $m \cdot n$ (`kolamCircuit`) proving it is a simple directed cycle visiting every dot vertex once (`kolamCircuit_isCycle`, `kolamCircuit_hamiltonian`) and traversing every directed edge once (`kolamCircuit_eulerian`, `kolamCircuit_isEulerianTrail`), and proves $n$-fold rotational symmetry (`kolamDigraph_rotIso`) and orientation-reversal invariance (`kolamDigraph_reverse_toSimpleGraphInclusive`).
4. **Polar Coordinate Algorithm & Arc Geometry (`PolarAlgorithm.lean`)**: formalizes Algorithm 1 (`extendedSeq`, `polarStep`, `kolamPolarList`), proves that the $m \cdot n$ generated polar points map injectively into `EuclideanSpace ℝ (Fin 2)` (`polarStep_euclidean_injective`) and transform equivariantly under $2\pi / n$ rotation (`rotate2D_deltaTheta_polarStep`), verifies the $m = 20$ extended arm counts $n \in \{7, 13, 19, 23, 27, 91\}$ (`extended_arm_counts_m20`), and formalizes outward, straight-line, and inward circular-arc interpolation (`circularArcPoint`, `norm_circularArcPoint_sub_center`, `circularArcPoint_outward_norm_gt`, `circularArcPoint_inward_inner_neg`, `figure12_m4_n5_arcs_witness`).

Section 4 (`1MainTEX.tex`, lines 663–696) illustrates physical textile weaving (Daries) and CorelDRAW colorings of the $(m, n) = (10, 7)$ pattern; those visual/manufacturing illustrations lie outside formal theorem-proving scope, while the underlying $(10, 7)$ mathematical properties are proved in `table1_m10` and `polarStep_euclidean_injective`.

## Module Map

- `Papers/arxiv_2507_02874.lean` — Root module re-exporting all submodules.
- `Papers/arxiv_2507_02874/ModularSequence.lean` — Section 2 and Subsection 3.1 (Remark 1, Table 1).
- `Papers/arxiv_2507_02874/KolamMatrix.lean` — Section 3 matrix properties and Examples 1–2.
- `Papers/arxiv_2507_02874/EulerianWalk.lean` — Subsection 3.2 directed Eulerian/Hamiltonian graph model, rotational symmetry, and reversal invariance.
- `Papers/arxiv_2507_02874/PolarAlgorithm.lean` — Subsections 3.3, 3.5, and 3.6 (Algorithm 1, $m = 20$ patterns, arc interpolation).

## Formalization Notes

1. **Section 3, row-wrapping description (`1MainTEX.tex`, lines 221–222)**:
   - *Source text*: Lists $m > n$ as continuing within the same row and $m < n$ as overflowing to the next row.
   - *Formalization note*: Because each row of the $m \times n$ matrix has length $n$ and the generator sequence $S$ has length $m$, when $m > n > 0$ a single copy of $S$ overflows row $0$ into row $1$ at entry $(1, 0) = a_n$ (`Papers.arxiv_2507_02874.kolamMatrix_overflow_of_lt`), whereas when $0 < m < n$ a single copy of $S$ finishes inside row $0$ and the second copy begins at column $m$ with entry $(0, m) = a_0 = m$ (`Papers.arxiv_2507_02874.kolamMatrix_repeat_in_row0_of_lt`), matching Examples 1 and 2 (`example1_m4_n3`, `example2_m4_n5`).

2. **Section 3, Property 1 (`1MainTEX.tex`, line 228 — row-shift description)**:
   - *Source statement*: "Each row is a cyclic right-shift of the previous row."
   - *Discrepancy & counterexample*: For every $m > 1$ with $\gcd(m, n) = 1$, consecutive rows $r$ and $r + 1$ of the $m \times n$ matrix are never permutations (and hence never cyclic shifts) of each other (`Papers.arxiv_2507_02874.errata_row_not_perm_succ`). In particular, in Example 1 (`1MainTEX.tex`, lines 234–250) with $(m, n) = (4, 3)$, row $0$ is `[4, 3, 2]` and row $1$ is `[1, 4, 3]` (`Papers.arxiv_2507_02874.errata_row_not_cyclic_shift_m4_n3`), and in Example 2 (`1MainTEX.tex`, lines 259–275) with $(m, n) = (4, 5)$, row $0$ is `[4, 1, 2, 3, 4]` and row $1$ is `[1, 2, 3, 4, 1]` (`Papers.arxiv_2507_02874.errata_row_not_cyclic_shift_m4_n5`).
   - *Formalized repair*: Advancing from row $r$ to row $r + 1$ shifts the index in the $m$-periodic generator sequence by $n \pmod m$ (`Papers.arxiv_2507_02874.kolamMatrix_succ_row`), which reduces to a cyclic column shift only when $n \equiv \pm 1 \pmod m$.

3. **Subsection 3.1, Table 1 (`1MainTEX.tex`, lines 318–319 — $(m, n) = (4, 11)$ and $(4, 13)$)**:
   - *Source statement*: For $m = 4$, Table 1 lists $n = 3, 7, 13$ with cycle $4 \to 3 \to 2 \to 1 \to 4$ and $n = 5, 9, 11$ with cycle $4 \to 1 \to 2 \to 3 \to 4$.
   - *Discrepancy & counterexample*: Since $11 \equiv 3 \pmod 4$ and $13 \equiv 1 \pmod 4$, the entries for $n = 11$ and $n = 13$ are transposed: $(4, 11)$ generates `[4, 3, 2, 1, 4]` and $(4, 13)$ generates `[4, 1, 2, 3, 4]` (`Papers.arxiv_2507_02874.errata_table1_m4_n11_n13`, `Papers.arxiv_2507_02874.table1_m4`, explained generally by `Papers.arxiv_2507_02874.closedGeneratorList_congr_mod`).

4. **Subsection 3.3 (`1MainTEX.tex`, line 372 — parity of $n$ in prose)**:
   - *Source statement*: "We fix the number of arms $n$ (an even number)..."
   - *Discrepancy & formalization note*: Algorithm 1 (`1MainTEX.tex`, line 377) and every example in the paper take $m$ even with $\gcd(m, n) = 1$, which forces $n$ to be odd (`Papers.arxiv_2507_02874.odd_of_even_coprime`, `Papers.arxiv_2507_02874.kolamMatrix_even_odd_arms`).
