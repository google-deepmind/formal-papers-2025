# Decomposition of Cliques into $k$-Star-Forests (`arXiv:2509.18567`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (under standard Lean axioms: `propext`, `Classical.choice`, and `Quot.sound`) of the preprint *Decomposition of Cliques into $k$-Star-Forests* by Jiaxi Nie, Yibo Ren, and Hehui Wu (`arXiv:2509.18567`, submitted `2025-09-23`).

## Formalization Notes

Notes on statement and diagram discrepancies encountered while formalizing `main.tex` (`arXiv:2509.18567`, submitted `2025-09-23`).

### 1. Small-$n$ Bound in Theorem 1.1 (`main.tex`, Section 1, lines 68–70)

- **Source statement**: Theorem 1.1 (quoting Pach, Saghafian, and Schnider) states that $F_2(n) = \lceil 3n/4 \rceil$ for all $n \ge 3$.
- **Note**: At $n = 3$, the right-hand side equals $\lceil 9/4 \rceil = 3$, whereas $K_3$ can be decomposed into two $1$-star-forests (hence two $2$-star-forests) centered at two distinct vertices, giving $F_2(3) = 2$.
- **Lean verification**:
  - Counterexample: `erratum_thm2Forest_three` ([Counterexamples.lean](Papers/arxiv_2509_18567/Counterexamples.lean)) and `completeKStarForestNumber_two_three_eq_two` ([LowerBounds.lean](Papers/arxiv_2509_18567/LowerBounds.lean)).
  - Amended statement: `thm_2_forest` ([LowerBounds.lean](Papers/arxiv_2509_18567/LowerBounds.lean)) proves $F_2(n) = \lceil 3n/4 \rceil$ for all $n \ge 4$.

### 2. Uniqueness up to Isomorphism in Theorem 1.2 (`main.tex`, Section 1, lines 74–77)

- **Source statement**: Theorem 1.2 (quoting Antić, Glišić, and Milivojčević) states that for any even integer $n = 2t$, any decomposition of $K_n$ into $t + 1$ star-forests is a broken double star decomposition (up to vertex and forest isomorphism).
- **Note**:
  - At $n = 4$ ($t = 2$): $K_4$ admits the pairwise edge-disjoint decomposition `counterexampleFour` into three $1$-star-forests ($K_{1,3}$, $K_{1,2}$, $K_2$), whose nontrivial component counts are $(1, 1, 1)$, whereas every forest of `brokenDoubleStar 2` has $2$ nontrivial components (counts $(2, 2, 2)$).
  - At $n = 8$ ($t = 4$): reversing the orientation on the vertex pair $(1, 3)$ yields the pairwise edge-disjoint $5$-star-forest decomposition `counterexampleEight` of $K_8$, which also satisfies the $(4, 2, 2, 2, 2)$ component-count profile yet is not isomorphic to `brokenDoubleStar 4`.
- **Lean verification & downstream repair**:
  - Counterexamples: `erratum_brokenDoubleStar_four` and `erratum_brokenDoubleStar_eight` ([Counterexamples.lean](Papers/arxiv_2509_18567/Counterexamples.lean)).
  - Downstream repair: For $t \ge 3$ ($n = 2t \ge 6$), `brokenDoubleStar_componentCounts_of_even` ([LowerBounds.lean](Papers/arxiv_2509_18567/LowerBounds.lean)) proves that every cover of $K_{2t}$ by $t + 1$ star-forests uniquely realizes the nontrivial component counts $(t, 2, \dots, 2)$. That component-count property already suffices to deduce `completeKStarForestNumber_ge_half_add_two` ($F_k(n) \ge n/2 + 2$ for $k \ge 2$, even $n > 2k$), which is all that Section 1 (line 94) requires for Theorem 1.5.

### 3. Section 3 Long-Distance Formula and Distribution Diagrams (`main.tex`, Subsection 3.4 and Figure 7)

- **Center index discrepancy in Subsection 3.4 (line 539)**:
  - The third union in the definition of $S_{X_{ki}}$ writes $S(C_k(i+2); \dots)$ rather than $S(C_k(i); \dots)$. Since the root hyperedge is $X_{ki} = \{A_k(i), B_k(i), C_k(i), A_{k+1}(i)\}$ and the short-distance star at $C_k(i)$ in $S_{X_{ki}}$ (line 493) already contains the edge $C_k(i)C_k(i+2)$ along with $C_k(i)A_k(i+1)$, using center $C_k(i+2)$ produces a $4$-vertex path ($P_4$), e.g. $A_0(1)\text{---}C_0(0)\text{---}C_0(2)\text{---}B_1(0)$ (`literalLongDistX00` at $m = 2, k = 0, i = 0, l = 1$) and $A_1(1)\text{---}C_1(0)\text{---}C_1(2)\text{---}B_2(0)$ (`literalLongDistX10` at $m = 3, k = 1, i = 0, j = 0, l = 2$, where both union ranges $0 \le j \le k - 1$ and $k + 1 \le l \le m - 1$ are nonempty).
- **Arrow/leaf assignment discrepancies in Figure 7 (lines 630–631, 649, 651, calibrated by lines 687–691)**:
  - Under the paper's calibration of the four vertical dots from top to bottom as $(t+1, t, t-1, t-2) \bmod 4$ (lines 687–691, with `-{Latex}` directed from row center to column leaf and `{Latex}-` from column center to row leaf):
    1. In the terminal-block diagram (lines 649 and 651, at $m = 2, i = 1, t = 0$, with the `A_1(0)` cyan edges belonging to $S_{X_{0,0}}$ per line 553), both $C_0(0)$ and $A_1(0)$ orient an edge to leaf $A_2(1)$ in $S_{X_{0,0}}$, creating the $5$-vertex path $C_0(2)\text{---}C_0(0)\text{---}A_2(1)\text{---}A_1(0)\text{---}A_1(2)$ (`literalDiagramX00`).
    2. In the middle-block diagram (lines 630–631, at $i = j = 1$ in the shaded $1 \le i \le j \le m - 1$ region), the cyan `{Latex}-` arrows assign $B_0(1)B_1(0)$ (at $t = 1$) and $B_0(2)C_1(0)$ (at $t = 2$) to centers $B_1(0)$ and $C_1(0)$ in $S_{X_{1,0}}$. Combined with the short-distance star of $A_1(0)$ (line 491), which also attaches $B_0(1)$ and $B_0(2)$ to $A_1(0)$, these yield the $5$-vertex paths $A_1(3)\text{---}A_1(0)\text{---}B_0(1)\text{---}B_1(0)\text{---}B_1(2)$ and $A_1(3)\text{---}A_1(0)\text{---}B_0(2)\text{---}C_1(0)\text{---}C_1(2)$ (`literalDiagramX10`).
- **Formalization note on Subsection 3.3 (lines 491 and 494) and `parent12m4`**:
  - Line 491 references $B_{k-1}, C_{k-1}$ (requiring $k \ge 1$) and line 494 references $B_{k+1}, C_{k+1}$ (requiring $k + 1 \le m - 1$).
  - Lean counterexamples: `erratum_sec4Star_literal_failures` ([Counterexamples.lean](Papers/arxiv_2509_18567/Counterexamples.lean)) shows that none of `literalLongDistX00`, `literalLongDistX10`, `literalDiagramX00`, `literalDiagramX10` is a star-forest.
  - Corrected construction: `parent12m4` and `forest12m4` ([Case12mAdd4.lean](Papers/arxiv_2509_18567/Case12mAdd4.lean)) incorporate the boundary index guards, the root center $C_k(i)$ in $S_{X_{ki}}$, and conflict-free leaf assignments, yielding `isKStarForest_forest12m4`, `iSup_forest12m4_eq_top`, and `thm_4_star` for all $m \ge 1$.

## Source & Attribution

- **Title**: *Decomposition of Cliques into $k$-Star-Forests*
- **Author(s)**: Jiaxi Nie, Yibo Ren, Hehui Wu
- **Copyright**: Copyright © 2025 Jiaxi Nie, Yibo Ren, Hehui Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.18567 (`arXiv:2509.18567v1`, submitted `2025-09-23`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Cited prerequisites proved directly**: Rather than assuming external theorems from Akiyama–Kano (`1984`), Pach–Saghafian–Schnider (`2023`, Theorem 4), or Antić–Glišić–Milivojčević (`2024`, Theorem 1), all required bounds are proved from scratch in Lean (`akiyama_kano_lower_bound`, `thm_2_forest`, `brokenDoubleStar_componentCounts_of_even`, and `completeKStarForestNumber_ge_half_add_two`).
- **Scope notes & source discrepancies**: Where literal statements or diagrams in `arXiv:2509.18567` admit boundary exceptions (`F_2(3) = 2` for Theorem 1.1; non-isomorphic broken double star decompositions at `n = 4, 8` for Theorem 1.2; and center/arrow discrepancies in Section 3 long-distance text and diagrams), the formalization proves the sharp amended statements (`n ≥ 4`, component-count uniqueness for `t ≥ 3`, and a corrected closed-form `parent12m4` construction) alongside verified counterexamples in `Papers.arxiv_2509_18567.Counterexamples`. See `## Formalization Notes`.

## Mathematical Overview & Module Map

General reusable definitions (`SimpleGraph.IsStarForest`, `SimpleGraph.IsKStarForest`, `SimpleGraph.starForestOfMap`, `SimpleGraph.completeStarForestNumber`, `SimpleGraph.completeKStarForestNumber`, `SimpleGraph.starForestRootHypergraph`, and `SimpleGraph.PachSaghafianSchniderConjecture`) live in `PaperLib.Combinatorics.SimpleGraph.StarForest`. Paper-specific results live under `Papers.arxiv_2509_18567`:

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Proposition 2.1, Lemma 2.2, Equations (1)–(2), bipartite double counting) | [RootHypergraph.lean](Papers/arxiv_2509_18567/RootHypergraph.lean) | `prop_no_isolated_vertex`, `no_two_degOne_in_hyperedge`, `not_degTwo_adjacent_two_degOne`, `bipartite_double_counting_starForest`, `brokenDoubleStarSix_witness` |
| Section 1 (Theorem 1.1, Theorem 1.2) & Subsection 2.1 | [LowerBounds.lean](Papers/arxiv_2509_18567/LowerBounds.lean) | `akiyama_kano_lower_bound`, `brokenDoubleStar`, `brokenDoubleStar_componentCounts_of_even`, `completeKStarForestNumber_ge_half_add_two`, `thm_2_forest`, `completeKStarForestNumber_three_ge`, `threeStar_extremal_edge_bound` |
| Subsections 2.2–2.3 (Lemma 2.3, Theorem 1.4) | [Case27AndBlowup.lean](Papers/arxiv_2509_18567/Case27AndBlowup.lean) | `completeKStarForestNumber_three_nine_gt`, `completeKStarForestNumber_three_eighteen_gt`, `forest27`, `completeKStarForestNumber_three_27_eq`, `lem_blowup`, `thm_3_star` |
| Section 3 (Subsection 3.1, Figure 4) | [Case16.lean](Papers/arxiv_2509_18567/Case16.lean) | `forest16`, `isKStarForest_forest16`, `iSup_forest16_eq_top`, `completeKStarForestNumber_four_16_le` |
| Section 3 (Subsections 3.2–3.6, Figures 5–7) | [Case12mAdd4.lean](Papers/arxiv_2509_18567/Case12mAdd4.lean) | `forest12m4`, `isKStarForest_forest12m4`, `iSup_forest12m4_eq_top`, `completeKStarForestNumber_four_12m_add_4_le` |
| Discrepancy witnesses (Theorem 1.1, Theorem 1.2, Section 3 long-distance text/diagrams) | [Counterexamples.lean](Papers/arxiv_2509_18567/Counterexamples.lean) | `erratum_thm2Forest_three`, `counterexampleFour`, `erratum_brokenDoubleStar_four`, `counterexampleEight`, `erratum_brokenDoubleStar_eight`, `erratum_sec4Star_literal_failures` |
| Section 1 (Conjecture 1.3, Theorem 1.5) & Subsection 3.6 conclusion | [MainTheorems.lean](Papers/arxiv_2509_18567/MainTheorems.lean) | `completeKStarForestNumber_four_16_eq`, `thm_4_star`, `completeKStarForestNumber_four_28_eq`, `thm_3_star_lt_pss_of_dvd`, `thm_4_star_lt_pss`, `not_pachSaghafianSchniderConjecture` |
| Umbrella export | [../arxiv-2509.18567.lean](Papers/arxiv_2509_18567/) | Re-exports all modules of `Papers.arxiv_2509_18567` |
