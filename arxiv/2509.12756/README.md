# The Power Contamination Problem on Grids Revisited (`arXiv:2509.12756`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of El-Mehdi Mehiri and Mohammed L. Nadji, *"The Power Contamination Problem on Grids Revisited: Optimality, Combinatorics, and Links to Integer Sequences"* (`arXiv:2509.12756`).

## Formalization Notes

The notes below record discrepancies identified during the Lean 4 formalization of El-Mehdi Mehiri and Mohammed L. Nadji, *"The Power Contamination Problem on Grids Revisited: Optimality, Combinatorics, and Links to Integer Sequences"* (`arXiv:2509.12756`, staged manuscript `main.tex`), together with compiling counterexamples and amended statements in `namespace Papers.arxiv_2509_12756`.

### 1. Corollary 2 (Section 4.2, `main.tex:2809-2814`)

- **Source statement** (`arXiv:2509.12756`, `main.tex:2809-2814`):
  *"For all integers $m \ge n \ge 1$, we have $\gamma_c(G(n, m)) \le \lfloor m / 2 \rfloor + 1$."*
- **Discussion**:
  The proof of Corollary 2 (`main.tex:2816-2821`) invokes the alternating zig-zag construction of Proposition 3 (`main.tex:2596-2602`), whose hypothesis requires $m \ge n \ge 3$. When $n = 2$ and $m$ is odd ($m = 2k + 1 \ge 3$), Theorem 1 (`main.tex:2920-2929`) establishes that $\gamma_c(G(2, 2k + 1)) = \lceil (2k + 1) / 2 \rceil + 1 = k + 2$, which exceeds $\lfloor (2k + 1) / 2 \rfloor + 1 = k + 1$ by $1$. In particular, on the $2 \times 3$ grid $G(2, 3)$ ($m = 3 \ge n = 2 \ge 1$), $\gamma_c(G(2, 3)) = 3$ whereas $\lfloor 3 / 2 \rfloor + 1 = 2$.
- **Compiling counterexample**:
  `Papers.arxiv_2509_12756.powerContamNumber_two_three` and `Papers.arxiv_2509_12756.not_corollary_upper_bound_two_three` in `Papers/arxiv_2509_12756/ContaminationNumber.lean`.
- **Amended statements**:
  - `Papers.arxiv_2509_12756.powerContamNumber_le_half_add_one_of_three_le`: proves $\gamma_c(G(n, m)) \le \lfloor m / 2 \rfloor + 1$ for all $m \ge n \ge 3$ directly from Proposition 3.
  - `Papers.arxiv_2509_12756.powerContamNumber_le_half_add_one`: proves the sharp upper bound $\gamma_c(G(n, m)) \le \lfloor m / 2 \rfloor + 1$ for all $m \ge n \ge 1$ satisfying $\neg(n = 2 \wedge \mathrm{Odd}\,m)$.

### 2. Example 1 (Section 5.3, `main.tex:3532`)

- **Source statement** (`arXiv:2509.12756`, `main.tex:3532`):
  *"The permutation $3142$ is contained in $1573462$ because the subsequence $5362$ is ordered the same way as $3142$."*
- **Discussion**:
  Ordering the values of the subsequence $(5, 3, 6, 2)$ gives $2 < 3 < 5 < 6$, so $(5, 3, 6, 2)$ standardizes to $3241$ rather than $3142$ (which would require the second entry to be smaller than the fourth, as in $(5, 2, 6, 3)$). Exhaustively checking all $\binom{7}{4} = 35$ length-4 subsequences of $1573462$ shows that $1573462$ avoids $3142$. All remaining assertions in Example 1 and Table 1 (`main.tex:3533-3559`) regarding $\pi = 2413$, $\sigma_1 = 43125$, and $\sigma_2 = 35124$ hold as stated.
- **Compiling counterexample**:
  `Papers.arxiv_2509_12756.example1_1573462_avoids_perm3142` (`exPerm1573462.Avoids PatternPerm.perm3142`) in `Papers/arxiv_2509_12756/EnumerationSquares.lean`.
- **Amended statements**:
  `Papers.arxiv_2509_12756.example1_subseq5362_eq_perm3241` and `Papers.arxiv_2509_12756.example1_perm3241_le_1573462` (`PatternPerm.perm3241 ≤ exPerm1573462`) in `Papers/arxiv_2509_12756/EnumerationSquares.lean`.

## Source & Attribution

- **Title**: *The Power Contamination Problem on Grids Revisited: Optimality, Combinatorics, and Links to Integer Sequences*
- **Author(s)**: El-Mehdi Mehiri, Mohammed L. Nadji
- **Copyright**: Copyright © 2025 El-Mehdi Mehiri, Mohammed L. Nadji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.12756 (`arXiv:2509.12756v3`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every definition, observation, lemma, proposition, theorem, corollary, remark, and example in Sections 2–5 of `arXiv:2509.12756` is formalized inside `namespace Papers.arxiv_2509_12756` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms:

- **Canonical shared carriers**:
  - `PaperLib/Combinatorics/Grid/PowerContamination.lean` (`Combinatorics.Grid`): Moore and von Neumann neighborhoods on `Fin n × Fin m` over `Combinatorics.Grid.rectGridGraph`, equivalence of the neighborhood-threat relation `IsPowerThreatenedBy` with the eight geometric contamination rules `IsPowerContamRulePair`, the `ClosureOperator` `powerContamClosure` and computable `Finset` closure `powerContamClosureFinset`, extremal parameters `powerContamNumber` ($\gamma_c(G(n, m))$) and `optimalPowerContamCount` ($\alpha_{n, m}$), dihedral grid symmetries, and contiguous subgrid monotonicity.
  - `PaperLib/Combinatorics/Words/FactorAvoidance.lean`: `List.AvoidsFactorSet` for ternary factor avoidance in Section 5.2.
  - `PaperLib/Combinatorics/PermutationPattern/SmallPatterns.lean`, `SchroderPatterns.lean`, and `BursteinConjecture.lean`: `PatternPerm`, `Equiv.Perm.ContainsPattern`, `Equiv.Perm.AvoidsPattern`, `PatternPerm.perm2413`, `PatternPerm.perm3142`, and `Nat.largeSchroder` (`Mathlib.Combinatorics.Enumerative.Schroder`) for Section 5.3.
- **Open conjectures and conditional statements**:
  - Conjecture 1 (Ainouche and Bouroubi 2021) is disproved on $G(4, 5)$ in Subsection 4.1 (`ainoucheBouroubiConjecture_false`).
  - Open Conjecture 2 ($\alpha_{2, 2k+1} = (k+1)(3k+2)2^{k-1}$) and Open Conjecture 3 ($\alpha_{2k+1, 2k+1} = \mathrm{largeSchroder}(k)$) are defined as `Prop` predicates `Combinatorics.Grid.PowerContamTwoRowOddCountConjecture` and `Combinatorics.Grid.PowerContamOddSquareSchroderConjecture`, with verified instances for $G(2, 3)$ and for $G(3, 3)$, $G(5, 5)$, and $G(7, 7)$.
  - Observation 2 (`main.tex:3348-3355`), which explicitly assumes Conjecture 2 in the source, is formalized with `(hconj : PowerContamTwoRowOddCountConjecture)` as an explicit binder (`twoRowSuboptimalCleanCount_eq_of_conjecture`).
- **Formalization notes & domain-boundary notes**:
  - Two discrepancies in `arXiv:2509.12756` (Corollary 2 on $G(2, 3)$ and the subsequence ranking in the first sentence of Example 1) are documented with compiling counterexamples and amended statements in `## Formalization Notes`.
  - On 0-indexed `Fin n × Fin m`, 1-indexed odd columns $1, 3, \dots, 2k+1$ correspond to `Even j.val` (`j.val = 2 * t`). In Proposition 2, the subtracted step-4 recurrence $\gamma_c(G(1, m)) = \gamma_c(G(1, m - 4)) + 2$ is stated for $m \ge 5$ (`powerContamNumber_one_rec`, alongside `powerContamNumber_one_four` and `powerContamNumber_one_add_four` for $m \ge 1$) so that $m - 4 \ge 1$ defines a nonempty path-grid, matching the proof in Section 4.2. In Lemma 4 (`isPowerContaminatingSet_zigZagPath`), the standing regime $n \le m$ used in the proof's $n \times n$ leading-square step is made explicit. In Lemmas 7 and 8, candidate canonical odd-column configurations `oddColWordSet w` are quantified directly over words `w : Fin (k + 1) → Fin 3` so that the non-contamination conclusion of Lemma 7 and the equivalence in Lemma 8 are non-vacuous.

## Section-to-Module Mapping

| Paper Section | Module | Contents |
|:--- |:--- |:--- |
| Section 2.1 | `PaperLib/Combinatorics/Grid/PowerContamination.lean` | Grid neighborhoods, threat rules `(a)`–`(h)`, synchronous step and closure operator `powerContamClosure` (Algorithm 1), $\gamma_c(G(n, m))$, $\alpha_{n, m}$, symmetries, and open conjectures |
| Section 2.2 (`main.tex:734-970`) | `Papers/arxiv_2509_12756/Defs.lean` | Conjecture 1 formula, nonempty/empty rows and clean columns, boundary/corner/interior cells, rectangular blocks, main diagonal, zig-zag and alternating zig-zag paths, and odd-column word encodings |
| Section 3 | `Papers/arxiv_2509_12756/Structural.lean` | Observation 1 `(A)`–`(C)`, Lemma 1, Proposition 1 `(A)`–`(C)`, Corollary 1, Lemma 2, Lemma 3, and Lemma 4 |
| Section 4 | `Papers/arxiv_2509_12756/ContaminationNumber.lean` | Subsection 4.1 disproof of Conjecture 1 on $G(4, 5)$, Proposition 2, Proposition 3, Corollary 2 (counterexample and amended bounds), Proposition 4, Lemma 5, Theorem 1, Corollary 3, and Corollary 4 |
| Subsections 5.1 & 5.2 | `Papers/arxiv_2509_12756/EnumerationRows.lean` | Proposition 5, Proposition 6, Corollary 5, Lemma 6, Proposition 7, Corollary 6, Observation 2, Lemma 7, Lemma 8, Proposition 8, and Remark 1 |
| Subsections 5.3 & 5.4 (`main.tex:3517-6029`) | `Papers/arxiv_2509_12756/EnumerationSquares.lean` | Definition 1 & Example 1, Proposition 9, $G(5, 5)$ and $G(7, 7)$ pattern-avoidance and large Schröder counts, Proposition 10, Proposition 11, and Proposition 12 (with Figure 12 witness) |

## Statement-by-Statement Correspondence

| Source Reference | Lean Declaration(s) | Notes |
|:--- |:--- |:--- |
| Algorithm 1 | `Combinatorics.Grid.powerContamClosureFinset`, `Combinatorics.Grid.coe_powerContamClosureFinset` | Finite-step synchronous fixed point matching `powerContamClosure` |
| Conjecture 1 (Subsection 4.1) | `ainoucheBouroubiFormula`, `powerContamNumber_four_five`, `ainoucheBouroubiConjecture_false` | Disproved on $G(4, 5)$ ($\gamma_c(G(4, 5)) = 3 \ne 4$) |
| Observation 1 `(A)`–`(C)` | `obs_rule_a_b_three_by_three`, `obs_rule_c_three_by_one`, `obs_rule_d_one_by_three`, `obs_rule_eh_two_by_two` | Local forcing rules on $G(3, 3)$, $G(3, 1)$, $G(1, 3)$, and $G(2, 2)$ |
| Lemma 1 | `not_contaminating_of_consecutive_clean_cols`, `not_contaminating_of_consecutive_clean_rows` | Consecutive clean columns or rows block full contamination |
| Proposition 1 `(A)`–`(C)` | `isPowerContamClosed_of_isRectangle`, `rect_complement_contaminated_of_two_outer_sides`, `not_contaminating_of_empty_boundary` | Rectangular fixed points, rectangular hole filling, and boundary necessity |
| Corollary 1 | `boundary_nonempty_of_isPowerContaminatingSet` | Every boundary row and boundary column intersects any contaminating set |
| Lemma 2 | `isPowerContaminatingSet_mainDiagonal` | Main diagonal contaminates $G(m, m)$ |
| Lemma 3 | `col_subset_closure_of_prev_col_full`, `col_subset_closure_of_adj_col_full` | Full column plus one adjacent contaminated cell contaminates the adjacent column |
| Lemma 4 | `isPowerContaminatingSet_zigZagPath` | Zig-zag path contaminates $G(n, m)$ for $1 \le n \le m$ |
| Proposition 2 | `powerContamNumber_one_one`, `powerContamNumber_one_two`, `powerContamNumber_one_three`, `powerContamNumber_one_four`, `powerContamNumber_one_rec`, `powerContamNumber_one_eq` | Initial values, step-4 recurrence ($m \ge 5$), and $\lfloor m / 2 \rfloor + 1$ formula |
| Proposition 3 | `isPowerContaminatingSet_altZigZagWithCorner` | Alternating zig-zag with bottom-right corner contaminates $G(n, m)$ for $3 \le n \le m$ |
| Corollary 2 | `not_corollary_upper_bound_two_three`, `powerContamNumber_le_half_add_one_of_three_le`, `powerContamNumber_le_half_add_one` | Counterexample on $G(2, 3)$ and sharp repaired upper bounds (see `## Formalization Notes`) |
| Proposition 4 | `half_add_one_le_powerContamNumber` | General lower bound $\gamma_c(G(n, m)) \ge \lfloor m / 2 \rfloor + 1$ |
| Lemma 5 | `canonical_odd_columns_of_card_eq`, `canonical_odd_columns` | Unique cell per odd column and empty even columns on $G(n, 2k+1)$ ($n \ge 3$) |
| Theorem 1 | `powerContamNumber_eq` | Exact formula for $\gamma_c(G(n, m))$ across all $m \ge n \ge 1$ |
| Corollary 3 (Eq. (7), `main.tex:2973-2981`) | `powerContamNumber_col_step_int` | Column-step identity over $\mathbb{Z}$ for $m > n \ge 3$ |
| Corollary 4 (`main.tex:2985-2994`) | `powerContamNumber_subgrid_shift` | Subgrid-shift identity for $m \ge n \ge 3$ |
| Proposition 5 | `optimalPowerContamCount_one` | Exact value of $\alpha_{1, m}$ ($1$ if $m$ odd, $m / 2$ if $m$ even) |
| Proposition 6 | `optimalPowerContamCount_two_even` | $\alpha_{2, 2k} = k 2^k$ for $k \ge 1$ |
| Corollary 5 (`main.tex:3171-3177`) | `optimalPowerContamCount_two_even_rec`, `optimalPowerContamCount_two_even_rec_with_zero` | Recurrence $\alpha_{2, 2k} = 2 \alpha_{2, 2k-2} + 2^k$ |
| Lemma 6 | `cleanColCount_two_odd_eq` | Clean-column count on $G(2, 2k+1)$ is $k$ or $k - 1$ |
| Proposition 7 | `card_optimal_two_odd_clean_eq_k` | $(k + 1) 2^k$ optimal solutions of $G(2, 2k+1)$ with $k$ clean columns |
| Corollary 6 | `optimalPowerContamCount_two_odd_decomp` | $\alpha_{2, 2k+1} = (k + 1) 2^k + \beta_k$ |
| Conjecture 2 & Observation 2 | `Combinatorics.Grid.PowerContamTwoRowOddCountConjecture`, `twoRowSuboptimalCleanCount_eq_of_conjecture` | Open `Prop` predicate ($k = 1$ verified in `optimalPowerContamCount_two_three`) and conditional formula $\beta_k = 3k(k+1)2^{k-1}$ |
| Lemma 7 | `closure_oddColWordSet_eq_evenBridgeSet`, `card_col_le_one_of_avoids`, `not_contaminating_oddColWordSet_of_avoids` | Closure $C(S) = D(S)$ and non-contamination when avoiding $\{13, 31\}$ |
| Lemma 8 | `isPowerContaminatingSet_oddColWordSet_iff`, `isPowerContaminatingSet_oddColWordSet_iff_exists_infix` | Full contamination on $G(3, 2k+1)$ iff the ternary word contains $13$ or $31$ |
| Proposition 8 & Remark 1 | `optimalPowerContamCount_three_odd`, `optimalPowerContamCount_three_odd_eq_sub_avoids` | Ternary word enumeration and $3^{k+1} - u_{k+1}$ complement formula |
| Definition 1, Example 1 & Table 1 | `example1_1573462_avoids_perm3142`, `example1_subseq5362_eq_perm3241`, `example1_perm3241_le_1573462`, `example1_43125_avoids_perm2413`, `example1_perm2413_le_35124` | Pattern containment/avoidance examples (see `## Formalization Notes` for `1573462` / `5362`) |
| Proposition 9 | `optimal_odd_square_eq_oddSquarePermFinset`, `optimal_odd_square_row_col_unique` | Bijection between optimal solutions of $G(2k+1, 2k+1)$ and odd-index permutations |
| Conjecture 3 | `Combinatorics.Grid.PowerContamOddSquareSchroderConjecture`, `optimalPowerContamCount_five_five`, `isPowerContaminatingFinset_oddSquarePermFinset_seven_iff`, `optimalPowerContamCount_seven_seven` | Open `Prop` predicate, with $k = 1, 2, 3$ verified and $G(7, 7) \leftrightarrow S_4(2413, 3142)$ proved |
| Proposition 10 | `optimalPowerContamCount_odd_le_pow` | $\alpha_{n, m} \le n^{\gamma_c(G(n, m))}$ for odd $m \ge n \ge 3$ |
| Proposition 11 | `optimalPowerContamCount_odd_square_le_min` | $\alpha_{m, m} \le \min\{m^{\gamma_c(G(m, m))}, \gamma_c(G(m, m))!\}$ for odd $m \ge 3$ |
| Proposition 12 (`main.tex:5947-5954`, Figure 12) | `isOptimalPowerContamFinset_extendOptimalRight`, `extendOptimalRight_injective`, `isOptimalPowerContamFinset_fig12Solution`, `not_isPowerContaminatingFinset_restrictLeftSubgrid_fig12Solution`, `exists_optimal_not_contaminating_restrictLeftSubgrid` | $n$-fold optimal extension from $G(n, m-2)$ to $G(n, m)$ and non-restricting optimal solutions |
