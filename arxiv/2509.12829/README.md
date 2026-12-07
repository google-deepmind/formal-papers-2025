# Formalization of `arXiv:2509.12829v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Additional Constructions of Sequences of Alternating Sum and Difference
Dominated Sets* by Yorick Herrmann, Connor Hill, Merlin Phillips, Daniel Flores, Steven J. Miller,
and Steven Senger (`arXiv:2509.12829v1`).

## Formalization Notes

All line and label references below refer to the compiled LaTeX source
`AdditionalConstructionsOfAlternatingSequences.tex` of `arXiv:2509.12829v1` (submitted 2025-09-16).

### 1. Subsection 2.1, Theorem 2.1 (`\label{NFIMethod1Theorem}`, lines 172–186) — Implicit Nonnegativity of $A_1$

- **Source statement**: Theorem 2.1 assumes that $A_1$ is an MSTD set with $0 \in A_1$ and
  $n > \max A_1$ satisfying the equal residue-count condition modulo $n$ and
  $2y - x - 1 > \lvert A_1 + A_1 \rvert - \lvert A_1 - A_1 \rvert$, without explicitly stating
  $\min A_1 \ge 0$ (i.e., $\forall a \in A_1,\; 0 \le a$).
- **Role in the proof**: Line 212 uses $0 \le a + b \le 2 \max A_1 < 2n$ to conclude that each
  residue class modulo $n$ represented in $A_1 + A_1$ occurs at most twice, and lines 296–306 use
  $a \ge 0$ to conclude $A_{2l+1} \setminus A_{2l} \subseteq [ln, (l+1)n - 1]$ for the
  non-filling-in property.
- **Counterexample without nonnegativity**: In `MethodOne.lean`,
  `shiftedConwayNeg_counterexample` sets
  $A_1 = \text{conwaySet} + \{-14\} = \{-14, -12, -11, -10, -7, -3, -2, 0\}$ and $n = 3$. Then
  $A_1$ is MSTD ($26 > 25$), $0 \in A_1$, $\max A_1 = 0 < 3$, both $A_1 + A_1$ and $A_1 - A_1$
  cover all $3$ residue classes modulo $3$, and $2y - x - 1 = 2(4) - 3 - 1 = 4 > 1 =
  \lvert A_1 + A_1 \rvert - \lvert A_1 - A_1 \rvert$, yet $A_3 = A_1 \cup (A_1 + \{3\})$ is
  sum-difference balanced ($\lvert A_3 + A_3 \rvert = \lvert A_3 - A_3 \rvert = 33$, hence not
  MSTD) and $-9 \in [-14, 0] \setminus A_1$ enters $A_3$ (violating the non-filling-in condition).
- **Formalization**: `methodOne_isAlternatingChain` and `methodOne_isNonFillingIn` include the
  explicit hypothesis `(hnonneg : ∀ a ∈ A₁, 0 ≤ a)`.

### 2. Subsection 2.2, Theorem 2.5 (`\label{NFIMethod3Theorem}`, item (3), line 883) — Odd-Step Sumset Identity

- **Source statement**: Summary item (3) of Theorem 2.5 (`\label{NFIMethod3Theorem}`, where tables
  and theorems share the section counter via `\let\c@table\c@master`) prints
  $\lvert A_{2r+1} + A_{2r+1} \rvert = \lvert A_{2r-1} + A_{2r-1} \rvert + 1$.
- **Comparison with the proof and table**: In the proof immediately preceding Theorem 2.5, line 558
  (`\eqref{ZZzz}`) proves $\lvert A_{2r-1} + A_{2r-1} \rvert = \lvert A_{2r-1} - A_{2r-1} \rvert +
  1$ for all $r \ge 1$, and line 678 (`\eqref{r_sum_cardinality_plus1}`) proves
  $\lvert A_{2r+1} + A_{2r+1} \rvert = \lvert A_{2r+1}^* + A_{2r+1}^* \rvert + 1$.
- **Counterexample to the literal printed wording**: In `MethodTwo.lean`,
  `methodTwo_item3_literal_counterexample` checks on Conway's instance $(m, d, k) = (4, 1, 3)$ at
  $r = 1$ (matching Table 2.6, lines 909 and 911) that all hypotheses of
  Theorem 2.5 hold while $\lvert A_1 + A_1 \rvert = 32$ and $\lvert A_3 + A_3 \rvert = 40 \ne 33$.
- **Formalization**: `methodTwo_theorem` records both proved odd-step identities
  `card_add_self_methodTwoSeq_odd_eq_star_add_one` and
  `card_add_self_methodTwoSeq_odd_eq_sub_add_one`.

### 3. Subsection 2.3 (`\label{NFI3Section}`, lines 977–979) — Intermediate Display for $A_{4k+3}$

- **Source display**: In the multi-line display defining $A_{4k+3}$, lines 977–978 write
  $\{-5k - 28, -7, 0, 5, 8, 15, 5k + 36\} \cup (5 \cdot [-k - 5, k + 6] + \{1, 2\}) \setminus
  \{-9, 6, 7, 17\}$ (omitting $1$ and $2$ from the set difference), whereas the concluding line 979
  of the same display defines $A_{4k+3} = A_{4k+1} \cup \{-5k - 28, 5k + 36\}$ (which excludes
  $\{-9, 1, 2, 6, 7, 17\}$).
- **Counterexample to lines 977–978**: In `MethodThree.lean`,
  `methodThree_line978_display_discrepancy` verifies at $k = 0$ that retaining $\{1, 2\}$ gives a
  set $A_3'$ of cardinality $27 \ne 25$ (cf. Table 2.7, line 1220), whose
  punctured set $B_3' = A_3' \setminus \{5\}$ satisfies $10 = 2 + 8 \in B_3' + B_3'$ (contrary to
  line 985) and which is sum-difference balanced ($\lvert A_3' + A_3' \rvert =
  \lvert A_3' - A_3' \rvert = 107$) rather than MSTD.
- **Formalization**: `methodThreeSeq` follows line 979 (`methodThreeSeq_four_mul_add_three`), and
  `methodThreeSeq_four_mul_add_three_explicit` states the repaired set-difference representation
  excluding $\{-9, 1, 2, 6, 7, 17\}$.

### 4. Minor Expository and Proof-Internal Typographical Notes

- **Subsection 2.1, line 198**: prints $\lvert A_2 - A_2 \rvert = \lvert A_1 + A_1 \rvert + 2y$ in
  place of $\lvert A_1 - A_1 \rvert + 2y$, which is used immediately on line 202 and in the general
  even-step formula at line 279 (`card_sub_self_methodOneSeq_even`).
- **Subsection 2.2, lines 749 and 847**: equation `\eqref{m+pNOTIN}` (line 749) prints
  $m + p \notin A_{2r-1} + A_{2r-1}$ right after lines 738–747 prove
  $m + p \in A_{2r-1} + A_{2r-1}$ and treat $m + p$ as an already-realized sum in the upper bound
  (`card_add_self_methodTwoSeq_even_le_odd_add_m`); equation `\eqref{A2rdiffs2m-2}` (line 847)
  prints $\lvert A_{2r-1} + A_{2r-1} \rvert + 2m - 2$ in place of
  $\lvert A_{2r-1} - A_{2r-1} \rvert + 2m - 2$, which is used on line 852
  (`card_sub_self_methodTwoSeq_even_ge_odd_add`).
- **Section 3, Table 3.1 (`\label{tab:method1}`, line 1358, row `Method 2`)**: the columns
  $\lvert A_1 \rvert = 8$ and $A_1\text{ Diam.} = 14$ report the cardinality and diameter of the
  input Nathanson MSTD set $A = \text{conwaySet} = \text{nathansonSet}\; 4\; 1\; 3$ to which Method
  2 is applied, whereas the initial term $A_1 = A \cup \{-1, 15\}$ of the resulting alternating
  chain has cardinality $10$ and diameter $16$ as shown in Table 2.6 (`\label{NFIM3Tabler}`, line
  909) and explained in the remark at lines 924–927. Both pairs $(8, 14)$ and $(10, 16)$ are
  included in `minimal_method_growth_summary` (`GrowthRates.lean`).

## Source & Attribution

- **Title**: *Additional Constructions of Sequences of Alternating Sum and Difference Dominated Sets*
- **Author(s)**: Yorick Herrmann, Connor Hill, Merlin Phillips, Daniel Flores, Steven J. Miller, Steven Senger
- **Copyright**: Copyright © 2025 Yorick Herrmann, Connor Hill, Merlin Phillips, Daniel Flores, Steven J. Miller, Steven Senger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.12829 (`arXiv:2509.12829v1`, submitted 2025-09-16); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, lemma, theorem, benchmark example, sequence table, and remark in
Sections 1–3 of `arXiv:2509.12829v1` is formalized unconditionally **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms and no
unproved conjecture hypotheses. Section 4 (*Future Directions*) consists solely of open-ended
directions for future investigation without formal statements.

All declarations reside inside `namespace Papers.arxiv_2509_12829` on canonical `Finset ℤ`
carriers with pointwise sumsets `A + A`, difference sets `A - A`, discrete intervals `Finset.Icc`,
and reflection maps `Finset.reflectAt` from `PaperLib.Combinatorics.IntegerSumset.Affine`.

## Module Structure & Source Correspondence

| Module | Source section (`arXiv:2509.12829v1`) | Key Lean declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2509_12829/Basic.lean` | Section 1 (lines 82–115) & Section 2 opening (lines 164–166) | `IsMSTD`, `IsMDTS`, `IsSumDiffBalanced`, `dilateSet`, `affineImage`, `isMSTD_affineImage_iff`, `Icc_one_add_self`, `Icc_one_sub_self`, `IsSymmetricAt`, `IsArithProg.isSymmetricAt_min_add_max`, `isMSTD_conwaySet`, `isMSTD_maricaSet`, `isMSTD_freimanPigarevSet`, `IsAlternatingChain`, `IsNonFillingIn`, `setDiameter`, `setDensity` |
| `Papers/arxiv_2509_12829/MethodOne.lean` | Subsection 2.1 (lines 167–345) | `modUniqueCount`, `methodOneNewSums`, `methodOneNewDiffs`, `methodOneSeq`, `card_add_self_methodOneSeq_odd`, `card_sub_self_methodOneSeq_odd`, `card_add_self_methodOneSeq_even`, `card_sub_self_methodOneSeq_even`, `methodOne_isAlternatingChain`, `methodOne_isNonFillingIn`, `shiftedConwayNeg_counterexample`, `conway_methodOne_isAlternatingChain_17`, `conway_methodOne_isAlternatingChain_18`, `conway_methodOne_isAlternatingChain_20`, `conway_methodOne_table_17`, `modUniqueCount_ne_of_two_mul_max_lt` |
| `Papers/arxiv_2509_12829/Nathanson.lean` | Subsection 2.2 (lines 351–374) | `puncturedInterval`, `puncturedInterval_sumset_and_diffset`, `nathansonB`, `nathansonL`, `nathansonCenter`, `nathansonSymmSet`, `nathansonSet`, `nathanson_mstd_theorem`, `conwaySet_eq_nathansonSet`, `isMSTD_nathansonSet_four_three_four` |
| `Papers/arxiv_2509_12829/MethodTwo.lean` | Subsection 2.2 (lines 376–927) | `methodTwoL`, `methodTwoSeq`, `methodTwoStar`, `methodTwo_isAlternatingChain`, `methodTwo_isNonFillingIn`, `methodTwo_theorem`, `card_methodTwoSeq_succ`, `setDiameter_methodTwoSeq_succ`, `conway_methodTwo_isAlternatingChain`, `methodTwo_four_three_four_isAlternatingChain`, `conway_methodTwo_table`, `setDensity_conway_methodTwo_odd`, `methodTwo_item3_literal_counterexample`, `isSumDiffBalanced_conwaySet_union_fifteen` |
| `Papers/arxiv_2509_12829/MethodThree.lean` | Subsection 2.3 (`\label{NFI3Section}`, lines 929–1001, 1126–1208) | `methodThreeBase`, `methodThreeSeq`, `methodThreeSymm`, `isSymmetricAt_methodThreeSymm_four_mul_add_one`, `isMSTD_methodThreeSeq_four_mul_add_one`, `isMSTD_methodThreeSeq_four_mul_add_three`, `isMDTS_methodThreeSeq_four_mul_add_two`, `isMDTS_methodThreeSeq_four_mul_add_four`, `methodThree_isAlternatingChain`, `methodThree_isNonFillingIn`, `card_methodThreeSeq`, `card_add_self_methodThreeSeq`, `methodThree_line978_display_discrepancy` |
| `Papers/arxiv_2509_12829/GrowthRates.lean` | Subsection 2.3 (lines 1208–1245) & Section 3 (lines 1335–1370) | `setDiameter_methodThreeSeq_mstd_step_even`, `setDiameter_methodThreeSeq_mstd_step_odd`, `setDiameter_methodThreeSeq_mstd_two_step`, `setDensity_methodThreeSeq_period`, `methodThree_table_values`, `remarkNineElemSet_stats`, `conway_methodOne_minimal_modulus_17`, `setDensity_conway_methodOne_odd_sub_limit`, `minimal_method_growth_summary` |
| `Papers/arxiv_2509_12829.lean` | Paper export | Re-exports all six modules above |
