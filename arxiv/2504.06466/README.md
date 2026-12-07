# Enumerating Flat Fubini Rankings (`arXiv:2504.06466`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Enumerating Flat Fubini Rankings* (`arXiv:2504.06466`) by Kenny Barrese,
Jennifer Elder, Pamela E. Harris, and Anthony Simpson.

## Source & Attribution

- **Title**: *Enumerating Flat Fubini Rankings*
- **Author(s)**: Kenny Barrese, Jennifer Elder, Pamela E. Harris, Anthony Simpson
- **Copyright**: Copyright © 2025 Kenny Barrese, Jennifer Elder, Pamela E. Harris, Anthony Simpson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.06466 (`arXiv:2504.06466v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and counterexamples in this
formalization are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry` placeholders and no external axioms. All declarations live inside
`namespace Papers.arxiv_2504_06466`.

- **Repaired literal statement discrepancies**: Three statements in the source preprint contain
  literal parameter or index typos (Proposition 3.11, Conjecture 4.3, and Conjecture 4.4). Each
  literal discrepancy is refuted by a zero-`sorry` Lean 4 counterexample theorem alongside the sharp
  repaired theorem or repaired conjecture predicate; see [Formalization Notes](#formalization-notes).
- **Open conjectures (`StrictFlatConjectures.lean`)**: Conjecture 4.3 and Conjecture 4.4 are open
  conjectures in the paper and are represented as formal `Prop` definitions (`GenFuncConjecture`,
  `MaxRunsOddConjecture`) rather than axioms, together with literal disproofs
  (`genfunc_literal_disproof`, `conj2_literal_disproof`) and verified small cases.

## Module Map

| Module | Source correspondence | Key declarations (`Papers.arxiv_2504_06466`) |
| :--- | :--- | :--- |
| [Papers/arxiv-2504.06466.lean](Papers/arxiv_2504_06466/) | Barrel re-export | Re-exports all 16 paper modules |
| [WordRuns.lean](Papers/arxiv_2504_06466/WordRuns.lean) | Sec 2 (Preliminaries) | `splitByRel`, `leadingTermsByRel`, `ascentRuns`, `weakAscentRuns`, `IsFlattenedAscent`, `IsWeaklyFlattenedAscent`, `IsFlattenedWeakAscent`, `IsWeaklyFlattenedWeakAscent` |
| [Basic.lean](Papers/arxiv_2504_06466/Basic.lean) | Sec 1–2 | `IsFubiniRanking`, `fubiniRankings`, `toWord`, `ofWord`, `IsFubiniWord`, `isFubiniRanking_iff_tie_gaps`, `flatRunsFR`, `flatWeakRunsFR`, `weakFlatRunsFR`, `weakFlatWeakRunsFR`, `*FRk` |
| [OrderedBell.lean](Papers/arxiv_2504_06466/OrderedBell.lean) | Sec 1 (Fubini numbers, $\mathrm{FR}_3$) | `exists_zero_rank_of_isFubiniRanking`, `card_fubiniRankings_eq_orderedBell`, `card_fubiniRankings_three`, `card_fubiniRankings_eq_cayley` |
| [Content.lean](Papers/arxiv_2504_06466/Content.lean) | Sec 3 (Definition 3.1, Lemma 3.4, Lemma 3.5) | `content`, `wordContent`, `IsFubiniContent`, `isFubiniRanking_iff_isFubiniContent`, `reducedContent`, `expandReducedContent`, `canonicalFubiniWord`, `exists_fubiniRanking_reducedContent`, `exists_weakFlatWeakRunsFR_reducedContent` |
| [SingleRun.lean](Papers/arxiv_2504_06466/SingleRun.lean) | Sec 2 (Lemma 2.1, Corollary 2.2) & Sec 5.2 (Lemma 5.3, Lemma 5.4) | `card_weakIncFR`, `card_weakDecFR`, `card_weakFlatWeakRunsFRk_one`, `card_flatWeakRunsFRk_one`, `card_flatWeakRunsFRk_one_content`, `lt_max_two_of_mem_flatWeakRunsFRk` |
| [WeakFlatRunBounds.lean](Papers/arxiv_2504_06466/WeakFlatRunBounds.lean) | Sec 3.1 (Lemma 3.8, Corollary 3.9, Theorem 3.10) | `eq_length_sub_one_of_length_eq_one_mem_weakAscentRuns`, `eq_length_sub_one_of_length_eq_one_mem_flatWeakRunsFR`, `exists_singleton_run_iff_ne_two`, `card_weakFlatWeakRunsFRk_eq_zero_iff`, `card_flatWeakRunsFRk_eq_zero_iff` |
| [EndInOneMatrix.lean](Papers/arxiv_2504_06466/EndInOneMatrix.lean) | Sec 3.2 (Proposition 3.11) | `nonemptyColWeakCompMatrices`, `endInOneWeakFlatCount`, `endInOneWeakFlatCount_one`, `endInOneWeakFlatCount_eq_choose_mul_card_matrices`, `prop_end_in_1_literal_disproof`, `prop_end_in_1_nonvacuity_six` |
| [WeakFlatInsertionGaps.lean](Papers/arxiv_2504_06466/WeakFlatInsertionGaps.lean) | Sec 3 gap-insertion machinery | `insertAtGaps`, `insertCopiesSet`, `gapComps`, `card_gapComps`, `validWeakGap`, `validWeakGaps`, `isWeaklyFlattenedWeakAscent_insertAtGaps_iff`, `validWeakGaps_insertAtGaps_card`, `validInsertCopies_eq_biUnion` |
| [WeakFlatInsertionEnum.lean](Papers/arxiv_2504_06466/WeakFlatInsertionEnum.lean) | Sec 3 (Theorem 3.6, Corollary 3.7, remarks) | `wwEnumCount`, `card_weakFlatWeakRunsFR_reducedContent`, `card_weakFlatWeakRunsFR_reducedContent_ends_in_one`, `card_weakFlatWeakRunsFR_ones_ends_in_one`, `card_weakFlatWeakRunsFR_ends_in_one_perm` |
| [WeakFlatMedianDefs.lean](Papers/arxiv_2504_06466/WeakFlatMedianDefs.lean) | Sec 3.2 median setup (Theorem 3.12) | `sortedWordOfContent`, `wordMedian`, `contentMedian`, `contentBelowMedian`, `contentAboveMedian`, `maxWeakFlatRunsWithContent`, `sorted_median_bounds` |
| [WeakFlatMedianSmallCases.lean](Papers/arxiv_2504_06466/WeakFlatMedianSmallCases.lean) | Sec 3.2 (Theorem 3.12, Cases 1–3) | `maxWeakFlatRunsWithContent_eq_one_of_eq_zero`, `maxWeakFlatRunsWithContent_eq_above_add_one`, `maxWeakFlatRunsWithContent_eq_below` |
| [WeakFlatMedianBounds.lean](Papers/arxiv_2504_06466/WeakFlatMedianBounds.lean) | Sec 3.2 (Theorem 3.12, Case 4 & main) | `maxWeakFlatRunsWithContent_eq_min`, `thm_sec6` |
| [MixedAscentGaps.lean](Papers/arxiv_2504_06466/MixedAscentGaps.lean) | Sec 5.1 gap-insertion machinery | `wsEnumCount`, `validAscentGap`, `validAscentGaps`, `subsetComps`, `card_subsetComps`, `isWeaklyFlattenedAscent_insertAtGaps_iff`, `validAscentGaps_insertAtGaps_card`, `validInsertCopies_strict_eq_biUnion` |
| [MixedAscentRuns.lean](Papers/arxiv_2504_06466/MixedAscentRuns.lean) | Sec 5.1 (Theorem 5.1, Lemma 5.2) | `card_weakFlatRunsFR_reducedContent`, `max_content_le_ascentRunCount_of_mem_weakFlatRunsFRk`, `foldl_max_content_le_ascentRunCount`, `maximum?_content_le_ascentRunCount`, `exists_weakFlatRunsFRk_max_content` |
| [StrictFlat.lean](Papers/arxiv_2504_06466/StrictFlat.lean) | Sec 4 (Theorem 4.2, examples), Sec 5.2, Tables 1–4 ($n \le 3$) | `strictFlat_example_123`, `exists_flatRunsFR_reducedContent_iff`, `strictFlat_nonextension_example`, `strictFlat_witness_1114`, `exists_flatWeakRunsFR_reducedContent`, `table1_weakFlatWeakRunsFRk_le_three`, `table2_flatRunsFRk_le_three`, `table3_weakFlatRunsFRk_le_three`, `table4_flatWeakRunsFRk_le_three` |
| [StrictFlatConjectures.lean](Papers/arxiv_2504_06466/StrictFlatConjectures.lean) | Sec 4.1 & Sec 6 (Conjecture 4.3, Conjecture 4.4) | `stirlingDescentCount`, `secondOrderEulerian`, `genFuncRHSCoeff`, `summable_genFuncRHSCoeff`, `GenFuncConjecture`, `genfunc_literal_disproof`, `MaxRunsOddConjecture`, `conj2_literal_disproof`, `conj2_lhs_only_repair_false` |

## Formalization Notes

Formalization target: Kenny Barrese, Jennifer Elder, Pamela E. Harris, and Anthony Simpson,
*Enumerating Flat Fubini Rankings*, `arXiv:2504.06466`
(`article.tex`).

Every literal statement discrepancy below is accompanied by a public, zero-`sorry` Lean 4
counterexample theorem verified strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), together with the sharp repaired statement (for proved results)
or the repaired open-conjecture `Prop` definition (for open conjectures).

---

### 1. Proposition 3.11 (`article.tex:571-578`, `240-245`, `1078`)

- **Published literal statement**: For a Fubini content $\mathbf{a} = (a_1, a_2, \dots, a_n)$
  satisfying $k \le a_1 \neq n - k + 1$, the count $F_{n,k}(\mathbf{a})$ of weakly flattened
  Fubini rankings of length $n$ with content $\mathbf{a}$, $k$ runs of weak ascents, and final
  entry $1$ is stated as
  $$F_{n,k}(\mathbf{a}) = \binom{a_1 - 1}{k - 1} \cdot \lvert \mathcal{B}_k(\mathbf{a}) \rvert,$$
  where $\mathcal{B}_k(\mathbf{a})$ is defined as the set of $n \times (k - 1)$ nonnegative integer
  matrices whose $i$-th row is a weak composition of $a_i$ ($1 \le i \le n$) and whose $k - 1$
  column sums are at least $1$.

- **Discrepancy**:
  1. **Matrix row count ($n \times (k - 1)$ vs. $(n - 1) \times (k - 1)$)**: As explained in the
     paper's own proof (`article.tex:587-590, 592-598`), the $a_1$ copies of $1$ are partitioned across the
     starts of the $k$ runs via a composition of $a_1$ into $k$ positive parts (counted by
     $\binom{a_1 - 1}{k - 1}$), while only the remaining values $i \in \{2, \dots, n\}$ (with
     multiplicities $a_2, \dots, a_n$) are placed into the $k - 1$ nonempty gaps between run starts.
     Including row $a_1$ in $\mathcal{B}_k(\mathbf{a})$ overcounts by allowing $1$'s to also be
     distributed across the $(k - 1)$ matrix columns.
  2. **Hypothesis range ($k \le a_1 \neq n - k + 1$ vs. $2 \le k \le a_1 \le n - k + 1$)**: In
     `article.tex:586`, the proof derives $k \le a_1 \le n - k + 1$, whereas the printed statement
     writes $k \le a_1 \neq n - k + 1$. When $a_1 > n - k + 1$, there are fewer than $k - 1$
     entries greater than $1$ (`n - a_1 < k - 1`), so no matrix can have $k - 1$ nonempty columns on
     rows $2, \dots, n$, yet the literal $n$-row matrix set includes $a_1$ and produces nonzero
     counts (e.g., $6$ at $n = 4, k = 3, \mathbf{a} = (3, 0, 0, 1)$, where $F_{4,3} = 0$). Also, when
     $k = 1$, a weakly flattened ranking ending in $1$ can only be all $1$'s ($a_1 = n$), whereas
     $k = 1$ gives $0$ columns in $\mathcal{B}_1$.

- **Lean verification & repair (`Papers/arxiv-2504.06466/EndInOneMatrix.lean`)**:
  - **Counterexamples & disproof**:
    `Papers.arxiv_2504_06466.prop_end_in_1_literal_lhs_four` ($= 0$) vs.
    `prop_end_in_1_literal_rhs_four` ($= 6$) at $n = 4, k = 3, \mathbf{a} = [3, 0, 0, 1]$;
    `prop_end_in_1_literal_lhs_six` ($= 4$) vs. `prop_end_in_1_literal_rhs_six` ($= 22$) at
    $n = 6, k = 3, \mathbf{a} = [3, 0, 0, 1, 2, 0]$; combined literal disproof
    `Papers.arxiv_2504_06466.prop_end_in_1_literal_disproof` paired with the joint non-vacuity
    witness `Papers.arxiv_2504_06466.prop_end_in_1_nonvacuity_six`.
  - **Sharp repaired theorems**: `Papers.arxiv_2504_06466.endInOneWeakFlatCount_one` (for $k = 1$,
    giving `[a[0] = n]`) and `Papers.arxiv_2504_06466.endInOneWeakFlatCount_eq_choose_mul_card_matrices`
    (for all $k \ge 2$, using `(n - 1) × (k - 1)` matrices on rows `a[1], ..., a[n - 1]`).

---

### 2. Conjecture 4.3 (`article.tex:809-816`, `1081-1089`)

- **Published literal statement**: Letting $s_n = \lvert \flatruns(\mathrm{FR}_n) \rvert$, the
  conjecture states
  $$\sum_{n \ge 0} s_n x^n = \sum_{n \ge 0} \frac{1}{2^{n+1}} \prod_{i=1}^n \bigl(1 + x(1+x)^i\bigr).$$

- **Discrepancy**: Comparing formal power series coefficients $[x^k]$ on the right-hand side against
  Table 2 (`s_0 = 1, s_1 = 1, s_2 = 1, s_3 = 3, \dots`):
  - $[x^0] \mathrm{RHS} = \sum_{m \ge 0} \frac{1}{2^{m+1}} = 1 = s_1 = s_0$,
  - $[x^1] \mathrm{RHS} = \sum_{m \ge 0} \frac{m}{2^{m+1}} = 1 = s_2 = s_1$,
  - $[x^2] \mathrm{RHS} = \sum_{m \ge 0} \frac{m^2}{2^{m+1}} = 3 \neq 1 = s_2$, whereas $s_3 = 3$.
  The right-hand side is the generating function for OEIS `A338793` ($1, 1, 3, 9, 35, 157, 799, \dots$),
  which equals $(s_{k+1})_{k \ge 0}$ rather than $(s_k)_{k \ge 0}$. Thus the intended conjecture
  relates $\sum_{k \ge 0} s_{k+1} x^k$ to the stated formal power series. Note also that $s_n$ grows
  super-exponentially (containing flattened permutations, counted by the Bell numbers), so the equality
  is an identity of formal power series coefficients rather than convergent real functions for $x \neq 0$.

- **Lean verification & repaired conjecture (`Papers/arxiv-2504.06466/StrictFlatConjectures.lean`)**:
  - **Disproof**: `Papers.arxiv_2504_06466.genfunc_literal_disproof` refutes
    `GenFuncLiteral` at $k = 2$ via `genFuncRHSCoeff_two` ($= 3$) and `card_flatRunsFR_le_three`
    ($s_2 = 1$).
  - **Repaired open conjecture definition**: `Papers.arxiv_2504_06466.GenFuncConjecture`
    ($s_{k+1} = [x^k]\mathrm{RHS}$ for all $k \ge 0$), verified at $k = 0, 1, 2$
    (`genFuncConjecture_at_zero`, `genFuncConjecture_at_one`, `genFuncConjecture_at_two`), with
    termwise summability `summable_genFuncRHSCoeff` proved for every $k \in \mathbb{N}$.

---

### 3. Conjecture 4.4 (`article.tex:859-868`, `1093-1097`)

- **Published literal statement**: Letting $s(n, k) = \lvert \flatruns_k(\mathrm{FR}_n) \rvert$,
  Equation (2) (`article.tex:862`) states
  $$s(2j + 1, j - 1) = \sum_{i=0}^{j-1} E_2(2j + 1, i)\, 2^i.$$

- **Discrepancy**: Comparing against the paper's own Table 2
  (`article.tex:834-852`), the companion remark referencing OEIS `A112487`
  (`article.tex:865-867`), and OEIS `A112487` ($2, 10, 82, 938, \dots$):
  1. On the left-hand side, $j = 1$ gives $s(3, 0) = 0$ (no nonempty word has $0$ runs), while the
     right-hand side is $E_2(3, 0) \cdot 2^0 = 1$. In Table 2,
     the largest possible number of runs for $n = 2j + 1$ is $k = j + 1$: $s(3, 2) = 2$, $s(5, 3) = 10$,
     $s(7, 4) = 82$, $s(9, 5) = 938$.
  2. Even correcting $j - 1$ to $j + 1$ on the left-hand side leaves a discrepancy at $j = 1$:
     $s(3, 2) = 2 \neq 1 = E_2(3, 0) \cdot 2^0$. Matching `A112487` requires both $E_2(j, i)$
     (order $j$, not $2j + 1$) and $2^{i+1}$ (not $2^i$):
     - $j = 1$: $E_2(1, 0)\cdot 2^1 = 1 \cdot 2 = 2 = s(3, 2)$;
     - $j = 2$: $E_2(2, 0)\cdot 2^1 + E_2(2, 1)\cdot 2^2 = 1 \cdot 2 + 2 \cdot 4 = 10 = s(5, 3)$;
     - $j = 3$: $1 \cdot 2 + 8 \cdot 4 + 6 \cdot 8 = 82 = s(7, 4)$;
     - $j = 4$: $1 \cdot 2 + 22 \cdot 4 + 58 \cdot 8 + 24 \cdot 16 = 938 = s(9, 5)$.

- **Lean verification & repaired conjecture (`Papers/arxiv-2504.06466/StrictFlatConjectures.lean`)**:
  - **Disproofs**: `Papers.arxiv_2504_06466.conj2_literal_disproof` (`0 ≠ 1` at $j = 1$) and
    `Papers.arxiv_2504_06466.conj2_lhs_only_repair_false` (`2 ≠ 1` at $j = 1$).
  - **Repaired open conjecture definition**: `Papers.arxiv_2504_06466.MaxRunsOddConjecture`
    ($s(2j+1, j+1) = \sum_{i=0}^{j-1} E_2(j, i) 2^{i+1}$), verified at $j = 1$
    (`maxRunsOddConjecture_at_one`) with $j = 2$ right-hand side `maxRunsOddRHS_two` ($= 10$).
