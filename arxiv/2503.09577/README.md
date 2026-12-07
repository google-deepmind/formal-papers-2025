# Permutation-Based Strategies for Labeled Chip-Firing on $k$-ary Trees (`arXiv:2503.09577`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Every theorem, proposition, and corollary in
`Inagaki_Khovanova_Luo_dmtcs-episciences.tex` (`arXiv:2503.09577`)
holds under the paper's standing assumptions ($k \ge 2$, $n \in \mathbb{N}^+$ where needed). Three
minor typographical discrepancies appear in numerical/tightness examples in the compiled TeX; each
has a counterexample formalized in its literal form and proved in its intended amended form under standard Lean axioms.

1. **$n = 2$ inversion example (`Inagaki_Khovanova_Luo_dmtcs-episciences.tex:384`, `sec:inversions`, `arXiv:2503.09577`)**:
   - *Source wording*: Displays $\frac{k^4 - 2k^{3+1} + k^2}{4} = \frac{k^2(k-1)^2}{4}$.
   - *Discrepancy*: The middle exponent $3+1$ is a typographical slip for $n+1 = 2+1$ (from
     `ex:Radixk` at line 378); for $k \ge 2$, $(k^4 - 2k^{3+1} + k^2)/4 = (-k^4 + k^2)/4 \neq
     k^2(k-1)^2/4$ (at $k = 2$, $-3 \neq 1$).
   - *Formalization*: Refuted by
     `Papers.arxiv_2503_09577.ex_two_swap_exponent_typo_counterexample` and proved in repaired
     form by `Papers.arxiv_2503_09577.four_mul_invCount_two_swap` in `Inversions.lean`.

2. **$k = 3$ Stanley-sequence descent count example (`Inagaki_Khovanova_Luo_dmtcs-episciences.tex:534–536`, `sec:descents`, `arXiv:2503.09577`)**:
   - *Source wording*: States that for $k = 3$, *"the number of descents in a terminal
     configuration can be any number that can be written in base 3 using digits 0 and 2 and having
     not more than $n$ digits."*
   - *Discrepancy*: Since $n \notin \mathrm{supp}(c_w)$ (as used in `thm:DescentNumbers`), the
     largest term $(k-1)k^{j-1}$ is at $j = n - 1$, so attainable descent counts have at most
     $n - 1$ base-$3$ digits ($< 3^{n-1}$). For every $n \ge 1$, $2 \cdot 3^{n-1} < 3^n$ has an
     $n$-digit base-$3$ expansion using only $\{0, 2\}$ (e.g. $6 = (20)_3$ for $n = 2$), yet cannot
     arise as $D(3, n, w)$.
   - *Formalization*: Refuted by
     `Papers.arxiv_2503_09577.ex_desCount_three_n_digits_counterexample` and proved in exact
     ($n - 1$)-digit form by `Papers.arxiv_2503_09577.mem_image_desCount_three_iff_msbDigit`
     (and `Papers.arxiv_2503_09577.mem_image_desCount_three_iff`) in `Descents.lean`.

3. **Tightness examples for increasing and decreasing tails (`Inagaki_Khovanova_Luo_dmtcs-episciences.tex:615–616, 633`, `sec:TailsExamples`, `arXiv:2503.09577`)**:
   - *Source wording*: Line 633 writes $\mathrm{supp}(c_w) = \{i_0, i_0 + 1, \dots, n\}$, and lines
     616 and 633 write the descent-count sums as $\sum_{i=1}^{i_0-1} (k-1)k^{k-1}$ and
     $\sum_{i=i_0}^{n-1} (k-1)k^{k-1}$.
   - *Discrepancy*: Because $(c_w)_n = 0$ always, $\mathrm{supp}(c_w) = \{i_0, \dots, n - 1\}$, and
     the summand exponent in `thm:DescentNumbers` is $k^{i-1}$ rather than $k^{k-1}$. For example,
     when $k = 2, n = 4$, `decTailTightPerm 4 1` ($1$-indexed $i_0 = 2$) does not contain $4$ in
     $\mathrm{supp}(c_w)$ and gives $6 \neq 4$ descents, while `valleyTightPerm 4 2` ($1$-indexed
     $i_0 = 3$) gives $3 \neq 4$ descents.
   - *Formalization*: Refuted by
     `Papers.arxiv_2503_09577.ex_tails_tightness_typo_counterexamples` and proved in repaired
     form by `Papers.arxiv_2503_09577.desCount_valleyTightPerm`,
     `Papers.arxiv_2503_09577.lehmerSupport_decTailTightPerm`, and
     `Papers.arxiv_2503_09577.desCount_decTailTightPerm` in `Tails.lean`.

*Notation note*: In `ex:Permutations` (`Inagaki_Khovanova_Luo_dmtcs-episciences.tex:566–567`),
the display writes $D(k, 5, 13425)$ where the surrounding text discusses $14523$; both
permutations share Lehmer support $\{1, 2\}$ (0-indexed) and the identical descent count
$(k - 1)k + (k - 1)k^2$, as verified in `Papers.arxiv_2503_09577.ex_permutations_five`.

## Source & Attribution

- **Title**: *Permutation-based Strategies for Labeled Chip-Firing on $k$-ary Trees*
- **Author(s)**: Ryota Inagaki, Tanya Khovanova, Austin Luo
- **Copyright**: Copyright © 2026 Ryota Inagaki, Tanya Khovanova, Austin Luo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.09577 (`arXiv:2503.09577v4`); DOI: https://doi.org/10.46298/dmtcs.16108; Discrete Mathematics & Theoretical Computer Science, vol. 28:2, Combinatorics (January 9, 2026) dmtcs:16108
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes every compiled definition, theorem, proposition, corollary, remark, and
numerical example in `Inagaki_Khovanova_Luo_dmtcs-episciences.tex`
(`arXiv:2503.09577`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and zero external axiom pillars. In particular, the directed-graph unlabeled
chip-firing global confluence theorem of Björner–Lovász (1992, Theorem 1.1) is proved from first
principles in `PaperLib.Combinatorics.ChipFiring.DirectedConfluence` under standard Lean axioms.

All declarations live in `namespace Papers.arxiv_2503_09577` and are built on canonical shared
types (`Digraph`, `Equiv.Perm`, `Finset.inversions`, `Equiv.Perm.lehmerCode`,
`Equiv.Perm.descentSet`, `Equiv.Perm.descentCount`, `PatternPerm`, `IsOrderIsomorphic`, `Lex`).

## Module Map

| Module | Contents | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2503_09577.lean` | Root umbrella export | Exports all five paper modules |
| `Papers/arxiv_2503_09577/Defs.lean` | Tree digraph, chip-firing dynamics, base-$k$ MSB digits, strategies & statistics | `kAryTreeDigraph`, `LabeledConfig`, `fireLabeled`, `msbDigitEquiv`, `permStrategy`, `stablePerm`, `revComplementPerm`, `invCount`, `lehmerDom`, `lehmerSupport`, `paperDescentSet`, `desCount` |
| `Papers/arxiv_2503_09577/Strategies.lean` | Unlabeled confluence, labeled examples, strategy legality/unbundling, lex order, pattern containment | `kAryTree_stabilizing_eq`, `permStrategy_isLegal`, `runLabeledSeq_permStrategy_leaf`, `card_image_stablePerm_symm`, `lex_stablePerm_lt_iff`, `stablePerm_injective`, `patternPerm_le_stablePerm` |
| `Papers/arxiv_2503_09577/Inversions.lean` | Inversion recurrence & formulas, radix-$k$ reversal, domination order, divisibility, $k=2$ AP, $k$-scaling, prefix/gap | `invCount_succ`, `invCount_eq_choose_sum`, `invCount_eq_rat`, `invCount_le_of_lehmerDom`, `denom_dvd_four_mul_invCount`, `image_invCount_two`, `invCount_liftZeroPerm`, `mul_invCount_lt_of_notMem`, `normInv_lt_of_notMem` |
| `Papers/arxiv_2503_09577/Descents.lean` | Descent set & count formulas, multiples of $k$, $k=2$ range, Stanley sequence, Table 1, reversed-support order | `paperDescentSet_stablePerm`, `biUnion_paperDescentSet_stablePerm`, `desCount_eq_sum`, `image_desCount_two`, `no_three_ap_of_isStanleyNumber`, `table_descents_inversions_two_three`, `desCount_lt_iff_lex_revSupportVec` |
| `Papers/arxiv_2503_09577/Tails.lean` | Zero/maximal descent characterization, valley formulas, tight increasing/decreasing tail bounds | `desCount_eq_zero_iff`, `desCount_eq_max_iff`, `card_perm_last_zero`, `desCount_of_isValleyPerm`, `invCount_of_isValleyPerm_rat`, `desCount_le_of_increasingTail`, `invCount_le_of_increasingTail`, `le_desCount_of_decreasingTail`, `le_invCount_of_decreasingTail_rat` |

## Reusable Library Results (`PaperLib/`)

- `PaperLib/Combinatorics/ChipFiring/DirectedConfluence.lean` (`PaperLib.Combinatorics.ChipFiring.DirectedConfluence`): proves global confluence and vertex firing-count invariance (`Digraph.IsLegalUnlabeledFiringSeq.count_eq_of_isStable`, `length_eq_of_isStable`, `unlabeledFireSeq_eq_of_isStable`) for unlabeled chip-firing on locally finite directed graphs under standard Lean axioms.
