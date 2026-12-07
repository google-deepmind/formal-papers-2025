# Formalization of `arXiv:2509.10868`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ian M. Musson, *Catalan numbers and a conjecture on the maximum composition length of a Kac module* (`arXiv:2509.10868`, compiled source `FinalCat.tex`).

## Scope

- Every theorem and lemma is proved in Lean 4 solely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms or megatheorems.
- All declarations live inside `namespace Papers.arxiv_2509_10868` and are exported through [`Papers/arxiv_2509_10868.lean`](Papers/arxiv_2509_10868/).
- **Motivational background**: As stated by the author (`FinalCat.tex:279`), the Lie-superalgebra Kac-module material in Subsection 1.1 (`Theorem 1.1`, Eqs. `(1.2)`–`(1.3)`) is cited representation-theoretic background (Brundan, Brundan–Stroppel, Serganova, Gruson–Serganova, Musson–Serganova) included solely to motivate the combinatorial problem. All combinatorial definitions, lemmas, propositions, theorems, corollaries, remarks, and worked examples in Subsections 1.2–2.5 are formalized.
- **Formalization notes**: Five minor local discrepancies in `FinalCat.tex` were identified, proved not holding as written via formal counterexamples in [`Errata.lean`](Papers/arxiv_2509_10868/Errata.lean), and repaired with full downstream proofs; see [Formalization Notes](#formalization-notes).
- **Canonical shared carriers**: Catalan numbers (`catalan`) from `Mathlib.Combinatorics.Enumerative.Catalan.Basic`, planar matchings (`TauCeti.PlanarMatching` and `card_planarMatching`) from `TauCeti.Combinatorics.PlanarMatching.DyckWord`, and real derivatives/local extrema (`HasDerivAt`, `IsLocalMax`, `IsLocalMin`) from Mathlib.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`WeightCapDiagrams.lean`](Papers/arxiv_2509_10868/WeightCapDiagrams.lean) | `WeightFn`, `atypicality`, `OfRank`, `ShiftEq`, `standardWeight`, `kostantWeight`, `Cap`, `CapDiagram`, `capDiagramOfWeight`, `CapDiagram.Matches`, `matchingSet` ($\flat f$), Eq. `(1.4)` (`catalan_succ_one_indexed`), Remark 1.2 (`boundedPlanarMatchingEquiv`). |
| [`BoundedCaps.lean`](Papers/arxiv_2509_10868/BoundedCaps.lean) | `BoundedOn`, `BoundedStrictly`, bijection `capDiagramOnIccEquiv` with `TauCeti.PlanarMatching`, bounded Catalan counts (`card_capDiagramOnIcc`, `card_strictlyBoundedCapDiagram`, `card_boundedCapDiagram`), `exists_strictlyBounded_capDiagram_matches`, Eq. `(1.8)` ($f = (2, 4)$), and $C_3 = 5$. |
| [`TallyAndMoves.lean`](Papers/arxiv_2509_10868/TallyAndMoves.lean) | `tally`, `tallyReal`, continuity and limits at $\pm\infty$, EVT separation corollaries (`exists_localExtremum_between_zeros`, `exists_localMin_between_localMax`, `exists_localMax_between_localMin`), `IsZigzag`, Lemma 2.2 (`cross_sub_dot_Ioo_eq_tally_sub`), `IsPotentialMove`, `IsLegalMove`, `potentialMoves`, `legalMoves`, `potentialMovesStar`, Eq. `(2.5)`, Examples 2.1 and 2.3. |
| [`CatalanRecursion.lean`](Papers/arxiv_2509_10868/CatalanRecursion.lean) | `barWeight`, `matchingSetHalf`, Lemma 2.4 (`matchingSetBarEquivHalf`, `card_matchingSetHalf_eq`), `matchingSetAt`, `leftSplitWeight`, `rightSplitWeight`, `matchingSetStrictlyBounded`, Lemma 2.5 repaired (`matchingSetAtEquivSplit`, `card_matchingSetAt_eq`, `matchingSetAt_nonempty`). |
| [`LocalExtrema.lean`](Papers/arxiv_2509_10868/LocalExtrema.lean) | `localMaxSet`, `localMinSet`, `slopePosSet`, `slopeNegSet`, `localMax`, `localMin`, `slopePos`, `slopeNegOn`, Lemma 2.12 (`supp_eq_localMax_union_slopePos`, `supportInterval_dots_eq_localMin_union_slopeNegOn`), `card_localMax_eq_card_localMin`, `card_localMin_eq_one_iff_shiftEq_kostantWeight`, Lemma 2.13 repaired, and Proposition 1.4 (`card_potentialMovesStar_le`, `card_potentialMovesStar_eq_iff`). |
| [`CatalanBound.lean`](Papers/arxiv_2509_10868/CatalanBound.lean) | Lemma 2.6 (`legalMove_of_mem_matchingSetAt`), Corollary 2.7 repaired (`mem_matchingSet_iff_legalMove_from_half`), Theorem 2.8 (`matchingSet_eq_union`, `card_matchingSet_recursion`), Lemma 2.9 repaired (`card_matchingSet_leftSplit_le`, `card_matchingSetStrictlyBounded_rightSplit_le`), `card_matchingSet_le_catalan`, Example 2.10 (`card_matchingSet_standardWeight`), and Example 2.11 (`example211Weight`). |
| [`MainTheorem.lean`](Papers/arxiv_2509_10868/MainTheorem.lean) | Lemma 2.4 bound (`card_matchingSetHalf_le_catalan`), Theorem 1.3 (`card_matchingSet_eq_catalan_iff`, `card_matchingSet_le_catalan_and_eq_iff`), Remark 2.14 (`potentialMoves_nonempty`, `card_matchingSet_kostantWeight`, `atypicality_add_one_le_card_matchingSet`, `atypicality_add_one_lt_card_matchingSet_of_one_lt_card_localMin`, `card_matchingSet_eq_atypicality_add_one_iff`), and Example 2.15 (`example215_matchingSet_supp_eq`, `example215_matchingSet_card`). |
| [`Errata.lean`](Papers/arxiv_2509_10868/Errata.lean) | Counterexamples under standard Lean axioms for all five verified formalization notes in [Formalization Notes](#formalization-notes). |

## Source-to-Lean Correspondence

| Paper item (`FinalCat.tex`) | Lean declaration(s) in `Papers.arxiv_2509_10868` |
|:--- |:--- |
| Definition 1.1 & $C_3 = 5$ (L217–253) | `catalan`, `card_capDiagramOnIcc`, `card_capDiagramOnIcc_three` |
| Eq. `(1.4)` Fundamental Recurrence (L255) | `catalan_succ_one_indexed` |
| Remark 1.2 Bounded Catalan count (L271–273) | `boundedPlanarMatchingEquiv`, `card_boundedPlanarMatching`, `card_boundedCapDiagram`, `card_strictlyBoundedCapDiagram` |
| Eq. `(1.8)` $f = (2, 4)$ (L376–377) | `twoFourWeight`, `matchingSet_two_four_eq`, `card_matchingSet_two_four` |
| Theorem 1.3 Main Catalan bound & equality (L379–380, L693–701) | `card_matchingSet_le_catalan`, `card_matchingSet_eq_catalan_iff`, `card_matchingSet_le_catalan_and_eq_iff` |
| Proposition 1.4 Bound on $\lvert\operatorname{PM}^* f\rvert$ (L382, L685–691) | `card_potentialMovesStar_le`, `card_potentialMovesStar_eq_iff` |
| EVT separation facts (L383–387) | `exists_localExtremum_between_zeros`, `exists_localMin_between_localMax`, `exists_localMax_between_localMin`, `finite_tallyReal_zeros`, `card_localMax_eq_card_localMin` |
| Example 2.1 $f = (1, 2, 3, 7, 9)$ (L418–452, L516–517) | `example21Weight`, `example21_tally_values`, `example21_potentialMoves`, `example21_legalMoves` |
| Lemma 2.2 Counting crosses minus dots (L481–485) | `cross_sub_dot_Ioo_eq_tally_sub` |
| Eq. `(2.5)` Potential moves via zeroes of $\mathtt{T}_f$ (L510–511) | `image_potentialMoves_eq_setOf`, `image_potentialMoves_eq_filter` |
| Example 2.3 $f = (1, 4, 5, 7)$ (L520–526, repaired) | `example23Weight`, `example23_tally_three`, `example23_not_isLegalMove_zero`, `example23_not_isLegalMove_two`, `example23_potentialMoves`, `example23_legalMoves` |
| Lemma 2.4 Bijection $\flat\bar f \to \flat_{1/2} f$ (L536–539) | `matchingSetBarEquivHalf`, `card_matchingSetHalf_eq`, `card_matchingSetHalf_le_catalan` |
| Lemma 2.5 / Eq. `(2.8)` Product bijection (L554–558, repaired) | `matchingSetAtEquivSplit`, `card_matchingSetAt_eq` |
| Lemma 2.6 Legal move from $\flat_{1/2} f$ to $\flat_i f$ (L559–570) | `legalMove_of_mem_matchingSetAt` |
| Corollary 2.7 Legal-move generation of $\flat f$ (L572–573, repaired) | `mem_matchingSet_iff_legalMove_from_half` |
| Theorem 2.8 Catalan-type recursion (L575–582) | `matchingSet_eq_union`, `disjoint_matchingSetHalf_matchingSetAt`, `pairwiseDisjoint_matchingSetAt`, `card_matchingSet_eq_sum`, `card_matchingSet_recursion` |
| Lemma 2.9 Upper bounds on split factors (L589–591, repaired) | `card_matchingSet_leftSplit_le`, `card_matchingSetStrictlyBounded_rightSplit_le` |
| Example 2.10 Alternating weight $p = (2, 4, \dots, 2r)$ (L593–597) | `potentialMoves_standardWeight`, `leftSplitWeight_standardWeight`, `card_matchingSetStrictlyBounded_rightSplit_standardWeight`, `card_matchingSet_standardWeight` |
| Example 2.11 $f = (2, 3)$ (L599–602) | `example211Weight`, `example211_legalMoves_empty`, `example211_potentialMoves`, `example211_matchingSet_supp_eq`, `example211_matchingSetHalf_supp_eq`, `example211_matchingSetAt_two_supp_eq` |
| Lemma 2.12 Disjoint unions Eqs. `(2.9)`–`(2.10)` (L614–667) | `supp_eq_localMax_union_slopePos`, `disjoint_localMax_slopePos`, `supportInterval_dots_eq_localMin_union_slopeNegOn`, `disjoint_localMin_slopeNegOn` |
| Lemma 2.13 Strict bound $\lvert\operatorname{PM} f\rvert \le r - 1$ (L671–684, repaired) | `card_potentialMoves_le_pred_of_slopePos_nonempty`, `card_potentialMoves_le_pred_of_slopeNegOn_nonempty` |
| Remark 2.14 Kostant lower bound & equality (L702–706) | `atypicality_add_one_le_card_matchingSet`, `atypicality_add_one_lt_card_matchingSet_of_one_lt_card_localMin`, `card_matchingSet_kostantWeight`, `card_matchingSet_eq_atypicality_add_one_iff` |
| Example 2.15 Enumeration of $\flat (2, 3, 5, 7)$ (L707–724, repaired) | `example215Weight`, `example215_potentialMoves`, `example215_matchingSetHalf_supp_eq`, `example215_matchingSetAt_one_supp_eq`, `example215_matchingSetAt_two_supp_eq`, `example215_matchingSetAt_four_supp_eq`, `example215_matchingSet_supp_eq`, `example215_matchingSet_card` |

## Formalization Notes

Source: Ian M. Musson, *Catalan numbers and a conjecture on the maximum composition length of a Kac module* (`arXiv:2509.10868`, compiled source `FinalCat.tex`).

Five minor local discrepancies were identified in the compiled source text during formalization. Each is formally demonstrated by a counterexample theorem proved under standard Lean axioms in [`Papers/arxiv_2509_10868/Errata.lean`](Papers/arxiv_2509_10868/Errata.lean) and repaired without affecting the main results (`Theorem 1.3`, `Proposition 1.4`, `Theorem 2.8`, `Remark 2.14`).

### 1. `Example 2.3` (`FinalCat.tex:522`) — Left endpoints printed instead of move indices, and duplicate $\operatorname{PM}$

- **Source statement**: For $f = (1, 4, 5, 7)$ ($a = 7$), the text prints $\operatorname{PM} = \{0, 2, 6\}$ and repeats $\operatorname{PM} = \{6\}$ (for legal moves).
- **Note**: By Eqs. `(2.2)`–`(2.4)` (`FinalCat.tex:498, 501, 508`), $\operatorname{PM} f$ and $\operatorname{LM} f$ are subsets of $\{1, \dots, r\}$ indexing moves $b = a + 1 - 2i$. For $f = (1, 4, 5, 7)$, the sets $\{0, 2, 6\}$ and $\{6\}$ are the left endpoints $b = 8 - 2i$ rather than the index sets $\operatorname{PM} f = \{1, 3, 4\}$ and $\operatorname{LM} f = \{1\}$, and the second set is $\operatorname{LM} f$ rather than $\operatorname{PM} f$.
- **Formal counterexamples**: `Papers.arxiv_2509_10868.erratum1_potentialMoves_ne_source`, `Papers.arxiv_2509_10868.erratum1_legalMoves_ne_source`.
- **Amended statements**: `Papers.arxiv_2509_10868.example23_potentialMoves`, `Papers.arxiv_2509_10868.example23_legalMoves` in `TallyAndMoves.lean`.

### 2. Eq. `(2.7)`, `Lemma 2.5` / Eq. `(2.8)`, `Lemma 2.9`, and `Example 2.10` (`FinalCat.tex:551, 555, 590, 596`) — Half-open interval $(b, a_r]$ and unrestricted $\flat f_{R,i}$

- **Source statements**: Eq. `(2.7)` (`FinalCat.tex:551`) defines $f_{R,i}^{-1}(\times) = f^{-1}(\times) \cap (b, a_r]$. `Lemma 2.5` (`FinalCat.tex:555`) states a bijection $\flat f_i \leftrightarrow \flat f_{L,i} \times \flat f_{R,i}$, `Lemma 2.9` (`FinalCat.tex:590`) states $|\flat f_{R,i}| \le C_{i-1}$, and `Example 2.10` (`FinalCat.tex:596`) states $|\flat p_{R,i}| = C_{i-1}$.
- **Note**:
  1. Including $a_r$ in $(b, a_r]$ adds one extra $\times$ to $f_{R,i}$: for $f = (2, 4)$ and $i = 2$ ($b = 1$, $a_2 = 4$), $(1, 4] \cap \{2, 4\} = \{2, 4\}$ has atypicality $2 \ne i - 1 = 1$, contradicting $\# f_{R,i} = i - 1$ (`FinalCat.tex:586`). The intended domain is the open interval $(b, a_r)$.
  2. Even on the open interval $(b, a_r)$, the unrestricted matching set $\flat f_{R,i}$ allows caps extending outside $(b, a_r)$ (violating the outer cap $D = (b, a_r)$, as noted in the prose at `FinalCat.tex:584`). For $f = (2, 4)$ and $i = 2$, $f_{R,2} = (2)$ has $|\flat f_{R,2}| = |\{(1), (2)\}| = 2 > C_1 = 1$, whereas $|\flat_2 (2, 4)| = 1 \ne 1 \cdot 2 = |\flat f_{L,2}| \cdot |\flat f_{R,2}|$.
- **Formal counterexamples**: `Papers.arxiv_2509_10868.erratum2_source_rightSplit_atypicality_counterexample`, `Papers.arxiv_2509_10868.erratum2_unrestricted_lemma25_lemma29_counterexample`.
- **Amended statements**: Define $f_{R,i}$ on $(b, a_r)$ (`rightSplitWeight`) and restrict its matching set to cap diagrams strictly bounded under $D = (b, a_r)$ (`matchingSetStrictlyBounded`). With this definition, `matchingSetAtEquivSplit`, `card_matchingSetAt_eq` (`CatalanRecursion.lean`), `card_matchingSetStrictlyBounded_rightSplit_le`, and `card_matchingSetStrictlyBounded_rightSplit_standardWeight` (`CatalanBound.lean`) hold universally and yield the exact Catalan recursion and bound.

### 3. `Corollary 2.7` (`FinalCat.tex:572-573`) — Omitted $f(b) = \cdot$ and $i = 1/2$ conditions

- **Source statement**: $\flat f = \{ g \in F \mid \text{there is a legal move } h \to g \text{ for some } h \in \flat_{1/2} f \}$.
- **Note**:
  1. Without requiring $f(b) = \cdot$ (equivalently $i \in \operatorname{PM} f$), a legal move from $h \in \flat_{1/2} f$ can leave $\flat f$: for $f = (2, 3)$ and $h = (1, 3) \in \flat_{1/2} f$, the move $b = 2, a = 3$ is legal on $h$ and yields $g = (1, 2) \notin \flat f$.
  2. Without including the identity move $i = 1/2$ (i.e., $g \in \flat_{1/2} f$), non-identity legal moves from $\flat_{1/2} f$ do not cover $\flat_{1/2} f$ itself: for $f = (1)$, $f \in \flat f$ is not of the form $h^a_b$ for any $h \in \flat_{1/2} f$ and $b < a$ with a legal move on $h$.
- **Formal counterexamples**: `Papers.arxiv_2509_10868.erratum3_corollary27_rhs_not_subset_lhs`, `Papers.arxiv_2509_10868.erratum3_corollary27_lhs_not_subset_rhs`.
- **Formalized statement**: `Papers.arxiv_2509_10868.mem_matchingSet_iff_legalMove_from_half` in `CatalanBound.lean`: $g \in \flat f$ iff either $g \in \flat_{1/2} f$ or there exist $i \in \operatorname{PM} f$ and $h \in \flat_{1/2} f$ such that $(b, a_r)$ is a legal move on $h$ with $g = h^{a_r}_b$.

### 4. `Lemma 2.13(b)` and proof of `Proposition 1.4` (`FinalCat.tex:674, 687`) — Global $f_-$ versus $f_- \cap \mathbb{I}$

- **Source statements**: `Lemma 2.13(b)` (`FinalCat.tex:674`) states that $|\operatorname{PM} f| \le r - 1$ whenever $f_+ = \emptyset$ and $f_- \ne \emptyset$; the proof of `Proposition 1.4` (`FinalCat.tex:687`) correspondingly assumes $f_+ = f_- = \emptyset$.
- **Note**: By definition (`FinalCat.tex:610`), $f_- = \{ b \in \mathbb{Z} \mid \mathtt{T}_f'(b) = -1 \}$, which always contains every $b \ge a_r + 1$ and every $b \le a_1 - 2$, so $f_-$ is nonempty for every weight function $f \in F$ (including the standard alternating weight $p = (2, 4, \dots, 2r)$ for every $r \ge 1$, which has $f_+ = \emptyset$ and $|\operatorname{PM} p| = r > r - 1$). The intended condition (matching the proof at `FinalCat.tex:680`, which chooses $c \in \mathbb{I}$ maximal with $\mathtt{T}_f'(c) = -1$) is $f_- \cap \mathbb{I} \ne \emptyset$ in `Lemma 2.13(b)` and $f_- \cap \mathbb{I} = \emptyset$ in the proof of `Proposition 1.4`.
- **Formal counterexample**: `Papers.arxiv_2509_10868.erratum4_lemma213b_counterexample` (and `LocalExtrema.lean:lemma213b_unrestricted_counterexample`).
- **Amended statements**: `Papers.arxiv_2509_10868.card_potentialMoves_le_pred_of_slopeNegOn_nonempty` and `Papers.arxiv_2509_10868.card_potentialMovesStar_eq_iff` in `LocalExtrema.lean`.

### 5. `Example 2.15` (`FinalCat.tex:709, 715, 717, 721`) — Move-index notation and misattributed legal move for `0134`

- **Source statement**: For $f = (2, 3, 5, 7)$ ($a = 7$), the text writes $b \in \operatorname{PM} = \{0, 4, 6\}$ and $M^7_a g$ (`FinalCat.tex:709`), places `0134` in row $M^7_4$, column `0137` (`FinalCat.tex:715`), colors `0134` red in row $M^7_0$, column `1347` (`FinalCat.tex:717`), and writes "However `0134` $\in \flat f$ because `0137` $\to$ `0134` is a legal move" (`FinalCat.tex:721`).
- **Note**:
  1. As in `Example 2.3`, $\{0, 4, 6\}$ is the set of left endpoints $b = 8 - 2i$ rather than the index set $\operatorname{PM} f = \{1, 2, 4\}$, and $M^7_a g$ is a misprint for $M^7_b g$.
  2. For $h = (0, 1, 3, 7)$, the open interval $(4, 7) = \{5, 6\}$ contains zero $\times$ and two $\cdot$, so `0137` $\to$ `0134` ($M^7_4$) is neither a potential move nor a legal move. Conversely, for $h = (1, 3, 4, 7)$, the interval $(0, 7) = \{1, 2, 3, 4, 5, 6\}$ has pattern $\times \cdot \times \times \cdot \cdot$ with nonnegative partial sums $1, 0, 1, 2, 1, 0$, so `1347` $\to$ `0134` ($M^7_0$) is a legal move producing $(0, 1, 3, 4) \in \flat_4 f$. Thus $|\flat_2 f| = 3$ and $|\flat_4 f| = 2$; the total set of $19$ matching weights in $\flat (2, 3, 5, 7)$ is unchanged.
- **Formal counterexample**: `Papers.arxiv_2509_10868.erratum5_example215_counterexample`.
- **Amended enumeration**: `Papers.arxiv_2509_10868.example215_matchingSetAt_two_supp_eq`, `example215_matchingSetAt_four_supp_eq`, `example215_matchingSet_supp_eq`, `example215_matchingSet_card`, and `example215_mem_0134_via_legalMove` in `MainTheorem.lean`.

## Source & Attribution

- **Title**: *Catalan numbers and a conjecture on the maximum composition length of a Kac module*
- **Author(s)**: Ian M. Musson
- **Copyright**: Copyright © 2025 Ian M. Musson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.10868 (`arXiv:2509.10868v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
