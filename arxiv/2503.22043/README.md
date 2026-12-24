# Shuffle Squares and Ordered Nest-Free Graphs (`arXiv:2503.22043`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of *Shuffle squares and ordered nest-free graphs*
by Jarosław Grytczuk, Bartłomiej Pawlik, and Andrzej Ruciński (`arXiv:2503.22043`, revised
2025-11-29, arXiv update 2025-12-02).

## Formalization Notes

The notes below record two mathematical statement discrepancies encountered while formalizing
*Shuffle squares and ordered nest-free graphs* by Jarosław Grytczuk, Bartłomiej Pawlik, and
Andrzej Ruciński (`arXiv:2503.22043`, revised 2025-11-29, arXiv update 2025-12-02, source file
`Shuffle_Squares_final.tex`), together with their compiling Lean 4 counterexamples and sharp
repaired characterizations proved under standard Lean axioms in `namespace Papers.arxiv_2503_22043`.

---

### 1. Boundary Parity Condition in Section 3.2, Corollary 1

- **Source location**: `Shuffle_Squares_final.tex`,
  Section 3.2 ("Words with separated ones"), Corollary 1 and Equation (3.4), lines 982–992 of
  `arXiv:2503.22043`.
- **Source statement**: An even binary word
  $$W = \mathtt{10}^{a_1}\mathtt{10}^{a_2}\mathtt{10}^{a_3}\mathtt{10}^{a_4}$$
  with $a_i \ge 0$ ($i = 1, 3, 4$) and $a_2 \ge 1$ is a shuffle square if and only if
  $$a_3 + a_2 - a_1 \ge 0 \quad \text{and} \quad a_4 \ge a_3 - a_2 - a_1.$$
- **Note**: When $a_3 = 0$ and $a_4$ is odd, the two inequalities in Equation (3.4) are necessary
  for $W$ to be a shuffle square, but not sufficient:
  1. In the alternating-ones analysis on line 992 of the proof, when $a_4 > a_3 - a_2 - a_1$ and
     $a_3 = 0$, the upper bound $\min(a_3 + a_2 - a_1, a_3, a_4)$ equals $0$, so the claimed strict
     inequality $\max(0, a_3 - a_2 - a_1) < \min(a_3 + a_2 - a_1, a_3, a_4)$ becomes equality
     $0 = 0$. Hence $r_3 = 0$ is the unique integer in the interval. Because $W$ is an even word,
     $a_1 + a_2 + a_3 + a_4$ is even; for $a_3 = 0$ and odd $a_4$, $a_3 + a_2 - a_1 \equiv a_4
     \equiv 1 \pmod 2$, so $r_3 = 0$ cannot satisfy $r_3 \equiv a_3 + a_2 - a_1 \pmod 2$ and no
     alternating-ones perfect twins exist (`hasAlternatingOnesTwins_one_zero_four_iff`).
  2. On line 988 of the proof, perfect twins in which the first twin takes the first two
     $\mathtt{1}$'s and the second twin takes the last two $\mathtt{1}$'s exist if and only if
     $a_1 \le a_3$ and $a_2 + a_3 \le a_1 + a_4$ (`hasConsecutiveOnesTwins_iff`), since the excess
     $a_1 + a_4 - a_2 - a_3$ is even and can be absorbed by $(a_1 + a_4 - a_2 - a_3)/2$ loops at the
     final $\mathtt{0}$-run; for instance, $(a_1, a_2, a_3, a_4) = (0, 1, 0, 3)$ yields
     $W = \mathtt{11011000}$ with perfect twins $\mathtt{1100}$ even though
     $a_2 + a_3 = 1 < 3 = a_1 + a_4$ (`consecutive_twins_strict_ineq_witness`). Checking the third
     $\mathtt{1}$-assignment pattern ($\mathtt{1001}$, where the outer two $\mathtt{1}$'s form one
     twin and the middle two $\mathtt{1}$'s form the other) likewise requires $a_4$ to be even when
     $a_3 = 0$. Consequently, when $a_3 = 0$ and $a_4$ is odd, $W$ is a shuffle square if and only
     if $a_1 = 0$ and $a_2 \le a_4$.
- **Lean counterexamples (`Papers/arxiv_2503_22043/SeparatedOnesCorollaries.lean`)**:
  Both counterexamples satisfy every standing and local assumption of Corollary 1 ($W$ is a binary
  even word of the form $\mathtt{10}^{a_1}\mathtt{10}^{a_2}\mathtt{10}^{a_3}\mathtt{10}^{a_4}$ with
  $a_1, a_3, a_4 \ge 0$, $a_2 \ge 1$, $a_1 \le a_2 + a_3$, and $a_3 \le a_1 + a_2 + a_4$):
  - `cor_one_counterexample_one`: $(a_1, a_2, a_3, a_4) = (1, 2, 0, 3)$, i.e.
    $W = \mathtt{1010011000}$ (length $10$, four $\mathtt{1}$'s, six $\mathtt{0}$'s,
    $a_3 + a_2 - a_1 = 1 \ge 0$, $a_4 = 3 \ge -3 = a_3 - a_2 - a_1$), which is not a shuffle
    square (`¬ IsShuffleSquare (sepOnesWord ![0, 1, 2, 0, 3])`).
  - `cor_one_counterexample_two`: $(a_1, a_2, a_3, a_4) = (0, 3, 0, 1)$, i.e.
    $W = \mathtt{11000110}$ (length $8$, four $\mathtt{1}$'s, four $\mathtt{0}$'s,
    $a_3 + a_2 - a_1 = 3 \ge 0$, $a_4 = 1 \ge -3 = a_3 - a_2 - a_1$), which is not a shuffle
    square (`¬ IsShuffleSquare (sepOnesWord ![0, 0, 3, 0, 1])`).
- **Sharp repaired characterization (`Papers/arxiv_2503_22043/SeparatedOnesCorollaries.lean`)**:
  - `isShuffleSquare_one_zero_four_repaired_iff`: for all $a_1, a_2, a_3, a_4 \in \mathbb{N}$ with
    $a_2 \ge 1$ and $a_1 + a_2 + a_3 + a_4$ even, `sepOnesWord ![0, a₁, a₂, a₃, a₄]` is a shuffle
    square if and only if
    $$a_1 \le a_2 + a_3, \quad a_3 \le a_1 + a_2 + a_4, \quad \text{and} \quad
      (a_3 = 0 \land a_4 \text{ odd} \implies a_1 = 0 \land a_2 \le a_4).$$
  - `isShuffleSquare_one_zero_four_iff_of_pos_or_even`: whenever $a_3 \ge 1$ or $a_4$ is even, the
    original two-inequality equivalence of Corollary 1 holds without modification.

---

### 2. Initial Even Prefixes of the Kolakoski Word and Question 1 (Section 6.1)

- **Source location**: `Shuffle_Squares_final.tex`,
  Section 6.1 ("Doubly binary words"), lines 2075–2080 of `arXiv:2503.22043`.
- **Source statement**: Lines 2075–2078 state that for the Kolakoski word
  $K = \mathtt{122112122122112112212112122112112\dots}$, *"The first two even prefixes of $K$ are
  $\mathtt{12211212}$ and $\mathtt{1221121221221121}$, and neither is a shuffle square (the largest
  twins in either prefix leave out each just two gaps)"*, followed by Question 1 (lines 2079–2080):
  *"Is there at least one prefix of the Kolakoski sequence which is a shuffle square?"*
- **Note**:
  1. Among nonempty prefixes of $K$ of length $n \le 16$, the even words occur at lengths
     $n \in \{4, 8, 16\}$ (`isEvenWord_infPrefix_kolakoskiWord_le_sixteen_iff`): the length-$4$
     prefix $K[1..4] = \mathtt{1221}$ is already an even word (two $\mathtt{1}$'s and two
     $\mathtt{2}$'s), so the first two nonempty even prefixes have lengths $4$ ($\mathtt{1221}$)
     and $8$ ($\mathtt{12211212}$), each having deletion distance $2$.
  2. The third nonempty even prefix, of length $16$,
     $$K[1..16] = \mathtt{1221121221221121},$$
     is in fact a shuffle square: partitioning $\{0, \dots, 15\}$ into the disjoint $0$-indexed
     supports
     $$I = \{0, 1, 2, 3, 5, 6, 10, 12\} \quad \text{and} \quad
       J = \{4, 7, 8, 9, 11, 13, 14, 15\}$$
     extracts identical subwords $K_I = K_J = \mathtt{12212121}$. In particular, Question 1 has an
     affirmative answer at prefix length $16$.
- **Lean declarations (`Papers/arxiv_2503_22043/DoublyBinary.lean`)**:
  - `kolakoskiRunPrefix_eq_infPrefix` and `kolakoskiRunPrefix_eq_wordOfRunLengths`: verify the
    self-defining run-length fixed-point property of `kolakoskiWord : ℕ → Bool` (encoding
    $\mathtt{1} \mapsto \text{true}$, $\mathtt{2} \mapsto \text{false}$).
  - `isEvenWord_infPrefix_kolakoskiWord_le_sixteen_iff`: for $n \le 16$,
    `IsEvenWord (List.infPrefix kolakoskiWord n) ↔ n = 0 ∨ n = 4 ∨ n = 8 ∨ n = 16`.
  - `deletionDist_infPrefix_kolakoskiWord_four` and
    `deletionDist_infPrefix_kolakoskiWord_eight`: the length-$4$ ($\mathtt{1221}$) and length-$8$
    ($\mathtt{12211212}$) prefixes are even non-shuffle-squares with deletion distance $2$.
  - `isShuffleSquare_infPrefix_kolakoskiWord_sixteen` and
    `exists_pos_isShuffleSquare_infPrefix_kolakoskiWord`: prove
    `IsShuffleSquare (List.infPrefix kolakoskiWord 16)` and
    `∃ n, 1 ≤ n ∧ IsShuffleSquare (List.infPrefix kolakoskiWord n)`.

## Source & Attribution

- **Title**: *Shuffle squares and ordered nest-free graphs*
- **Author(s)**: Jarosław Grytczuk, Bartłomiej Pawlik, Andrzej Ruciński
- **Copyright**: Copyright © 2025 Jarosław Grytczuk, Bartłomiej Pawlik, Andrzej Ruciński (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.22043 (`arXiv:2503.22043v2`; revised 2025-11-29, arXiv update 2025-12-02); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Foundations

All proved definitions, lemmas, propositions, theorems, corollaries, remarks, and concrete examples
from Sections 1–6 of `arXiv:2503.22043` (`Shuffle_Squares_final.tex`)
are formalized in `namespace Papers.arxiv_2503_22043` under standard Lean axioms
(`propext`, `Classical.choice`, and `Quot.sound`), with no external pillar axioms:

- **Carriers**: Words over an alphabet $\mathbb{A}$ are modeled as `List α`, infinite words as
  `ℕ → α` (`List.infPrefix`, `TauCeti.thueMorse`), twin supports as disjoint subsets
  `Finset (Fin w.length)`, canonical shuffle-square and deletion/cutting-distance carriers
  (`Combinatorics.IsShuffleSquare`, `Combinatorics.shuffleDeletionDist`,
  `Combinatorics.shuffleCuttingDist`) via `PaperLib.Combinatorics.Words.ShuffleSquare`, and
  ordered run multigraphs with loops and parallel edges via Mathlib's `Graph α β` on the run index
  order `Fin (runs w).length`.
- **Conjectures & conditional implications**: The four conjectures posed in Sections
  1.2, 6.2, and 6.3 (`Combinatorics.HeHuangNamThaperConjecture`,
  `Combinatorics.BukhSqrtDeletionConjecture`, `Combinatorics.CuttingDistanceConjecture`, and
  `Combinatorics.KaryCuttingDistanceConjecture`) are formalized as `Prop` definitions in
  `PaperLib.Combinatorics.Words.ShuffleSquare`. Conditional consequences—such as the asymptotic
  density-one bound for deletion distance at most $2$
  (`tendsto_deletionDist_le_two_of_heHuangNamThaperConjecture`) and the specialization from $k$-ary
  to binary cutting distance (`Combinatorics.KaryCuttingDistanceConjecture.cuttingDistanceConjecture`)—assume
  the corresponding conjecture explicitly as a hypothesis. Problem 1 in Section 6.1 (characterizing
  all doubly binary even words that are not shuffle squares) is an open research problem; Section
  6.1's `IsDoublyBinaryWord` carrier, its complete Thue–Morse prefix characterization
  (`isShuffleSquare_infPrefix_thueMorse_iff`), and its Kolakoski prefix analysis
  (`DoublyBinary.lean`) are proved under standard Lean axioms.
- **Additional result, not in the paper**: In §6.3, Conjecture 4 asks whether $k$ cuts suffice
  for every even word on $k$ letters. `Papers.arxiv_2503_22043.not_karyCuttingDistanceConjecture`
  refutes the imported statement: some length-512 even word using all eight letters needs more
  than eight cuts. This does not settle the binary Conjecture 3. The counting idea also appears
  in an [unreviewed model-generated comment on ProbXiv](https://probxiv.com/problems/more-variations-on-shuffle-squares-3).
  The Lean proof gives a finite argument: extend any 488-letter prefix by correcting parity and
  ensuring full support. The resulting $8^{488}$ words outnumber the at most
  $8^{256} 2^{512} 513^{18}$ codes for a shuffle square root, its position mask and nine slices.
- **Statement discrepancies (`## Formalization Notes`)**: Two statement discrepancies in `arXiv:2503.22043` are
  documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`:
  1. **Section 3.2, Corollary 1**: when $a_3 = 0$ and $a_4$ is odd, the two
     stated inequalities in Equation (3.4) do not suffice (`cor_one_counterexample_one`,
     `cor_one_counterexample_two`); the exact equivalence adding
     $a_3 = 0 \land \mathrm{Odd}(a_4) \implies a_1 = 0 \land a_2 \le a_4$
     is proved in `isShuffleSquare_one_zero_four_repaired_iff`.
  2. **Section 6.1, Kolakoski prefixes and Question 1**: the first two nonempty even prefixes of
     the Kolakoski word have lengths $4$ ($\mathtt{1221}$) and $8$ ($\mathtt{12211212}$) with
     deletion distance $2$, while the third even prefix of length $16$
     ($\mathtt{1221121221221121}$) is a shuffle square (`isShuffleSquare_infPrefix_kolakoskiWord_sixteen`),
     answering Question 1 affirmatively (`exists_pos_isShuffleSquare_infPrefix_kolakoskiWord`).

---

## Section-to-Module Mapping

| Paper Section | Source Content | Lean Module |
|:--- |:--- |:--- |
| Shared Foundation | Twins, shuffle squares, deletion/cutting distances $g(W)$, $g(n)$, $c(W)$, Equation (1.1), and Conjectures 1–4 | `PaperLib/Combinatorics/Words/ShuffleSquare.lean` |
| Umbrella | Re-exports all paper modules | `Papers/arxiv_2503_22043.lean` |
| Sec. 1.1–1.2, Sec. 3 | Word powers, blocks, avoidability, runs, run support/indexing, dull words | `Papers/arxiv_2503_22043/Words.lean` |
| Sec. 1.1–1.2, Sec. 1.4 | Monotone twins, swapping, $(g,h)$-rewiring, left-shifting, canonical twins, Examples 1 and 4 (Figs. 1–2) | `Papers/arxiv_2503_22043/CanonicalTwins.lean` |
| Sec. 2.1, Sec. 4 | Ordered multigraphs `Graph α β`, nests, nest-free multigraphs, left/right degrees, weight-matrix realization, Lemma 1 (path-union-cycle parity) | `Papers/arxiv_2503_22043/NestFreeGraph.lean` |
| Sec. 2.1 | Twins matching, quotient run multigraph, canonical support reconstruction, Proposition 1 (graphic characterization), `wordOfRuns` | `Papers/arxiv_2503_22043/GraphicCharacterization.lean` |
| Sec. 2.2 | Example 5 (ternary benchmark), Example 6 (twelve-bit binary non-shuffle-square), Example 7 (thirty-bit binary shuffle square) | `Papers/arxiv_2503_22043/GraphicExamples.lean` |
| Sec. 3.1 | Shuffle squares with $\le 3$ runs, Proposition 2 ($4$ runs), Remark 1 (cyclic rotations), and Proposition 3 ($5$ runs) | `Papers/arxiv_2503_22043/EasyPieces.lean` |
| Sec. 3.2 | Separated-ones words (Equation (3.1)), degree-split system (Equation (3.2)), Proposition 4, Remark 2, $m=1$, Example 8, $m=2$ (Equation (3.3)) | `Papers/arxiv_2503_22043/WordsWithSeparatedOnes.lean` |
| Sec. 3.2 | Corollary 1 (Equation (3.4)) & boundary repair, Examples 9–11, Remark 3, Corollary 2 | `Papers/arxiv_2503_22043/SeparatedOnesCorollaries.lean` |
| Sec. 1.3, Sec. 4 | Examples 2–3, Observations 1–2, Proposition 5, Theorem 1, Corollary 3, odd $(\mathtt{1001})^n$ | `Papers/arxiv_2503_22043/OddAbba.lean` |
| Sec. 5 | Run-length words and Equation (5.1), Proposition 6 ($g(O_{m, r}) \le 23$), $O_{47, 24}$, Claim 1, decreasing-tail benchmark examples | `Papers/arxiv_2503_22043/DeletionDistance.lean` |
| Sec. 6.1 | Verified queue-automaton certificates, doubly binary words, Thue–Morse prefixes, Kolakoski prefixes & Question 1 | `Papers/arxiv_2503_22043/DoublyBinary.lean` |
| Sec. 1.2, Sec. 6.2–6.4 | Parity bijections, conditional density theorem (Conjecture 2), cutting distance $c(W)$ (Conjectures 3–4), reverse shuffle squares, alignment-free necessity, 2-cut Necklace-Splitting bound | `Papers/arxiv_2503_22043/OpenProblems.lean` |
| Sec. 6.3, Conjecture 4 (additional result) | Finite counting refutation for eight letters | `Papers/arxiv_2503_22043/CuttingCount.lean` |

---

## Highlights of Main Formalized Results

- **Canonical twins (`CanonicalTwins.lean`)**: Every pair of twins $(I, J)$ in $W$ can be
  transformed via pairwise swapping, $(g, h)$-rewiring, and left-shifting into canonical twins of
  the same cardinality and subword (`exists_isCanonicalTwins_of_isTwins`), characterized within
  each run $U$ by contiguous prefix/middle/suffix intervals for $I \cap U$, $J \cap U$, and
  $U \setminus (I \cup J)$ (`isCanonicalTwins_iff_runSupport_intervals`).
- **Ordered nest-free graphic characterization (`NestFreeGraph.lean`,
  `GraphicCharacterization.lean`)**: Proposition 1 (`isShuffleSquare_iff_exists_isShuffleSquareGraph`)
  proves that $W$ is a shuffle square if and only if there exists an ordered nest-free multigraph on
  `Fin (runs w).length` joining only runs of equal letter whose vertex degrees match `runLen w`.
  Lemma 1 (`even_cycle_of_isNestFree_path_union_cycle`) proves that when an ordered nest-free graph
  is the edge-disjoint union of a spanning alternating path and a single cycle, the cycle has even
  length.
- **Few runs and separated ones (`EasyPieces.lean`, `WordsWithSeparatedOnes.lean`,
  `SeparatedOnesCorollaries.lean`)**: Complete characterizations for $\le 3$, $4$, and $5$ runs;
  existence of a shuffle-square cyclic rotation for every even $4$-run word; the linear system
  equivalence (`hasAlternatingOnesTwins_iff_nonempty_sepOnesDegreeSplit`) and uniqueness of
  alternating-ones twin words (`sepOnesTwinWord`) for separated-ones words; the sharp $m = 2$,
  $a_0 = 0$ characterization (`isShuffleSquare_one_zero_four_repaired_iff`); and Corollary 2
  (`isShuffleSquare_of_one_eq_one_zero_le_two`).
- **Odd ABBA Theorem (`OddAbba.lean`)**: Theorem 1 (`not_isShuffleSquare_abbaWord`) proves via the
  graphic characterization, König's odd-cycle theorem, cut-parity analysis, and the path-union-cycle
  parity lemma that no alternating $(2n+1)$-run even binary word
  $\mathtt{1}^{a_1}\mathtt{0}^{b_1}\cdots\mathtt{0}^{b_n}\mathtt{1}^{a_{n+1}}$ whose $\mathtt{0}$-run
  lengths admit no equal-sum bipartition is a shuffle square, yielding Corollary 3
  (`not_isShuffleSquare_abbaConstZero`, `not_isShuffleSquare_wordPow_one_zero_one_odd`), resolution
  of the odd ABBA problem (`not_isShuffleSquare_wordPow_abba_odd`), and Proposition 5
  (`isShuffleSquare_of_zero_eq_two_one_le_two`) classifying even words with $\mathtt{0}$-runs of
  length $2$ and $\mathtt{1}$-runs of length at most $2$.
- **Deletion distance, doubly binary words, cutting distance, and reverse shuffle squares
  (`DeletionDistance.lean`, `DoublyBinary.lean`, `OpenProblems.lean`)**: The decreasing odd-run
  lower bound `min_length_le_deletionDist_wordOfRunLengths` (Equation (5.1)), Proposition 6
  (`deletionDist_oddRunWord_le`, proving $g(O_{m, r}) \le 23$ for all odd $m \ge 2r - 1$), Claim 1
  (`not_isShuffleSquare_wordOfRunLengths_of_odd_head_decreasing`), the Thue–Morse prefix theorem
  (`isShuffleSquare_infPrefix_thueMorse_iff`), the Kolakoski length-$16$ shuffle square
  (`isShuffleSquare_infPrefix_kolakoskiWord_sixteen`), the $\le 4$-run cutting-distance bound
  (`cuttingDist_le_one_of_length_runs_le_four`), exact cutting-distance benchmarks $c(P) = 2$ and
  $c(\mathtt{122231113332}) = 3$, alignment-free run-multigraph necessity for reverse shuffle
  squares (`exists_isAlignmentFree_graph_of_isReverseShuffleSquare`), and the discrete
  Necklace-Splitting bound `reverseCuttingDist_le_two_of_isEvenWord`.
