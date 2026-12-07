# Sequential Apportionment from Stationary Divisor Methods (`arXiv:2512.20686v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies and typographical notes encountered while formalizing the compiled manuscript `jones-wilson-arxiv2.tex` of `arXiv:2512.20686v2` (*Sequential Apportionment from Stationary Divisor Methods*, Michael A. Jones, Brittany Ohlinger, and Jennifer Wilson). Each mathematical discrepancy below is paired with a machine-checked Lean 4 counterexample on the paper's apportionment carriers inside `namespace Papers.arxiv_2512_20686`.

---

### 1. Reversed Vote-Ordering Inequality (Section 2, `arXiv:2512.20686v2`)

- **Source statement**: Section 2 assumes that parties are ordered so that "$p_i \ge p_j$ if $i > j$."
- **Note**: The inequality direction $i > j$ describes non-decreasing vote totals, whereas tie-breaking in favor of smaller indices ("the party with the smallest index $i$, that is, the party with the most votes"), Theorem 1 ("$p_1 \ge p_i$ for $i = 2$ to $n$"), Proposition 2 ("$p_i > p_j$ and hence $i < j$"), and Section 3 ($p_1 > p_2$) all use non-increasing vote order ($p_i \ge p_j$ for $i < j$). Under a strictly increasing vote vector such as $\mathbf{p} = (1, 3)$, Adams' method starts with party $2$ rather than $(1, 2, \dots)$, party $2$ receives consecutive seats under D'Hondt, and $S_1(2, \mathbf{p}) > S_0(2, \mathbf{p})$ lexicographically.
- **Formalization & verification**: All general theorems use `Antitone p` ($i \le j \implies p_j \le p_i$) or `StrictAnti p`. The failure under reversed ordering is verified by `erratum_reversed_vote_order` in `Papers/arxiv_2512_20686/Examples.lean`.

### 2. Divisor Upper Bound at Zero Seats (Section 2.1, Definition 6, `arXiv:2512.20686v2`)

- **Source statement**: Section 2.1 rewrites $a_i - 1 + c \le p_i / d \le a_i + c$ as $\max_i \frac{p_i}{a_i + c} \le d \le \min_i \frac{p_i}{a_i - 1 + c}$.
- **Note**: When $a_i = 0$ and $0 \le c < 1$, the quantity $a_i - 1 + c = c - 1$ is negative, so dividing by $a_i - 1 + c$ reverses the inequality and makes $\frac{p_i}{a_i - 1 + c} < 0 < \max_j \frac{p_j}{a_j + c}$ (and when $a_i - 1 + c = 0$, the denominator vanishes). In Definition 6, the rounding-rule lower bound $f(a_i) \le p_i / d$ applies only for $a_i \ge 1$ with $a_i - 1 + c > 0$ (and requires $c > 0$ or $h \ge n$ so denominators $a_i + c$ are positive).
- **Formalization & verification**: `IsDivisorApportionment` (`Papers/arxiv_2512_20686/Defs.lean`) guards $a_i = 0$ versus $1 \le a_i$, and `seqApportCount_isDivisorApportionment` (`GeneralMethods.lean`) proves the equivalence under $0 < c \lor n \le h$. The negative-denominator failure at $a_i = 0$ is verified on $\mathbf{p} = (32, 14), c = 1/2, h = 1$ by `erratum_divisor_bound_zero_seat` (`Examples.lean`).

### 3. Prefix Upper Bound and Cut-Point Interval Inclusion in Proposition 5 (Section 3 and Appendix, `arXiv:2512.20686v2`)

- **Source statement**: For coprime $p_1 > p_2$, Proposition 5(1) states that a periodic block sequence $1^{k_1} 2 \cdots 1^{k_{p_2}} 2 1^{p_1 - \sum k_j}$ corresponds to a stationary divisor method ($c \in [0, 1]$) if and only if $1 \le k_1 \le \lfloor p_1 / p_2 \rfloor$ and $\lfloor (i' - i) p_1 / p_2 \rfloor \le k_{i+1} + \cdots + k_{i'} \le \lfloor (i' - i) p_1 / p_2 \rfloor + 1$ for $1 \le i < i' \le p_2$. Its Appendix proof claims that whenever these two conditions hold, the cut-point interval lies inside $[0, 1]$.
- **Note**:
  1. The two gap conditions ensure that the cut-point interval is a nonempty subset of $[0, \infty)$, so some $c \ge 0$ generates the sequence, but they do **not** bound the left endpoint of the interval by $1$: for $p_1 = 7, p_2 = 3$ and $(k_1, k_2, k_3) = (2, 3, 2)$, both gap conditions hold (with $\sum k_j = 7 \le p_1$), yet the cut-point interval equals $[5/4, 6/4)$, which is disjoint from $[0, 1]$. Necessary and sufficient realizability by $c \in [0, 1]$ requires adding the prefix upper bounds $\sum_{j \le i} k_j \le \lfloor i p_1 / p_2 \rfloor$ for $1 \le i \le p_2$ (which are equivalent to the left endpoint of the cut-point interval being $\le 1$).
  2. Even when $c \in [0, 1]$ exists, the cut-point interval itself need not be a subset of $[0, 1]$: for $p_1 = 7, p_2 = 3$ at $c = 1$, $(k_1, k_2, k_3) = (2, 2, 3)$ has cut-point interval $[1, 5/4) \not\subseteq [0, 1]$.
- **Formalization & verification**: `exists_cutPoint_twoPartySeq_iff` (`TwoPartyStructure.lean`) proves the repaired equivalence for $c \in [0, 1]$, `exists_nonneg_cutPoint_twoPartySeq_of_satisfiesGapBounds` proves realization by $c \ge 0$ under the two gap conditions alone, and `gapBounds_counterexample_seven_three` and `gapInterval_not_subset_unit_seven_three` (`TwoPartyStructure.lean`) verify both $(7, 3)$ counterexamples.

### 4. $p_2 = 1$ Case in Theorem 4 and Interval Typo in Section 4.1 (`arXiv:2512.20686v2`)

- **Source statement**: In the Appendix proof of Theorem 4, the manuscript writes $p_1 = a p_2 + b$ with $0 < b < p_2$. In Section 4.1, the prose prints $\left[\frac{\ell}{p_1 - p_2}, \frac{\ell}{p_1 - p_2}\right)$ before defining $A = \{0, \frac{1}{p_1 - p_2}, \dots, \frac{p_1 - p_2 - 1}{p_1 - p_2}\}$.
- **Note**: When $p_2 = 1$ and $p_1 > 2$, Euclidean division has remainder $b = 0$, so $0 < b < p_2$ does not hold, though constancy and distinctness on $\left[\frac{\ell}{p_1 - 1}, \frac{\ell + 1}{p_1 - 1}\right)$ for $0 \le \ell < p_1 - 1$ remain valid because $k_1 = \ell + 1$. In Section 4.1, $\left[\frac{\ell}{p_1 - p_2}, \frac{\ell}{p_1 - p_2}\right)$ is a typographical slip for $\left[\frac{\ell}{p_1 - p_2}, \frac{\ell + 1}{p_1 - p_2}\right)$.
- **Formalization & verification**: Proved for all $0 \le \ell < p_1 - p_2$ and all coprime $0 < p_2 < p_1$ (including $p_2 = 1$) in `twoParty_constant_intervals`, `seqApport_twoParty_const_on_Ico`, and `seqApport_twoParty_strictAnti_intervals` (`TwoPartyClassification.lean`).

### 5. Right-Endpoint Denominator and $\ell'$ Formula in Theorem 5 (Section 3, `arXiv:2512.20686v2`)

- **Source statement**: Theorem 5 states that if $k_i$ satisfy the gap bounds of Proposition 5, the corresponding cut point lies in $\left[\frac{\ell}{p_1 - p_2}, \frac{\ell + 1}{p_1 + p_2}\right)$ where $\ell = \nu p_2 + \ell'$, $\nu = k_1 - 1$, and $\ell' = \max_{i_j \in S} \{ p_2 j - (i_j - 1) b \}$ for $S = \{ i_j \mid k_{i_j} = \lfloor p_1 / p_2 \rfloor + 1,\; 2 \le i_j \le p_2 \}$.
- **Note**:
  1. The right-endpoint denominator $p_1 + p_2$ is a typographical slip for $p_1 - p_2$ (for $p_1 = 16, p_2 = 7, \ell = 1$, $[1/9, 2/23) = \emptyset$).
  2. When $\ell' = 0$, $\max_{i_j \in S} \{ p_2 j - (i_j - 1) b \}$ can be negative or taken over an empty set: for $p_1 = 16, p_2 = 7$ at $c = 0$, $S = \{5\}$ ($j = 1, i_1 = 5, b = 2$) gives $7(1) - 4(2) = -1$ whereas $\ell' = 0$; for $p_1 = 7, p_2 = 3$ at $c = 0$, $k = (1, 2, 2)$ gives $S = \emptyset$ whereas $\ell' = 0$. Clamping below at $0$ ($\ell' = \max(\{0\} \cup \{p_2 j - (i_j - 1) b\})$) and including the prefix upper bound from Item 3 recovers $\ell \le p_1 - p_2$ and $c \in [0, 1] \cap [\ell / (p_1 - p_2), (\ell + 1) / (p_1 - p_2))$ across all cases.
- **Formalization & verification**: Amended in `twoParty_backwards` and verified by `backwards_erratum_denom_sixteen_seven`, `backwards_erratum_neg_sixteen_seven`, and `backwards_erratum_empty_seven_three` (`TwoPartyClassification.lean`).

### 6. Loop Bound, Counter Reset, and Pair-Sum Index in Algorithm 1 and Theorem 6 (Section 4, `arXiv:2512.20686v2`)

- **Source statement**: In Algorithm 1, the inner loop runs `j = 1` to $\frac{n(n + 1)}{2}$ and resets $n_k = 0$ inside the `j` loop; in the proof of Theorem 6, the total number of entries is written $\sum_{i \ne j} \frac{p_i + p_j}{\gcd(p_1, \dots, p_n)} = (n - 1) \cdot \frac{p_1 + \cdots + p_n}{\gcd(p_1, \dots, p_n)}$.
- **Note**: There are $\binom{n}{2} = \frac{n(n - 1)}{2}$ two-party sequences ($i < j$), the counters $n_k$ are initialized once per outer seat step before scanning all pairs, and summing unordered pairs once corresponds to $\sum_{i < j}$ (whereas ordered pairs $i \ne j$ sum to $2(n - 1) P$).
- **Formalization & verification**: Formalized over $i < j$ in `liftHeadCount`, `liftAlgorithm`, `sum_length_pairPeriodLists`, and `liftAlgorithm_eq_seqApportPrefix` (`MultiPartyLifting.lean`).

### 7. Distinct Votes, Positive Period Counts, Periodic Block Form, and Intersection with $[0, 1]$ in Theorem 7 (Section 4, `arXiv:2512.20686v2`)

- **Source statement**: Theorem 7 states that a periodic $n$-party sequence $S$ of period $Q$ with period counts $q_i$ ($q_i > q_j$ for $i < j$) corresponds to a stationary divisor method if and only if every relabeled pairwise subsequence $S'_{i, j}$ ($i < j$) satisfies the gap conditions from Proposition 5 on $(q_i / \gcd(q_i, q_j), q_j / \gcd(q_i, q_j))$ and the cut-point intervals have nonempty intersection, in which case $S$ corresponds to all $c$ in that intersection.
- **Note**:
  1. Applying Proposition 5 and its cut-point interval across every pair $i < j$ requires all $n$ parties to appear ($q_i > 0$, since $q_n = 0$ would make $p_2 = 0$ and render Proposition 5 vacuous while no positive vote vector realizes $S$) and strictly decreasing counts $q_i > q_j$ (when $q_i = q_j$, the denominator vanishes and $S'_{i, j}$ is the alternating sequence $1, 2, 1, 2, \dots$ for all $c \in [0, 1]$).
  2. Each $S'_{i, j}$ must have the periodic block form of Section 3 on reduced counts $(q_i / \gcd(q_i, q_j), q_j / \gcd(q_i, q_j))$, and the intersection of the pairwise cut-point intervals must have nonempty intersection **with $[0, 1]$** (as shown in Item 3 for $n = 2, \mathbf{p} = (7, 3)$, where the interval can be $[5/4, 6/4)$ disjoint from $[0, 1]$ or $[1, 5/4)$ extending past $1$).
- **Formalization & verification**: Formalized without known votes from period counts `periodCount S Q` in `exists_votes_cutPoint_seqApport_iff_pairwise` and `seqApport_periodCount_eq_of_mem_inter` (via vote proportionality `eq_smul_periodCount_of_seqApport_eq`), extended to general antitone period counts with ties in `exists_votes_cutPoint_seqApport_iff_pairwise_antitone` and `seqApport_periodCount_eq_of_mem_inter_antitone` (with fixed-vote counterparts `exists_cutPoint_seqApport_iff_pairwise`, `exists_cutPoint_seqApport_iff_pairwise_antitone`, and `seqApport_eq_of_pairwise_twoPartySeq_iff`), and accompanied by counterexamples `characterization_errata_counterexample` and `characterization_inter_not_subset_Icc_counterexample` (`MultiPartyCharacterization.lean`).

## Source & Attribution

- **Title**: *Sequential Apportionment from Stationary Divisor Methods* (typeset as *Sequential Apportionments from Stationary Divisor Methods* in the LaTeX manuscript)
- **Author(s)**: Michael A. Jones, Brittany Ohlinger, Jennifer Wilson
- **Copyright**: Copyright © 2026 Michael A. Jones, Brittany Ohlinger, Jennifer Wilson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.20686 (`arXiv:2512.20686v2`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory provides a complete Lean 4 formalization of `arXiv:2512.20686v2` (`jones-wilson-arxiv2.tex`) inside `namespace Papers.arxiv_2512_20686`. Every compiled definition, lemma, proposition, theorem, corollary, algorithm, and worked mathematical example in Sections 2–5 is proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms or unproved hypotheses.

Parties are indexed `0`-based by `Fin n` (`[NeZero n]`) in non-increasing vote order `Antitone p` (`i < j → p j ≤ p i`), with `0`-indexed seat steps `t : ℕ`. Several minor typographical and boundary-condition discrepancies in the compiled `v2` manuscript were encountered and repaired during formalization, each accompanied by a machine-checked counterexample on the canonical apportionment carriers; see `## Formalization Notes` for details.

## Module Overview & Source Correspondence

| Lean Module | Source Section (`jones-wilson-arxiv2.tex`) | Principal Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2512_20686/Defs.lean` | Section 2, Definitions 1–6 | `stationaryBeats`, `stationaryWinner`, `seqApport`, `seqApportPrefix`, `seqApportCount`, house monotonicity `seqApportCount_mono`, homogeneity `seqApport_smul`, `FavorsLargeParties`, `IsRoundingRule`, `stationaryRounding`, `IsDivisorApportionment` |
| `Papers/arxiv_2512_20686/GeneralMethods.lean` | Section 2 | Theorem 1 & Corollary 1 (`seqApport_adams_lt`, `seqApport_adams_add`, `seqApportPrefix_adams_add`, `seqApportCount_adams_eq`, `seqApportCount_adams_add`), Proposition 1 (`favorsLargeParties_stationary`), Proposition 2 (`seqApport_antitone_cutPoint`, `seqApportPrefix_antitone_cutPoint`, `seqApport_dhondt_le_le_adams`), divisor equivalence & Proposition 3 (`seqApportCount_isDivisorApportionment`, `isDivisorApportionment_mul_period_iff`, `seqApportCount_mul_period`), Theorem 2 (`seqApport_periodic`, `seqApport_minimalPeriod`), Proposition 4 (`not_periodic_of_irrational_ratio`) |
| `Papers/arxiv_2512_20686/TwoPartyStructure.lean` | Section 3, first half | Two-party vote vectors (`twoPartyVotes`, `twoPartyNatVotes`), Lemma 1 (`twoParty_no_two_in_a_row`), periodic block words (`twoPartyWord`, `twoPartySeq`), gap conditions (`SatisfiesGapBounds`, `gapInterval`), Proposition 5 (`seqApport_twoParty_eq_twoPartySeq_iff`, `twoParty_gap_formulas`, `exists_cutPoint_twoPartySeq_iff`, `exists_twoPartySeq_of_seqApport`), Theorem 3 (`twoParty_amax`) |
| `Papers/arxiv_2512_20686/TwoPartyClassification.lean` | Section 3, second half | Proposition 6 (`twoParty_diff_one`), Theorem 4 (`twoParty_constant_intervals`, `seqApport_twoParty_const_on_Ico`, `seqApport_twoParty_strictAnti_intervals`), Corollary 2 (`twoParty_corsimple`), Proposition 7 (`twoParty_sum_eq_iff_cutPoint_eq_one`), Corollary 3 (`twoParty_dhondt`), Corollary 4 (`ncard_twoParty_seqApport`), Theorem 5 (`twoParty_backwards`), general non-coprime reduction (`seqApport_twoParty_div_gcd`, `ncard_twoParty_seqApport_general`) |
| `Papers/arxiv_2512_20686/MultiPartyLifting.lean` | Section 4, consistency & lifting | Subset and Balinski–Young complement consistency (`seqApportPrefix_filter_mem`, `seqApportCount_subset_eq`, `consistency_compl`), pairwise extraction (`extractPair_seqApport`), Algorithm 1 (`liftAlgorithm`), Theorem 6 (`liftPick?_eq_some_seqApport`, `liftAlgorithm_eq_seqApportPrefix`, `liftRun_empties_lists`), uniqueness from pairwise projections (`eq_of_extractPair_eq`, `seqApport_eq_of_extractPair_eq`) |
| `Papers/arxiv_2512_20686/MultiPartyCharacterization.lean` | Section 4, characterization | Proposition 8 (`no_two_between_of_lt_votes`, `no_two_before_next_seat_of_lt_votes`), Theorem 7 (`periodCount`, `eq_smul_periodCount_of_seqApport_eq`, `exists_votes_cutPoint_seqApport_iff_pairwise`, `seqApport_periodCount_eq_of_mem_inter`, `exists_votes_cutPoint_seqApport_iff_pairwise_antitone`, `seqApport_eq_of_pairwise_twoPartySeq_iff`, `exists_cutPoint_seqApport_iff_pairwise`, `exists_cutPoint_seqApport_iff_pairwise_antitone`) |
| `Papers/arxiv_2512_20686/Counting.lean` | Section 4.1 | Rational endpoint sets (`endpointSet`) and Lemma 2 (`inf'_endpointSet_eq`, `biInter_endpointSet_tuple`), Theorem 8 (`ncard_seqApport_eq_one_add_card_endpointUnion`, `ncard_seqApport_eq_inclusion_exclusion`, `ncard_seqApport_eq_sum_powersetCard`), Corollary 5 (`ncard_seqApport_antitone_eq_distinct_subset`), multi-party counting examples (`(16, 11, 7)`, `(25, 17, 13, 5)`, `(27, 25, 17, 9)`) |
| `Papers/arxiv_2512_20686/Examples.lean` | Worked examples across Sections 2–5 | Worked examples on `(32, 14)`, Hill–Huntington geometric-mean non-periodicity on `(23, 4)` (`hillHuntington_twentyThree_four_not_periodic_twentySeven`, `hillHuntington_twentyThree_four_not_periodic`), `(16, 7)` table, `(7a + 2, 7)` jump positions, `(16, 11, 7)` lifted 34-seat sequence, `(27, 25, 17, 9)` 10-seat comparison, and counterexamples for `## Formalization Notes` |
