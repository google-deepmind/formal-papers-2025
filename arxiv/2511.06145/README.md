# Extremal Poker Hand Rankings (`arXiv:2511.06145v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christopher Williamson, *"Extremal poker hand rankings: why the standard 52 card deck and a 3044 card deck are special"*, `arXiv:2511.06145v1`.

## Formalization Notes

Reference source: Christopher Williamson, *"Extremal poker hand rankings: why the standard 52 card deck and a 3044 card deck are special"*, `arXiv:2511.06145v1` (`poker_arxiv.tex`).

### 1. High-Card (`HC`) Frequency Tie at `r = 5` and `r = 6`

- **Compiled location**: Section 3, p. 2 (`poker_arxiv.tex:74`).
- **Source statement**: Defining `h_0` to rank above `h_1` strictly when `freq_r(h_0) < freq_r(h_1)` (on the standing domain `r ≥ 5` of Figure 1's caption), Section 3 states:
  > *"To reduce clutter in the diagram, we omit HC and SF hands, as these are always the lowest (resp., highest) ranking hand types (note that when $r=5$, every FL is also a SF)."*
- **Discrepancy under the standing assumptions (`r ≥ 5`)**: While `SF` is strictly the rarest hand type for all `r ≥ 6` (tying only with `FL` at `r = 5`, as noted in the parenthetical), `HC` is **not** strictly the lowest-ranking hand type at `r = 5` or `r = 6`. By the pigeonhole principle (`7 > r`), every 7-card hand drawn from `4r` cards with `r ≤ 6` contains at least two cards of the same rank, so every 7-card hand contains `1P`:
  - At `r = 5`, `freq_5(1P) = freq_5(HC) = \binom{20}{7} = 77,520`.
  - At `r = 6`, `freq_6(1P) = freq_6(HC) = \binom{24}{7} = 346,104`.
  Strict dominance of every other hand type over `HC` (`freq_r(h) < freq_r(HC)` for all `h ≠ HC`) holds if and only if `r ≥ 7`.
- **Lean counterexamples & adjusted formulation** (`Papers/arxiv_2511_06145/FrequencyRankings.lean`):
  - `freq_five_onePair_eq_highCard`: `freq 5 .onePair = freq 5 .highCard ∧ freq 5 .onePair = 77520`.
  - `erratum_highCard_not_strictly_lowest_five`: `¬ freqBeats 5 .highCard .onePair`.
  - `freq_six_onePair_eq_highCard`: `freq 6 .onePair = freq 6 .highCard ∧ freq 6 .onePair = 346104`.
  - `erratum_highCard_not_strictly_lowest_six`: `¬ freqBeats 6 .highCard .onePair`.
  - `erratum_highCard_lowest_counterexample`: `∃ r : ℕ, 5 ≤ r ∧ ∃ h : HandType, h ≠ .highCard ∧ ¬ freqBeats r .highCard h`.
  - Adjusted formulation: `freqBeats_highCard_iff` proves `(∀ h : HandType, h ≠ .highCard → freqBeats r .highCard h) ↔ 7 ≤ r` for `5 ≤ r`, and `canonicalFreqBeats` (`Defs.lean`) explicitly breaks the `r = 5, 6` end-point ties by placing `HC` strictly lowest and `SF` strictly highest (`canonicalFreqBeats_eq_freqBeats_iff` shows `canonicalFreqBeats r = freqBeats r ↔ 7 ≤ r` for `5 ≤ r`).

## Source & Attribution

- **Title**: *Extremal poker hand rankings: why the standard 52 card deck and a 3044 card deck are special*
- **Author(s)**: Christopher Williamson
- **Copyright**: Copyright © 2025 Christopher Williamson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.06145 (`arXiv:2511.06145v1`); arXiv math.HO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, table entry, figure classification, fact, observation, footnote claim, closed-form polynomial, and asymptotic equivalence in `poker_arxiv.tex` (`arXiv:2511.06145v1`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2511_06145`, with no extra axioms, no `sorry`, and no unverified hypotheses. Uncompiled `\iffalse`-guarded draft blocks in the source TeX are excluded; see `## Formalization Notes` for the Section 3 (`r = 5, 6`) high-card tie discrepancy and its sharp `r ≥ 7` repair.

## Formalized Results

1. **Deck, Hands & Inclusive Frequencies (`Defs.lean`, `StraightCounting.lean`, `ProfileCounting.lean`, `FlushCounting.lean`)**
   - Generalized `4r`-card deck (`4` suits, `Fin r` ranks, `deck_card_count_13`, `deck_card_count_761`), `SevenCardHands r` of cardinality `(4 * r).choose 7`, inclusive five-card containment (`ContainsHand`) including `4X ⊆ 2P` and royal flushes as straight flushes (`IsRoyalFlush`, Footnote 1), `freq`, `freqBeats`, `canonicalFreqBeats`, `showdownFreq`, `showdownBeats`, and `iterShowdownBeats`, together with intended-domain non-vacuity (`sevenCardHands_nonempty_of_ge_two`, `exists_containsHand_of_ge_five`).
   - Exact counting of `k`-element straight-containing rank subsets (`k = 5, 6, 7`), uniform rank-multiplicity shape counting (`HasShape c₄ c₃ c₂ c₁`), unique-suit flush decomposition, `r = 5` equivalence `FL = SF` (`420`), and `∑ h, freq r h > (4 * r).choose 7` (`r ≥ 5`).

2. **Table 2 Closed Forms & Asymptotics (`ExactFormulas.lean`)**
   - Exact Table 2 formulas for `SF (r ≥ 6)`, `ST (r ≥ 8)`, `4X`, `FH`, `3X`, `2P`, `1P`, `FL`, and the `NO` inclusion-exclusion identity (`nothingCount_table2`, `nothingCount_table2_sets` via `noPairCount`), together with `5040`-scaled integer polynomials and `Asymptotics.IsEquivalent Filter.atTop` for all Table 2 rows.

3. **Figure 1 Classification & Facts 1–3 (`FrequencyRankings.lean`)**
   - Impossibility of `ST`, `FL`, and `SF` for `r < 5` (`freq_impossible_of_lt_five`), minimum-frequency property of `SF` for `r ≥ 5` (`freq_straightFlush_le_of_ge_five`), and complete 10-regime strict ranking classification for all `r ≥ 5` (`freqRanking_five` .. `freqRanking_ge_761`, unified in `freqRanking_all`).
   - Short-deck (`r = 9`) flush-over-full-house (`shortDeck_flush_beats_fullHouse`), standard-deck (`r = 13`) ranking, and sharp `↔` and `IsLeast` threshold characterizations of Fact 1 (`307`), Fact 2 (`761`), and Fact 3 (`761` stability and `r = 760` sharpness).
   - Exact `r = 5, 6` high-card tie counterexamples (`freq r .onePair = freq r .highCard`) and sharp `7 ≤ r` repair (`freqBeats_highCard_iff`, `canonicalFreqBeats_eq_freqBeats_iff`).

4. **Showdown Frequencies, Paradoxes & Dynamics (`ShowdownAtoms.lean`, `ShowdownTableAndParadox.lean`, `ShowdownDynamics.lean`)**
   - 22-atom Boolean partition (`HandAtom`) of `SevenCardHands r` and closed-form `atomCount r a` valid for all `r : ℕ`.
   - Exact Table 1 showdown frequencies and rankings for short-deck (`r = 9`) and standard (`r = 13`) poker, short-deck Gadbois paradox (`1P > 2P`, `3X > FH`, and `715,584` improving hands vs `607,200` staying at `3X`), and `IsLeast` minimality of `r = 13` (excluding `HC`) and `r = 23` (all hands).
   - Footnote 3 iterated showdown dynamics: alternating 2-cycles (`r = 9`, `13`, `35`), finite convergence (`r = 23`, `r = 760`), unconditional stabilization `iterShowdownBeats r (freqBeats r) n = freqBeats r` for all `r ≥ 761` and all `n : ℕ` (`Filter.atTop`), and Table 2 `Asymptotics.IsEquivalent Filter.atTop` showdown asymptotics (`showdownFreq_isEquivalent`, `showdownFreq_canonicalFreqBeats_isEquivalent`).

## Module Map

| File | Contents |
|:--- |:--- |
| [`Papers/arxiv_2511_06145.lean`](Papers/arxiv_2511_06145/) | Barrel re-export of all submodules |
| [`Defs.lean`](Papers/arxiv_2511_06145/Defs.lean) | Deck, hand types, inclusive containment, frequency, and showdown definitions |
| [`StraightCounting.lean`](Papers/arxiv_2511_06145/StraightCounting.lean) | Straight-containing rank subset counts (`k = 5, 6, 7`) and double counting |
| [`ProfileCounting.lean`](Papers/arxiv_2511_06145/ProfileCounting.lean) | Rank-multiplicity profile counting and rank-hand frequency formulas |
| [`FlushCounting.lean`](Papers/arxiv_2511_06145/FlushCounting.lean) | Flush decomposition, `freq_flush`, `freq_straightFlush`, royal flushes, and `r = 5` `FL = SF` |
| [`ExactFormulas.lean`](Papers/arxiv_2511_06145/ExactFormulas.lean) | Table 2 closed forms, `NO` inclusion-exclusion, polynomials, and asymptotics |
| [`ShowdownAtoms.lean`](Papers/arxiv_2511_06145/ShowdownAtoms.lean) | 22-atom partition of `SevenCardHands r` and master showdown sum |
| [`FrequencyRankings.lean`](Papers/arxiv_2511_06145/FrequencyRankings.lean) | Figure 1 (all 10 regimes + `r < 5`), Facts 1–3, special decks, and Section 3 formalization note |
| [`ShowdownTableAndParadox.lean`](Papers/arxiv_2511_06145/ShowdownTableAndParadox.lean) | Table 1 (`r = 9, 13`), Gadbois paradox, and `r = 13`, `r = 23` minimality |
| [`ShowdownDynamics.lean`](Papers/arxiv_2511_06145/ShowdownDynamics.lean) | Footnote 3 cycles/convergence, `r ≥ 761` stabilization, showdown asymptotics |
