# Formalization of *Winning Probabilities of Balanced and Nontransitive $n$-tuples of Dice*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Joshua E. Rooney, *Winning Probabilities of Balanced and Nontransitive $n$-tuples of Dice* (`arXiv:2505.21950v1`, May 28, 2025).

## Formalization Notes

Source: Joshua E. Rooney, *Winning Probabilities of Balanced and Nontransitive $n$-tuples of Dice* (`arXiv:2505.21950v1`).

### 1. Strict inequality in central-word definition excludes `m_n = 1` (Definition 2.2, `bndice-winnings.tex:315-317`)

- **Source statement** (Definition 2.2, `bndice-winnings.tex:316`, `arXiv:2505.21950v1`):
  A $(m_1, m_2, \dots, m_n)$-word $\sigma$ is called *central* if there exist positive integers $i, j$ with $1 \le i < j \le |\sigma|$ such that $\sigma(k) = A_n$ if and only if $i \le k \le j$.
- **Note**:
  Because $i$ and $j$ are required to satisfy the strict inequality $i < j$, the interval $[i, j]$ contains $j - i + 1 \ge 2$ indices, forcing $m_n \ge 2$ and excluding $m_n = 1$. However, Observation 2.3 (`bndice-winnings.tex:321-323`) replaces $A_n^{m_n}$ by $A_n^\ell$ for *any* positive integer $\ell \ge 1$ and states that $\sigma_{\text{new}}$ is again a central word, and Lemma 3.2 (`bndice-winnings.tex:345-358`) likewise allows any positive integer $m_n \ge 1$.
- **Lean counterexample**:
  - `Papers.arxiv_2505_21950.IsStrictCentralWord` formalizes the literal strict condition `i < j`.
  - `Papers.arxiv_2505_21950.not_isStrictCentralWord_of_count_eq_one` proves under standard Lean axioms that no word in which the final letter occurs once satisfies `IsStrictCentralWord`.
  - `Papers.arxiv_2505_21950.strictCentral_erratum_example` exhibits the concrete 3-die word `[0, 2, 1] : List (Fin 3)` (i.e., $A_1 A_3 A_2$, with $(m_1, m_2, m_3) = (1, 1, 1)$), showing it satisfies `IsCentralWord` (with $i = j = 1$ in 0-based indexing) and fails `IsStrictCentralWord`.
- **Formalization**:
  Relaxing $1 \le i < j \le |\sigma|$ to $1 \le i \le j \le |\sigma|$ (`Papers.arxiv_2505_21950.IsCentralWord`) accommodates all $m_n \ge 1$, makes Observation 2.3 true for every positive integer $\ell \ge 1$ (`Papers.arxiv_2505_21950.splitCentralWord_isCentralWordOfType`), and coincides with `IsStrictCentralWord` whenever $m_n \ge 2$ (`Papers.arxiv_2505_21950.isStrictCentralWord_iff_isCentralWord_of_two_le`).

## Source & Attribution

- **Title**: *Winning Probabilities of Balanced and Nontransitive n-tuples of Dice*
- **Author(s)**: Joshua Rooney
- **Copyright**: Copyright © 2025 Joshua Rooney (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.21950 (`arXiv:2505.21950v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **External citations proved directly**:
  - The Bogdanov–Komisarski upper bound (Theorem 1.5) and the Niven rationality classification ($\pi_n \in \mathbb{Q} \iff n = 4$ for $n \ge 3$) are proved in full from standard Lean axioms in `PaperLib/Probability/NontransitiveDice/KomisarskiBound.lean`.
  - The three-die central word lemma (Lemma 3.1, originally Lemma 16 of Kim, Kim, Lee, Lim, and So, 2024) is proved constructively in `Papers/arxiv_2505_21950/CentralWordConstruction.lean`.
- **Minor source discrepancy repaired**: Section 2 (Definition 2.2, `bndice-winnings.tex:316`) defines central words using strict `1 ≤ i < j ≤ |\sigma|`, which unintentionally excludes $m_n = 1$ (including the $\ell = 1$ case of Observation 2.3). Replacing `i < j` with `i ≤ j` (`IsCentralWord`) repairs this boundary case while preserving equivalence for $m_n \ge 2$; see `## Formalization Notes`.
- **Open future-work problem**: Section 5 (Problem 5.1, `bndice-winnings.tex:604-606`) states an open research problem posed by Kim et al. (2024) asking to characterize all realizable side-count tuples $(m_1, \dots, m_n)$, which the paper leaves for future work.

## Module Map

### Shared Mathematical Infrastructure
- `PaperLib/Probability/NontransitiveDice/Defs.lean`: `PMF`, `UniformDie`, `MultisetDie`, pairwise winning probability (`winProb`), cyclic indexing (`diceCyclicNext`, `diceCyclicPrev`), `IsBalancedDice`, `IsNontransitiveDice`, `IsBalancedNontransitiveDice`, `diceWinProb`.
- `PaperLib/Probability/NontransitiveDice/KomisarskiBound.lean`: `komisarskiBound` ($\pi_n$), special values and strict monotonicity, Niven rationality classification (`komisarskiBound_mem_range_ratCast_iff`), and the Bogdanov–Komisarski upper bound (`IsBalancedDice.diceWinProb_le_komisarskiBound`).

### Paper Modules (`Papers.arxiv_2505_21950`)
- `Papers/arxiv_2505_21950.lean`: root export module importing all six submodules below.
- `Papers/arxiv_2505_21950/RationalBounds.lean`: `rooneyHalfIndex`, `rooneyParityExp`, `rooneyPi`, `rooneyOptParam`, `RooneyProbIneqs`, Lemma 4.3 (`rooneyLowerMax_rooneyOptParam_lt_half`), Lemma 4.4 (`rooneyUpperMin_rooneyOptParam_eq_rooneyPi`), and Lemma 3.3 (`exists_rat_rooneyProbIneqs` for $n \ge 3$).
- `Papers/arxiv_2505_21950/ParameterBridge.lean`: integer side-count and central-word type parameter constructions for $n = 3$ (`exists_central_params_three`), $n = 4$ (`exists_central_params_four`), and $n \ge 5$ (`exists_central_params_of_five_le`).
- `Papers/arxiv_2505_21950/DiceWords.lean`: order invariance (`UniformDie.mapFaces`, `strictMono_winProb_mapFaces`), Steinhaus–Trybula consecutive dice (`IsSteinhausTrybulaDice`), multiwords (`IsMultiWord`, `wordWinCount`, `wordWinProb`, `wordToDice`, `diceToWord`), central words (`IsCentralWord`, `IsStrictCentralWord`, `IsCentralWordOfType`), and Observation 2.3 (`splitCentralWord_isCentralWordOfType`, `splitCentralWord_preserves_winProb`).
- `Papers/arxiv_2505_21950/CentralWordConstruction.lean`: `wordCyclicCount`, `InView`, Observation 4.2 (`transposition_observation_case1..3`), Lemma 3.1 (`kklls_central_word_exists`), and Lemma 3.2 (`exists_centralWord_wordWinCount`).
- `Papers/arxiv_2505_21950/MainTheorem.lean`: `bogdanov_komisarski_bound` (Theorem 1.5), `main_theorem_nat` and `main_theorem` (Theorem 1.2), `kklls_triple_theorem` (Theorem 1.3), and `mem_realizableWinProbs_iff_rat`, `winning_probability_lub`, `winning_probability_lub_four_le` (Problem 1.4).
- `Papers/arxiv_2505_21950/Examples.lean`: concrete formalizations of Figures 1–4 (`efronDice`, `modEfronDice`, `firstBalNontranDice`, `secondBalNontranDice`), the 5-tuple central word (`fiveTupleCentralWord`), and the §4.1 transposition examples (`transpoBaseWord`, `transpoCase1Word`–`transpoCase3Word`).

## Source-to-Lean Correspondence

| Paper Reference (`bndice-winnings.tex`) | Lean Declaration(s) | Notes |
|:--- |:--- |:--- |
| Definition 1.1 (§1, `L67–73`), `w` (`L126–128`) | `IsBalancedDice`, `IsNontransitiveDice`, `IsBalancedNontransitiveDice`, `diceWinProb` | Defined in `PaperLib/Probability/NontransitiveDice/Defs.lean` |
| Figure 1 (`L75–124`) | `efronDice`, `efronDice_isBalancedNontransitive`, `efronDice_tupleWinProb` | Repeated/zero faces modeled via `MultisetDie ℕ` (`2 / 3`) |
| Equation (1) (`L133–135`) | `rooneyPi`, `rooneyPi_eq_komisarskiBound`, `rooneyPi_three`, `rooneyPi_four` | Matches `komisarskiBound` |
| Theorem 1.2 (`L131–138`, proof `L378–428`) | `main_theorem_nat`, `main_theorem` | Realizes every rational $p \in (1/2, \pi_n]$ for $n \ge 3$ |
| Theorem 1.3 (`L142–144`) | `kklls_triple_theorem` | Specialization at $n = 3$ |
| Problem 1.4 (`L146–148`, `L61`, `L139`) | `mem_realizableWinProbs_iff_rat`, `winning_probability_lub`, `winning_probability_lub_four_le` | Exact characterization and LUB $\pi_n$ for $n \ge 3$ and $n \ge 4$ |
| Theorem 1.5 (`L152–154`) | `bogdanov_komisarski_bound`, `bogdanov_komisarski_bound_nontransitive` | Proved via `IsBalancedDice.diceWinProb_le_komisarskiBound` |
| §2 Order invariance & Steinhaus–Trybula (`L168, 222`) | `UniformDie.mapFaces`, `strictMono_winProb_mapFaces`, `IsSteinhausTrybulaDice` | Order-preserving face relabeling |
| Figure 2 (`L171–220`, `L330`) | `modEfronDice`, `modEfronWord`, `modEfronDice_eq_wordToDice`, `modEfronDice_winProb` | `2 / 3` (`N = 24`) |
| Definition 2.1 & Definition 2.4 (`L224–226`, `L326–330`) | `IsMultiWord`, `wordWinCount`, `wordWinProb`, `wordToDice`, `diceToWord` | Bijection between words and Steinhaus–Trybula tuples |
| Figure 3 (`L233–271`, `L229`) | `firstBalNontranDice`, `firstBalNontranWord`, `firstBalNontranDice_winProb` | `5 / 9` |
| Figure 4 (`L273–307`, `L231, 319`) | `secondBalNontranDice`, `secondBalNontranWord`, `secondBalNontranWord_isCentral`, `secondBalNontranDice_winProb` | Central of type `(2, 3)` (`3 / 5`) |
| Definition 2.2 (`L315–317`), 5-tuple example (`L319`) | `IsCentralWord`, `IsStrictCentralWord`, `IsCentralWordOfType`, `strictCentral_erratum_example`, `fiveTupleCentralWord_isCentral` | `i ≤ j` boundary repair (see `## Formalization Notes`) |
| Observation 2.3 (`L321–323`) | `splitCentralWord_isCentralWordOfType`, `splitCentralWord_preserves_winProb` | Splitting preserves cyclic winning probabilities for all $\ell \ge 1$ |
| Lemma 3.1 (`L337–341`) | `exists_two_letter_word`, `kklls_central_word_exists` | Constructive 3-die base case |
| Lemma 3.2 (`L345–358`, proof `L460–491`) | `step_swap_in_block`, `exists_centralWord_wordWinCount` | Inductive central-word construction |
| Lemma 3.3 (`L360–373`, `L564–599`) | `exists_rat_rooneyProbIneqs`, `exists_central_params_three`, `exists_central_params_four`, `exists_central_params_of_five_le` | Rational parameter existence for $n \ge 3$ and integer bridges for $n = 3, 4, \ge 5$ |
| §4.1 `q_i`, Definition 4.1, Observation 4.2 (`L434–457`) | `wordCyclicCount`, `InView`, `transposition_observation_case1..3`, `transpoCase1Word`–`transpoCase3Word` | Exact swap laws and §4.1 examples |
| Lemma 4.3 (`L495–524`) | `rooneyLowerMax_rooneyOptParam_lt_half` | $L(p^*) < 1 / 2$ for $n \ge 3$ |
| Lemma 4.4 (`L526–560`) | `rooneyUpperMin_rooneyOptParam_eq_rooneyPi` | $U(p^*) = \pi_n$ for $n \ge 3$ |
