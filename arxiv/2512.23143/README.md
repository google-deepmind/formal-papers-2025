# $x$ Plays Pokémon, for Almost-Every $x$ (`arXiv:2512.23143v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of C. Evans Hedges, *$x$ Plays Pokémon, for Almost-Every $x$*.

## Source & Attribution

- **Title**: *$x$ Plays Pokemon, for Almost-Every $x$*
- **Author(s)**: C. Evans Hedges
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2512.23143 (`arXiv:2512.23143v1`); arXiv math.HO (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, theorems, and observations in `plays_pokemon.tex` (`arXiv:2512.23143v1`) are formalized unconditionally with zero `sorry`s.

Finite deterministic games are modeled directly on Mathlib's `DFA` and `DFA.IsSynchronizingWordTo` / `DFA.IsSynchronizingWord` / `DFA.IsSynchronizing` / `DFA.resetThreshold` from `PaperLib.Computability.Automata.DeterministicMortality`, base-$b$ expansions on Mathlib's `Real.digits`, and true random number generators on Mathlib's infinite product probability measure `MeasureTheory.Measure.infinitePi`. The general theory of disjunctive real numbers and their full Lebesgue measure is developed in `PaperLib.NumberTheory.NormalNumber.Disjunctive`.

## Section-to-Module Mapping

| Source item (`plays_pokemon.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| Section 2, Definition 2.1 (disjunctive in base $b$, disjunctive) & Lebesgue measure-1 remark | `PaperLib.NumberTheory.NormalNumber.Disjunctive` | `Real.IsDisjunctiveInBase`, `Real.IsDisjunctive`, `Real.IsNormalInBase.isDisjunctiveInBase`, `Real.IsAbsolutelyNormal.isDisjunctive`, `Real.ae_isDisjunctiveInBase`, `Real.ae_isDisjunctive` |
| Section 2 (game graph, sink state, synchronizing word, win-reducible game) | `Papers/arxiv_2512_23143/SynchronizingGame.lean` | `IsSink`, `IsSynchronizingWord`, `isSynchronizingWord_iff_dfa`, `IsSynchronizingTo`, `IsWinReducible`, `IsWinReducible.unique_sink` |
| Section 3, Theorem 3.1 (synchronizing word of length $\le \lvert G \rvert^2$) | `Papers/arxiv_2512_23143/SynchronizingGame.lean` | `exists_word_evalFrom_length_lt_card`, `exists_synchronizing_word_le_pred_sq`, `exists_synchronizing_word_le_sq`, `IsWinReducible.isSynchronizing`, `IsWinReducible.resetThreshold_le_pred_sq`, `IsWinReducible.resetThreshold_le_sq` |
| Section 3, Theorem 3.4 (disjunctive $x$ wins deterministic win-reducible games) & Section 1 / 4 (almost-every $x$) | `Papers/arxiv_2512_23143/SynchronizingGame.lean` | `WinsStream`, `WinsFrom`, `disjunctiveInBase_wins`, `disjunctiveInBase_wins_prepend`, `disjunctive_wins`, `ae_wins_deterministic_game`, `ae_wins_all_deterministic_games` |
| Section 3, Observation 3.5 (concatenation of all $b^{\lvert G \rvert^2}$ sequences of length $\lvert G \rvert^2$) | `Papers/arxiv_2512_23143/SynchronizingGame.lean` | `allWordsOfLength`, `universalWord`, `length_allWordsOfLength`, `length_universalWord`, `infix_universalWord`, `universalWord_synchronizes` |
| Section 1 & Section 2 (deterministic finite-state pRNG state-space extension) | `Papers/arxiv_2512_23143/PseudoRngGame.lean` | `withPrng`, `IsPrngWinReducible`, `exists_prng_synchronizing_word_le_sq`, `disjunctiveInBase_wins_prng`, `disjunctive_wins_prng`, `ae_wins_prng_game` |
| Section 3, Theorem 3.6 (disjunctive $x$ wins games with full-support true RNG with probability $1$) | `Papers/arxiv_2512_23143/StochasticGame.lean` | `rngWordCylinder`, `HasFullWordSupport`, `hasFullWordSupport_infinitePi_iff`, `WinsWithRng`, `infinitePi_avoid_disjoint_blocks_eq_zero`, `disjunctiveInBase_wins_with_rng_ae`, `disjunctiveInBase_wins_with_rng_prob_one`, `disjunctive_wins_with_rng_ae`, `disjunctive_wins_with_rng_prob_one`, `ae_wins_with_rng_prob_one`, `ae_wins_all_rng_games_prob_one` |

## Formalization Notes

- **i.i.d. product-measure model for Theorem 3.6**: Theorem 3.6 in the paper states that a true RNG has "full support over the space of all words" and uses an independence step $(1 - P(R))^n \to 0$. In `StochasticGame.lean`, this is specialized to i.i.d. product probability measures `Measure.infinitePi (fun _ : ℕ ↦ μ)` on `[MeasurableSpace ρ] [MeasurableSingletonClass ρ]` satisfying `HasFullWordSupport` (equivalently `∀ r : ρ, 0 < μ {r}`), which makes the disjoint-block $(1 - P(R))^n$ decay rigorous and rules out non-independent mixtures that have positive probability on every finite word without guaranteeing almost-sure hitting.
- **Post-radix base-$b$ digits in `WinsFrom`**: `WinsFrom` (and `WinsWithRng`) feeds the post-radix base-$b$ fractional digits `Real.digits (Int.fract x) b` to the game automaton. Arbitrary finite prefixes (such as integer-part digits preceding the radix point) are additionally covered by `disjunctiveInBase_wins_prepend`.
