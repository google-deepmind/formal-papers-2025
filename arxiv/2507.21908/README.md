# A Note on the Strength of a Hypercube (`arXiv:2507.21908`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Melissa A. Huggan, M. E. Messinger, and Dylan Pearson,
*A note on the strength of a hypercube* (`arXiv:2507.21908`,
Strength_MessingerHuggan.tex).

## Source & Attribution

- **Title**: *A note on the strength of a hypercube*
- **Author(s)**: Melissa A. Huggan, M. E. Messinger, Dylan Pearson
- **Copyright**: Copyright © 2025 Melissa A. Huggan, M. E. Messinger, Dylan Pearson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.21908 (`arXiv:2507.21908v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization is complete and `sorry`-free under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero open
conjecture assumptions. All definitions and theorems live in `namespace Papers.arxiv_2507_21908`
and are built directly on Mathlib's `SimpleGraph` and `PaperLib`'s canonical
`SimpleGraph.hypercubeGraph n`, `SimpleGraph.IsVertexOrdering`, `SimpleGraph.orderingStrength`,
and `SimpleGraph.strength` interfaces.

Two internal lemmas are proved in slightly stronger generality than stated in `arXiv:2507.21908`:

- **Complement-reversal lemma**: `lexWeightList_complement` establishes
  both $S_m^{m-j} = \overline{(S_m^j)^{\mathrm{rev}}}$ and $R_m^{m-j} = \overline{S_m^j}$ for
  every `m : ℕ` and `j ≤ m`, without restricting `m` to positive even integers or requiring
  `j ≠ m / 2`.
- **`11`-prefix recurrence**: `orderingStrength_le_of_head_true_true`
  holds for all `n ≥ 5` without requiring `Even n`.

In addition, `orderingStrength_hypercubeGraph_paperBijection_eq_paperUpper` proves the exact
equality $\mathrm{str}_f(Q_m) = 2 + 2^m + \sum_{k=1}^{m-2} \binom{k}{\lceil k/2 \rceil}$ for
every $m \ge 2$ via strong induction for the upper bound and an explicit 4-periodic prefix
witness of Hamming weight $2 \lfloor m / 4 \rfloor$ for the lower bound.

## Module Structure

### Supporting Reusable Modules

- [`PaperLib.Combinatorics.SimpleGraph.Strength`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/Strength.lean):
  `SimpleGraph.IsVertexOrdering`, `SimpleGraph.orderingStrength`, `SimpleGraph.strength`,
  minimum-degree and vertex-isoperimetric lower bounds, and the $K_{2,3}$-free Cauchy--Schwarz
  neighborhood bound.
- [`PaperLib.Combinatorics.SimpleGraph.HammingGraph`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/HammingGraph.lean)
  and [`HammingBurning`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/HammingBurning.lean):
  canonical `SimpleGraph.hypercubeGraph n` carrier and $Q_2 \simeq_g C_4$.
- [`PaperLib.Combinatorics.Enumerative.CentralBinomial`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/CentralBinomial.lean):
  Wallis upper bound $\binom{2k}{k} < 4^k / \sqrt{\pi k}$ for $k \ge 1$
  (`Nat.two_mul_choose_lt_four_pow_div_sqrt_pi_mul`).

### Paper Modules (`Papers.arxiv_2507_21908`)

| Paper Section / Labels | Module | Main Contents |
|:--- |:--- |:--- |
| §2 | [`Bitstring.lean`](Papers/arxiv_2507_21908/Bitstring.lean) | `bitWeight`, `bitCompl`, `appendBit`/`initBits`/`prependBit`/`tailBits`, and lexicographic order lemmas on `Fin n → Bool` |
| §2 | [`WeightLists.lean`](Papers/arxiv_2507_21908/WeightLists.lean) | $S_n^i$ (`lexWeightList`), $R_n^i$ (`revLexWeightList`), lengths $\binom{n}{i}$, prefix decompositions, $S_n^n = R_n^n$, and complement-reversal duality (`lexWeightList_complement`) |
| §2 (`\label{sec:defn}`, Tables 1a--1c) | [`BitstringOrder.lean`](Papers/arxiv_2507_21908/BitstringOrder.lean) | $S_n$ (`paperSeq`), `paperBijection`, odd/even half characterization, `succAfterRev`/`precBeforeLex`, `paperBijection_bitCompl_of_odd`, exact values `11, 21, 40` for $Q_3, Q_4, Q_5$ |
| §1 | [`PriorBounds.lean`](Papers/arxiv_2507_21908/PriorBounds.lean) | Complete proofs of Ichishima et al. (2018) (`ichishima_hypercube_strength`) and Gao--Lau--Shiu (2021) (`gaoLauShiu_hypercube_strength`): exact strengths for $Q_1$--$Q_5$, $2^n + 4n - 12$ ($n \ge 4$), and $2^n + \lfloor n^2/4 \rfloor + 4$ ($n \ge 10$) |
| §2.1 and §2.2 prefix slice identities | [`PreliminaryLemmas.lean`](Papers/arxiv_2507_21908/PreliminaryLemmas.lean) | Odd/even maximizing pair orientation, last-bit alignment $x = w1, y = w0$, alternating binomial identity, $f(w1)+f(w0)$ expansion, and prefix/complement slice counts |
| §2.2 (`\ref{YA}`) | [`Recurrence.lean`](Papers/arxiv_2507_21908/Recurrence.lean) | Exact `paperUpper m` closed form for `orderingStrength (hypercubeGraph m) (paperBijection m)` ($m \ge 2$), all four prefix-case theorems, `strength_hypercubeGraph_le_recurrence` / `strength_hypercubeGraph_le_recurrence_ceil` ($n \ge 5$), and `recurrence_hypotheses_witnesses` |
| §1 headline bound, §2.3 (`\label{smalln}`, `\ref{ineq}`, `\label{eqnlist1}`--`\label{eqnlistH}`) | [`AsymptoticBound.lean`](Papers/arxiv_2507_21908/AsymptoticBound.lean) | Table 2 comparison for $5 \le n \le 13$, Wallis central-binomial bound (`two_mul_choose_lt_four_pow_div_sqrt_pi_mul`) and thresholds for $k \ge 6, 21, 82$, even-dimension expansion with constant `527`, $\mathrm{str}(Q_n) < 2^n + 2^{n-3} + 15$ and $\mathrm{str}(Q_n) \le 2^n + 2^{n-3} + 28$ for all $n \ge 14$ |

Umbrella export: [`Papers/arxiv_2507_21908.lean`](Papers/arxiv_2507_21908/).
