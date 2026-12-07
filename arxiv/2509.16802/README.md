# Discrepancy And Fair Division For Non-Additive Valuations (`arXiv:2509.16802`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Max Dupre la Tour and Kaito Fujii,
*Discrepancy And Fair Division For Non-Additive Valuations* (`arXiv:2509.16802`).
All definitions and theorems are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2509_16802`, including a
self-contained proof of Volovikov's theorem on bounded-multiplicity word complexes and the
Jojić–Panina–Živaljević prime-power necklace splitting theorem for continuous non-additive set
functions.

## Source & Attribution

- **Title**: *Discrepancy And Fair Division For Non-Additive Valuations*
- **Author(s)**: Max Dupre la Tour, Kaito Fujii
- **Copyright**: Copyright © 2025 Max Dupre la Tour, Kaito Fujii (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.16802 (`arXiv:2509.16802v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2509_16802/Defs.lean`: core definitions (`Valuation`, `HasBoundedMarginals`,
  `IsAdditiveValuation`, `IsMonotoneValuation`, `multilinearExtension`, `probSimplex`,
  `colorClass`, `IsFractionalColoring`, `fracColorVec`, `nonIntegralCoords`,
  `coloringDiscrepancy`, `discrepancy`, `IntervalPartition`, `prefixCut`,
  `IsContinuousIntervalSetFn`, `transferImbalance`, `coloringTransferDiscrepancy`,
  `transferDiscrepancy`, `IsEnvyFreeWithPayments`, `IsEnvyFreeable`,
  `MaximizesWelfareOverPerms`, `envyWeight`, `walkWeight`, `cycleWeight`,
  `HasNoPositiveCycle`), reusing `CslibFrontier.GameTheory.FairDivision.Indivisible.Basic`.
- `Papers/arxiv_2509_16802/SemiSimplicial.lean` through `Papers/arxiv_2509_16802/Volovikov.lean`:
  self-contained proof of Volovikov's theorem (`volovikov_wordComplex_two`,
  `volovikov_wordComplex_odd`) on the bounded-multiplicity word complex `wordSimplicialSet` for
  elementary abelian `p`-groups `(ZMod p)^ν`, via Alexander–Whitney diagonal approximation,
  periodic/tensor/elementary-abelian free resolutions, cup powers in group cohomology, and
  iterated barycentric subdivision.
- `Papers/arxiv_2509_16802/JojicNecklace.lean`: discrete Fourier inversion over `(ZMod p)^ν`,
  prime-power necklace splitting for continuous non-additive set functions
  (`jojic_necklace_splitting`), and the counterexample `jojic_strict_bound_counterexample`.
- `Papers/arxiv_2509_16802/Rounding.lean`: uniform two-sided McDiarmid inequality
  (`mcdiarmid_inequality`), randomized rounding lemma (`randomized_rounding_discrepancy`), and
  the main non-additive multi-color discrepancy theorem (`nonadditive_discrepancy`,
  `nonadditive_discrepancy_scaled`, `main_intro_discrepancy`).
- `Papers/arxiv_2509_16802/ConsensusHalving.lean`: Walsh–Hadamard lower bound on `k`-color
  transfer-discrepancy (`transfer_discrepancy_lower_bound`), `1`-Lipschitz property of
  transfer-imbalance (`transferImbalance_lipschitz`), and the `2`-color consensus halving upper
  bound (`consensus_halving_transfer_discrepancy`).
- `Papers/arxiv_2509_16802/EnvyFreeSubsidy.lean`: Halpern–Shah equivalence and minimal payment
  characterization (`halpern_shah_envy_freeability`, `minimalPayment`,
  `isEnvyFreeWithPayments_minimalPayment`, `minimalPayment_le_of_isEnvyFreeWithPayments`,
  `exists_minimalPayment_eq_zero`), subsidy bound via discrepancy
  (`subsidy_bounded_by_discrepancy`), prime-power subsidy upper bound
  (`subsidy_prime_power_bound`), and intended-domain non-vacuity witness
  (`nonvacuity_nonadditive_valuations`).

## Formalized Results

| Source claim (`main.tex`) | Lean declaration (`Papers.arxiv_2509_16802.*`) | Notes |
| :--- | :--- | :--- |
| Theorem 1 (`thm:mainintro`, `main.tex:90-96`) | `main_intro_discrepancy` | Explicit constant `4 * √(n * log(n * k))` |
| Corollary 1 (`cor:consensushalving`, `main.tex:106-108, 464`) | `consensus_halving_transfer_discrepancy` | Explicit constant `4 * √(n * log(2 * n))` |
| Corollary 2 (`cor:subsidyintro`, `main.tex:115-117, 549`) | `subsidy_prime_power_bound` | Explicit constant `4 * √2 * n * √(n * log n)` |
| Lemma 1 (`lem:McDiarmid`, `main.tex:246-264`) | `mcdiarmid_inequality` | Two-sided uniform McDiarmid inequality |
| Theorem 2 (`thm:main`, `main.tex:273-278` + footnote) | `nonadditive_discrepancy`, `nonadditive_discrepancy_scaled` | Explicit constants `4` and `4 * L` |
| Lemma 2 (`lem:rounding`, `main.tex:282-296`) | `randomized_rounding_discrepancy` | Explicit constant `2 * √(2 * t * log(n * k))` |
| Theorem 3 (`thm:Jojic`, `main.tex:368-376`) | `jojic_necklace_splitting`, `jojic_strict_bound_counterexample` | Repaired to `≤ ⌊n(k-1)/k⌋ + 1` (see Formalization Notes) |
| Proposition 1 (`prop:T-lb`, `main.tex:445-458`) | `transfer_discrepancy_lower_bound` | Explicit constant `(1 / 9) * √n` via Walsh–Hadamard |
| Lemma 3 (`lem:Lipschitz`, `main.tex:468-484`) | `transferImbalance_lipschitz` | Unconditional `1`-Lipschitzness |
| Lemma 4 (`lem:HalpernShah`, `main.tex:517-529`) | `halpern_shah_envy_freeability`, `minimalPayment`, `isEnvyFreeWithPayments_minimalPayment`, `minimalPayment_le_of_isEnvyFreeWithPayments`, `exists_minimalPayment_eq_zero` | Full `List.TFAE` plus componentwise minimality |
| Lemma 5 (`lem:subsidydiscrepancy`, `main.tex:533-545`) | `subsidy_bounded_by_discrepancy` | Per-agent `≤ disc(V, n)` and total `≤ (n - 1) * disc(V, n)` |

## Formalization Notes

- **Theorem 3 (`thm:Jojic`, `main.tex:374`, `arXiv:2509.16802v1`)**: The second bullet of
  Theorem 3 states that each bundle contains *fewer than* `⌊n(k - 1)/k⌋ + 1` intervals, whereas
  the paper's own application on `main.tex:392` uses the non-strict bound *at most*
  `⌊n(k - 1)/k⌋ + 1 ≤ n`. The strict inequality does not hold in general: for `n = 2` and
  `k = 2` (`⌊2(2 - 1)/2⌋ + 1 = 2`), the two continuous probability measures uniform on
  `[1/4, 3/4)` and `[0, 1/2)` admit no equal-value `2`-bundle partition in which each bundle
  consists of strictly fewer than `2` non-degenerate intervals (formalized unconditionally under
  standard Lean axioms as `Papers.arxiv_2509_16802.jojic_strict_bound_counterexample`). The
  sharp non-strict bound `P.bundleIntervalCount ℓ ≤ n * (k - 1) / k + 1` holds for all prime
  powers `k` and is proved in `Papers.arxiv_2509_16802.jojic_necklace_splitting`; all
  downstream results (`nonadditive_discrepancy`, `consensus_halving_transfer_discrepancy`,
  `subsidy_prime_power_bound`) follow without change.
- **Corollary 1 (`cor:consensushalving`, `main.tex:106-108, 464, 488-504`, `arXiv:2509.16802v1`)**:
  `consensus_halving_transfer_discrepancy` instantiates the asymptotic `O(√(n log n))` bound as
  `4 * √(n * log(2 * n))` (valid for all `n : ℕ` and matching `O(√(n log n))` for `n ≥ 2`),
  because at `n = 1` a bare `C * √(n * log n)` vanishes (`log 1 = 0`) whereas a single agent with
  one item (`v({0}) = 1`, `v(∅) = 0`) has `2`-color transfer-discrepancy `1`. Note also that the
  antisymmetrized transfer valuation `signedTransferVal` has marginals bounded by `2` rather than
  `1` (when a single-item flip reverses the sign between `S` and `Sᶜ`, each side has transfer
  imbalance at most `1`, so `|v'(S') - v'(S)| ≤ 2`), which cancels against the factor of `2` in
  `|v'(S) - v'(Sᶜ)| = 2 * T_v(S, Sᶜ)` via `nonadditive_discrepancy_scaled` with `L = 2`.
- **Lemma 5 (`lem:subsidydiscrepancy`, `main.tex:533-538`, `arXiv:2509.16802v1`)**:
  `subsidy_bounded_by_discrepancy` carries the explicit standing domain hypothesis `0 < n`, which
  is required for `[n]`-colorings and `disc(V, n)` (`main.tex:232-239`) to be nonempty and for
  complete allocations of nonempty item sets to exist.
