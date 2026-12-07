# Formalization of *Pullback parking functions* (`arXiv:2503.17256v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Section 3.2, Corollary 3.15 (`Article.tex`, lines 965–989, specifically line 984)**:
   - **Compiled statement**: Specializing Theorem 3.14 to $\ell = n - 1$ for $1 \le m \le n$ and $0 \le k \le n - 1$, line 984 writes the Subcase 2b summand as
     $$V(i, x, R) = \binom{m - 1}{x} |\mathrm{PF}_{x, i - 1}| \binom{m - 1 - x}{R} |\mathrm{C}_{R, R}(k, n - 1)| |\mathrm{C}_{m - 1 - x - R, n - R - i - 1}(k, n - 1)| \min(R, k),$$
     omitting the parameter $(k)$ on the factor $|\mathrm{PF}_{x, i - 1}|$ (where $\mathrm{PF}_{a, b}$ denotes classical $(a, b)$-parking functions per Section 1, line 170, whereas $X(i)$, $Y(i)$, $Z(i, x)$, and $W(i, x, R)$ on lines 978, 980, 982, and 986 write $|\mathrm{PF}_{\dots}(k)|$).
   - **Counterexample under standing assumptions**: At $(m, n, k) = (4, 5, 1)$, which satisfies $1 \le m \le n$ and $0 \le k \le n - 1$, $|\mathrm{PF}_{4, 5}(1)| = 560$, whereas evaluating the displayed sum with classical $|\mathrm{PF}_{x, i - 1}|$ in $V(i, x, R)$ gives $557$ (the index $(i, x, R) = (3, 2, 1)$ has $|\mathrm{PF}_{2, 2}(1)| = 4$ vs. $|\mathrm{PF}_{2, 2}| = 3$, lowering the count by $\binom{3}{2}(4 - 3)\binom{1}{1}\cdot 1 \cdot 1 \cdot \min(1, 1) = 3$). This is verified in `Papers.arxiv_2503_17256.card_kNaplesPF_ne_literal_cor_four_five_one` (`Papers/arxiv_2503_17256/RecursiveFormula.lean`).
   - **Formalization**: Restoring the intended $k$-Naples factor $|\mathrm{PF}_{x, i - 1}(k)|$ in `Papers.arxiv_2503_17256.kNaplesRecV` yields the exact identity `Papers.arxiv_2503_17256.card_kNaplesPF_rec` (`Papers/arxiv_2503_17256/RecursiveFormula.lean`).

## Source & Attribution

- **Title**: *Pullback parking functions*
- **Author(s)**: Jennifer Elder, Pamela E. Harris, Lybitina Koene, Ilana Lavene, Lucy Martinez, Molly Oldham
- **Copyright**: Copyright © 2025 the author(s). Released under the CC BY 4.0 International License.
- **Source**: https://arxiv.org/abs/2503.17256 (`arXiv:2503.17256v1`); DOI: https://doi.org/10.63151/amjc.v4i.21; *American Journal of Combinatorics* Vol. 4 (2025), 1–22
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs have been translated and formalized in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This directory formalizes the mathematical definitions, constructions, examples, intermediate lemmas, propositions, theorems, and corollaries of Elder, Harris, Koene, Lavene, Martinez, and Oldham, *Pullback parking functions* (`arXiv:2503.17256v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live in `namespace Papers.arxiv_2503_17256` and connect directly to canonical shared combinatorics carriers (`Combinatorics.IsParkingFunction` and `Combinatorics.parkingFunctions` in `PaperLib.Combinatorics.ParkingFunction.Basic`, and `Combinatorics.IsMaximalInterval` and `Combinatorics.maximalIntervals` in `PaperLib.Combinatorics.ParkingFunction.Excess`).

### Module Map

- `Papers/arxiv_2503_17256.lean`: Top-level umbrella module exporting all paper modules.
- `Papers/arxiv_2503_17256/Protocol.lean`: Single-car `(k, ℓ)`-pullback parking step `pullbackStep`, backward/forward/failure characterizations, empty-spot barrier and subinterval restriction lemmas, and sequential `(k, ℓ)`-pullback `(m, n)`-parking functions `pullbackPF`.
- `Papers/arxiv_2503_17256/Outcomes.lean`: Parking outcome vectors `parkingOutcomes` ($\mathfrak{S}_{m,n}$), multiset permutation characterization, canonical bijection with injective car-position embeddings `Fin m ↪ Fin n`, outcome map `pullbackOutcome`, and outcome fibers `outcomeFiber`.
- `Papers/arxiv_2503_17256/ParkingRules.lean`: Classical (`classicalPF`), `k`-Naples (`kNaplesPF`, `kNaplesPFSelf`), `ℓ`-interval (`intervalPF`), vacillating (`vacillatingPF`, `vacillatingPFSelf`), and car-specific heterogeneous (`IsHeterogeneousPullbackPF`) parking rules, equivalence on `m = n` with `Combinatorics.parkingFunctions`, and concrete Section 1 examples.
- `Papers/arxiv_2503_17256/Specializations.lean`: Konheim–Weiss circular enumeration `|(classicalPF m n)| = (n + 1 - m)(n + 1)^{m - 1}` for `1 ≤ m ≤ n` and `|(classicalPF n n)| = (n + 1)^{n - 1}`, monotonicity of `k`-Naples parking functions in `k`, and the bijection between `0`-interval `(n, n)`-parking functions and `Equiv.Perm (Fin n)`.
- `Papers/arxiv_2503_17256/CountingPermutations.lean`: Section 2 counting-through-outcomes theory (`carPrefSet`, `backPrefCount`, `fwdPrefCount`, `lookRight`, `lookLeft`), closed-form preference count lemmas, product formula for `|(outcomeFiber m n k ℓ π)|`, outcome-sum formulas for `pullbackPF`, `kNaplesPF`, and `vacillatingPF`, and the `(8, 11)` benchmark example.
- `Papers/arxiv_2503_17256/ClassicalOutcomes.lean`: Classical `m = n` outcome permutations `classicalOutcome`, suffix run lengths `longestLeSuffixLen`, fiber enumeration, permutation-sum identity for `(n + 1)^{n - 1}`, and length-`8` outcome examples.
- `Papers/arxiv_2503_17256/ContainedParking.lean`: Section 3.1 contained `(k, ℓ)`-pullback `(a, b)`-parking functions `containedPullbackPF`, motivating non-containment example, maximal contiguous occupied subintervals (`occupiedSpots`, `occupiedIntervals`, `intervalCars`), zero-prepended subinterval outcomes `zeroPrependedOutcomes` ($\mathfrak{T}_T$), and outcome-sum enumeration of `containedPullbackPF t t k ℓ` and its `k`-Naples specialization.
- `Papers/arxiv_2503_17256/BarrierDecomposition.lean`: Empty-spot barrier decoupling (`pullbackPFAvoiding`, `sum_pullbackPFAvoiding_mul`, `sum_pullbackPFAvoiding_zero_and_succ_mul`) and Pollak's circular `k`-Naples proof of Christensen et al.'s contained enumeration `(r + 1)^{r - 1}`.
- `Papers/arxiv_2503_17256/PopularRegion.lean`: Bridge between `containedPullbackPF` and `0`-avoiding pullback parking (`card_containedPullbackPF_kNaples_self`), Section 3.2 popular-region run lengths (`rightPopularLen`, `leftPopularLen`, `suffixOccupiedLen`), single-car final-step preference counts, and interior popular-region fiber enumerations.
- `Papers/arxiv_2503_17256/RecursiveFormula.lean`: Five-case recursive enumeration of `|(pullbackPF m n k ℓ)|`, the specialized `k`-Naples `(m, n)` recurrence `card_kNaplesPF_rec` (together with the counterexample `card_kNaplesPF_ne_literal_cor_four_five_one` documented in `## Formalization Notes`), and Christensen et al.'s length-`(n + 1)` `k`-Naples recurrence in both `ℕ` and `ℚ`.

Section 4 surveys open research directions (such as enumerating weakly increasing `(k, ℓ)`-pullback parking functions and closed formulas for contained counts under general parameters); its concrete mathematical definitions and cited background identity — car-specific `(k_i, ℓ_i)`-pullback parking functions (item 1) and the `(n + 1)^{n - 1}` enumeration of contained `k`-Naples parking functions of length `n` (item 3) — are formalized in `ParkingRules.lean` and `PopularRegion.lean`.
