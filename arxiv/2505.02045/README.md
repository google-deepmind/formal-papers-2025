# Pattern Avoidance of Cyclic Permutations (`arXiv:2505.02045`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Section 1 (line 176) and Section 3 (`\label{pan3-8}`, line 300) of `arXiv:2505.02045`**:
   The paper states that
   $$a_n(3412, 4321; 213) = a_n(3412, 4321; 312) = P_{n-1}$$
   for every integer $n \ge 1$, where $(P_n)_{n \ge 0}$ is the Pell sequence ($P_0 = 0, P_1 = 1$,
   and $P_n = 2P_{n-1} + P_{n-2}$ for $n \ge 2$, as used on line 302; note that Section 2, line 186
   contains a minor typographical slip omitting the coefficient $2$ in the prose display
   $P_n = P_{n-1} + P_{n-2}$).

   - **Counterexample at $n = 1$**: Under Section 1's definition of cyclic permutations as single
     $n$-cycles, the symmetric group $S_1$ consists of the single $1$-cycle $\pi = (1)$, which
     vacuously avoids all patterns of length $3$ and $4$. Hence, with `Nat.pell 0 = 0`,
     $$a_1(3412, 4321; 213) = a_1(3412, 4321; 312) = 1 \neq 0 = P_0.$$
     In Lean, this counterexample is formally proved in
     `Papers.arxiv_2505_02045.cyclicAvoidsCount_3412_4321_213_one`
     (`Papers/arxiv_2505_02045/FibonacciPell.lean`).
   - **Formalization**: The formula $a_n(3412, 4321; 213) = a_n(3412, 4321; 312) = P_{n-1}$ holds
     for all integers $n \ge 2$ (matching the base cases $n = 2, 3, 4$ verified in the paper's
     proof on line 302), proved in `Papers.arxiv_2505_02045.cyclicAvoidsCount_3412_4321_213`.

## Source & Attribution

- **Title**: *On two conjectures about pattern avoidance of cyclic permutations*
- **Author(s)**: Junyao Pan
- **Copyright**: Copyright © 2025 Junyao Pan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.02045 (`arXiv:2505.02045v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete formalization of Junyao Pan's *On two conjectures about pattern avoidance of cyclic permutations* (`arXiv:2505.02045`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All definitions and enumerations build directly on Mathlib (`Equiv.Perm (Fin n)`, `Nat.fib`), `TauCeti` (`TauCeti.orbitCount`), and `PaperLib` (`PatternPerm`, `Equiv.Perm.AvoidsPattern`, `Nat.pell`). Both conjectures of Archer et al. resolved in the paper are proved unconditionally:
1. $a_n(\tau, 4321; 213) = a_n(\tau^{-1}, 4321; 312) = F_{2n-3}$ ($n \ge 2$) for all patterns $\tau = \tau_1 \cdots \tau_{k-2} 2 1$ ($k \ge 4$), and in particular $a_n(3421, 4321; 213) = F_{2n-3}$ and $a_n(4321; 213) = F_{2n-3}$.
2. $a_n(4312, 4321; 213) = a_n(3421, 4321; 312) = 2^{n-2}$ ($n \ge 2$).
3. $a_n(3412, 4321; 213) = a_n(3412, 4321; 312) = P_{n-1}$ (`Nat.pell (n - 1)`) for $n \ge 2$, with the $n = 1$ boundary discrepancy $a_1 = 1 \neq 0 = P_0$ documented in `## Formalization Notes`.
4. $a_n(1324, 1423; 213) = a_n(1324, 1342; 312) = \binom{n}{3} + 1$ ($n \ge 3$).

## Module Map

- [`Papers/arxiv_2505_02045.lean`](Papers/arxiv_2505_02045/): Umbrella module exporting all sections.
- [`Preliminaries.lean`](Papers/arxiv_2505_02045/Preliminaries.lean): Sections 1 and 2.1–2.2 — `IsCyclicPerm`, `stdCyclePerm`, `cyclicAvoidsFinset`, `cyclicAvoidsCount`, `cyclicAvoidsSlice`, inverse symmetry, Fact `\label{pan2-0}`, Equation `\label{eq1}`, `IsEndingWith21`, and named length-4 pattern permutations.
- [`Contractions.lean`](Papers/arxiv_2505_02045/Contractions.lean): Section 2.3 (tail and prefix contractions) — `HasIncreasingTailAfterTwo`, `contractTailAfterTwo`, `expandTailAfterTwo`, `tailAfterTwoEquiv`, Lemma `\label{pan2-2}`, Remark `\label{pan2-2-1}`, `HasIncreasingPrefixBeforeTwo`, `contractPrefixBeforeTwo`, `expandPrefixBeforeTwo`, `prefixBeforeTwoEquiv`, Lemma `\label{pan2-3}`, and the `1324`/`1423` prefix-contraction equivalence.
- [`TwoAtSecond.lean`](Papers/arxiv_2505_02045/TwoAtSecond.lean): Section 2.4 — `HasTwoAtSecond`, `contractAtTwo`, `expandAtTwo`, `contractAtTwoEquiv`, Corollary `\label{pan2-4}`, Remark `\label{pan2-4-1}`, and $a_m(132; 213) = m - 1$ ($m \ge 2$).
- [`FibonacciPell.lean`](Papers/arxiv_2505_02045/FibonacciPell.lean): Section 3 — Lemma `\label{pan3-1}`, Lemma `\label{pan3-2}`, Lemma `\label{pan3-3}`, Theorem `\label{pan3-4}`, Corollary `\label{pan3-5}`, Corollary `\label{pan3-6}`, Theorem `\label{pan3-7}`, Theorem `\label{pan3-8}` (in terms of `Nat.pell`, plus $n = 1$ boundary theorem `cyclicAvoidsCount_3412_4321_213_one`), and `perm45321` / `cyclicAvoidsCount_perm45321_4321_213_six`.
- [`SlicePlus1324.lean`](Papers/arxiv_2505_02045/SlicePlus1324.lean): Section 4 (first half) — Lemma `\label{pan4-1}`, `cyclicAvoidsSlicePlus`, `cyclicAvoidsSliceMinus`, Lemma `\label{pan4-2}`, Equation `\label{eq3}`, and Lemma `\label{pan4-3}`.
- [`CubicConjecture.lean`](Papers/arxiv_2505_02045/CubicConjecture.lean): Section 4 (second half) — Lemma `\label{pan4-4}`, Lemma `\label{pan4-5}`, Lemma `\label{pan4-6}`, Lemma `\label{pan4-7}`, Theorem `\label{pan4-8}`, and `cyclicAvoidsCount_1324_1423_213_six`.
- `## Formalization Notes`: Verified formalization notes with Lean counterexamples and adjusted formulations.
