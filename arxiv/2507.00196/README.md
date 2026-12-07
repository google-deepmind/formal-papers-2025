# A Simple Algorithm for Trimmed Multipoint Evaluation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A Simple Algorithm for Trimmed Multipoint Evaluation* by Nick Fischer, Melvin Kallmayer, and Leo Wennmann (`arXiv:2507.00196`). Every definition, algorithm, lemma, and theorem from the paper is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Simple Algorithm for Trimmed Multipoint Evaluation*
- **Author(s)**: Nick Fischer, Melvin Kallmayer, Leo Wennmann
- **Copyright**: Copyright © 2025 Nick Fischer, Melvin Kallmayer, Leo Wennmann
- **Source**: https://arxiv.org/abs/2507.00196 (`arXiv:2507.00196v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Given an $n$-variate polynomial $P \in \mathbb{F}[X_1, \dots, X_n]$ of individual degree at most $d$ and total degree at most $D$, and a Cartesian grid $Z = \{z_{1,0}, \dots, z_{1,d}\} \times \dots \times \{z_{n,0}, \dots, z_{n,d}\}$ over an arbitrary field $\mathbb{F}$, the paper gives simple recursive algorithms for:

1. **Trimmed Multipoint Evaluation**: evaluating $P(Z_\ell)$ for all $\ell \in \binom{[n]}{\le D}_d$ in $O^*\!\left(\binom{n}{\le D}_d\right)$ field operations via an LU decomposition of the $(d+1) \times (d+1)$ Vandermonde matrix $V(z_{n,0}, \dots, z_{n,d}) = L \cdot U$.
2. **Trimmed Interpolation**: recovering the unique $n$-variate polynomial $P$ of individual degree at most $d$ and total degree at most $D$ satisfying $P(Z_\ell) = \alpha_\ell$ for all $\ell \in \binom{[n]}{\le D}_d$ in $O^*\!\left(\binom{n}{\le D}_d\right)$ field operations via the UL decomposition $V(z_{n,0}, \dots, z_{n,d})^{-1} = U \cdot L$.

## Module Structure

All declarations live in `namespace Papers.arxiv_2507_00196` and are exported through [`Papers/arxiv_2507_00196.lean`](Papers/arxiv_2507_00196/):

- [`ExtendedBinomial.lean`](Papers/arxiv_2507_00196/ExtendedBinomial.lean): extended binomial coefficients (`extendedBinom`, `extendedBinomLe`), trimmed index sets and computable duplicate-free enumeration (`trimmedLayer`, `trimmedIndices`, `trimmedList`), Extended Pascal Triangle (`extendedBinom_succ`, `extendedBinom_eq_sum_sub`), cumulative identity (`extendedBinomLe_succ`), abstract running-time recurrence (`recurrence_bound`), Cartesian grids (`Grid`), and the multivariate polynomial bridge (`IsTrimmedPoly`, `toTrimmedCoeffs`, `ofTrimmedCoeffs`, `sliceLastPoly`).
- [`FieldQuery.lean`](Papers/arxiv_2507_00196/FieldQuery.lean): algebraic unit-cost field-operation query model `FieldQuery F` built on `Cslib.FreeM`, division-by-zero safety predicate (`NoDivZero`), and universe-polymorphic `FreeM` combinators (`tabulateFin`, `tabulateList`, `mapMList`, `foldlMList`, `dotFilterProg`).
- [`VandermondeLU.lean`](Papers/arxiv_2507_00196/VandermondeLU.lean): executable Vandermonde matrix construction (`vandermondeProg`), straight-line Gaussian elimination without pivoting (`luDecompProg`, `vandermondeLUProg`), and forward/backward triangular matrix inversion (`invLowerUnitriProg`, `invUpperTriProg`, `vandermondeInvULProg`), proving exact correctness, `NoDivZero`, and $O(d^3)$ field-operation bounds.
- [`TrimmedEvaluation.lean`](Papers/arxiv_2507_00196/TrimmedEvaluation.lean): Algorithm 1 (`trimmedEvalProg`), input-locality (`trimmedEvalProg_congr`), correctness (`trimmedEvalProg_correct`, `trimmedEvalProg_noDivZero`), running time (`trimmedEvalProg_countQueries_le`), and Theorem 1 (`trimmed_multipoint_evaluation`).
- [`TrimmedInterpolation.lean`](Papers/arxiv_2507_00196/TrimmedInterpolation.lean): Algorithm 2 (`trimmedIntProg`), input-locality (`trimmedIntProg_congr`), uniqueness of trimmed interpolation (`eq_of_eval_trimmedGrid_eq`), correctness (`trimmedIntProg_correct`, `trimmedIntProg_noDivZero`), running time (`trimmedIntProg_countQueries_le`), Theorem 2 (`trimmed_interpolation`), inverse theorems (`trimmedInt_trimmedEval`, `trimmedEval_trimmedInt`), and concrete witnesses over `ℚ` and `ZMod 5` (`trimmed_eval_int_witness_rat`, `trimmed_eval_int_witness_zmod`).

## Formalized Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2507_00196.*`) | Summary |
| :--- | :--- | :--- |
| Lemma (`lem:extended-pascal`, L243–249) | `extendedBinom_succ`, `extendedBinom_eq_sum_sub` | Extended Pascal identity $\binom{n}{k}_d = \sum_{j=0}^{d} \binom{n-1}{k-j}_d$ |
| Cumulative identity (`eq:extended-pascal-2`, L295–298) | `extendedBinomLe_succ` | $\binom{n+1}{\le D}_d = \sum_{j=0}^{d} \binom{n}{\le D-j}_d$ |
| Algorithm 1 (`algo:TrimmedEval`, L302–370) | `trimmedEvalProg`, `vandermondeLUProg` | Recursive trimmed multipoint evaluation in `FreeM (FieldQuery F)` |
| Theorem (`thm:trimmed-eval`, L390–394) | `trimmed_multipoint_evaluation` | Correctness, `NoDivZero`, and $O^*\!\left(\binom{n}{\le D}_d\right)$ field-op bound |
| Lemma (`lem:TECorrectness`, L399–432) | `trimmedEvalProg_correct`, `trimmedEvalProg_noDivZero` | Exact evaluation $P(Z_\ell)$ for all $\ell \in \binom{[n]}{\le D}_d$ |
| Lemma (`lem:TERunningTime`, L436–460) | `trimmedEvalProg_countQueries_le`, `recurrence_bound` | $\le \binom{n}{\le D}_d \cdot (4(d+1)^3 + 4(d+1)) \cdot n$ field operations |
| Algorithm 2 (`algo:TrimmedInt`, L464–529) | `trimmedIntProg`, `vandermondeInvULProg` | Recursive trimmed interpolation in `FreeM (FieldQuery F)` |
| Theorem (`thm:trimmed-int`, L535–539) | `trimmed_interpolation` | Existence, uniqueness, `NoDivZero`, and $O^*\!\left(\binom{n}{\le D}_d\right)$ bound |
| Lemma (`lem:TICorrectness`, L544–572) | `trimmedIntProg_correct`, `eq_of_eval_trimmedGrid_eq` | Interpolates the unique trimmed polynomial satisfying $P(Z_\ell) = \alpha_\ell$ |
| Running time of `TrimmedInterpolation` (L574) | `trimmedIntProg_countQueries_le` | $\le \binom{n}{\le D}_d \cdot (11(d+1)^3 + 4(d+1)) \cdot n$ field operations |

## Formalization Notes

- **Algebraic cost model**: Following Section 2 (`main.tex:230`), field operations (`+`, `-`, `*`, `/`) are modeled as unit-cost queries in `Cslib.FreeM (FieldQuery F)`. The algorithm programs `trimmedEvalProg`, `trimmedIntProg`, `vandermondeLUProg`, and `vandermondeInvULProg` take only `[Zero F] [One F]` (without `[Field F]`), structurally guaranteeing that every arithmetic operation is recorded and counted by `Cslib.FreeM.countQueries`. Every theorem also certifies `NoDivZero`, ensuring that no division by zero occurs along any execution on a valid grid.
- **Explicit polynomial factors**: Both running-time theorems give explicit cubic factors in `d` (`evalPolyFactor d = 4 * (d + 1) ^ 3 + 4 * (d + 1)` and `intPolyFactor d = 11 * (d + 1) ^ 3 + 4 * (d + 1)`), refining the paper's $O^*\!\left(\binom{n}{\le D}_d\right)$ notation (which omits polynomial factors in `n` and `d`, `main.tex:197`).
- **Integer total-degree indexing and boundary generality**: Extended binomial counts (`extendedBinom`, `extendedBinomLe`) and the internal recursive degree parameter `D` are indexed by `ℤ` so that recursive calls with `D - j < 0` vanish cleanly without natural-number subtraction clamping, while top-level theorems take `n d D : ℕ`. All results hold uniformly for `d ≥ 0` (generalizing the paper's `d ≥ 1` convention).
- **Grid distinctness**: A grid `Grid F n d` records pairwise distinctness along each axis (`Grid.injective`), matching the paper's grid definition and Vandermonde invertibility requirement (`main.tex:251,411,554`).
