# Report on the 63rd Annual International Mathematical Olympiad (`arXiv:2509.19303v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all mathematical problems, auxiliary lemmas, and proofs from Béla Bajnok's
report on the 63rd International Mathematical Olympiad (Oslo, July 2022).

## Formalization Notes

Source: Béla Bajnok, *Report on the 63rd Annual International Mathematical Olympiad*,
`arXiv:2509.19303v1` (`IMO2022toMathMag.tex`, lines 26–303, and `Pentagon.pdf`).

None.

## Source & Attribution

- **Title**: *Report on the 63rd Annual International Mathematical Olympiad*
- **Author(s)**: Béla Bajnok
- **Copyright**: Copyright © 2025 Béla Bajnok (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.19303 (`arXiv:2509.19303v1`); arXiv math.HO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All six problems and Problem 6's auxiliary tree-marking lemma from `arXiv:2509.19303v1`
(`IMO2022toMathMag.tex` and `Pentagon.pdf`) are formalized and proved in Lean 4 with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) under `namespace Papers.arxiv_2509_19303`.

## Contents & Module Correspondence

| Source Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Problem 1 (lines 64–86) | [`Problem1.lean`](Papers/arxiv_2509_19303/Problem1.lean) | `IsCoinRow`, `coinStep`, `LeftmostSameType`, `workedExample`, `imo2022_p1`, `imo2022_p1_ceil` |
| Problem 2 (lines 92–112) | [`Problem2.lean`](Papers/arxiv_2509_19303/Problem2.lean) | `inv_partner_iff`, `strictAnti_of_unique_partner`, `imo2022_p2`, `imo2022_p2_real` |
| Problem 3 (lines 115–136) | [`Problem3.lean`](Papers/arxiv_2509_19303/Problem3.lean) | `IsPosKFriend`, `IsKFriend`, `CircularArrangement`, `imo2022_p3_general`, `imo2022_p3` |
| Problem 4 (lines 141–156, Fig. 1) | [`Problem4.lean`](Papers/arxiv_2509_19303/Problem4.lean) | `IsConvexPentagon`, `sSameSide_of_mem_interior_convexHull`, `imo2022_p4`, `imo2022_p4_witness` |
| Problem 5 (lines 162–182) | [`Problem5.lean`](Papers/arxiv_2509_19303/Problem5.lean) | `lt_two_mul_of_pow_eq_factorial_add`, `not_five_le_of_pow_eq_factorial_add`, `imo2022_p5` |
| Problem 6 & Lemma (lines 186–274, Fig. 2) | [`Problem6.lean`](Papers/arxiv_2509_19303/Problem6.lean) | `GridAdj`, `IsNordicSquare`, `IsValley`, `IsUphillPath`, `imo2022_p6_lemma`, `imo2022_p6_lower_bound`, `imo2022_p6_exists_eq`, `imo2022_p6` |
| Umbrella export | [`../arxiv-2509.19303.lean`](Papers/arxiv_2509_19303/) | Re-exports `Problem1` through `Problem6` |

## Mathematical Summary

1. **Problem 1 (Coin-Chain Process)**: On a row of $n$ aluminum and $n$ bronze coins ($n \ge 1$), repeatedly moving the maximal monochromatic chain containing the $k$-th coin ($1 \le k \le 2n$) to the left end eventually groups $n$ identical coins on the left for every initial arrangement if and only if $n \le k \le \lceil 3n/2 \rceil$.
2. **Problem 2 (Functional Equation)**: The unique function $f : \mathbb{R}^+ \to \mathbb{R}^+$ such that each $x \in \mathbb{R}^+$ admits a unique $y \in \mathbb{R}^+$ with $x f(y) + y f(x) \le 2$ is $f(x) = 1/x$.
3. **Problem 3 (Prime Circle)**: For any positive integer $k$ and finite set $S$ of odd primes, there is at most one circular arrangement of $S$ up to rotation and reflection in which every pair of neighboring primes has product $x^2 + x + k$ for some positive integer $x$.
4. **Problem 4 (Convex Pentagon Concyclicity)**: In a convex pentagon $ABCDE$ with $BC = DE$ and interior point $T$ satisfying $TB = TD$, $TC = TE$, and $\angle ABT = \angle TEA$, the intersections $P = AB \cap CD$, $Q = AB \cap CT$, $R = AE \cap CD$, $S = AE \cap DT$ (with $P,B,A,Q$ and $R,E,A,S$ in linear order) lie on a circle.
5. **Problem 5 (Factorial-Power Diophantine Equation)**: The only triples $(a, b, p)$ of positive integers with $p$ prime and $a^p = b! + p$ are $(2, 2, 2)$ and $(3, 4, 3)$.
6. **Problem 6 (Nordic Squares & Grid Tree Lemma)**: Every $m \times n$ board ($m, n \ge 1$) admits an independent set of marked cells whose unmarked complement forms a tree, and the minimum total number of uphill paths in an $n \times n$ Nordic square is $2n^2 - 2n + 1$.
