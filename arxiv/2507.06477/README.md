# An Improved Bound for Plane Covering Paths (`arXiv:2507.06477`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *An Improved Bound for Plane Covering Paths* by Hugo A. Akitaya, Greg Aloupis, Ahmad Biniaz, Prosenjit Bose, Jean-Lou De Carufel, Cyril Gavoille, John Iacono, Linda Kleist, Michiel Smid, Diane Souvaine, and Leonidas Theocharous (`arXiv:2507.06477`).

All definitions, geometric case analyses (both general-position and collinear configurations), the constructive $O(n \log n)$ algorithm, and the introductory and main bounds on $\pi(n)$ are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorems.

## Source & Attribution

- **Title**: *An Improved Bound for Plane Covering Paths*
- **Author(s)**: Hugo A. Akitaya, Greg Aloupis, Ahmad Biniaz, Prosenjit Bose, Jean-Lou De Carufel, Cyril Gavoille, John Iacono, Linda Kleist, Michiel Smid, Diane Souvaine, Leonidas Theocharous
- **Copyright**: Copyright © 2025 Hugo A. Akitaya, Greg Aloupis, Ahmad Biniaz, Prosenjit Bose, Jean-Lou De Carufel, Cyril Gavoille, John Iacono, Linda Kleist, Michiel Smid, Diane Souvaine, Leonidas Theocharous (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.06477 (`arXiv:2507.06477v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

Every declaration lives in `namespace Papers.arxiv_2507_06477`.

| Source Item (`main.tex`) | Lean Declaration(s) | Statement |
| :--- | :--- | :--- |
| Definition of plane covering path (`main.tex:149-152`) | `PolygonalPath`, `PolygonalPath.Covers`, `PolygonalPath.IsNoncrossing`, `SegmentsNoncrossing` | A polygonal path in `EuclideanSpace ℝ (Fin 2)` covers `P` if every point lies on one of its closed segments, and is non-crossing if its vertices are distinct and distinct segments intersect only at a shared endpoint. |
| Question (`main.tex:159-160`) | `planeCoveringNumber` | $\pi(n)$: the minimum $k \in \mathbb{N}$ such that every $n$-point set in $\mathbb{R}^2$ admits a non-crossing covering path with at most $k$ straight-line segments. |
| Introductory lower bound (`main.tex:162`) | `planeCoveringNumber_ge_half`, `parabolaSet_two_mul_numSegments_ge` | $n / 2 \le \pi(n)$ for every $n \in \mathbb{N}$, witnessed by the general-position parabola set $\{(k, k^2) \mid 0 \le k < n\}$. |
| Introductory upper bound (`main.tex:162`) | `planeCoveringNumber_le_sub_one` | $\pi(n) \le n - 1$ for every $n \ge 2$ (rotating so $x$-coordinates are distinct and connecting points left to right). |
| **Theorem 1** (`\label{path-thr}`, `main.tex:200-205`) — existence & $\pi(n)$ bound | `exists_plane_covering_path`, `planeCoveringNumber_le` | Every finite set $P \subset \mathbb{R}^2$ of $n$ points (without any general-position restriction) admits a non-crossing covering path with at most $\lceil 6n/7 \rceil$ segments; hence $\pi(n) \le \lceil 6n/7 \rceil$. |
| **Theorem 1** (`\label{path-thr}`, `main.tex:203-204, 405-413`) — $O(n \log n)$ algorithm | `planeCoveringPathAlgo`, `planeCoveringPathAlgo_correct`, `planeCoveringPathAlgo_numSegments_mul_seven_le`, `planeCoveringPathAlgo_time_le`, `planeCoveringPathAlgo_time_O_n_log_n`, `planeCoveringPathAlgo_time_isBigO_family`, `planeCoveringPathAlgo_time_isBigO` | Constructive algorithm in `Cslib.Algorithms.Lean.TimeM` that lexicographically sorts (`TimeM.mergeSort`), deduplicates, computes a rigid rotation angle (`planarRot`), sweeps left to right via `intermediateStep`, and rotates back; produces a valid non-crossing covering path of at most $\lceil 6n/7 \rceil$ segments (and $\lfloor 6n/7 \rfloor$ for $n \ge 2$) in time $\le n \lceil \log_2 n \rceil + 15n + 3 = O(n \log n)$. |
| Non-degenerate concrete witnesses | `witness_parabola7`, `witness_parabola8`, `witness_nineDotGrid` | Verified covering-path witnesses on `parabolaSet 7` ($\le 6$ segments), `parabolaSet 8` ($\le 6 < 7$ segments, strictly beating $n - 1$), and the collinear $3 \times 3$ `nineDotGrid` ($\le 7$ segments). |

## Module Structure

- `Papers/arxiv_2507_06477.lean` — Umbrella module re-exporting all submodules.
- `Papers/arxiv_2507_06477/Defs.lean` — `PolygonalPath`, `SegmentsNoncrossing`, `Covers`, `IsNoncrossing`, affine invariance (`mapAffine`), reversal, concatenation (`isNoncrossing_concat_of_slab`), and `planeCoveringNumber`.
- `Papers/arxiv_2507_06477/Geometry.lean` — Planar orientation (`orient`), slopes (`slope`), affine line heights (`lineY`), line intersections (`lineInter`), reflection symmetries (`reflectX`, `reflectY`), `SlabStep`, and 5-/6-segment non-crossing path constructors.
- `Papers/arxiv_2507_06477/Cases12.lean` — Case 1 (3-point convex hull, `main.tex:238-281`), Case 2 (4-point convex hull with one exterior point, `main.tex:283-336`), and direct collinear handlers (`stepCol_123`, `stepCol_234`, `stepCol_345`, `stepCol_124_pos`).
- `Papers/arxiv_2507_06477/Case3.lean` — `Step6Or7`, Case 3a (5-point convex hull with both diagonals crossing on the right, `main.tex:338-368`), and Case 3b subcases (a)–(d) (`main.tex:370-393`).
- `Papers/arxiv_2507_06477/Step.lean` — Case 3b subcases (e)–(f) (`main.tex:395-397`) and the master 8-point `intermediateStep` (`main.tex:238-404`) covering all configurations `l' < q₁ < ... < q₇` without assuming general position.
- `Papers/arxiv_2507_06477/Algorithm.lean` — Lexicographic sorting via `TimeM.mergeSort`, linear-time deduplication and rigid rotation (`planarRot`), right-associative linear-time sweep (`sweepLoopM`), `planeCoveringPathAlgo` correctness and $O(n \log n)$ complexity, Theorem 1, introductory bounds on $\pi(n)$, and concrete witnesses.

## Upstream Dependencies

- **Mathlib**: `EuclideanSpace ℝ (Fin 2)`, `segment ℝ`, `AffineEquiv`, `Asymptotics.IsBigO`, `Real.arctan`, `Real.log`, `Nat.clog`, `Finset`, `Prod.Lex`.
- **Cslib**: `Cslib.Algorithms.Lean.TimeM` (`TimeM`, `✓`, `⟪...⟫`) and `Cslib.Algorithms.Lean.MergeSort.MergeSort` (`TimeM.mergeSort`, `mergeSort_perm`, `mergeSort_sorted`, `mergeSort_time`, `mergeSort_same_length`).
- **PaperLib**: `PaperLib.Geometry.Euclidean.AnnulusTrilateration` (`planarCross`), `PaperLib.Geometry.Euclidean.SquareDiskArea.Basic` (`planarPoint`), and `PaperLib.Geometry.Euclidean.PlanarCurve` (`planarRot`).
