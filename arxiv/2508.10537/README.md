# Computing the Fréchet Distance When Just One Curve is $c$-Packed: A Simple Almost-Tight Algorithm (`arXiv:2508.10537`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all definitions, geometric complexity bounds, and approximation algorithms (with explicit Real-RAM running times in `Cslib.Algorithms.Lean.TimeM ℕ`) from Conradi, van der Hoog, van der Horst, and Ophelders (`arXiv:2508.10537`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Computing the Fréchet Distance When Just One Curve is $c$-Packed: A Simple Almost-Tight Algorithm*
- **Author(s)**: Jacobus Conradi, Ivor van der Hoog, Thijs van der Horst, Tim Ophelders
- **Copyright**: Copyright © 2025 Jacobus Conradi, Ivor van der Hoog, Thijs van der Horst, Tim Ophelders (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.10537 (`arXiv:2508.10537v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2508_10537` and are exported by `Papers/arxiv_2508_10537.lean`. Running times are modeled using the upstream `Cslib.Algorithms.Lean.TimeM ℕ` time-complexity monad.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2508_10537/Defs.lean` | Polygonal curves in $\mathbb{R}^d$, $c$-packedness, continuous Fréchet distance, $\Delta$-free space, reachability, short/long free cells, greedy $\mu$-simplification |
| `Papers/arxiv_2508_10537/CurveGeometry.lean` | Subcurve length-in-ball geometry and reparameterization utilities |
| `Papers/arxiv_2508_10537/FrechetMetric.lean` | Metric properties of `frechetDist` and cell-level reachability extensions |
| `Papers/arxiv_2508_10537/AltGodau.lean` | Alt–Godau dynamic-programming reachability recurrence and soundness/completeness |
| `Papers/arxiv_2508_10537/FrechetReachability.lean` | Exact equivalence `frechetDist P Q ≤ Δ ↔ IsReachable P Q Δ P.paramLen Q.paramLen` (Section 2) |
| `Papers/arxiv_2508_10537/Simplification.lean` | Geometric properties of greedy $\mu$-simplifications (Lemma 1 geometry) |
| `Papers/arxiv_2508_10537/FreeSpaceComplexity.lean` | Section 3 free-space complexity bounds: Lemmas 2–6, Theorem 2, and the $\Delta = 0$ counterexample |
| `Papers/arxiv_2508_10537/RealRAM.lean` | Real-RAM geometric primitives in `TimeM ℕ` and timed Lemma 1 (`lem_simplificationIsClose`) |
| `Papers/arxiv_2508_10537/FreeSpaceBFS.lean` | Diagonal-wave BFS reachable-cell explorer `exploreReachableM` with optional cell budget |
| `Papers/arxiv_2508_10537/ExponentialApprox.lean` | Bringmann–Mulzer $O(d(n+m))$-time $2^{O(n+m)}$-approximation `exponentialApproxM` |
| `Papers/arxiv_2508_10537/Algorithms.lean` | Algorithm 1 (Lemma 7), `FallibleDecider` (Lemma 8), and packedness-oblivious `RefineUpperBound` (Lemma 9) |
| `Papers/arxiv_2508_10537/MainTheorems.lean` | `ApproxFréchetDistance`, Theorem 1 (`thm_main`), linear-bound corollary, and Theorem 3 (`thm_weaker_main`) |
| `Papers/arxiv_2508_10537/Witnesses.lean` | Concrete non-degenerate intended-domain joint-hypothesis witnesses in $\mathbb{R}^2$ |

## Mapping from Source Paper to Lean 4

| Source Item (`main.tex`, `arXiv:2508.10537`) | Lean Declaration(s) |
| :--- | :--- |
| Section 2, Free Space & Reachability (`main.tex:194–201`) | `IsFreePoint`, `freeSpace`, `IsReachable`, `frechetDist_le_iff_reachable` |
| **Theorem 1** (`thm:main`, `main.tex:208–215`, `656`) | `approxFrechetDistanceM`, `thm_main` |
| Definition 3.1, Greedy $\mu$-simplifications (`def:greedy_simplification`, `main.tex:265–279`) | `greedySimplification`, `greedySimplificationM` |
| **Lemma 1** (`lem:simplificationIsClose`, `main.tex:280–288`) | `greedySimplification_frechetDist_le`, `greedySimplification_isPacked`, `lem_simplificationIsClose` |
| **Lemma 2** (`lem:symmetricFreespace`, `main.tex:289–295`) | `symmetric_cpacked_freeCells_le` (for $\Delta > 0$); `counterexample_symmetricFreespace_delta_zero` (for $\Delta = 0$) |
| **Theorem 2** (`thm:symmetric_complexity_free_space`, `main.tex:297–303`) | `symmetric_complexity_free_space` |
| **Lemma 3** (`lem:long_edges_packed`, `main.tex:324–364`) | `longEdges_isPacked`, `card_longEdges_intersect_ball_le` |
| **Lemma 4** (`lem:few_intersections_ball`, `main.tex:366–385`) | `card_segments_intersect_ball_le` |
| **Lemma 5** (`lem:free_short_cells`, `main.tex:387–404`) | `card_shortFreeCells_le` |
| **Lemma 6** (`lem:free_long_cells`, `main.tex:406–446`) | `card_longFreeCells_le`, `card_longFreeCells_lt` |
| **Algorithm 1** (`alg:polynomial`, `main.tex:467–513`) | `approxDeciderM`, `approxFrechetPolynomialM` |
| **Lemma 7** (`lemm:with_polynomial_estimate`, `main.tex:516–537`) | `lemm_with_polynomial_estimate` |
| **Theorem 3** (`thm:weaker_main`, `main.tex:544–549`) | `approxFrechetPolynomialM_of_linear_bound`, `thm_weaker_main` |
| **Lemma 8** (`lem:fallible_decider`, `main.tex:567–589`) | `fallibleDeciderBudget`, `fallibleDeciderM`, `lem_fallible_decider` |
| **Lemma 9** (`main.tex:600–649`) | `refineUpperBoundM`, `lem_refineUpperBound` |
| **Algorithm 2** (`alg:approximation`, `main.tex:660–708`) | `exponentialApproxM`, `fallibleDeciderM`, `refineUpperBoundM`, `approxFrechetDistanceM` |

## Modeling & Scope

- **Real-RAM complexity model**: Every algorithmic routine returns a value in `Cslib.Algorithms.Lean.TimeM ℕ`, charging `O(d)` unit steps for each $d$-dimensional vector operation, distance evaluation, segment-ball intersection, and Alt–Godau cell update, matching the paper's Real-RAM convention (`main.tex:190–202`).
- **Packedness-oblivious execution**: Neither `refineUpperBoundM` nor `approxFrechetDistanceM` accepts the packedness constant `c` or a proof of `IsPacked` as input. Unconditional termination on all polygonal curves follows from `PolygonalCurve.isPacked_self`, which proves that every polygonal curve $P$ is $(2 \cdot \mathrm{numEdges}(P) + 1)$-packed.
- **Standing domain parameters**: Complexity bounds take `1 ≤ d` (ambient dimension) and `1 ≤ c` (any non-constant curve satisfies `2 ≤ c` by `IsPacked.two_le_of_exists_ne`; `main.tex:596,644` initialize $c' = 1$ with $c' < 2c$). Lemmas 7 and 9 take `0 < frechetDist P Q` as required by the $\log(\Delta^+ / d_F(P, Q))$ term; Theorems 1 and 3 handle all $d_F(P, Q) \ge 0$ unconditionally (the $d_F(P, Q) = 0$ branch is handled directly via `exponentialApprox_eq_zero_iff`). In Algorithm 1 (`main.tex:508`), the pseudocode prints $\frac{\varepsilon}{4}\Delta$ where the proof (`main.tex:525–528`) uses $\frac{\varepsilon'}{4}\Delta$ with $\varepsilon' = \varepsilon / 3$; `approxDeciderM` uses $\frac{\varepsilon'}{4}\Delta$.
- **Intended-domain non-vacuity**: `Papers/arxiv_2508_10537/Witnesses.lean` constructs concrete non-collinear 3-vertex curves `witnessCurveP` and `witnessCurveQ` in $\mathbb{R}^2$ with exact Fréchet distance `1` and packedness `5`, witnessing joint satisfiability of all hypotheses of Theorems 1–3 and Lemmas 1–9.

## Formalization Notes

- **Boundary condition $\Delta = 0$ in Lemma 2 (`lem:symmetricFreespace`, `main.tex:289–295`, `arXiv:2508.10537`)**: The statement of Lemma 2 writes "For any $\Delta \ge 0$ and $\varepsilon \in (0, 1)$", whereas Definition 3.1 (greedy $\mu$-simplification, `main.tex:265`) assumes $\mu > 0$, and at $\Delta = 0$ we have $\mu = \frac{\varepsilon}{4}\Delta = 0$. Taking $P = Q$ in $\mathbb{R}^1$ with $N + 1$ coincident vertices at the origin gives $1$-packed curves whose greedy $0$-simplification retains all $N$ degenerate edges, so all $N^2$ cells of the $0$-free space are free — exceeding any linear bound $C \cdot (2N + 2)$ for arbitrary $C \in \mathbb{R}$ when $N$ is sufficiently large. We formalize Lemma 2 with the hypothesis `0 < Δ` (`Papers.arxiv_2508_10537.symmetric_cpacked_freeCells_le`), matching Theorem 2 (`main.tex:297`), and record the $\Delta = 0$ counterexample in `Papers.arxiv_2508_10537.counterexample_symmetricFreespace_delta_zero` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
