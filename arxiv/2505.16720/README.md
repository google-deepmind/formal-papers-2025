# Streaming Diameter of High-Dimensional Points (`arXiv:2505.16720`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of every compiled definition, algorithm, lemma, theorem, and corollary in Halldórsson, Matsakis, and Veselý, *Streaming Diameter of High-Dimensional Points* (`arXiv:2505.16720`), including an unconditional proof of the cited Chan–Pathak `1.22 + ε` MEB union theorem (`th:chanPathak`).

## Source & Attribution

- **Title**: *Streaming Diameter of High-Dimensional Points*
- **Author(s)**: Magnús M. Halldórsson, Nicolaos Matsakis, Pavel Veselý
- **Copyright**: Copyright © 2025 Magnús M. Halldórsson, Nicolaos Matsakis, Pavel Veselý (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.16720 (`arXiv:2505.16720v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

All declarations live in `namespace Papers.arxiv_2505_16720` and build directly on canonical `Mathlib` inner product spaces (`InnerProductSpace ℝ E`, `ProperSpace E`, `EuclideanSpace ℝ (Fin d)`) and `CslibFrontier` streaming primitives (`Cslib.Streaming.Algorithm`, `Cslib.Streaming.Randomized`).

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2505_16720/MinEnclosingBall.lean` | Extent predicates (`IsMinEnclosingBall`, `IsApproxMEB`, `IsApproxFN`, `IsApproxFP`, `IsApproxCoreset`), MEB existence & uniqueness, **Lemma 1** (`lm:halfspace`), and the dual barycentric characterization of the MEB of a finite union of closed balls. |
| `Papers/arxiv_2505_16720/GuardedBallCover.lean` | **Algorithm 1** (`alg:ours`, Guarded Ball Cover), **Lemma 2** (`lm:close`), **Lemma 3** (`lm:expon`), **Lemma 4** (`lm:small`), execution trace `GBCTrace`, and **Theorem 5** (`th:main`). |
| `Papers/arxiv_2505_16720/ChanPathakBounds.lean` | Elementary logarithm upper bounds, piecewise antiderivatives (`phiLower`, `psiLower`), finite Abel summation identities (`abel_sum_identities`), and three-regime polynomial positivity bounds supporting Theorem 7. |
| `Papers/arxiv_2505_16720/ChanPathak.lean` | Unconditional proof of **Theorem 7** (`th:chanPathak`, the Chan–Pathak `1.22 + ε` MEB union theorem). |
| `Papers/arxiv_2505_16720/Applications.lean` | Streaming algorithms (`gbcFNStreamingAlg`, `gbcFPStreamingAlg`, `gbcMEBStreamingAlg`, `gbcCoresetStreamingAlg`) and **Corollaries 6, 8, and 9 (`cor:new4`)**. |
| `Papers/arxiv_2505_16720/LowerBound.lean` | Coreset-based streaming model (`IsCoresetFNAlgorithm`, `IsCoresetFPAlgorithm`), verification that the Guarded Ball Cover algorithms satisfy it, **Theorem 10** (`Ω(1 / ε)` space lower bounds for FN and FP), and non-degenerate `ℝ³` witnesses. |
| `Papers/arxiv_2505_16720.lean` | Root re-export module for `Papers.arxiv_2505_16720`. |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2505_16720.*`) | Notes |
| :--- | :--- | :--- |
| §2 Preliminaries (L103–114) | `IsMinEnclosingBall`, `IsApproxMEB`, `IsApproxFN`, `IsApproxFP`, `IsApproxCoreset`, `existsUnique_isMinEnclosingBall_of_isCompact` | Holds in any proper real inner product space `E` (including `ℝᵈ`). |
| Algorithm 1 (`alg:ours`, L150–167) | `GuardedBall`, `GBCState`, `gbcInit`, `gbcStep`, `gbcRun`, `gbcStepOpt` | Exact Guarded Ball Cover with deletion threshold `ε² r / 80`. |
| Lemma 1 (`lm:halfspace`, L172–174) | `exists_boundary_mem_halfspace_of_isMinEnclosingBall`, `exists_boundary_dist_sq_ge_of_isMinEnclosingBall` | Proved unconditionally via KKT / separating hyperplane on convex hull. |
| Lemma 2 (`lm:close`, L179–194) | `deleted_ball_subset_closedBall_first` | Any deleted ball lies inside `Metric.closedBall p₁ (ε² r / 40)`. |
| Lemma 3 (`lm:expon`, L199–228) | `radius_step_ge_of_meb`, `GBCTrace.history_expon` | Consecutive added balls satisfy `r_{i+1} ≥ (1 + ε² / 8) r_i`. |
| Lemma 4 (`lm:small`, L238–246) | `deleted_expansion_subset_tight_later_expansion`, `deleted_expansion_subset_later_expansion` | `(1 + ε) B̂ ⊆ (1 + ε / 20) B_i ⊆ (1 + ε) B_i`. |
| Theorem 5 (`th:main`, L250–262) | `guardedBallCover_card_le`, `guardedBallCover_card_le_log`, `guardedBallCover_covers`, `guardedBallCover_main` | Explicit `≤ 83 (1 / ε²) log(1 / ε)` balls (`≤ 85 (1 / ε²) log(1 / ε)` stored points) for `ε ∈ (0, 1/2]` and `S ⊆ (1 + ε)ℬ`. |
| Corollary 6 (L330–331) | `gbcFNStreamingAlg`, `gbcFNStreamingAlg_approx`, `gbcFPStreamingAlg`, `gbcFPStreamingAlg_approx`, `guardedBallCover_fn_fp_corollary` | `(√2 + ε)`-FN (`≤ 680 (1 / ε²) log(1 / ε)` points) and `(√2 + ε)`-FP (`≤ 684 (1 / ε²) log(1 / ε)` points) for `ε ∈ (0, 1/2]`. |
| Theorem 7 (`th:chanPathak`, L338–340) | `chan_pathak_meb_union_radius_le` | Unconditional proof of `r(MEB(⋃ᵢ Bᵢ)) ≤ (1.22 + ε) r(MEB(S))` for any real inner product space `E`. |
| Corollary 8 (L345–347) | `gbcApproxMEB`, `gbcMEBStreamingAlg`, `gbcMEBStreamingAlg_approx`, `guardedBallCover_meb_corollary` | `(1.22 + ε)`-MEB in `≤ 4080 (1 / ε²) log(1 / ε)` stored points for `ε ∈ (0, 1/2]`. |
| Corollary 9 (`cor:new4`, L389–391) | `gbcCoresetStreamingAlg`, `gbcCoresetStreamingAlg_approx`, `guardedBallCover_coreset_corollary` | `(√2 + ε)`-coreset for MEB in `≤ 680 (1 / ε²) log(1 / ε)` stored points for `ε ∈ (0, 1/2]`. |
| Theorem 10 (L404–408) | `IsCoresetFNAlgorithm`, `IsCoresetFPAlgorithm`, `coreset_fn_space_lower_bound`, `coreset_fp_space_lower_bound`, `coreset_streaming_lower_bound` | For all `ε > 0`, `δ ∈ [0, 1)`, `d ≥ ⌊1 / (2ε)⌋ + 1`: `s ≥ (1 - δ) / (2ε)` for FN and `s ≥ (1 - δ) / (8ε)` for FP. |

## Implementation Notes

- **General ambient space**: Sections 2–4 are formalized for an arbitrary proper real inner product space `E` (`[NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]`), which directly generalizes `ℝᵈ` (`EuclideanSpace ℝ (Fin d)`).
- **Theorem 10 for Farthest Pair**: The theorem statement holds unconditionally for both Farthest Neighbor and Farthest Pair. While the source proof (`main.tex`, L419–430) sketches the lower bound using off-coordinate value `2ε` for both queries, for Farthest Pair the orthogonal basis pairs `(eᵢ, eᵢ')` already have distance `√2`, so the formal proof of `coreset_fp_space_lower_bound` uses the same `k = ⌊1 / (2ε)⌋ + 1` standard basis vectors with off-coordinate value `4ε` (for `ε ≤ 1 / 8`), giving `‖qⱼ - eᵢ‖² ≤ 2` for `i ≠ j` while `‖qⱼ - eⱼ‖² > 2(√2 + ε)²`, establishing `s ≥ (1 - δ) / (8ε) = Ω(1 / ε)`.
- **Appendix A (`app:AS15issue`)**: Appendix A is an expository discussion of a proof gap in prior work (`[AS15j]`, Lemma 2) rather than a numbered formal theorem of the present paper, and requires no separate Lean theorem.
