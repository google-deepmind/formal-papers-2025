# VQhull: a Fast Planar Quickhull (`arXiv:2510.09417`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, algorithms, correctness proofs,
parallel partitioning invariants, cacheline-disjointness property, and planar geometry analyses
from Thomas Koopman, Jordy Aaldering, Bernard van Gastel, and Sven-Bodo Scholz, *VQhull: a Fast
Planar Quickhull* (`arXiv:2510.09417`). Every theorem is proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *VQhull: a Fast Planar Quickhull*
- **Author(s)**: Thomas Koopman, Jordy Aaldering, Bernard van Gastel, Sven-Bodo Scholz
- **Copyright**: Copyright © 2025 Thomas Koopman, Jordy Aaldering, Bernard van Gastel, Sven-Bodo Scholz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.09417 (`arXiv:2510.09417v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

All declarations live in `namespace Papers.arxiv_2510_09417` and are re-exported from
`Papers/arxiv_2510_09417.lean`.

- `Papers/arxiv_2510_09417/PlanarGeom.lean`: Euclidean planar geometry primitives on
  `EuclideanSpace ℝ (Fin 2)` (`Point`, `orient`, `LeftOf`, `RightOf`, `lineOf`, `distToLine`,
  `lexLE`), exact point-to-line distance and comparison test (`main.tex:167-175`), triangle
  discarding (`main.tex:116-120`), and extreme-point criteria (`main.tex:122-127`).
- `Papers/arxiv_2510_09417/Quickhull.lean`: Algorithm 1 (`quickhull`, `quickhullRec`,
  `hullWithPivot`, `main.tex:108-181`), convex hull equality (`convexHull_quickhull`), exact
  extreme-point characterization (`quickhull_eq_extremePoints`), duplicate-free strict clockwise
  ordering (`quickhull_isClockwiseConvex`, `quickhull_nodup`, `quickhull_clockwise`), and a
  7-point non-vacuity witness (`quickhull_nonvacuity_witness`).
- `Papers/arxiv_2510_09417/SubsetExtract.lean`: Algorithm 2 vectorized in-place subset extraction
  (`subsetExtract`, `extractStep`, `vcompress`, `main.tex:239-347`), loop invariant and
  Assertions 1–3 (`ExtractionInvariant`, `ExtractionInvariant.assertion3`,
  `ExtractionInvariant.max_gap_ge`), exact multiset correctness (`subsetExtract_correct`),
  non-vacuity witness (`subsetExtract_nonvacuity_witness`), and source-note counterexamples.
- `Papers/arxiv_2510_09417/ParallelExtract.lean`: Section 3.2 block-cyclic distribution
  (`blockCyclicThread`, `blockCyclicIndices`, `main.tex:362-366`), cacheline disjointness
  (`blockCyclic_cacheline_disjoint`, `main.tex:474-475`), Key Observation
  (`parallel_key_observation`, `main.tex:426-435`), in-place Dutch National Flag 3-way cleanup
  (`dnfRange`, `parallelCleanup`, `parallelCleanup_correct`, `main.tex:436-448`), concrete
  instantiation with per-thread Algorithm 2 (`parallelStepWithSubsetExtract_spec`,
  `parallelExtract_end_to_end`), non-vacuity witness (`parallelExtract_nonvacuity_witness`), and
  source-note counterexample.
- `Papers/arxiv_2510_09417/CircleOctagon.lean`: Section 5.2 unit-circle tangent distance
  (`dist_unitCircleTangent_eq`, `circle_tangent_infDist_eq`, `circle_tangent_infDist_le`,
  `circle_tangent_infDist_isBigO`, `main.tex:585-606`), Section 6 general Akl–Toussaint
  elimination (`akl_toussaint_discard_not_extreme`, `akl_toussaint_convexHull_eq`), inscribed
  regular octagon extrema, half-space and unique exterior-sector orientation partition
  (`mem_aklOctagon_iff_orient_nonpos`, `disk_exterior_unique_orient_pos`), exact Lebesgue areas
  `2√2` and `π` with `0.89 < 2√2 / π < 0.91` (`volume_aklOctagon`, `volume_unitDisk`,
  `aklOctagon_area_ratio_bounds`, `main.tex:798-831`), and non-vacuity witness
  (`aklOctagon_nonvacuity_witness`).

## Formalized Results

| Source location (`main.tex`) | Mathematical statement | Lean declaration(s) |
| :--- | :--- | :--- |
| §2.1 (`167-175`) | Orientation predicate `LeftOf` / `RightOf` and signed distance comparison | `orient`, `LeftOf`, `RightOf`, `distToLine_eq`, `distToLine_gt_iff` |
| §2.1 (`116-127`) | Extreme-point membership of leftmost, rightmost, and farthest points; triangle discarding | `leftmost_mem_extremePoints`, `rightmost_mem_extremePoints`, `farthest_mem_extremePoints`, `triangle_discard_not_mem_extremePoints`, `disjoint_leftOf_of_orient_le` |
| Alg. 1 (`138-165`) | Planar Quickhull (`QuickHull` / `Hull`) computes exact extreme vertices in strict clockwise order | `quickhull`, `hullWithPivot_eq_quickhullRec`, `quickhull_subset`, `convexHull_quickhull`, `quickhull_eq_extremePoints`, `quickhull_isClockwiseConvex`, `quickhull_nodup`, `quickhull_clockwise` |
| §3.1, Alg. 2 (`239-347`) | Vectorized double-buffered subset extraction preserves exact multisets `S₁` and `S₂` via Assertions 1–3 | `vcompress`, `subsetExtract`, `ExtractionInvariant`, `ExtractionInvariant.assertion3`, `ExtractionInvariant.max_gap_ge`, `initExtraction_invariant`, `extractStep_invariant`, `extractLoop_spec`, `subsetExtract_correct` |
| §3.2 (`362-366`) | Block-cyclic index partition `I^(t)` of `[0, n)` across `T` threads | `blockCyclicThread`, `blockCyclicIndices`, `mem_blockCyclicIndices_iff`, `blockCyclicIndices_disjoint`, `biUnion_blockCyclicIndices` |
| §4 (`474-475`) | Block size a multiple of cacheline size eliminates cross-thread cacheline sharing | `blockCyclic_cacheline_disjoint` |
| §3.2 (`426-435`) | Key Observation on global write-pointer extrema `w_l^{\min}, w_l^{\max}, w_r^{\min}, w_r^{\max}` | `wlMin`, `wlMax`, `wrMin`, `wrMax`, `pointer_extrema_bounds`, `parallel_key_observation` |
| §3.2 (`436-448`) | In-place Dutch National Flag 3-way cleanup on active windows and full parallel extraction | `dnfRange_correct`, `parallelCleanup_correct`, `parallelStepWithSubsetExtract_spec`, `parallelExtract_end_to_end` |
| §5.2 (`585-606`) | Distance from `(cos(θ + δ), sin(θ + δ))` to tangent line at `(cos θ, sin θ)` is `1 - cos δ = O(δ²)` | `dist_unitCircleTangent_eq`, `circle_tangent_infDist_eq`, `circle_tangent_infDist_le`, `circle_tangent_infDist_isBigO` |
| §6, Fig. `\label{fig:akl}` (`798-831`) | Akl–Toussaint octagon elimination, inscribed octagon area `2√2 ≈ 90%` of unit disk, unique exterior-sector orientation partition | `akl_toussaint_discard_not_extreme`, `akl_toussaint_convexHull_eq`, `aklOctagonVertex_extrema`, `mem_aklOctagon_iff_orient_nonpos`, `disk_exterior_unique_orient_pos`, `volume_aklOctagon`, `volume_unitDisk`, `aklOctagon_area_ratio_bounds` |

## Scope & Conventions

- In `main.tex:365`, the block-cyclic index formula is written `(pk + s)b + j` using `p, s` in
  place of the variables `T, t` introduced on lines 362–364; `mem_blockCyclicIndices_iff` uses the
  consistent parameters `(T * k + t) * b + j`.
- Empirical benchmark timings, hardware bandwidth measurements, and energy figures (Sections 4–5
  excluding the analytic circle-tangent calculation in Section 5.2 and cacheline-disjointness
  property in Section 4) are experimental measurements rather than mathematical theorems and are
  not formalized.
- Algorithm 2 (`subsetExtract`) is formalized under the natural alignment precondition `2 * d ≤ n`
  and `d ∣ n` matching the paper's full-register `vload` / `while r_l < r_r` loop
  (`main.tex:299-313`; tail handling is discussed in `main.tex:292-293`).

## Formalization Notes

During formalization of `arXiv:2510.09417`, four literal expressions in the compiled LaTeX source
required minor sign, index, or scope corrections to match the paper's intended algorithm and
proofs. Each note below pairs a compiling counterexample to the literal wording with the repaired
statement proved under standard Lean axioms.

1. **Algorithm 2 postcondition (`main.tex:296`, `arXiv:2510.09417`)**: The `Ensure` clause of
   Algorithm 2 states that the output array is "a permutation of $P$",
   whereas the algorithm intentionally overwrites discarded points `P \ (S₁ ∪ S₂)` (`main.tex:232-233,
   443`). Theorem `Papers.arxiv_2510_09417.counterexample_subsetExtract_not_full_perm` constructs
   a concrete `d = 2, n = 4` instance where the full output array is not a permutation of `P`.
   The intended postcondition — exact multiset equality of `P'[0, w_l)` with `S₁` and `P'[w_r, n)`
   with `S₂` — is proved in `Papers.arxiv_2510_09417.subsetExtract_correct`.

2. **Algorithm 2 gap invariant (`main.tex:323-327`, `arXiv:2510.09417`)**: In the proof of
   Assertion 3 for Algorithm 2, the prose writes `(r_l - w_l) + (r_r - w_l) ≥ 2d` and concludes
   `min(r_l - w_l, r_r - w_l) ≥ d`. The right-side write buffer gap is `w_r - r_r` rather than
   `r_r - w_l`, and a sum `≥ 2d` guarantees that the *maximum* (not the minimum) of the two gaps is
   at least `d` — which is precisely what the `if r_l - w_l ≥ d ... else ...` branch uses. Theorem
   `Papers.arxiv_2510_09417.counterexample_source_gap_sum_and_min` exhibits a valid reachable
   state (`d = 2, n = 8`) falsifying both the literal sum `(r_l - w_l) + (r_r - w_l) ≥ 2d` and
   `min(r_l - w_l, w_r - r_r) ≥ d`. The repaired invariant `(r_l - w_l) + (w_r - r_r) ≥ 2d` and
   consequence `max(r_l - w_l, w_r - r_r) ≥ d` are proved in
   `Papers.arxiv_2510_09417.ExtractionInvariant.assertion3` and
   `Papers.arxiv_2510_09417.ExtractionInvariant.max_gap_ge`.

3. **Key Observation right-subarray interval (`main.tex:431`, `arXiv:2510.09417`)**: Section 3.2's
   Key Observation writes `P[0, w_r^{\max}) \subseteq S_2` instead of `P[w_r^{\max}, n) \subseteq
   S_2`. Theorem `Papers.arxiv_2510_09417.counterexample_source_wrMax_interval` exhibits a valid
   2-thread block-cyclic extraction where `0 < w_r^{\max}` while slot `0` belongs to `S₁`. The
   repaired statement `P[w_r^{\max}, n) \subseteq S_2` is proved in
   `Papers.arxiv_2510_09417.parallel_key_observation`.

4. **Circle tangent-line distance sign (`main.tex:600-601`, `arXiv:2510.09417`)**: Section 5.2
   writes `|\cos(\theta)\cos(\theta + \delta) + \sin(\theta + \delta)\sin(\theta) - 1| =
   \cos(\delta) - 1 = O(\delta^2)`. Because `\cos(\delta) ≤ 1`, the absolute value equals
   `1 - \cos(\delta) ≥ 0` rather than `\cos(\delta) - 1 ≤ 0`. Theorem
   `Papers.arxiv_2510_09417.counterexample_source_circle_tangent_sign` verifies the discrepancy at
   `θ = 0, δ = π / 2` (distance `1` vs. `-1`), while
   `Papers.arxiv_2510_09417.circle_tangent_infDist_eq`, `circle_tangent_infDist_le`, and
   `circle_tangent_infDist_isBigO` establish the exact distance `1 - cos δ ≤ δ² / 2 = O(δ²)`.
