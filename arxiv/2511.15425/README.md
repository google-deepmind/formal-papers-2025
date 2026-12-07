# Beyond Tchakaloff Quadrature: Positive Functionals, Frames and Widths (`arXiv:2511.15425v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Beyond Tchakaloff Quadrature: Positive Functionals, Frames and Widths*
- **Author(s)**: Martin Schäfer, Tino Ullrich
- **Copyright**: Copyright © 2025 Martin Schäfer, Tino Ullrich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.15425 (`arXiv:2511.15425v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This folder contains a self-contained Lean 4 (`v4.36.0`, `module` system) formalization of
Martin Schäfer and Tino Ullrich, *Beyond Tchakaloff Quadrature: Positive Functionals, Frames and
Widths* (`arXiv:2511.15425v1`), formalized inside `namespace Papers.arxiv_2511_15425` and
re-exported through `Papers/arxiv_2511_15425.lean`.

### Formalization Scope

- Covers every theorem, proposition, lemma, corollary, and worked counterexample/benchmark in
  Sections 2–7 under standard Lean axioms.
- Canonical shared carriers are reused directly from `Mathlib`, `TauCeti`
  (`VectorMeasure.scalarMeasureRealPart` / `ImagPart`), and `PaperLib`
  (`Metric.kolmogorovWidth`, `RKHS.quadratureErrorCLM`).
- Expository literature comparisons and unproved heuristic remarks (such as the remark on
  high-probability quadrature citing external concentration methods with unspecified threshold and
  constants `n_{k,μ}` and `C'_{k,μ}` in Section 4, and asymptotic comparisons on mixed Sobolev
  classes) are outside the proved claim set of the source manuscript; all quantitative statements
  proved in the source manuscript (including the expected Monte Carlo error bound for finite-trace
  RKHS) are formalized.

## Module Map

| Module | Paper Section(s) | Key Formalized Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2511_15425` (`Papers/arxiv_2511_15425.lean`) | All | Root re-export of all 10 modules |
| `ExtendedMeasures.lean` | §2.1 | Extended signed measures (`WithTop ℝ`), Hahn–Jordan decomposition, `KMeasure`, discrete measures, Bochner integration |
| `ConvexHulls.lean` | §2 | `linHull`, `coneHull`, `intLinHull`/`intConvHull`/`intConeHull`, supporting hyperplanes, Carathéodory subsampling, `effDim` |
| `Quadrature.lean` | §2 | Exact `𝕜`- and real-weighted quadrature, Bisgaard–Tchakaloff quadrature (`exists_tchakaloff_quadrature`), weight sums, minimal-node family `V_{m,n}` |
| `PositiveFunctionals.lean` | §3 | `IsRealPreserving`, `realPartFunctional`, real-weighted characterization, `IsSetPositiveFunctional`, real positive discretizability, finite-domain & strictly positive cases, two counterexamples |
| `NodeSuitability.lean` | §3 | `IsPositivelyDiscretizable` for `𝕜`-linear functionals via `kerNonneg`, second proof of Tchakaloff quadrature, three-way node-set suitability in `𝕜`, `ℝ`, and `ℝ≥0` |
| `MarcinkiewiczZygmund.lean` | §5 | `conjSubspace`, `effDim = dim_𝕜 V ↔ V̄ = V`, `L_2` and even-`p` `L_p`-Marcinkiewicz–Zygmund equalities, polarization, finite-measure and minimal-node sharpness |
| `Widths.lean` | §4 | `tchakaloffWidth`, `ennrealTchakaloffWidth`, uniform & `L_2` Kolmogorov width bounds, distorted ellipsoids, separable vs. non-separable RKHS counterexample on `[0, 1]`, finite-trace RKHS `O(n^{-1/2})` Monte Carlo bounds |
| `ContinuousFrames.lean` | §6 | `rankOneOuter`, `posDefSqrt`/`posDefInvSqrt`, orthonormal discretization, continuous/discrete `μ`-frames, optimal frame bounds, analysis/synthesis/frame operators, Loewner order |
| `FrameSubsampling.lean` | §6 | Parseval `μ`-frame equivalence (`parseval_muFrame_tfae`), discrete scalability, exact weighted subsampling, unweighted counterexample in `𝕜²`, prescribed frame-operator tuning |
| `OptimalDesign.lean` | §7 | `christoffelFun`, `christoffelWeight`, `christoffelRescale`, `WeightedKnot`, `d_optimal_design_tfae`, weight recovery, `F^{-1/2}` reduction, indicator example on `ℕ`, joint trigonometric benchmark `trig_joint_benchmark` |
